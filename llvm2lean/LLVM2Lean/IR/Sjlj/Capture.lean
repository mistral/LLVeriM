import LLVM2Lean.IR.Syntax.Builtin
import LLVM2Lean.IR.Syntax.StdLib

/-!
# What the landing of a `longjmp` reads off the recording function

The landing of a `longjmp` poisons what LLVM's passes may have compiled differently from the
semantics: the bytes of the function's local objects that LLVM's alias analysis may hide from the
jump (the landing rule), the destinations of call-slot copies, and the levels code generation may
recompute after the landing (the scope rule). Each is a static question about the recording
function, answered here once, by a scan of its body, without running it.

LLVM's answers are not computable from one module in general: passes may delete a capture, inline
a callee or infer an attribute. Where the scan cannot be exact it errs towards more poison: the
facts that hide an object (`capturedBefore`, `argReaches`) or exempt it (`volatileOnly`) may be
missed; the facts that poison (`objectCall`, `originOf?`, `mayWrite`, `callSlotDest`, `g2Levels`,
`allocaAfter`) may be reported where LLVM would not. One fact errs the other way: `ownGlobals`,
which adds an object, follows GlobalOpt's own conditions and may miss a global that inlining makes
the function's own.

**Captures LLVM's passes cannot remove.** A capture counts only when every capture analysis sees it
after LLVM's pipeline too. So the scan does not count an argument of a call to a C library function
(InferFunctionAttrs marks most of their pointer parameters `captures(none)`, and SimplifyLibCalls
may rewrite the others into intrinsics that capture nothing), nor an argument of a call that only
reads memory and either returns nothing or neither unwinds nor fails to return (deleted when its
result is unused). A store of the pointer into an `alloca` counts only when that `alloca` is
captured too (`capturedAllocas`): SROA and mem2reg may remove the stores into an `alloca` whose
pointer does not escape, and leave alone one whose pointer does. A capture counts only where it
runs before the call on every path (`mustBefore`, dominance), and a definition captures a
parameter only when it does so before any call it makes and before it returns (`paramCaps`):
constant propagation and inlining may delete a capture on a conditional path.

**Positions and levels.** A position `(l, i)` is the instruction `i` of block `l`, or, when `i` is
the block's number of instructions, its terminator: an `invoke` there is the call at that position,
as the frame suspended at it has `pc = insts.length`. Every instruction pushes one level, `void`
results included (`fnStep`), so level `k` of a block's scope is its dominators' levels, then its
parameters (landing-pad payload, then phis; the entry block's are the function's), then one per
instruction (docs: reading a module, "Dominator-scoped environments"). An `invoke`'s result is no
level of any block's scope: its normal edge reads it as one more level and passes it as a phi.
-/

namespace LLVM2Lean.IR.Sjlj

/-- An instruction's position in a function: its block and its index in the block's `insts`. -/
abbrev Pos := Label × Nat

/-- A function-local object in LLVM's sense (`isIdentifiedFunctionLocal`), by the IR value that
identifies it. -/
inductive Origin where
  /-- The result of the `alloca` at `p`. -/
  | alloca (p : Pos)
  /-- The memory of the function's parameter `i`, when `byval`, `noalias` or `sret`. -/
  | param (i : Nat)
  /-- The result of the call at `p` that may return a fresh object (`objectCall`): `malloc`,
  `calloc`, `__attribute__((malloc))`, and every pointer a function the module defines or a call
  through a pointer returns. -/
  | call (p : Pos)
  /-- Parameter `i` of block `l` (not the entry block): a phi, or an `invoke`'s result passed to its
  normal edge, that may point into an object (`objectDefs`). LLVM does not take a phi for an object,
  but its passes may fold one into a single allocation, and an `invoke`'s result is one. -/
  | phi (l : Label) (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-! ## Levels, positions and the control-flow graph -/

/-- What defines a level: parameter `i` of block `l`, or the instruction at a position. Unlike a
level, which is relative to a scope, it names one value of the function. -/
inductive LevelDef where
  | param (l : Label) (i : Nat)
  | inst (p : Pos)
  deriving DecidableEq, Repr, Inhabited

/-- The definition of every level of block `l`'s final scope, the mirror of `Func.endCtx`: its
immediate dominator's, then its parameters, then its instructions. -/
def levelDefs (fn : Func) (l : Label) : Array LevelDef :=
  (match fn.blocks[l]?.bind (·.idom) with
    | some p => if p < l then levelDefs fn p else #[]
    | none => #[]) ++
  ((fn.blocks[l]?.map fun b =>
      (List.range b.params.length).map (LevelDef.param l) ++
        (List.range b.insts.length).map fun i => LevelDef.inst (l, i)).getD []).toArray
termination_by l

/-- `levelDefs` of every block, computed once per scan. -/
def scopes (fn : Func) : Array (Array LevelDef) :=
  (List.range fn.blocks.size).toArray.map (levelDefs fn)

/-- The instruction at a position. -/
def instAt? (fn : Func) (p : Pos) : Option Inst :=
  fn.blocks[p.1]?.bind (·.insts[p.2]?)

/-- The call at a position: a `call` instruction, or the `invoke` that ends the block when the
index is the block's number of instructions. -/
def callAt? (fn : Func) (p : Pos) : Option Call :=
  match fn.blocks[p.1]? with
  | none => none
  | some b =>
    match b.insts[p.2]? with
    | some (.call c) => some c
    | some _ => none
    | none =>
      match b.term with
      | .invoke c _ _ => if p.2 == b.insts.length then some c else none
      | _ => none

/-- The value that identifies the object. -/
def Origin.root : Origin → LevelDef
  | .alloca p | .call p => .inst p
  | .param i => .param 0 i
  | .phi l i => .param l i

/-- A terminator's edges: the jump, the number of parameters the edge pushes before the jump's
arguments (the landing-pad payload), and whether the arguments read the `invoke`'s result as one
more level (its normal edge). -/
def edges : Term → List (Jump × Nat × Bool)
  | .br j => [(j, 0, false)]
  | .condBr _ t f => [(t, 0, false), (f, 0, false)]
  | .switch _ _ d cs => (d, 0, false) :: cs.map fun c => (c.2, 0, false)
  | .invoke _ n u => [(n, 0, true), (u, 1, false)]
  | .indirectbr _ ts => ts.map fun j => (j, 0, false)
  | .ret _ | .resume _ | .unreachable => []

/-- The successors of block `l`. -/
def succs (fn : Func) (l : Label) : List Label :=
  (fn.blocks[l]?.map fun b => (edges b.term).map (·.1.target)).getD []

/-- Iterates a step that only adds to a list until it adds nothing, at most `n` times. -/
def grow {α : Type} (step : List α → List α) : Nat → List α → List α
  | 0, s => s
  | n + 1, s => let s' := step s; if s'.length == s.length then s else grow step n s'

/-- One round of reachability: every successor of a block already seen. -/
def reachStep (fn : Func) (seen : List Label) : List Label :=
  seen.foldl (init := seen) fun acc l =>
    (succs fn l).foldl (init := acc) fun acc s => if acc.contains s then acc else acc ++ [s]

/-- The blocks reachable from `start` (included) in the control-flow graph. -/
def reach (fn : Func) (start : List Label) : List Label :=
  grow (reachStep fn) (fn.blocks.size + 1) start

/-- A use at `u` precedes the call at `c`: `u` is reachable from the
entry block (`ent`), and a path leads from it to `c`, within the block or through an edge. -/
def before (fn : Func) (ent : List Label) (u c : Pos) : Bool :=
  ent.contains u.1 && ((u.1 == c.1 && u.2 < c.2) || (reach fn (succs fn u.1)).contains c.1)

/-- The position `u` is reachable from the call at `c`: later in its block, or in a block reachable
through an edge. -/
def after (fn : Func) (c u : Pos) : Bool :=
  (u.1 == c.1 && c.2 < u.2) || (reach fn (succs fn c.1)).contains u.1

/-- Block `a` dominates block `b`: `a` is `b` or on its chain of immediate dominators. -/
def dominates (fn : Func) (a b : Label) : Bool :=
  go fn.blocks.size b
where
  /-- The chain from `b`, at most `n` links. -/
  go : Nat → Label → Bool
    | 0, b => a == b
    | n + 1, b => a == b || match fn.blocks[b]?.bind (·.idom) with
      | some p => p != b && go n p
      | none => false

/-- The use at `u` runs before the call at `c` on every path from the entry block: earlier in its
block, or in a block that strictly dominates `c`'s. A pass that proves `u` dead proves `c` dead too;
only dead-store elimination deletes a store of the pointer alone, a limit of the landing rule. -/
def mustBefore (fn : Func) (u c : Pos) : Bool :=
  if u.1 == c.1 then u.2 < c.2 else dominates fn u.1 c.1

/-! ## Operands -/

/-- A call's operands: an indirect callee, then the arguments. -/
def callOpds (c : Call) : List Opd :=
  (match c.callee with | .indirect p => [p] | _ => []) ++ c.args.map (·.val)

/-- Every operand of an instruction, the operands of its contractions included. -/
def instOpds : Inst → List Opd
  | .bin _ _ _ a b _ | .icmp _ _ _ a b | .fcmp _ _ _ a b | .shuffleVector _ a b _ => [a, b]
  | .fbin _ _ _ a b contr =>
    [a, b] ++ contr.flatMap fun k => [k.a.o, k.b.o, k.c.o] ++ (k.guard.map (·.1)).toList
  | .cast _ _ _ _ a | .fneg _ _ a | .fcast _ _ _ _ _ a | .freeze _ a | .extractValue _ a _ => [a]
  | .select _ _ c a b => [c, a, b]
  | .insertValue _ a _ v _ => [a, v]
  | .extractElement _ v _ i => [v, i]
  | .insertElement _ v e _ i => [v, e, i]
  | .bitextract _ _ s o => [s, o]
  | .bitinsert _ _ b v o => [b, v, o]
  | .alloca _ _ n _ _ => [n]
  | .load _ p _ _ _ _ _ => [p]
  | .store _ v p _ _ _ _ => [v, p]
  | .cmpxchg _ p c n _ _ _ _ _ _ _ => [p, c, n]
  | .atomicrmw _ _ p v _ _ _ _ => [p, v]
  | .fence _ => []
  | .gep _ _ b is _ => b :: is.map (·.2)
  | .call c => callOpds c

/-- A terminator's operands, its jumps' arguments excluded. -/
def termOpds : Term → List Opd
  | .condBr c .. | .switch _ c .. | .resume c | .indirectbr c _ => [c]
  | .ret v => v.toList
  | .invoke c .. => callOpds c
  | .br _ | .unreachable => []

/-- The operand is a level whose definition is in `s`; `defs` is the scope it is read in. -/
def inSet (s : List LevelDef) (defs : Array LevelDef) : Opd → Bool
  | .loc k => defs[k]?.any s.contains
  | .const _ => false

/-! ## Attributes of a call -/

/-- The callee's attributes of parameter `i`; none for an indirect call or an intrinsic. -/
def calleeParam (m : Module) (c : Call) (i : Nat) : ParamAttrs :=
  match c.callee with
  | .external d => (m.decls[d]?.bind (·.paramAttrs[i]?)).getD {}
  | .defined f => (m.funcs[f]?.bind (·.paramAttrs[i]?)).getD {}
  | _ => {}

/-- The call site's attributes of argument `i`. -/
def argAttrs (c : Call) (i : Nat) : ParamAttrs := (c.args[i]?.map (·.attrs)).getD {}

/-- The callee's function attributes; none for an indirect call or an intrinsic. -/
def calleeAttrs (m : Module) (c : Call) : FnAttrs :=
  match c.callee with
  | .external d => (m.decls[d]?.map (·.attrs)).getD {}
  | .defined f => (m.funcs[f]?.map (·.attrs)).getD {}
  | _ => {}

/-- The access right allows a write. -/
def accWrites : Access → Bool
  | .write | .readwrite => true
  | .none | .read => false

/-- The call's memory effects: the call site's and the callee's both hold. -/
def callMem (m : Module) (c : Call) : MemEffects := c.attrs.mem.meet (calleeAttrs m c).mem

/-- The effects allow no write at all (`readonly`, `memory(read)`, `memory(none)`). -/
def readsOnly (e : MemEffects) : Bool :=
  !(accWrites e.argmem || accWrites e.inaccessiblemem || accWrites e.errnomem ||
    accWrites e.other)

/-- The parameters whose `captures(…, ret: …)` the front end joined into one attribute
(`FnAttrs.capturesRetJoined`): the call may return the pointer. -/
def joined (m : Module) (c : Call) : List Nat :=
  c.attrs.capturesRetJoined ++ (calleeAttrs m c).capturesRetJoined

/-- The argument's capture attribute keeps full provenance (the default). -/
def provAll (a : ParamAttrs) : Bool := a.captures.provenance == .all

/-- The argument's capture attribute keeps no provenance (`captures(none)`, `captures(address)`):
nothing reached through the copy can be read or written. -/
def provNone (a : ParamAttrs) : Bool := a.captures.provenance == .none

/-! ## The values that point into an object -/

/-- The call's result points into the object when an argument does. `ptrmask` returns its
argument masked; a parameter whose capture the front end joined may come back as the result
(followed, not counted). `blind` is for scans without the module, which cannot read the callee's
attributes: every call result with such an argument is then taken to point into the object. -/
def callCarries (m : Module) (blind : Bool) (inS : Opd → Bool) (c : Call) : Bool :=
  match c.callee with
  | .intrinsic .ptrmask => c.args.head?.any (inS ·.val)
  | .intrinsic _ => false
  | _ =>
    if blind then c.args.any (inS ·.val)
    else (joined m c).any fun i => c.args[i]?.any (inS ·.val)

/-- The instruction's result points into the object when an operand does, as
`PointerMayBeCaptured` follows uses: `getelementptr`, `select`, `bitcast`, `addrspacecast`, and
the calls of `callCarries`. Phis are block parameters, followed through the jumps
(`derivedStep`). Not followed: `ptrtoint` and `inttoptr` (a capture LLVM's passes may remove),
`freeze`, aggregates and vectors that hold the pointer, and pointers reloaded from memory. -/
def carries (m : Module) (blind : Bool) (inS : Opd → Bool) : Inst → Bool
  | .gep _ _ b _ _ => inS b
  | .select _ _ _ a b => inS a || inS b
  | .cast op _ _ _ a => (op == .bitcast || op == .addrspacecast) && inS a
  | .call c => callCarries m blind inS c
  | _ => false

/-- Adds a definition to a set kept as a list. -/
def addDef (s : List LevelDef) (d : LevelDef) : List LevelDef :=
  if s.contains d then s else s ++ [d]

/-- One pass over the function: the results `carries` follows, and the phis a jump passes a
member to. -/
def derivedStep (m : Module) (blind : Bool) (fn : Func) (sc : Array (Array LevelDef))
    (s : List LevelDef) : List LevelDef :=
  (List.range fn.blocks.size).foldl (init := s) fun s l =>
    match fn.blocks[l]? with
    | none => s
    | some b =>
      let defs := sc[l]?.getD #[]
      let s := (List.range b.insts.length).foldl (init := s) fun s i =>
        match b.insts[i]? with
        | some ins => if carries m blind (inSet s defs) ins then addDef s (.inst (l, i)) else s
        | none => s
      let me : LevelDef := .inst (l, b.insts.length)
      let s := match b.term with
        | .invoke c _ _ => if callCarries m blind (inSet s defs) c then addDef s me else s
        | _ => s
      (edges b.term).foldl (init := s) fun s ⟨j, extra, res⟩ =>
        let defs' := if res then defs.push me else defs
        (List.range j.args.length).foldl (init := s) fun s k =>
          match j.args[k]? with
          | some a => if inSet s defs' a then addDef s (.param j.target (extra + k)) else s
          | none => s

/-- The values that point into the object of `roots`, without a use limit (LLVM stops at a
number of uses, which only makes it report captures the scan does not). -/
def derived (m : Module) (blind : Bool) (fn : Func) (roots : List LevelDef) : List LevelDef :=
  grow (derivedStep m blind fn (scopes fn))
    (fn.blocks.foldl (fun n b => n + b.params.length + b.insts.length + 1) 1) roots

/-- The function's `alloca`s. -/
def allocaDefs (fn : Func) : List LevelDef :=
  (List.range fn.blocks.size).flatMap fun l =>
    match fn.blocks[l]? with
    | none => []
    | some b => (List.range b.insts.length).filterMap fun i =>
      match (b.insts[i]? : Option Inst) with
      | some (.alloca ..) => some (LevelDef.inst (l, i))
      | _ => none

/-! ## The uses of an object -/

/-- What one use of a pointer into the object can do. -/
inductive UseKind where
  /-- A capture the scan counts: an argument of a direct call to a declaration outside the C
  library, or to a definition that captures that parameter (`paramCaps`), or a store of the pointer
  outside the function's allocas or into allocas counted as captured (`uses`'s `caps`). LLVM's
  passes do not remove it (but for a store dead-store elimination deletes), so every capture
  analysis counts it before and after them when it runs before the call on every path
  (`mustBefore`). -/
  | counted
  /-- A capture the scan does not count, or a use the scan does not follow: an indirect call's
  argument, an argument of a C library function's call, `ptrtoint`, a store into an alloca not
  counted as captured. It may still let a callee write the object. -/
  | escape
  /-- An access through the pointer, by the function or by a callee. -/
  | access (volatile : Bool)
  deriving DecidableEq, Repr

/-- The memory intrinsic's `isvolatile` flag, its last argument, is the constant `i1 true`. -/
def volFlag (c : Call) : Bool :=
  match c.args.getLast?.map (·.val) with
  | some (Opd.const (Const.int w k)) => w == 1 && k.toNat == 1
  | _ => false

/-- The uses of a pointer argument of an intrinsic: none for those that only read the pointer's
value (`ptrmask` returns it, followed by `callCarries`), an access for the memory transfers and
`va_list` operations, which capture nothing, volatile when the call's `isvolatile` flag is set
(`vol`), and an unknown use otherwise. -/
def intrinsicUse (vol : Bool) : Intrinsic → List UseKind
  | .ptrmask | .lifetimeStart | .lifetimeEnd | .objectsize | .assumeAlign | .assumeNonnull
  | .assumeKnown | .assume | .expect | .noaliasScopeDecl => []
  | .memcpy | .memmove | .memset | .memcpyInline => [.access vol]
  | .vaStart | .vaEnd | .vaCopy => [.access false]
  | _ => [.escape, .access false]

/-- The callee is a declaration of the C library: a built-in (`Decl.builtin?`) or a standard-library
name (`Decl.isStdLib`). InferFunctionAttrs gives most of their pointer parameters `captures(none)`
(`puts`, `strlen`, `free`, `realloc`, `printf`'s format), and SimplifyLibCalls may rewrite a call of
the others into one that captures nothing (`memcpy` into `llvm.memcpy`, `printf("%s\n", s)` into
`puts(s)`), so no argument of theirs counts as a capture. The declarations the front end gives
recognised inline assembly (`llvm2lean.asm.`, reserved as library names) are not: LLVM sees an
assembly call, whose pointer operands it counts as captures. -/
def libCall (m : Module) (c : Call) : Bool :=
  match c.callee with
  | .external d => (m.decls[d]?).any fun dc =>
    dc.builtin?.isSome || (dc.isStdLib && !dc.name.startsWith "llvm2lean.asm.")
  | _ => false

/-- The call captures none of its arguments after LLVM's pipeline: it only reads memory, and it
returns nothing (`DetermineUseCaptureKind` counts no capture when it does not unwind either) or it
neither unwinds nor fails to return (`__attribute__((pure))`: deleted as trivially dead when its
result is unused). A used result may carry the pointer; the scan does not follow it, which only
leaves the object hidden from more jumps. -/
def readCall (m : Module) (c : Call) : Bool :=
  let a := (calleeAttrs m c).meet c.attrs
  readsOnly (callMem m c) &&
    ((match c.fty.ret with | .void => true | _ => false) || (a.nounwind && a.willreturn))

/-- The uses a call makes of the object, `tbl` being the parameters each definition captures
(`paramCaps`) and `vol` those each definition accesses only by volatile accesses (`volParams`;
empty: none). An argument of a direct call counts as a capture when its capture attributes keep
full provenance on both sides, it is not a joined `captures(ret: …)` parameter, the call is not a
`readCall` and the callee is not of the C library (`libCall`); for a definition, also when the
definition captures that parameter, so that inlining moves the capture into the caller and
FunctionAttrs cannot infer `captures(none)`. An argument without provenance captures nothing. An
argument of a definition that accesses that parameter only by volatile accesses is a volatile
access. -/
def classifyCall (m : Module) (tbl : Array (List Nat)) (inS : Opd → Bool) (c : Call)
    (vol : Array (List Nat) := #[]) : List UseKind :=
  (match c.callee with
    | .indirect p => if inS p then [UseKind.escape, .access false] else []
    | _ => []) ++
  (List.range c.args.length).flatMap fun i =>
    match c.args[i]? with
    | none => []
    | some a =>
      if !inS a.val then [] else
      match c.callee with
      | .intrinsic k => intrinsicUse (volFlag c) k
      | .indirect _ => if provNone a.attrs then [.access false] else [.escape, .access false]
      | .external _ | .defined _ =>
        let pa := calleeParam m c i
        let counts := provAll a.attrs && provAll pa && !(joined m c).contains i &&
          !readCall m c && !libCall m c &&
          match c.callee with
          | .defined f => (tbl[f]?.map (·.contains i)).getD false
          | _ => true
        let v := match c.callee with
          | .defined f => (vol[f]?.map (·.contains i)).getD false
          | _ => false
        .access v ::
          (if counts then [.counted] else if provNone a.attrs || provNone pa then [] else [.escape])

/-- The uses an instruction makes of the object (`inS`); `inA` tells the pointers that may point
into an alloca not counted as captured, a store into which is not counted (SROA may remove it). A
store of the pointer through anything else (a global, a parameter, a load, a call result or a
captured alloca) is counted. -/
def classifyInst (m : Module) (tbl : Array (List Nat)) (inS inA : Opd → Bool)
    (vol : Array (List Nat) := #[]) : Inst → List UseKind
  | .load _ p _ vol _ _ _ => if inS p then [.access vol] else []
  | .store _ v p _ vol _ _ =>
    (if inS p then [.access vol] else []) ++
      (if inS v then [if inA p then UseKind.escape else .counted] else [])
  | .cmpxchg _ p c n _ _ vol _ _ _ _ =>
    (if inS p then [.access vol] else []) ++ (if inS c || inS n then [.escape] else [])
  | .atomicrmw _ _ p v _ vol _ _ =>
    (if inS p then [.access vol] else []) ++ (if inS v then [.escape] else [])
  | .gep .. | .select .. | .icmp .. => []
  | .cast op _ _ _ a =>
    if inS a && !(op == .bitcast || op == .addrspacecast) then [.escape] else []
  | .call c => classifyCall m tbl inS c vol
  | i => if (instOpds i).any inS then [.escape, .access false] else []

/-- The uses a terminator makes of the object; its jumps' arguments are phis, followed. -/
def classifyTerm (m : Module) (tbl : Array (List Nat)) (inS : Opd → Bool)
    (vol : Array (List Nat) := #[]) : Term → List UseKind
  | .invoke c _ _ => classifyCall m tbl inS c vol
  | .ret (some v) => if inS v then [.escape] else []
  | t => if (termOpds t).any inS then [.escape, .access false] else []

/-- Every use the function makes of the object of `roots`, with its position; `vol` as in
`classifyCall`. A store of the pointer into memory that may be an alloca outside `caps` is not
counted (`classifyInst`); `caps` holds the allocas counted as captured (`capturedAllocas`). -/
def uses (m : Module) (blind : Bool) (tbl : Array (List Nat)) (fn : Func)
    (roots : List LevelDef) (vol : Array (List Nat) := #[]) (caps : List LevelDef := []) :
    List (Pos × UseKind) :=
  let sc := scopes fn
  let s := derived m blind fn roots
  let a := derived m blind fn ((allocaDefs fn).filter (!caps.contains ·))
  (List.range fn.blocks.size).flatMap fun l =>
    match fn.blocks[l]? with
    | none => []
    | some b =>
      let defs := sc[l]?.getD #[]
      ((List.range b.insts.length).flatMap fun i =>
        match b.insts[i]? with
        | some ins => (classifyInst m tbl (inSet s defs) (inSet a defs) vol ins).map ((l, i), ·)
        | none => []) ++
      (classifyTerm m tbl (inSet s defs) vol b.term).map ((l, b.insts.length), ·)

/-- The object of `root` has a counted use at a position `ok` accepts, a store into the allocas of
`caps` counted. -/
def countedAt (m : Module) (tbl : Array (List Nat)) (fn : Func) (ok : Pos → Bool)
    (caps : List LevelDef) (root : LevelDef) : Bool :=
  (uses m false tbl fn [root] (caps := caps)).any fun (u, k) => k == .counted && ok u

/-- **The allocas captured at the positions `ok` accepts**: the least set of the function's allocas
that each have a counted use there, a store of the pointer into an alloca of the set counting
(`countedAt`). SROA leaves alone an alloca whose pointer escapes (LLVM 23.1.6, `SROA.cpp:1135-1138`
and `:6170-6171`), and mem2reg one whose pointer is stored (`PromoteMemoryToRegister.cpp:81-83`), so
a store into it stays, which every capture analysis counts (`CaptureTracking.cpp:323-327`). Each
round that changes the set adds an alloca, so the number of allocas plus one bounds the rounds. -/
def capturedAllocas (m : Module) (tbl : Array (List Nat)) (fn : Func) (ok : Pos → Bool) :
    List LevelDef :=
  let all := allocaDefs fn
  grow (fun caps => caps ++ all.filter fun r => !caps.contains r && countedAt m tbl fn ok caps r)
    (all.length + 1) []

/-- The object of `root` has a counted use at a position `ok` accepts, a store of the pointer into
an alloca counting when the alloca is captured at a position `okA` accepts (`capturedAllocas`).
Without the stores into allocas (`countedAt` with no alloca), or even with them all, the answer
needs no fixpoint. -/
def capturedWhere (m : Module) (tbl : Array (List Nat)) (fn : Func) (okA ok : Pos → Bool)
    (root : LevelDef) : Bool :=
  let all := allocaDefs fn
  countedAt m tbl fn ok [] root ||
    (!all.isEmpty && countedAt m tbl fn ok all root &&
      countedAt m tbl fn ok (capturedAllocas m tbl fn okA) root)

/-! ## The parameters a definition captures -/

/-- The positions a capture must precede for a definition to capture a parameter: each call that
is not to an intrinsic (it may jump, or run a jump further down) and each `ret` or `resume`, in a
block reachable from the entry. -/
def exits (fn : Func) : List Pos :=
  (reach fn [0]).flatMap fun l =>
    match fn.blocks[l]? with
    | none => []
    | some b =>
      let isCall (c : Call) : Bool := match c.callee with | .intrinsic _ => false | _ => true
      ((List.range b.insts.length).filter fun i =>
        match (b.insts[i]? : Option Inst) with
        | some (.call c) => isCall c
        | _ => false).map ((l, ·)) ++
      match b.term with
      | .invoke c _ _ => if isCall c then [(l, b.insts.length)] else []
      | .ret _ | .resume _ => [(l, b.insts.length)]
      | _ => []

/-- One round: the parameters of each definition with a counted capture that runs, on every path
from its entry, before each of its `exits` (`mustBefore`), given the previous round's table for the
calls it makes; a store into an alloca counts when the alloca is captured so too
(`capturedWhere`). Once inlined, such a capture runs before the jump leaves through any call of the
body, and constant propagation cannot delete it alone. -/
def paramCapsStep (m : Module) (tbl : Array (List Nat)) : Array (List Nat) :=
  m.funcs.map fun fn =>
    let ent := reach fn [0]
    let ex := exits fn
    let ok (u : Pos) : Bool := ent.contains u.1 && ex.all fun e => e == u || mustBefore fn u e
    (List.range fn.ty.params.length).filter fun i => capturedWhere m tbl fn ok ok (.param 0 i)

/-- Iterates `paramCapsStep` until it changes nothing, at most `n` times. -/
def paramCapsLoop (m : Module) : Nat → Array (List Nat) → Array (List Nat)
  | 0, t => t
  | n + 1, t => let t' := paramCapsStep m t; if t' == t then t else paramCapsLoop m n t'

/-- The parameters each definition of the module captures, by `FnId`: the least fixpoint
over the call graph, from no capture. Each round that changes the table adds a parameter, so
the module's number of parameters bounds the rounds; stopping early would only miss captures. -/
def paramCaps (m : Module) : Array (List Nat) :=
  paramCapsLoop m (m.funcs.foldl (fun n fn => n + fn.ty.params.length) 1) (m.funcs.map fun _ => [])

/-! ## The analyses -/

/-- The parameter's memory is a local object: `byval` (the callee's copy), `noalias`, or `sret`.
LLVM's `isIdentifiedFunctionLocal` takes `noalias` and `byval`; Clang marks every `sret` `noalias`,
and an `sret` without it is taken too, which only adds an object. -/
def paramObject (fn : Func) (i : Nat) : Bool :=
  (fn.paramAttrs[i]?).any fun a => a.byval.isSome || a.noalias || a.sret.isSome

/-- The call returns a fresh object (`isNoAliasCall`): its result is `noalias` at the call site
or on the callee, or the callee is a C library allocator InferFunctionAttrs marks so
(`Decl.allocKindLib`). -/
def noaliasCall (m : Module) (c : Call) : Bool :=
  (match c.fty.ret with | .ptr .. => true | _ => false) &&
  (c.retAttrs.noalias || match c.callee with
    | .external d => m.decls[d]?.any fun dc => dc.retAttrs.noalias || dc.allocKindLib
    | .defined f => m.funcs[f]?.any (·.retAttrs.noalias)
    | _ => false)

/-- **The call may return a fresh object once LLVM's passes have run**: `noaliasCall`, or a pointer
returned by a function the module defines or by a call through a pointer. FunctionAttrs gives a
definition a `noalias` result when every pointer it returns is null or a fresh allocation (an
allocator wrapper such as `xmalloc`), the inliner moves the allocation into the caller, and a call
through a pointer may become a direct call of either. Deciding which definitions qualify would mean
running those passes, so every one is taken, which only adds objects. A declaration the module does
not define gains no `noalias` but by its attributes or InferFunctionAttrs (`noaliasCall`). -/
def objectCall (m : Module) (c : Call) : Bool :=
  noaliasCall m c ||
    (match c.fty.ret with | .ptr .. => true | _ => false) &&
      match c.callee with
      | .defined _ | .indirect _ => true
      | _ => false

/-- The values that identify an object other than a phi: the `alloca`s, the entry block's
parameters that are objects (`paramObject`), and the results of the calls (`invoke`s included)
that may return one (`objectCall`). -/
def objectRoots (m : Module) (fn : Func) : List LevelDef :=
  ((List.range fn.ty.params.length).filter (paramObject fn)).map (LevelDef.param 0) ++
  (List.range fn.blocks.size).flatMap fun l =>
    match fn.blocks[l]? with
    | none => []
    | some b =>
      ((List.range b.insts.length).filterMap fun i =>
        match (b.insts[i]? : Option Inst) with
        | some (.alloca ..) => some (LevelDef.inst (l, i))
        | some (.call c) => if objectCall m c then some (.inst (l, i)) else none
        | _ => none) ++
      match b.term with
      | .invoke c _ _ => if objectCall m c then [.inst (l, b.insts.length)] else []
      | _ => []

/-- The values that may point into an object of `objectRoots`, phis included: computed once per
function, it tells which phis `originOf?` takes. -/
def objectDefs (m : Module) (fn : Func) : List LevelDef :=
  derived m false fn (objectRoots m fn)

/-- The object a definition identifies (the landing rule's objects), given the function's
`objectDefs` (`ph`): an `alloca`; an entry block's parameter that is `byval`, `noalias` or `sret`;
the result of a call that may return a fresh object (`objectCall`); and a phi that may point into
one of those, an `invoke`'s result included (its normal edge passes it as a phi). A pointer loaded
from memory is none: an object reached at the record only through a pointer stored in memory (an
allocation in a branch that does not dominate the record, whose result Clang stores to a local) is
missed. -/
def originIn (m : Module) (fn : Func) (ph : List LevelDef) : LevelDef → Option Origin
  | .param 0 i => if paramObject fn i then some (.param i) else none
  | .param l i => if ph.contains (.param l i) then some (.phi l i) else none
  | .inst p =>
    match instAt? fn p with
    | some (.alloca ..) => some (.alloca p)
    | some (.call c) => if objectCall m c then some (.call p) else none
    | _ => none

/-- The object level `lvl` of block `l`'s scope identifies (`originIn`), when it is the value that
identifies one, not merely a pointer derived from it. -/
def originOf? (m : Module) (fn : Func) (l : Label) (lvl : Nat) : Option Origin :=
  ((levelDefs fn l)[lvl]?).bind (originIn m fn (objectDefs m fn))

/-- The object is captured, by a use the scan counts, that runs before the call at `c` on every
path from the entry block (`mustBefore`); the use at `c` itself is excluded. A store of the pointer
into an alloca counts when the alloca is captured at `c` or before it on every path: SROA then
keeps the store (`capturedWhere`). Under-approximates LLVM's captures: it ignores the captures
passes may remove (a conditional one included, which constant propagation may delete), and does not
follow pointers through memory, `ptrtoint`, `freeze` or aggregates, so a missed capture leaves the
object hidden. -/
def capturedBefore (m : Module) (fn : Func) (o : Origin) (c : Pos) : Bool :=
  capturedBeforeWith m (paramCaps m) fn o c
where
  /-- `capturedBefore` with the module's `paramCaps` given, to compute the fixpoint once per
  landing rather than once per object. -/
  capturedBeforeWith (m : Module) (tbl : Array (List Nat)) (fn : Func) (o : Origin) (c : Pos) :
      Bool :=
    capturedWhere m tbl fn (fun u => u == c || mustBefore fn u c)
      (fun u => u != c && mustBefore fn u c) o.root

/-- The argument counts for the landing rule's hidden test: the call is to a declaration, or to a
definition that captures that parameter (`paramCaps`); an argument the call does not access
(`readnone`) does not reach the object. An indirect call's arguments do not count. -/
def argCounts (m : Module) (tbl : Array (List Nat)) (c : Call) (i : Nat) : Bool :=
  !(argAttrs c i).readnone && !(calleeParam m c i).readnone &&
  match c.callee with
  | .external _ => true
  | .defined f => (tbl[f]?.map (·.contains i)).getD false
  | _ => false

/-- The landing rule's hidden test at the jumping call: an argument of the call at `c` that counts
(`argCounts`) may point into the object. Under-approximates: only pointers derived from the object
without a capture (`carries`) are seen, which hides the object from more jumps. -/
def argReaches (m : Module) (fn : Func) (o : Origin) (c : Pos) : Bool :=
  argReachesWith m (paramCaps m) fn o c
where
  /-- `argReaches` with the module's `paramCaps` given, as `capturedBefore.capturedBeforeWith`. -/
  argReachesWith (m : Module) (tbl : Array (List Nat)) (fn : Func) (o : Origin) (c : Pos) :
      Bool :=
    match callAt? fn c with
    | none => false
    | some call =>
      let inS := inSet (derived m false fn [o.root]) (levelDefs fn c.1)
      (List.range call.args.length).any fun i =>
        (call.args[i]?.any (inS ·.val)) && argCounts m tbl call i

/-- The intrinsic writes no memory: its arguments are values. -/
def pureIntrinsic : Intrinsic → Bool
  | .assume | .expect | .umin | .umax | .smin | .smax | .abs | .ctlz | .cttz | .ctpop | .bswap
  | .bitreverse | .fshl | .fshr | .saddWithOverflow | .uaddWithOverflow | .ssubWithOverflow
  | .usubWithOverflow | .smulWithOverflow | .umulWithOverflow | .saddSat | .uaddSat | .ssubSat
  | .usubSat | .ushlSat | .sshlSat | .objectsize | .noaliasScopeDecl | .fabs | .copysign | .fma
  | .fmuladd | .sqrt | .fround _ | .fminmax _ | .ucmp | .scmp | .assumeAlign | .assumeNonnull
  | .assumeKnown | .ehTypeidFor | .ptrmask | .returnAddress => true
  | _ => false

/-- The landing rule's written test: the call at `c` may write the object, through a pointer into it
among its arguments (unless the argument is `readonly` or `readnone`, or the effects exclude
`argmem` writes), or because the object is captured, by any use, at or before the call (unless the
effects exclude writes to `argmem` and `other` memory). False at a position that holds no call, and
for an intrinsic that writes nothing. Over-approximates: every use not known to be harmless counts
as a capture, and the call's own capture counts too. -/
def mayWrite (m : Module) (fn : Func) (o : Origin) (c : Pos) : Bool :=
  match callAt? fn c with
  | none => false
  | some call =>
    match call.callee with
    | .intrinsic k => !pureIntrinsic k && writesObject m fn o c call
    | _ => writesObject m fn o c call
where
  /-- The two ways a call writes the object. -/
  writesObject (m : Module) (fn : Func) (o : Origin) (c : Pos) (call : Call) : Bool :=
    let eff := callMem m call
    let inS := inSet (derived m false fn [o.root]) (levelDefs fn c.1)
    let viaArg := accWrites eff.argmem && (List.range call.args.length).any fun i =>
      (call.args[i]?.any (inS ·.val)) &&
        !((argAttrs call i).readonly || (argAttrs call i).readnone ||
          (calleeParam m call i).readonly || (calleeParam m call i).readnone)
    let ent := reach fn [0]
    viaArg || ((accWrites eff.argmem || accWrites eff.other) &&
      (uses m false #[] fn [o.root]).any fun (u, k) =>
        (k == .counted || k == .escape) && (u == c || before fn ent u c))

/-- One round: the parameters of each definition, among those of `t`, that it accesses only by
volatile accesses, an argument of a definition being volatile when that definition's parameter is
in `t` (`classifyCall`). Other uses (a store of the pointer, `ptrtoint`) are allowed, as in
`volatileOnly` without `nowhere`. -/
def volParamsStep (m : Module) (t : Array (List Nat)) : Array (List Nat) :=
  m.funcs.mapIdx fun f fn => ((t[f]?).getD []).filter fun i =>
    (uses m false #[] fn [.param 0 i] t).all fun (_, k) =>
      match k with
      | .access v => v
      | .counted | .escape => true

/-- Iterates `volParamsStep` until it changes nothing, at most `n` times. -/
def volParamsLoop (m : Module) : Nat → Array (List Nat) → Array (List Nat)
  | 0, t => t
  | n + 1, t => let t' := volParamsStep m t; if t' == t then t else volParamsLoop m n t'

/-- **The parameters each definition accesses only by volatile accesses**, by `FnId` (C's
`volatile T *` parameters, as far as the body shows): the greatest fixpoint over the call graph, from
every parameter. Each round that changes the table removes a parameter, so the module's number of
parameters plus one bounds the rounds and the loop reaches the fixpoint. -/
def volParams (m : Module) : Array (List Nat) :=
  volParamsLoop m (m.funcs.foldl (fun n fn => n + fn.ty.params.length) 2)
    (m.funcs.map fun fn => List.range fn.ty.params.length)

/-- The volatile exemption of the landing rule and of the C check under `optnone`: every access to
the alloca is volatile, and, with `nowhere`, no use captures it either. An argument of a definition
that accesses that parameter only by volatile accesses (`volParams`), and a memory intrinsic whose
`isvolatile` flag is set, are volatile accesses. Under-approximates: an argument of a declaration or
of a call through a pointer, and any use the scan does not classify, count as non-volatile accesses,
so the object is not exempted. Without `nowhere` (the C check under `optnone`), a store of the
pointer or a `ptrtoint` is allowed, as C's volatile qualification follows the object. -/
def volatileOnly (m : Module) (fn : Func) (o : Origin) (nowhere : Bool) : Bool :=
  match o with
  | .alloca _ =>
    (uses m false #[] fn [o.root] (volParams m)).all fun (_, k) =>
      match k with
      | .access v => v
      | .counted | .escape => !nowhere
  | _ => false

/-- An `llvm.memcpy`, `llvm.memmove` or `llvm.memcpy.inline`. -/
def isTransfer : Callee → Bool
  | .intrinsic .memcpy | .intrinsic .memmove | .intrinsic .memcpyInline => true
  | _ => false

/-- The object of `d` is an argument of a call that is not an intrinsic. -/
def passedToCall (fn : Func) (sc : Array (Array LevelDef)) (d : List LevelDef) : Bool :=
  (List.range fn.blocks.size).any fun l =>
    match fn.blocks[l]? with
    | none => false
    | some b =>
      let inD := inSet d (sc[l]?.getD #[])
      let isCall (c : Call) : Bool :=
        (match c.callee with | .intrinsic _ => false | _ => true) && c.args.any (inD ·.val)
      b.insts.any (fun | .call c => isCall c | _ => false) ||
        (match b.term with | .invoke c _ _ => isCall c | _ => false)

/-- The operand is the result of a load from a pointer in `t`. -/
def loadsFrom (fn : Func) (sc : Array (Array LevelDef)) (t : List LevelDef)
    (defs : Array LevelDef) : Opd → Bool
  | .loc k =>
    match defs[k]? with
    | some (.inst q) =>
      match instAt? fn q with
      | some (.load _ p _ _ _ _ _) => inSet t (sc[q.1]?.getD #[]) p
      | _ => false
    | _ => false
  | .const _ => false

/-- The call-slot addition: the alloca is the destination of a memory transfer (`llvm.memcpy`,
`llvm.memmove`, or a load and a store) whose source is an alloca passed to a call, and the transfer
may run after the recording call at `s` (`after`), so MemCpyOpt may let that call write the
destination directly. A transfer that runs only before the record copies before it, whichever call
writes the destination, and the record sees the copy's bytes. Over-approximates: the load and store
may be of any type (LLVM's call-slot rewrite also takes a scalar pair), in any blocks, and pointers
are followed through every call result (`blind`). -/
def callSlotDest (fn : Func) (o : Origin) (s : Pos) : Bool :=
  match o with
  | .alloca _ =>
    let m : Module := default
    let sc := scopes fn
    let dst := derived m true fn [o.root]
    let t := derived m true fn
      ((allocaDefs fn).filter fun r => passedToCall fn sc (derived m true fn [r]))
    (List.range fn.blocks.size).any fun l =>
      match fn.blocks[l]? with
      | none => false
      | some b =>
        let defs := sc[l]?.getD #[]
        (List.range b.insts.length).any fun i => after fn s (l, i) &&
          match b.insts[i]? with
          | some (.call c) => isTransfer c.callee && match c.args with
            | d :: src :: _ => inSet dst defs d.val && inSet t defs src.val
            | _ => false
          | some (.store _ v p _ _ _ _) => inSet dst defs p && loadsFrom fn sc t defs v
          | _ => false
  | _ => false

/-- The scope rule: among the levels below `n` of block `l`'s scope, those defined in a block of
`entered` (block parameters included), closed under "defined by a non-phi instruction with an
operand in the set". An instruction's operands are levels below its own, shared by its block's
scope and `l`'s, so one pass in level order closes the set. A level without a definition is
included (over-approximation). -/
def g2Levels (fn : Func) (l : Label) (n : Nat) (entered : List Label) : List Nat :=
  let defs := levelDefs fn l
  ((List.range n).foldl (init := []) fun acc k =>
    let hit := match defs[k]? with
      | none => true
      | some (.param b _) => entered.contains b
      | some (.inst p) => entered.contains p.1 ||
        match instAt? fn p with
        | some i => (instOpds i).any fun | .loc j => acc.contains j | .const _ => false
        | none => true
    if hit then k :: acc else acc).reverse

/-- The save point's test: an `alloca` is reachable in the control-flow graph from the call at `c`,
later in its block or in a block reachable through an edge. The entry block has no predecessor, so
an entry-block `alloca` before `c` never qualifies, and every one that does is outside the entry
block, of non-constant size, or after `c`. -/
def allocaAfter (fn : Func) (c : Pos) : Bool :=
  let later := reach fn (succs fn c.1)
  (allocaDefs fn).any fun
    | .inst u => (u.1 == c.1 && c.2 < u.2) || later.contains u.1
    | .param .. => false

/-- An `llvm.stackrestore` is reachable from the call at `c` (`after`): the function may leave the
scope of a variable-length array allocated before `c`. -/
def restoreAfter (fn : Func) (c : Pos) : Bool :=
  (List.range fn.blocks.size).any fun l =>
    match fn.blocks[l]? with
    | none => false
    | some b => (List.range b.insts.length).any fun i =>
      after fn c (l, i) && match (b.insts[i]? : Option Inst) with
        | some (.call k) => (k.callee matches .intrinsic .stackrestore)
        | _ => false

/-- **The record takes the implicit stack save point**: an `alloca` (`allocaAfter`) or an
`llvm.stackrestore` (`restoreAfter`) may run after the recording call at `c`. With the save point,
the landing ends the blocks allocated since the record, and a program `stackrestore` to an older
point (leaving a variable-length array's scope, C17 7.13.2.1p2) ends the save point, so that the
landing's restore is `unsupported`. -/
def saveNeeded (fn : Func) (c : Pos) : Bool :=
  allocaAfter fn c || restoreAfter fn c

/-! ## Globals a function owns -/

mutual
/-- The constant mentions global `g`. -/
def constMentions (g : GlobalId) : Const → Bool
  | .global g' _ => g' == g
  | .vec _ cs | .arr _ cs | .struct _ cs => constsMention g cs
  | .bin _ _ _ a b => constMentions g a || constMentions g b
  | .cast _ _ _ _ c => constMentions g c
  | .gep _ _ base idxs => constMentions g base || constsMention g idxs
  | _ => false
/-- One of the constants mentions global `g`. -/
def constsMention (g : GlobalId) : List Const → Bool
  | [] => false
  | c :: cs => constMentions g c || constsMention g cs
end

/-- The operand mentions global `g`. -/
def opdMentions (g : GlobalId) : Opd → Bool
  | .const c => constMentions g c
  | .loc _ => false

/-- The operand is global `g` itself. -/
def isGlobal (g : GlobalId) : Opd → Bool
  | .const (.global g' _) => g' == g
  | _ => false

/-- How an instruction uses global `g`: whether it is a non-volatile load or store with `g` as its
pointer, and whether it mentions `g` in any other way. -/
def instGlobalUse (g : GlobalId) : Inst → Bool × Bool
  | .load _ p _ vol _ _ _ =>
    if isGlobal g p && !vol then (true, false) else (false, opdMentions g p)
  | .store _ v p _ vol _ _ =>
    if isGlobal g p && !vol then (true, opdMentions g v)
    else (false, opdMentions g v || opdMentions g p)
  | i => (false, (instOpds i).any (opdMentions g))

/-- The terminator mentions global `g`, its jumps' arguments included. -/
def termMentions (g : GlobalId) (t : Term) : Bool :=
  (termOpds t).any (opdMentions g) || (edges t).any fun e => e.1.args.any (opdMentions g)

/-- Some operand of the function reads the level `d` defines, a jump's argument included. -/
def usedAnywhere (fn : Func) (sc : Array (Array LevelDef)) (d : LevelDef) : Bool :=
  (List.range fn.blocks.size).any fun l =>
    match fn.blocks[l]? with
    | none => false
    | some b =>
      let defs := sc[l]?.getD #[]
      let me : LevelDef := .inst (l, b.insts.length)
      let rd := inSet [d] defs
      b.insts.any (fun i => (instOpds i).any rd) || (termOpds b.term).any rd ||
        (edges b.term).any fun ⟨j, _, res⟩ =>
          j.args.any (inSet [d] (if res then defs.push me else defs))

/-- The function mentions global `g` anywhere. -/
def fnMentions (g : GlobalId) (fn : Func) : Bool :=
  (fn.personality.any (constMentions g)) ||
  fn.blocks.any fun b =>
    b.insts.any (fun i => let u := instGlobalUse g i; u.1 || u.2) || termMentions g b.term

/-- A load of global `g` whose result is used runs, on every path, after a store to `g`
(`mustBefore`): `isPointerValueDeadOnEntryToFunction`'s condition, which GlobalOpt needs to turn the
global into an alloca. A load whose result is never read may be deleted, so it needs no store. -/
def deadOnEntry (fn : Func) (g : GlobalId) : Bool :=
  let sc := scopes fn
  let pos (pick : Bool × Bool → Inst → Bool) : List Pos :=
    (List.range fn.blocks.size).flatMap fun l =>
      match fn.blocks[l]? with
      | none => []
      | some b => ((List.range b.insts.length).filter fun i =>
          (b.insts[i]?).any fun ins => pick (instGlobalUse g ins) ins).map ((l, ·))
  let stores := pos fun u ins => u.1 && ins matches .store ..
  let loads := pos fun u ins => u.1 && ins matches .load ..
  loads.all fun ld => !(usedAnywhere fn sc (.inst ld)) || stores.any (mustBefore fn · ld)

/-- The landing rule's globals: the module's internal globals (`Module.localGlobals`) whose every
use is a load or a store in function `f`, at least one, and whose every used load follows a store
(`deadOnEntry`), as `GlobalId`s (the index `Addrs.globals` keys). GlobalOpt turns such a global into
an alloca of `f` when `f` is also `norecurse`, a condition dropped here, as FunctionAttrs may infer
it. Under-approximates, as GlobalOpt's own conditions do: a global of aggregate type, one accessed by
a volatile access, or mentioned in a constant expression, an initializer or another function is left
out. -/
def ownGlobals (m : Module) (f : FnId) : List Nat :=
  match m.funcs[f]? with
  | none => []
  | some fn =>
    m.localGlobals.filter fun g =>
      let scalar := m.globals[g]?.any fun gl =>
        match gl.ty with | .struct .. | .arr .. => false | _ => true
      let inInit := m.globals.any fun gl => gl.init.any (constMentions g)
      let elsewhere := (List.range m.funcs.size).any fun f' =>
        f' != f && m.funcs[f']?.any (fnMentions g)
      let us := fn.blocks.toList.flatMap fun b => b.insts.map (instGlobalUse g)
      let other := us.any (·.2) || fn.blocks.any (termMentions g ·.term) ||
        fn.personality.any (constMentions g)
      scalar && !inInit && !elsewhere && us.any (·.1) && !other && deadOnEntry fn g

end LLVM2Lean.IR.Sjlj
