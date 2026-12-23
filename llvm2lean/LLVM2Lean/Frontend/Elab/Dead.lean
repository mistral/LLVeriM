import LLVM2Lean.Frontend.Elab.Func
import LLVM2Lean.IR.Syntax.Wf

/-!
# Unreachable blocks (docs: reading a module, "Unreachable blocks")

LLVM's parser and verifier check every block, reachable or not. The elaborator numbers and
elaborates only the reachable blocks (`Elab.Cfg`) and drops the others, so on its own it would
accept any invalid instruction in an unreachable block. `checkDeadBlocks` checks every statement of
every unreachable block with the same functions as a reachable one, the elaborator's
(`elabFuncTys`) and the checker's (`IR.Func.wf`), each on a small definition made for it:

* the entry block defines every local the statement reads, other than a parameter, at its type:
  an `alloca` of the same type when the local is an `alloca`'s result (lifetime markers require
  one), else `freeze T poison`; then it branches to
* a block with the statement's label `%U`: the statement, then `unreachable` (a `musttail` call
  keeps the `ret` after it); for the terminator, `%U`'s phis when it branches back to `%U`, with
  an entry for the entry block;
* for the terminator, one block per successor `%T`: `%T`'s phis with only their entries for `%U`
  (renamed, so that an entry may read a value of `%T`), its `landingpad`, then `unreachable`, so
  that the edge's arguments are checked as on a reachable edge.

LLVM checks no dominance in unreachable code: a value may be used before its definition, or by
another unreachable block in any order. The statements are checked in an order where every local a
statement reads has a type: the reachable ones (`elabFuncTys`), the phis, landing pads and `invoke`
results (their written types), and the results of the statements checked before. An `invoke` result
that a phi of its unwind destination reads (valid there, never in reachable code) is passed to the
phi as a value of the entry block.

Only invalid IR rejects the module (`ErrKind`), and so does a call of an undeclared `llvm.*` name
the front end cannot classify, which may be invalid IR (`undeclaredUnknown`). A statement that
uses a construct the semantics does not support (inline assembly, `va_arg`, `callbr`, …) is
skipped, and so is every statement
that reads its result: the code never runs, and LLVM accepts it. Statements whose values depend on
each other in a cycle, or a value that reads itself, are skipped too (valid IR, which a definition
in dominance order cannot express). A landing pad is checked in the blocks that unwind to it; one
that no block reaches is checked on the unwind edge of an `invoke` of `null` made for it. A phi in a
block that no block reaches has entries and no predecessor, which `checkPhis` rejects ("PHINode
should have one entry for each predecessor"). The block-grouping rule (phis first, then at most one
`landingpad`) is checked on every unreachable block, as `splitBlock` and `elabInst` check it on the
reachable ones.
-/

namespace LLVM2Lean.Frontend.Elab

open LLVM2Lean FVM

/-- The kind of an elaboration error: the IR is invalid (LLVM rejects it too), or it uses a
construct the semantics does not support. -/
inductive ErrKind where
  | invalid
  | unsupported
  deriving DecidableEq

/-- The kind of an elaboration error (`M`'s message). An unsupported construct's message starts with
`unsupported`, after the context prefixes `withCtx` adds (`block %b: instruction %c: unsupported
va_arg instruction`); `scripts/difftest/compare.py` (`unsupported_construct`) reads the same
rule. -/
def ErrKind.of (e : String) : ErrKind :=
  if (e.splitOn ": ").any (·.startsWith "unsupported") then .unsupported else .invalid

/-- The result of a check of unreachable code: invalid IR rejects; an unsupported construct is
skipped (`none`). -/
def orSkip {α : Type} (x : M α) : M (Option α) := match x with
  | .ok a => pure (some a)
  | .error e => if ErrKind.of e == .unsupported then pure none else throw e

/-! ## The operands of a statement -/

mutual
/-- The leaves of an operand: the values not built of others (a local, a global, a
`blockaddress`, a literal), in constant expressions and metadata operands too. -/
partial def valueLeaves : Raw.Value → List Raw.Value
  | .struct _ es | .array es | .vector es => es.flatMap (valueLeaves ·.val)
  | .splat a | .cast _ a _ => valueLeaves a.val
  | .bin _ _ a b | .extractelement a b => valueLeaves a.val ++ valueLeaves b.val
  | .gep _ _ _ b is => (b :: is).flatMap (valueLeaves ·.val)
  | .insertelement a b c | .shufflevector a b c => [a, b, c].flatMap (valueLeaves ·.val)
  | .md m => mdLeaves m
  | v => [v]
/-- The leaves of the values in a metadata operand (`metadata ptr %x`). -/
partial def mdLeaves : Raw.Md → List Raw.Value
  | .tuple _ es => es.flatMap mdLeaves
  | .node _ _ fs => fs.flatMap fun f => match f.val with
    | .md m => mdLeaves m
    | .list ms => ms.flatMap mdLeaves
    | _ => []
  | .value v => valueLeaves v.val
  | _ => []
end

/-- The local names an operand reads (`%x`). -/
def valueLocals (v : Raw.Value) : List Raw.Name :=
  (valueLeaves v).filterMap fun | .local n => some n | _ => none

def callValues (c : Raw.Call) : List Raw.Value :=
  c.callee :: c.args.map (·.val) ++ c.bundles.flatMap (·.inputs.map (·.val))

/-- The operands of an instruction. -/
def instValues : Raw.Inst → List Raw.Value
  | .bin _ _ _ a b | .fbin _ _ _ a b | .icmp _ _ _ a b | .fcmp _ _ _ a b => [a, b]
  | .fneg _ a | .cast _ _ _ a _ | .freeze a | .load _ _ a _ _ | .extractvalue a _ | .vaArg a _ =>
    [a.val]
  | .select _ c a b | .insertelement c a b | .shufflevector c a b | .cmpxchg _ _ c a b ..
  | .bitinsert c a b => [c.val, a.val, b.val]
  | .bitextract _ a b => [a.val, b.val]
  | .store _ a b _ _ | .insertvalue a b _ | .extractelement a b | .atomicrmw _ _ _ a b _ _ =>
    [a.val, b.val]
  | .phi _ _ inc => inc.map (·.1)
  | .alloca _ _ _ n _ _ => n.toList.map (·.val)
  | .fence _ => []
  | .gep _ _ b is => (b :: is).map (·.val)
  | .call _ _ c => callValues c
  | .landingpad _ _ cs => cs.map fun | .catch v | .filter v => v.val

/-- The operands of a terminator. -/
def termValues : Raw.Term → List Raw.Value
  | .ret v => v.toList.map (·.val)
  | .br _ | .unreachable => []
  | .condBr c _ _ => [c]
  | .switch c _ cs => (c :: cs.map (·.1)).map (·.val)
  | .indirectBr a _ | .resume a => [a.val]
  | .invoke c _ _ | .callBr c _ _ => callValues c

/-- The local names an instruction reads. -/
def instLocals (i : Raw.Inst) : List Raw.Name := (instValues i).flatMap valueLocals

/-- The local names a terminator reads. -/
def termLocals (t : Raw.Term) : List Raw.Name := (termValues t).flatMap valueLocals

/-- The blocks whose address the module takes (`blockaddress(@f, %l)` as `(f, l)`), anywhere: a
global's initialiser, an alias, a personality, an operand. -/
def blockAddrsTaken (rm : Raw.Module) : Std.HashSet (Raw.Name × Raw.Name) :=
  let vals := rm.globals.flatMap (·.init.toList) ++ rm.aliases.map (·.aliasee) ++
    rm.functions.flatMap fun f => f.personality.toList.map (·.val) ++
      (f.body.getD []).flatMap fun b => b.insts.flatMap (instValues ·.op) ++ termValues b.term.op
  (vals.flatMap valueLeaves).foldl (init := {}) fun s v => match v with
    | .blockAddress f l => s.insert (f, l)
    | _ => s

/-- A spelling of an elaborated type. -/
partial def rawTy : IR.Ty → Raw.Ty
  | .void => .void
  | .int w => .int w
  | .byte w => .byte w
  | .fp f => .fp f
  | .ptr a => .ptr a
  | .vec n t => .vec false n (rawTy t)
  | .arr n t => .arr n (rawTy t)
  | .struct p fs => .struct p (fs.map rawTy)

/-! ## The definition made for one statement -/

/-- The entry block's label, the names of the values it passes to `%U`'s phis, and the names of
the successors' phis: not names the lexer produces (it rejects NUL in names). -/
def deadEntry : Raw.Name := .named "\x00entry"
def deadPhiIn (k : Nat) : Raw.Name := .named s!"\x00phi{k}"
def deadStubPhi (j k : Nat) : Raw.Name := .named s!"\x00stub{j}.{k}"
/-- The name under which an `invoke`'s result reaches a phi of its unwind destination. -/
def deadInvokeRes : Raw.Name := .named "\x00result"

/-- The phis of a block, and its leading `landingpad` (`splitBlock`). -/
def phisOf (b : Raw.Block) : List (Raw.Stmt Raw.Inst) := b.insts.takeWhile (·.op matches .phi ..)
def landingOf (b : Raw.Block) : List (Raw.Stmt Raw.Inst) :=
  (b.insts.dropWhile (·.op matches .phi ..)).take 1 |>.filter (·.op matches .landingpad ..)

/-- A phi with only its entries for block `src`. -/
def onlyFrom (src : Raw.Name) (s : Raw.Stmt Raw.Inst) : Raw.Stmt Raw.Inst :=
  match s.op with
  | .phi fmf t inc => { s with op := .phi fmf t (inc.filter (·.2 == src)) }
  | _ => s

/-- The statement to check: instruction `i` of block `u`, or its terminator (`none`). Returns the
blocks after the entry, the locals they read, the names they define, the values the entry block
defines for them besides the imports, and the source names of the internal names (for messages). -/
def deadCheckBody (body : List Raw.Block) (u : Raw.Block) (i : Option Nat) :
    List Raw.Block × List Raw.Name × List Raw.Name × List (Raw.Stmt Raw.Inst) ×
      List (Raw.Name × Raw.Name) :=
  match i with
  | some i =>
    let s := u.insts[i]!
    -- A `musttail` call must be followed by a `ret` of its result.
    let keepRet := (s.op matches .call .musttail ..) && i + 1 == u.insts.length &&
      (u.term.op matches .ret _)
    let term : Raw.Stmt Raw.Term := if keepRet then u.term else { op := .unreachable }
    ([{ label := u.label, insts := [s], term }],
     instLocals s.op ++ (if keepRet then termLocals u.term.op else []), s.result.toList, [], [])
  | none =>
    let succs := u.term.op.successors.eraseDups
    let self := succs.contains u.label
    -- Back to `%U`: its phis, with an entry for the entry block.
    let phis := if !self then [] else (phisOf u).zipIdx.map fun (s, k) =>
      match (onlyFrom u.label s).op with
      | .phi fmf t inc => { s with op := .phi fmf t ((.local (deadPhiIn k), deadEntry) :: inc) }
      | _ => s
    -- An `invoke`'s result read on its unwind edge: from the entry block, at the result's type.
    let unwindRes : Option (Raw.Name × Raw.Name × Raw.Ty) := match u.term.op, u.term.result with
      | .invoke c n uw, some r => if uw == n then none else
        some (uw, r, match c.ty with | .fn rt .. => rt | t => t)
      | _, _ => none
    let fromUnwind (t : Raw.Name) (s : Raw.Stmt Raw.Inst) : Raw.Stmt Raw.Inst :=
      match unwindRes, s.op with
      | some (uw, r, _), .phi fmf ty inc =>
        if uw != t then s else { s with op := .phi fmf ty (inc.map fun (v, l) =>
          (if v == .local r then .local deadInvokeRes else v, l)) }
      | _, _ => s
    -- The successors' phis and landing pads get other names: nothing reads them, and the edge's
    -- arguments may read the values the names denote (`[%p, %U]` in the block of `%p`).
    let succBlocks := (succs.filter (· != u.label)).zipIdx.filterMap fun (t, j) =>
      (body.find? (·.label == t)).map ((t, j, ·))
    let stubs := succBlocks.map fun (t, j, b) =>
        { label := t, term := { op := .unreachable }
          insts := (phisOf b).zipIdx.map (fun (s, k) => { fromUnwind t (onlyFrom u.label s) with
              result := some (deadStubPhi j k) }) ++
            (landingOf b).map ({ · with result := none }) : Raw.Block }
    let names := succBlocks.flatMap fun (_, j, b) =>
      (phisOf b).zipIdx.filterMap fun (s, k) => s.result.map ((deadStubPhi j k, ·))
    let reads := termLocals u.term.op ++ (phis ++ stubs.flatMap (·.insts)).flatMap fun s =>
      match s.op with
      | .phi _ _ inc => inc.flatMap fun (v, l) => if l == u.label then valueLocals v else []
      | _ => []
    let readsRes := stubs.any fun b => b.insts.any fun s => match s.op with
      | .phi _ _ inc => inc.any (·.1 == .local deadInvokeRes)
      | _ => false
    let extra := if !readsRes then [] else (unwindRes.map fun (_, _, rt) =>
      { result := some deadInvokeRes, op := .freeze ⟨rt, .poison⟩ }).toList
    let names := names ++ (unwindRes.map fun (_, r, _) => (deadInvokeRes, r)).toList
    ({ label := u.label, insts := phis, term := u.term } :: stubs,
     reads.filter (· != deadInvokeRes), u.term.result.toList ++ phis.filterMap (·.result), extra,
     names)

/-- A message with the internal names of a check (`deadStubPhi`, `deadInvokeRes`) replaced by the
source names they stand for. -/
def deadSourceNames (names : List (Raw.Name × Raw.Name)) (e : String) : String :=
  -- Longer spellings first: `%\x00stub1.1` is a prefix of `%\x00stub1.10`.
  let names := names.map (fun (n, src) => (local? n, local? src)) |>.mergeSort
    fun a b => a.1.length ≥ b.1.length
  names.foldl (init := e) fun e (n, src) => e.replace n src

/-- The block-grouping rule (`Verifier::visitPHINode`, `visitLandingPadInst`): phis first, then at
most one `landingpad`, first after them. Messages as `elabInst`'s. -/
def checkDeadGrouping (b : Raw.Block) : M Unit := do
  let rest := b.insts.dropWhile (·.op matches .phi ..)
  for (s, k) in rest.zipIdx do
    let what := (s.result.map fun n => s!"instruction {local? n}").getD "instruction"
    match s.op with
    | .phi .. => throw s!"unreachable block {local? b.label}: {what}: phi after a non-phi \
        instruction"
    | .landingpad .. =>
      if k != 0 then throw s!"unreachable block {local? b.label}: {what}: landingpad is not the \
        first non-phi instruction of its block"
    | _ => pure ()

/-- **Check the unreachable blocks of definition `f`** (module docstring). `g` is its numbering,
`reach` the types of its reachable locals (`elabFuncTys`), `m` the elaborated module. -/
def checkDeadBlocks (mc : ModCtx) (ix : Raw.MdIndex) (m : IR.Module) (f : Raw.Function)
    (body : List Raw.Block) (g : Cfg) (reach : Std.HashMap Raw.Name IR.Ty) : M Unit := do
  let arr := body.toArray
  let dead := (List.range arr.size).filter (g.labelOf[·]? |>.join |>.isNone) |>.map (arr[·]!)
  if dead.isEmpty then return
  for b in dead do checkDeadGrouping b
  -- An undeclared intrinsic the front end cannot classify (`undeclaredUnknown`) may be invalid IR:
  -- the module is refused, not the call skipped.
  for b in dead do
    let callees := b.insts.filterMap (fun s => match s.op with
      | .call _ _ c => some c.callee | _ => none) ++
      (match b.term.op with | .invoke c .. | .callBr c .. => [c.callee] | _ => [])
    for v in callees do
      if let .global (.named s) := v then
        if !mc.syms.contains (.named s) && undeclaredUnknown s mc.gpu then
          throw s!"unreachable block {local? b.label}: unsupported undeclared intrinsic @{s}: LLVM \
            rejects an undeclared llvm.* name its table does not have (unknown intrinsic), and the \
            front end cannot tell whether it has this one"
  let params : List Raw.Name := f.params.filterMap (·.name)
  let defOf : Std.HashMap Raw.Name Raw.Inst := body.foldl (init := {}) fun d b =>
    b.insts.foldl (init := d) fun d s => match s.result with | some n => d.insert n s.op | none => d
  let allNames : Std.HashSet Raw.Name := body.foldl (init := {}) fun a b =>
    (b.insts.filterMap (·.result) ++ b.term.result.toList).foldl (·.insert ·) a
  -- The types known before any statement is checked; the names of the statements skipped.
  let mut tys := reach
  let mut skipped : Std.HashSet Raw.Name := {}
  for b in body do
    match ← orSkip (invokeResult? mc b.term) with
    | some (some (r, _, t)) => tys := tys.insert r t
    | some none => pure ()
    | none => if let some r := b.term.result then skipped := skipped.insert r
  for b in dead do
    for s in phisOf b ++ landingOf b do
      match s.op, s.result with
      | .phi _ t _, some n | .landingpad t _ _, some n =>
        match ← orSkip (withCtx s!"unreachable block {local? b.label}" (mc.ty t)) with
        | some t => tys := tys.insert n t
        | none => skipped := skipped.insert n
      | _, _ => pure ()
  let mut todo : List (Raw.Block × Option Nat) := dead.flatMap fun b =>
    let lead := (phisOf b ++ landingOf b).length
    ((List.range b.insts.length).filter (· ≥ lead)).map (b, some ·) ++ [(b, none)]
  for _ in [0:todo.length + 1] do
    if todo.isEmpty then break
    let mut later := []
    for (u, i) in todo do
      let (blocks, reads, defined, extra, names) := deadCheckBody body u i
      let result := i.bind fun i => u.insts[i]!.result
      let outside := reads.eraseDups.filter fun n => !params.contains n && !defined.contains n
      -- Skipped: a value that reads itself, or a statement that reads a skipped one.
      let readsSelf := i.any fun i => result.any (instLocals u.insts[i]!.op).contains
      if readsSelf || outside.any skipped.contains then
        if let some n := result then skipped := skipped.insert n
        continue
      -- Wait for the type of a local defined in unreachable code and not checked yet.
      if outside.any fun n => allNames.contains n && !tys.contains n then
        later := later ++ [(u, i)]
        continue
      let imports : List (Raw.Stmt Raw.Inst) := outside.filterMap fun n => do
        let t ← tys.get? n
        match defOf.get? n with
        | some (.alloca _ _ at_ _ al _) =>
          some { result := n, op := .alloca false false at_ none al none }
        | _ => some { result := n, op := .freeze ⟨rawTy t, .poison⟩ }
      let phiIns : List (Raw.Stmt Raw.Inst) := match blocks with
        | b :: _ => (phisOf b).zipIdx.filterMap fun (s, k) => match s.op with
          | .phi _ t _ => some { result := some (deadPhiIn k), op := .freeze ⟨t, .poison⟩ }
          | _ => none
        | [] => []
      let entry : Raw.Block := { label := deadEntry, insts := imports ++ extra ++ phiIns,
                                 term := { op := .br u.label } }
      let synth := entry :: blocks
      let what := match i with
        | some i => (u.insts[i]!.result.map fun n => s!"instruction {local? n}").getD
            s!"instruction {i}"
        | none => "terminator"
      let checked := withCtx "unreachable code" do
        let r := do
          let (fn, defs) ← elabFuncTys mc ix { f with body := some synth } synth (← bodyCfg synth)
          match IR.Func.wf m fn with
          | .ok () => pure defs
          | .error e => throw s!"block {local? u.label}: {what}: checker: {e}"
        match r with
        | .ok defs => pure defs
        | .error e => throw (deadSourceNames names e)
      match ← orSkip checked with
      | some defs =>
        if let some n := result then
          if let some t := defs.get? n then tys := tys.insert n t
      | none => if let some n := result then skipped := skipped.insert n
    -- The rest depend on each other in a cycle, or on such a value: skipped.
    if later.length == todo.length then break
    todo := later
  -- A landing pad that no block reaches: no unwind edge checks it above.
  let targets : Std.HashSet Raw.Name := body.foldl (init := {}) fun s b =>
    b.term.op.successors.foldl (·.insert ·) s
  for b in dead do
    let lp := landingOf b
    if lp.isEmpty || targets.contains b.label then continue
    let normal : Raw.Name := .named "\x00normal"
    let call : Raw.Call := { ty := .void, callee := .null, args := [] }
    let synth : List Raw.Block :=
      [{ label := deadEntry, insts := [], term := { op := .invoke call normal b.label } },
       { label := normal, insts := [], term := { op := .unreachable } },
       { label := b.label, insts := lp, term := { op := .unreachable } }]
    let _ ← orSkip <| withCtx "unreachable code" do
      let (fn, _) ← elabFuncTys mc ix { f with body := some synth } synth (← bodyCfg synth)
      match IR.Func.wf m fn with
      | .ok () => pure ()
      | .error e => throw s!"block {local? b.label}: landing pad: checker: {e}"

end LLVM2Lean.Frontend.Elab
