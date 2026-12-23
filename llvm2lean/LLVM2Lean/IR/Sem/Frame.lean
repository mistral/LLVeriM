import FVM.Core.Machine.Frame
import LLVM2Lean.IR.Sem.Inst
import LLVM2Lean.IR.Sem.Intrinsic
import LLVM2Lean.IR.Memory.Budget
import FVM.Libraries.OS.Linux.Table

/-!
# LLVM frames (docs: semantics, "The machine"; semantics, "The LLVM frame")

The LLVM instance of the generic machine's frame interface `FrameSem M CallTarget CallFrame Ret`:

* `CallFrame.fn`: an activation of a defined function, `FnFrame {fn, blk, pc, env, k}`: the block it
  runs, the index of the next instruction, the block's environment, and — while suspended in a
  call — how the callee's result comes back (`RetK`: into the instruction slot at `pc`, or along
  an `invoke`'s edges);
* `CallFrame.env`: an **environment frame** (docs: calls, "External calls are environment frames"),
  an activation of an external function: the environment decides what it does.

A frame's result is `Ret.ret v` or `Ret.unwind e` (an exception in flight, payload `e`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H]

section
variable [Who]

/-- How a suspended frame takes its callee's result (docs: semantics, "The LLVM frame"). -/
inductive RetK where
  /-- A `call` instruction at `pc`: the result is bound in its slot, the frame continues at
  `pc + 1`; an unwind passes through the frame. -/
  | inst
  /-- An `invoke` terminator: a result takes the normal edge (its arguments read in the scope
  extended by the result), an unwind enters the landing pad `unwind` with the payload. -/
  | invoke (normal unwind : Jump)
  deriving Repr, Inhabited

/-- Whether `v` is a pointer other than null: one with provenance that is not `Ptr.null`, or a
nonzero address without provenance. -/
def Val.nonNullPtr : Val → Bool
  | .ptr (.val q) => q != Ptr.null
  | .ptr (.noprov x ..) => x != 0
  | _ => false

/-- An activation of a defined function (docs: semantics, "The LLVM frame"). -/
structure FnFrame where
  fn : FnId
  blk : Label
  /-- The next instruction; `blk.insts.length` is the terminator. While suspended in a call
  instruction, the call's index (the slot its result fills). -/
  pc : Nat
  env : Env
  /-- How the result of the pending call comes back; `.inst` while running. -/
  k : RetK := .inst
  /-- The pending call is a `tail`/`musttail` call: the frame's stack blocks are hidden during
  the callee and restored when it ends (docs: calls, "Tail calls"). -/
  tail : Bool := false
  /-- The call-site attributes of the pending call (checked on its result). -/
  site : Call := default
  /-- The return attributes of the pending call's callee, a defined function or a declaration
  (`Code.retAttrs`): checked on the result after the callee's frame ends, with the call site's
  and the call's metadata (`checkAttrsAll`; `dereferenceable` holds "at the point of the call",
  `LangRef c46feed:1664-1666`). -/
  calleeRet : ParamAttrs := {}
  /-- The pending call's (checked) arguments: an argument the call site marks `returned` that is
  not the result is UB (LangRef `returned`, `returnedArgsBad`; LLVM's reading, docs: readings of
  LangRef, "A result other than the returned argument"). -/
  callArgs : List Val := []
  /-- The stack bytes charged for the pending call's `byval` copies (`chargeCopies`), given back
  when the call ends (`fnResume`); `0` while running. -/
  copyCharge : Nat := 0
  /-- The pending call's callee's claims about its result that LangRef gives no consequence
  (`CalleeLate`), judged when the call returns, after the caller's checks (`fnResume`). -/
  calleeLate : CalleeLate := {}
  deriving Inhabited

/-- An environment frame that runs the exit handlers (`St.atexit`, C17 7.22.4.4p3): what it
ends with once none is left. -/
inductive EnvExit where
  /-- The **start frame**, below the entry function (`EnvFrame.start`): suspended until the entry
  function returns, which begins exit processing (C17 5.1.2.2.3). -/
  | main
  /-- The entry function returned `v`: the run returns `v` after the handlers. -/
  | ret (v : Val)
  /-- `exit(c)` (the built-in, or the environment's `exit` action): the run exits with `c`. -/
  | status (c : BitVec 32)
  deriving DecidableEq, Inhabited

/-- An activation of an external function (docs: calls, "External calls are environment frames"):
its declaration, arguments and the effective function attributes: the declaration's met with the
call site's (`FnAttrs.meet`, set by `init`). -/
structure EnvFrame where
  decl : DeclId
  args : List Val
  /-- The call site's argument types: a variadic built-in (`printf`) checks its arguments against
  them, since an FP value is represented as `Val.int` (C11 7.21.6.1p9). -/
  argTys : List Ty := []
  attrs : FnAttrs := {}
  /-- The environment has taken its first step: the boundary checks are done and the captured
  arguments escaped. A frame resumed after a callback, or still running, acts again without
  repeating them (docs: calls, "External calls are environment frames"). -/
  started : Bool := false
  /-- Exit processing (`EnvExit`): the frame runs the exit handlers instead of acting. -/
  exit : Option EnvExit := none
  /-- The call is served by LLVM's virtual allocator (allocation elision, `LangRef
  c46feed:2155-2160`): an environment answer chose it at the first step of a call to an
  `allockind("alloc,…")` external (`IR.EnvFrame.elide`). The frame then has no memory effect,
  makes no callback, emits no event and returns a block the environment does not know
  (`IR.FnAttrs.elided`, `IR.EnvFrame.step`). -/
  elided : Bool := false
  /-- **A system call that goes on** (a POSIX entry, `IR/Sem/Sys/Posix.lean`): the phase of the
  kernel's table its next section runs, in the frame's next step (`IR.Sys.resume`). A call runs
  one kernel critical section per step; `none` before its first step and once it has ended. -/
  sys : Option (FVM.OS.Linux.Call Val) := none
  deriving Inhabited

/-- The start frame (`EnvExit.main`): the bottom of every whole-program run (`IR.run`), which runs
the exit handlers when the entry function returns. It names no declaration. -/
def EnvFrame.start : EnvFrame := { decl := 0, args := [], exit := some .main }

/-- A frame of the LLVM machine (named `CallFrame` because
`LLVM2Lean.IR.Frame` is the memory model's frame; docs: semantics, "The LLVM frame"). -/
inductive CallFrame where
  | fn (f : FnFrame)
  | env (e : EnvFrame)
  deriving Inhabited

/-- A frame's result: a return value (`Val.unit` for `void`), or unwinding with payload `e`
(a `Ty.lpad` value, docs: calls, "How a frame ends: return or unwind"). -/
inductive Ret where
  | ret (v : Val)
  | unwind (e : Val)
  deriving Repr, Inhabited

/-- A call: the code it enters (a defined function or an external declaration), the arguments,
and the call site's function attributes (which strengthen the callee's, docs: attributes and operand
bundles, "Call site attributes"). -/
structure CallTarget where
  code : Code
  args : List Val
  /-- The call site's argument types (`EnvFrame.argTys`). -/
  argTys : List Ty := []
  site : FnAttrs := {}
  deriving Inhabited

/-! ## Setting up a frame -/

/-- The defined function `f` of the module, `illFormed` if there is none. -/
def Module.func? (m : Module) (f : FnId) : MG H Func :=
  match m.funcs[f]? with
  | some fn => pure fn
  | none => throwIllFormed "call: no such function"

/-- The external declaration `d`, `illFormed` if there is none. -/
def Module.decl? (m : Module) (d : DeclId) : MG H Decl :=
  match m.decls[d]? with
  | some dc => pure dc
  | none => throwIllFormed "call: no such declaration"

/-- The block `l` of `fn`, `illFormed` if there is none. -/
def Func.block? (fn : Func) (l : Label) : MG H Block :=
  match fn.blocks[l]? with
  | some b => pure b
  | none => throwIllFormed "jump: no such block"

/-- Parameter and return attributes whose violation is UB or poison but which this semantics does
not check at this position (docs: attributes and operand bundles, "Attributes the semantics does not
judge"). Ignoring them would make programs more defined than LLVM (docs: attributes and operand
bundles, "Attributes the semantics does not judge"), so a call carrying one is `unsupported` until
it is checked. `noundef`, `nonnull`, `align`, `range`, `nofpclass` and `dereferenceable(_or_null)`
are checked (`checkAttrs`); `sret`, `writable` and `byval` at a call (`checkAbi`, `abiCheck`),
`dead_on_return`/`dead_on_unwind` at the callee's exit (`poisonArg`). On a defined function's
parameter the "based on" ones are checked on the activation's accesses (`ParamAttrs.forEntry`,
`bindRoots`); they stay unchecked on a call site's argument and a return value. `initializes` is
checked on a definition's parameter (`bindRoots`) and modelled on a declaration's
(`poisonInitializes`, `ParamAttrs.forEnv`); on a built-in's or the C++ runtime's declaration
(`Libc.builtinChecks`) it stays unchecked: the callee is deterministic and would leave the bytes it
does not write unchanged, where LangRef makes them undef. A `readnone` on a `byval` source is left
to `abiCheck`: the callee's marks a copy it cannot read (`ParamAttrs.valueChecks`), the call site's
is `unsupported` there. A `captures` that restricts only the address (its provenance `all`) is not
refused here: the environment's answers are chosen independently of the layout, so no run of an
external call depends on the address it was given; a defined callee's is refused at the call instead
(`siteAddrRefusal?`), since the callee's roots come from its own parameters. -/
def ParamAttrs.unchecked (a : ParamAttrs) : Option String :=
  if a.readonly || a.writeonly || (a.readnone && a.byval.isNone) then
    some "readonly/writeonly/readnone"
  else if a.nofree || a.nofreeobj then some "nofree"
  else if a.captures.provenance != .all then some "captures"
  else if !a.initializes.isEmpty then some "initializes"
  else none

/-- **A call site's address-only `captures` on an argument of a call to a defined function**, from
position `i`, the first one: the callee's activation gets its roots and shadows from its own
parameters (`bindRoots`), so the call site's restriction on the address (`ParamShadow.addr`) is not
checked there, `unsupported`. An `address_is_null` restricts nothing a run observes
(`CaptureAddress.barsRead`), so only `none` is refused. Its provenance restrictions are refused for
every callee (`ParamAttrs.unchecked`). -/
def siteAddrRefusal? : Nat → List Arg → Option String
  | _, [] => none
  | i, ⟨_, _, a⟩ :: as =>
    if a.captures.address == .none then
      some s!"argument {i}: attribute captures (the address, at a call to a definition) not modelled"
    else siteAddrRefusal? (i + 1) as

/-- A defined function's parameter attributes as boundary checks at entry (`checkAttrs`): the
"based on" ones, `readonly`/`writeonly`/`readnone`, `nofree`/`nofreeobj`, `captures`,
`initializes` and `dead_on_*`, are checked on the activation's accesses instead (`bindRoots`,
`checkEffect`, `checkFree`, `finalizeInit`, `poisonRecorded`). -/
def ParamAttrs.forEntry (a : ParamAttrs) : ParamAttrs :=
  { a with readonly := false, writeonly := false, readnone := false, nofree := false,
           nofreeobj := false, captures := .all, initializes := [], deadOnReturn := false,
           deadOnUnwind := false }

/-- Function attributes whose violation is UB but which this semantics does not check (docs:
attributes and operand bundles, "Attributes the semantics does not judge"): `speculatable` (LangRef:
its UB "may be observed even if the call site is dead code", which no step can check). A definition
or a call to one carrying it is `unsupported`. A `memory(...)` that tells `argmem` from the other
kinds is checked with "based on" roots (`FnAttrs.act`, `bindRoots`). -/
def FnAttrs.unchecked (a : FnAttrs) : Option String :=
  if a.speculatable then some "speculatable"
  else none

/-- The limits of an activation of a defined function with attributes `a` that begins when the
memory has `mark` blocks (`Act`): a uniform `memory(...)` is the right of both kinds; otherwise
`argmem` and `other` (the module's own code reaches no inaccessible memory). The right on
`errnomem` judges every access to the running thread's `errno` object, the module's own included
(`StG.errnoAt`, `Act.errnoView`, `accessCheck`), and with `inaccessiblemem` the environment's
accesses to the location kinds no block holds (`kindExcluded?`); `nosync` judges its
synchronizations (`checkEnvStep`). -/
def FnAttrs.act (a : FnAttrs) (mark : Nat) : Act :=
  { mem := a.mem.uniform?.getD a.mem.other, argmem := a.mem.uniform?.getD a.mem.argmem,
    nofree := a.nofree, nocallback := a.nocallback, mark,
    inaccmem := a.mem.inaccessiblemem, errnomem := a.mem.errnomem, nosync := a.nosync }

/-- The limits of a built-in's activation (`withLimits`): a `memory(...)` that tells location
kinds apart binds nothing here, the built-in's own accesses go through no root of its own;
`Libc.prelude` judges it statically (`MemEffects.covers`). -/
def FnAttrs.envAct (a : FnAttrs) (mark : Nat) : Act :=
  { a.act mark with mem := a.mem.uniform?.getD .readwrite,
                    argmem := a.mem.uniform?.getD .readwrite,
                    inaccmem := a.mem.uniform?.getD .readwrite,
                    errnomem := a.mem.uniform?.getD .readwrite }

/-- Record the limits of the activation that begins now, with attributes `a` (the definition's met
with the call site's): `unsupported` if they include an unchecked one (`FnAttrs.unchecked`). Its
mark is the heap's record request `actMark`, which is also its entry for a heap that judges
`nofree` on the graph; its exit is `popFrame`'s `actExit`. -/
def pushAct (a : FnAttrs) : MG H Unit := do
  if let some what := a.unchecked then unsupported s!"function attribute {what} not modelled"
  let mark ← LHeap.access ‹Who› (.actMark a.nofree)
  modify fun s => s.setActs (a.act mark :: s.acts)

/-- A parameter with attributes `a` gets a "based on" root (`Root.arg`) and a shadow
(`ParamShadow`): an attribute consults it (a root is made only when something consults it);
`noalias` only under the exact check; `dead_on_*`, whose exit poisons the bytes written through
the parameter (`ParamShadow.wrote`, `poisonRecorded`). Capture roots
enforce provenance when the activation ends (`Captures.keep`) and, while it runs, the address
(`ParamShadow.addr`, `StG.addrCaptureBarred`). -/
def ParamAttrs.rooted (cfg : SemCfg) (a : ParamAttrs) : Bool :=
  a.readonly || a.writeonly || a.readnone || a.nofree || a.nofreeobj || a.captures != .all ||
    !a.initializes.isEmpty || (cfg.noaliasExact && a.noalias) || a.deadOnReturn || a.deadOnUnwind

/-- Only the provenance dimension determines access rights after the activation ends. -/
def Captures.keep (c : Captures) : Keep :=
  match c.provenance with
  | .none => .none
  | .read => .read
  | .all => .all

/-- `q` without the roots of ended activations that restrict nothing any more (`Keep.all`): keeps
the root sets of pointers passed around a loop of calls bounded. `acts` are the live activations,
another thread's included (`StG.liveActsFor`, `bindRoots`): a root of another thread's live call
still restricts (its `nofree` parameter forbids a free based on it, its `noalias` one allows an
access based on it). Over the guessing heap, whose step does not see the other threads' activations,
their roots are all kept, and under `SemCfg.noaliasExact` the running thread's ended ones too
(`HeapReg.unseenActs`), so the graph's `Based` reads every pointer's roots. Over the registry an
ended call's root is dropped, also when another thread's clocks have not seen its exit
(`Reg.gone`): an access through such a pointer, after a rooted call, is then judged not based on
the `noalias` parameter, which adds UB under `SemCfg.noaliasExact` (docs: threads and GPU launches,
"What cross-thread checks miss"). -/
def Ptr.pruneRoots (acts : List Act) (q : Ptr) : Ptr :=
  { q with tags := q.tags.filter fun
    | .arg a _ .all => acts.any (·.id == a)
    | _ => true }

/-- **The bytes a `dead_on_*` parameter `a` counts as written at entry**, its argument at offset
`off`: under `writable`, the dereferenceable bytes `[off, off + N)` (`ParamAttrs.needOf [a]`,
written out here, since it is defined below: `dereferenceable(_or_null)`, `sret(T)`), "loaded and
stored back on entry to the function" (`LangRef c46feed:1848-1849`), a write through the pointer
during the call, which `dead_on_unwind` names: "This includes memory written by the implicit write
implied by the `writable` attribute" (`LangRef c46feed:1913-1915`), and so does `dead_on_return`,
which implies it. None for another parameter. -/
def ParamAttrs.entryWrite (a : ParamAttrs) (off : Nat) : List (Nat × Nat) :=
  let n := max (max a.deref (max ((a.sret.map (·.allocSize)).getD 0)
    ((a.byval.map (·.allocSize)).getD 0))) a.derefOrNull
  if (a.deadOnReturn || a.deadOnUnwind) && a.writable && n != 0 then [(off, off + n)] else []

omit [Who] in
/-- A parameter without `dead_on_*` counts nothing as written at entry. -/
@[simp] theorem ParamAttrs.entryWrite_of_live {a : ParamAttrs} {off : Nat}
    (h : (a.deadOnReturn || a.deadOnUnwind) = false) : a.entryWrite off = [] := by
  simp [ParamAttrs.entryWrite, h]

/-- Whether argument `v` with attributes `a` gets a root (`bindRoots`; `kinds` when the
activation's `memory(...)` tells `argmem` apart): a pointer with provenance outside the null
block. A null pointer, or an address without provenance (`inttoptr`), gets none, also under a
`captures` that restricts the address: it lies in no block whose placement could change what the
call does, so a comparison or a conversion of it keeps nothing private (`LangRef c46feed:3956-3957`
counts the address captured when behaviour depends on it; LLVM's passes read the call's `captures`
only to choose placements of blocks, `CaptureTracking.cpp:302-310` at `llvmorg-23.1.6`;
`Pairs/Capture.lean`, `nullArgSrc`). -/
def needsRoot (cfg : SemCfg) (kinds : Bool) (v : Val) (a : ParamAttrs) : Bool :=
  match v with
  | .ptr (.val q) => q.blk != 0 && (kinds || a.rooted cfg)
  | _ => false

/-- The arguments from position `i` with their roots `arg act i keep` added, and their shadows. -/
def rootArgs (cfg : SemCfg) (kinds : Bool) (acts : List Act) (act : Nat) :
    Nat → List (Val × ParamAttrs) → List Val × List ParamShadow
  | _, [] => ([], [])
  | i, (v, a) :: rest =>
    let r := rootArgs cfg kinds acts act (i + 1) rest
    match v with
    | .ptr (.val q) =>
      if needsRoot cfg kinds v a then
        let q' := q.pruneRoots acts
        let sh : ParamShadow :=
          { idx := i, blk := q.blk, readonly := a.readonly, writeonly := a.writeonly,
            readnone := a.readnone, nofree := a.nofree, nofreeobj := a.nofreeobj,
            noalias := cfg.noaliasExact && a.noalias,
            derefRead := cfg.noaliasExact && a.noalias && (a.deref != 0 || a.derefOrNull != 0),
            addr := a.captures.address,
            retAddr := a.capturesRetAddr,
            inits := a.initializes.map fun (lo, hi) =>
              ((q.off + BitVec.ofInt 64 lo).toNat, (hi - lo).toNat),
            dead := a.deadOnReturn || a.deadOnUnwind,
            wrote := ParamAttrs.entryWrite a q.off.toNat }
        (.ptr (.val { q' with tags := .arg act i a.captures.keep :: q'.tags }) :: r.1, sh :: r.2)
      else (v :: r.1, r.2)
    | _ => (v :: r.1, r.2)

/-- The roots carried by the pointer arguments `args` (`rootArgs` prunes them). -/
def Val.argRoots (args : List Val) : List Root :=
  args.flatMap fun
    | .ptr (.val q) => q.tags
    | _ => []

/-- **Some pointer argument in `args` points into the block of the running thread's `errno`
object** (`Addrs.errno`), whatever the block's kind: an access to the object based on an argument
needs that argument's root (`MemEffects.rootKinds`, `bindRoots`). -/
def StG.errnoArg (s : StG H) (args : List Val) : Bool :=
  match s.addrs.errno with
  | some p => args.any fun
    | .ptr (.val q) => q.blk == p.blk
    | _ => false
  | none => false

omit [LHeap H] [Who] in
/-- With no `errno` object, no argument points to it. -/
@[simp] theorem StG.errnoArg_of_none {s : StG H} (h : s.addrs.errno = none) (args : List Val) :
    s.errnoArg args = false := by
  simp [StG.errnoArg, h]

/-- **The roots of an activation**, right after
`pushAct`: each pointer argument that needs one (`needsRoot`: an attribute of its parameter consults
it, or the activation's `memory(...)` tells `argmem` apart) is "based on" a new root `arg id i keep`
(LangRef: the callee gets "a new pointer with the same address and a derived provenance",
`LangRef c46feed:1582-1585`), and the activation records its id and the shadows. Nothing happens, and
no id is taken, when no argument needs a root: a root-free call is exactly as before roots existed.
`eff` is the activation's `memory(...)`. Two checks decide it. The first reads the attributes and
the arguments, with `eff.argKinds`; the second also reads whether an argument points to the running
thread's `errno` object (`StG.errnoArg`, `MemEffects.rootKinds`). Without such an argument, the
`errnomem` disjunct of `argKinds` is dropped: no access based on an argument reaches the object
(a pointer stays in its block), and under `argmem = other` an access elsewhere has one right, based
on an argument or not (`Act.forbids`), so the roots it would add decide no verdict. -/
def bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val) :
    MG H (List Val) := do
  let pairs := args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))
  unless pairs.any (fun (v, a) => needsRoot cfg eff.argKinds v a) do return args
  let s ← get
  let kinds := eff.rootKinds (s.errnoArg args)
  unless pairs.any (fun (v, a) => needsRoot cfg kinds v a) do return args
  match s.acts with
  | top :: rest =>
    let r := rootArgs cfg kinds (s.liveActsFor (Val.argRoots args) cfg.noaliasExact) s.nextAct 0
      pairs
    modify fun s' => { s' with acts := { top with id := s.nextAct, params := r.2 } :: rest,
                               nextAct := s.nextAct + 1, tagged := true }
    return r.1
  | [] => return args

omit [Who] in
/-- **`bindRoots` roots nothing at a call with no argument at the `errno` object**
(`StG.errnoArg`) when no argument needs a root without one (`needsRoot` with
`MemEffects.rootKinds false`: `argmem` has `other`'s right and no parameter's attribute consults a
root): it returns the arguments, the state unchanged, whatever `errnomem` is. -/
theorem bindRoots_run_of_noErrnoArg {cfg : SemCfg} {eff : MemEffects} {ps : List ParamAttrs}
    {args : List Val} (o : Orc) {s : StG H} (hs : s.errnoArg args = false)
    (h : ∀ x ∈ args.zip (ps ++ List.replicate args.length ({} : ParamAttrs)),
      needsRoot cfg (eff.rootKinds false) x.1 x.2 = false) :
    (bindRoots cfg eff ps args).run o s = .ret [] (.ok args, s) := by
  have hany : (args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))).any
      (fun (v, a) => needsRoot cfg (eff.rootKinds false) v a) = false :=
    List.any_eq_false.mpr fun x hx => by simpa using h x hx
  unfold bindRoots
  by_cases h₁ : (args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))).any
      (fun (v, a) => needsRoot cfg eff.argKinds v a)
  · simp only [h₁, ↓reduceIte]
    rw [SemM.run_bind]
    show (T.ret [] (Except.ok s, s) >>= _) = _
    rw [T.ret_bind, T.prepend_nil]
    simp only [hs, hany, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [Bool.not_eq_true] at h₁
    simp only [h₁, Bool.false_eq_true, ↓reduceIte]
    rfl

mutual
/-- Every integer leaf of the value made poison: the effect of `range(iN 0, 0)`, the empty set,
which no integer satisfies (LangRef "Parameter Attributes", `range`). -/
def Val.poisonInts : Val → Val
  | .int w _ => .int w .poison
  | .vec vs => .vec (Val.poisonIntsList vs)
  | .agg vs => .agg (Val.poisonIntsList vs)
  | v => v
def Val.poisonIntsList : List Val → List Val
  | [] => []
  | v :: vs => v.poisonInts :: Val.poisonIntsList vs
end

/-- The attribute that asks a boundary pointer for `max deref orNull` dereferenceable bytes, as UB
messages name it (`checkAttrs`, `checkDeref`): `byval` or `sret` among the sources `as`, which imply
the bytes of their type (`ParamAttrs.derefBytes`), else `dereferenceable(n)`, or
`dereferenceable_or_null(n)` when only it asks. -/
def derefAttrName (as : List ParamAttrs) (deref orNull : Nat) : String :=
  if as.any (·.byval.isSome) then "byval"
  else if as.any (·.sret.isSome) then "sret"
  else if deref = 0 then s!"dereferenceable_or_null({orNull})"
  else s!"dereferenceable({max deref orNull})"

/-- The refusal of bytes asked of a boundary pointer without provenance at a nonzero address
(`checkDeref`, `argPre`): the object it is based on is not tracked. -/
def noprovDerefWhy (what : String) (as : List ParamAttrs) (deref orNull : Nat) : String :=
  s!"{what}: {derefAttrName as deref orNull} on a pointer without provenance: the object it is \
    based on is not tracked"

/-- The first `n` bytes at the boundary pointer `p` are dereferenceable (LangRef "Parameter
Attributes", `dereferenceable(<n>)`, `LangRef c46feed:1651-1662`), checked as a read of `n` bytes
(`Mem.check`, alignment 1), on the block's records read through the heap's record requests
(`fixedOf`, `liveOf`; `Mem.checkRec`, as `checkR`). Its UB names the attribute `attr`
(`derefAttrName`) before the access rule broken (`out-of-bounds access`, `use after free`, …): the
rule alone read as a bad access of the program's own, which differential tests classify as a
bounds error, not an attribute's. At `Mem` it is the check on the memory (`checkDerefBytes_mem`).
-/
def checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) : MG H Unit := do
  let k ← LHeap.access ‹Who› (.fixedOf p.blk)
  let l ← LHeap.access ‹Who› (.liveOf p.blk)
  liftExcept (((Mem.checkRec k l p n 1 .read).map fun _ => ()).mapError fun
    | .ub why => .ub s!"{what} violates {attr}: {why}"
    | e => e)

end

section
variable {w : Who}

/-- At `Mem` the `dereferenceable` check reads the memory: `Mem.check`, its UB renamed. -/
theorem checkDerefBytes_mem (what attr : String) (p : Ptr) (n : Nat) :
    (checkDerefBytes what attr p n : M Unit) =
      memRead fun mm => ((mm.check p n 1 .read).map fun _ => ()).mapError fun
        | .ub why => .ub s!"{what} violates {attr}: {why}"
        | e => e :=
  SemM.ext fun o s => by
    rw [run_memRead_at]
    have hc : ((s.mem.check p n 1 .read).map fun _ => ()) =
        ((Mem.checkRec (s.mem.fixedOf p.blk) (s.mem.livenessOf p.blk) p n 1 .read).map
          fun _ => ()) := by
      rw [← Mem.check_map_eq]; cases s.mem.check p n 1 .read <;> rfl
    rw [hc]
    simp only [checkDerefBytes, SemM.run_bind, run_access_fixedOf, run_access_liveOf, T.ret_bind,
      T.prepend_nil]
    cases Mem.checkRec (s.mem.fixedOf p.blk) (s.mem.livenessOf p.blk) p n 1 .read <;> rfl

end

section
variable [Who]

/-- Check one boundary value against its attributes (docs: attributes and operand bundles, "Value
checks"): `nonnull`, `align`, `range` and `nofpclass` violations make it poison (`rangeEmpty`, the
empty range, poisons every integer leaf), then `noundef` on a poison value is UB, with a message
naming `what` (a return value, a parameter, a library call's argument or result), not the load
metadata's `!noundef`. `returned` and a `noalias` result are judged by the caller after these checks
(`callResult`; with no defined caller left, by `leave`), a `noalias` parameter by its accesses under
`SemCfg.noaliasExact`, the default (docs: attributes and operand bundles, "noalias as a caller
assumption"). The ABI attributes are not checked here: `sret`, `writable` and `byval` at the call,
against the call site's and the callee's attributes (`checkAttrsAll`, `checkAbi`), `dead_on_*` at
the callee's exit (`poisonArg`). -/
def checkAttrs (what : String) (a : ParamAttrs) (v : Val) : MG H Val := do
  if let some attr := a.unchecked then unsupported s!"{what}: attribute {attr} not modelled"
  let md : ValMd := { range := a.range.map ([·]), nonnull := a.nonnull, align := a.align }
  let v ← md.applyPoison ((if a.rangeEmpty then v.poisonInts else v).noFPClass a.nofpclass)
  if a.noundef && v.hasPoison then ub s!"{what} violates noundef"
  -- `dereferenceable(n)`: the first `n` bytes are dereferenceable at the boundary, else UB
  -- (`checkDerefBytes`); `_or_null` also allows null: the null block at offset 0, whatever roots
  -- the pointer carries, or the address 0 without provenance.
  let need := max a.deref a.derefOrNull
  if need ≠ 0 then
    match v with
    | .ptr (.val p) =>
      unless a.deref = 0 && p.blk == 0 && p.off == 0 do
        checkDerefBytes what (derefAttrName [] a.deref a.derefOrNull) p need
    | .ptr (.noprov x r sl st) =>
      -- `dereferenceable` is an access at its point ("the implied read of a `dereferenceable`
      -- attribute", `LangRef c46feed:1613-1616`): through a pointer without provenance it follows
      -- `Mem.noprovAccess`, UB at address 0 and for a range that wraps; then, resolved to its
      -- contributor's block (`PPtr.resolveR`, docs: pointers, "Resolving a pointer made from an
      -- integer"), the bytes' UB there; then `unsupported`, resolved or not, the rule of
      -- `checkDeref` on an argument (`argPre`): the value stays a pointer without provenance.
      unless a.deref = 0 && x == 0 do
        if x == 0 then ub s!"{what} violates {derefAttrName [] a.deref a.derefOrNull}: null pointer"
        else if 2 ^ 64 < x.toNat + need then
          ub s!"{what} violates {derefAttrName [] a.deref a.derefOrNull}: out-of-bounds access"
        else
          if let .val q ← (PPtr.noprov x r sl st).resolveP need then
            checkDerefBytes what (derefAttrName [] a.deref a.derefOrNull) q need
          unsupported (noprovDerefWhy what [] a.deref a.derefOrNull)
    | .ptr _ => ub s!"{what} violates {derefAttrName [] a.deref a.derefOrNull}: poison pointer"
    | _ => throwIllFormed s!"{what}: dereferenceable on a non-pointer"
  return v

/-- The bytes an attribute record makes dereferenceable at the boundary: `dereferenceable(n)`, and
`sret(T)`/`byval(T)`, which imply that the first `allocSize T` bytes are (LangRef `writable`: "The
'other attributes' that imply dereferenceability are … the `sret`, `byval` … family"; `byval`'s
copy reads them). -/
def ParamAttrs.derefBytes (a : ParamAttrs) : Nat :=
  max a.deref (max ((a.sret.map (·.allocSize)).getD 0) ((a.byval.map (·.allocSize)).getD 0))

/-- **The read of a `writable` argument's store-back**, `p` of `n` bytes (LangRef `writable`: "the
first `N` bytes will be (non-atomically) loaded and stored back on entry to the function"), made by
the caller at the call, so judged by its live activations,
in the check pass of the call's arguments (`checkCallArgs`). The result is the store-back's mask:
the offsets of the bytes of `p`'s block it stores back poison (`CReq.storeBack`, in the write pass):

* the load is judged as a read (`checkEffect`): the bytes it reads before the write of an activation
  that restricts the read to its own writes, a `writeonly` root or `memory(write)`/`argmem: write`
  (LangRef `memory`: such a read before the function's own write reads poison), are stored back
  poison, so the poison stays: C++ forwards a `writeonly` `sret` pointer to a `writable` `sret`
  parameter (Clang `-O1`), which a UB read would reject;
* a read the activations forbid (`readnone`, `memory(none)`, `inrange`, an ended `captures`) stores
  every byte back poison; its write, checked after every argument's read (`checkStoreBacks`), is
  then UB under every such rule.

The write is checked in the second pass (`checkStoreBacks`) and made in the write pass
(`makeCopies`). -/
def storeBackRead (p : Ptr) (n : Nat) : MG H (List Nat) := do
  if n = 0 then return []
  let s ← get
  if s.accessFree then return []
  match accessVerdict s p n false true with
  | .ok _ => checkEffect (.val p) n false
  | .error _ => return (List.range n).map (p.off.toNat + ·)

/-- The first ABI attribute without meaning of its own (`AbiAttrs`, `typeId` aside) on which `a` and
`b` differ, as the phrase of the call's `unsupported` message (`abiMismatchWhy`); `none` when they
agree. -/
def AbiAttrs.diff (a b : AbiAttrs) : Option String :=
  let flag (n : String) (x y : Bool) : Option String :=
    if x != y then some s!"{n} on one side of the call only" else none
  flag "zeroext" a.zeroext b.zeroext <|> flag "signext" a.signext b.signext <|>
    flag "inreg" a.inreg b.inreg <|> flag "nest" a.nest b.nest <|>
    flag "swiftself" a.swiftself b.swiftself <|> flag "swiftasync" a.swiftasync b.swiftasync <|>
    if a.alignstack != b.alignstack then
      some "alignstack on one side of the call only, or at different alignments"
    else none

/-- How the ABI attributes of a call site `a` and of its callee `b` differ where the call's argument
passes act on them (`abiCheck`), as a message; `none` when they agree:

* `byval(T)` on one side only or at types of different allocation sizes: whether a copy is made,
  and how many bytes it reads, depend on the side;
* `sret(T)` on one side only or at different types (its `align` is not an ABI attribute: the
  pointer's known alignment): the bytes checked as a store depend on it.

A `byval` type is compared by its allocation size only: "The byval type argument is only used for
its allocation size and alignment (if there is no explicit align attribute)" (:1373-1374), and a
`byval` without `align` is refused (`argsRefusal?`), so the type's alignment never counts
(`byval` types of one allocation size; docs: attributes and operand bundles, "byval copies"). An
`sret` type is compared as LLVM identifies it, structurally (`Ty`) and by name (`AbiAttrs.typeId`).
A `byval` at different `align`s is not one of these: the copy is made under either reading, and the
passes judge its source at the call site's own `align` (`byvalSiteAligns`); only the copy's own
alignment, which no pass uses before the call's refusal, depends on the side
(`ParamAttrs.abiDiff`). -/
def ParamAttrs.abiDiffReads (a b : ParamAttrs) : Option String :=
  if a.byval.isSome != b.byval.isSome ||
      (a.byval.map (·.allocSize)) != (b.byval.map (·.allocSize)) then
    some "byval on one side of the call only, or at types of different sizes"
  else if a.sret != b.sret || (a.sret.isSome && a.abi.typeId != b.abi.typeId) then
    some "sret on one side of the call only, or at different types"
  else none

/-- How the ABI attributes of a call site `a` and of its callee `b` differ, on one parameter or on
the return value (LangRef c46feed:1317-1325), as a message; `none` when they match: where the
argument passes act on them (`ParamAttrs.abiDiffReads`: `byval`, `sret`), then `byval` at different
`align`s ("the alignment of the stack slot to form", LangRef `byval`, :1380-1384, which places the
arguments after it), then `zeroext`, `signext`, `inreg`, `nest`, `swiftself`, `swiftasync`,
`alignstack(n)` (`AbiAttrs`), which the semantics passes no differently. -/
def ParamAttrs.abiDiff (a b : ParamAttrs) : Option String :=
  match a.abiDiffReads b with
  | some why => some why
  | none =>
    if a.byval.isSome && a.align != b.align then
      some "byval with different alignments on the two sides of the call"
    else a.abi.diff b.abi

/-- The first declared parameter, from position `i`, whose call-site attributes (`site`) and
callee's attributes (`ps`, `{}` past its end) differ in an ABI attribute (`ParamAttrs.abiDiff`). -/
def abiMismatchArgs (ps : List ParamAttrs) : Nat → List ParamAttrs → Option String
  | _, [] => none
  | i, a :: site =>
    match a.abiDiff (ps.getD i {}) with
    | some why => some s!"argument {i}: {why}"
    | none => abiMismatchArgs ps (i + 1) site

/-- **The ABI attributes of a call match its callee's** (LangRef c46feed:1323-1325: they "must be
specified *both* at the function declaration/definition and call-site, otherwise the behavior may
be undefined"). The first difference (`ParamAttrs.abiDiff`), as a message, between the call site's
attributes `site` and the callee's `ps` on the `n` declared parameters, then between `siteRet` and
the callee's return attributes `r`; `none` when all match. An extra argument of a variadic call has
no declared counterpart and is not compared (its `byval` is the caller's own, `varargSources`). The
optimisation attributes need not match: "the intersection of their implied semantics applies"
(`checkAttrsAll`).

"May be undefined" leaves the call's behaviour to the target: `beginCall` answers `unsupported`
(docs: attributes and operand bundles, "ABI attributes agree at a call"), at once when the
difference changes what the argument passes read (`abiMismatchReads`), else after them and the
store-backs' checks, which decide UB (`evalCallArgs`; a `byval` at different `align`s is judged
there at the call site's own `align`, `byvalSiteAligns`); whenever the call runs at its callee's
type: a definition or a declaration, directly or through a pointer, or an intrinsic, whose
declaration has none (LLVM's intrinsic table gives no ABI attribute); not for a call
`Callee.resolve` refuses. A thread start routine with ABI attributes is refused at `pthread_create`
(`startPending`), an exit handler with ABI attributes when exit processing calls it
(`handlerAttrRefusal?`). -/
def abiMismatch (site : List ParamAttrs) (siteRet : ParamAttrs) (ps : List ParamAttrs)
    (r : ParamAttrs) (n : Nat) : Option String :=
  match abiMismatchArgs ps 0 (site.take n) with
  | some why => some why
  | none => (siteRet.abiDiff r).map fun why => s!"call result: {why}"

/-- The first declared parameter, from position `i`, whose ABI attributes differ where the call's
argument passes act on them (`ParamAttrs.abiDiffReads`). -/
def abiMismatchReadsArgs (ps : List ParamAttrs) : Nat → List ParamAttrs → Option String
  | _, [] => none
  | i, a :: site =>
    match a.abiDiffReads (ps.getD i {}) with
    | some why => some s!"argument {i}: {why}"
    | none => abiMismatchReadsArgs ps (i + 1) site

/-- **An ABI difference that changes what a call's argument passes read** (`abiMismatch`'s part
the passes act on: `byval`, `sret`, `ParamAttrs.abiDiffReads`), on the `n` declared parameters: the
passes cannot be run without choosing one side, so `beginCall` refuses the call before them. A
return value has neither attribute. -/
def abiMismatchReads (site : List ParamAttrs) (ps : List ParamAttrs) (n : Nat) : Option String :=
  abiMismatchReadsArgs ps 0 (site.take n)

/-- The refusal of a call whose ABI attributes differ from its callee's (`abiMismatch`,
`abiMismatchReads`). -/
def abiMismatchWhy (why : String) : String :=
  s!"ABI attributes differ between the call site and the callee ({why}): LangRef says the \
    behavior may be undefined"

/-- The callee's parameter attributes `ps` a call whose ABI attributes differ from its callee's
(`abiMismatch`) checks its arguments against, with its call-site attributes `site`: on a `byval`
parameter whose `align` differs from the call site's, the call site's `align`. The call site's own
`align` makes a source it does not fit poison (LangRef `align`, :1498-1500, "additional" semantics
with `byval`, :1505-1506, "the known alignment of the pointer specified to the call site",
:1380-1384), and the copy, made under either reading of the difference, is a `memcpy` from that
source (:1373-1376): so its UB is decided, before the call's refusal (`evalCallArgs`). The callee's
`align` is not: an ABI attribute ("the alignment of the stack slot to form") or an optimisation one
on a parameter, LangRef does not say. -/
def byvalSiteAligns : List ParamAttrs → List ParamAttrs → List ParamAttrs
  | a :: site, p :: ps =>
    (if a.byval.isSome && p.byval.isSome && a.align != p.align then { p with align := a.align }
      else p) :: byvalSiteAligns site ps
  | _, ps => ps

omit [Who] in
/-- `byvalSiteAligns` changes the callee's attributes in their `align` only. -/
theorem byvalSiteAligns_getD : ∀ (site ps : List ParamAttrs) (j : Nat),
    ∃ al, (byvalSiteAligns site ps).getD j {} = { ps.getD j {} with align := al }
  | _ :: _, p :: _, 0 => by
    simp only [byvalSiteAligns, List.getD_cons_zero]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨p.align, rfl⟩
  | _ :: site, _ :: ps, j + 1 => by
    simp only [byvalSiteAligns, List.getD_cons_succ]
    exact byvalSiteAligns_getD site ps j
  | [], ps, j => ⟨(ps.getD j {}).align, rfl⟩
  | _ :: _, [], _ => ⟨none, rfl⟩

omit [Who] in
theorem ParamAttrs.abiDiffReads_none {a b : ParamAttrs} (h : a.abiDiff b = none) :
    a.abiDiffReads b = none := by
  unfold ParamAttrs.abiDiff at h
  split at h <;> simp_all

omit [Who] in
theorem abiMismatchReadsArgs_none {ps : List ParamAttrs} :
    ∀ {i : Nat} {site : List ParamAttrs}, abiMismatchArgs ps i site = none →
      abiMismatchReadsArgs ps i site = none
  | _, [], _ => rfl
  | i, a :: site, h => by
    unfold abiMismatchArgs at h
    unfold abiMismatchReadsArgs
    cases hd : a.abiDiff (ps.getD i {}) with
    | some why => rw [hd] at h; cases h
    | none =>
      rw [hd] at h
      rw [ParamAttrs.abiDiffReads_none hd]
      exact abiMismatchReadsArgs_none h

omit [Who] in
/-- **No ABI difference, none that changes what the argument passes read** (`abiMismatchReads`). -/
theorem abiMismatchReads_none {site ps : List ParamAttrs} {siteRet r : ParamAttrs} {n : Nat}
    (h : abiMismatch site siteRet ps r n = none) : abiMismatchReads site ps n = none := by
  unfold abiMismatch at h
  unfold abiMismatchReads
  cases hd : abiMismatchArgs ps 0 (site.take n) with
  | some why => rw [hd] at h; cases h
  | none => exact abiMismatchReadsArgs_none hd

/-- **What the check pass of a call's arguments leaves for its write pass** (`checkCallArgs`, then
`makeCopies`; docs: calls, "A call's arguments in three passes"): the value the callee receives
(`val`), a `byval` copy still to be made (`copy`: its size, its alignment and the bytes read from
its source), a `writable` argument's store-back still to be written (`storeBack`), or an argument
the call refuses (`refused`, with the reason). They are written only once every argument is checked
(`checkStoreBacks`), so a call that is UB writes nothing before its UB; a refusal is answered then,
before anything is written (`evalCallArgs`). -/
inductive ArgPre where
  | val (v : Val)
  /-- A `byval` copy of `n` bytes aligned to `al` holding `bs`, the bytes read from its source
  `src`, and its source's unmarked `initializes` bytes `pz` (`checkRead`), poison in `bs` through
  the read's mask; the write pass passes them to `poisonInits`, which writes nothing. -/
  | copy (n al : Nat) (bs : List Byte) (pz : Option InitPz) (src : Ptr)
  /-- A `writable` argument `p` whose `n` bytes are stored back, those at the offsets `mask` of its
  block as poison (`storeBackRead`); the callee receives `p`. -/
  | storeBack (p : Ptr) (n : Nat) (mask : List Nat)
  /-- An argument whose check found what the semantics does not model after its decided UB (a
  pointer without provenance asked for bytes, a `byval` copy's read only the caller's rights
  forbid): `evalCallArgs` answers `unsupported why` after the call's other checks. Never one with a
  store-back (`abiCheck`), so no write check is lost with it. -/
  | refused (why : String)
  deriving Inhabited

/-- **A `byval` copy's read that the caller's rights forbid** (`abiCheck`; docs: attributes and
operand bundles, "byval copies"): the copy "is considered to belong to the caller not the callee"
and "is interpreted as a call to memcpy" (`LangRef c46feed:1368-1375`), so the source is read. The
rules that judge that read whoever makes it are UB, in order: the source's records (freed, out of
bounds, misaligned at the copy's alignment `al`: `checkR`), another thread's `noalias`
(`checkForeign`), the pointer's roots (`rootsForbid`: an ended `captures(none)` argument,
`inrange`), and this thread's `noalias` shadows (`Act.accessAll` with no `readnone` shadow). Whose
`memory(...)` and `readnone` roots judge the copy LangRef does not say: LLVM does not count it as
the caller's (it infers `memory(none)` for a caller of a `memory(none)` callee that takes a `byval`
argument). So a read only they forbid is `unsupported`: the answer is `true`, and the call refuses
the argument after its other checks (`abiCheck`, `ArgPre.refused`, `byvalForbiddenWhy`). `false`
when no activation restricts memory (`StG.accessFree`) or the read is allowed; the read is then
judged as the caller's (`checkRead`). -/
def byvalForbidden (p : Ptr) (n al : Nat) : MG H Bool := do
  let s ← get
  if !s.accessFree && (accessVerdict s p n false true matches .error _) then
    discard <| checkR p n al .read
    let cands := s.rootSets p
    checkForeign s p.blk p.off.toNat cands n false
    if let some why := cands.findSome? (rootsForbid (s.liveActsFor cands.flatten) · p.off.toNat n
        false) then
      ub why
    if let .error why := Act.accessAll p.blk cands p.off.toNat n false true
        (s.acts.map fun a => { a with params := a.params.map ({ · with readnone := false }) }) then
      ub why
    return true
  return false

/-- The refusal of a `byval` copy's read that only the caller's rights forbid (`byvalForbidden`). -/
def byvalForbiddenWhy (what : String) : String :=
  s!"{what}: a byval copy of memory that the caller's memory(...) or a readnone parameter forbids \
    reading: LangRef does not say whose rights judge the copy"

/-- The ABI attributes of the sources `as` on a boundary pointer `p` whose first `need` bytes were
just checked dereferenceable (`checkDeref`, docs: calls, "A call's arguments in three passes"), the
check pass's part (`checkAbi`); what it leaves for the write pass (`ArgPre`):

* `byval(T)` must be on every source alike (LangRef `call`: the arguments "match the function
  signature argument types and parameter attributes"; the call site and the callee would disagree
  on who copies): a call where they differ is refused before its arguments are evaluated, with the
  other ABI attributes that change what this pass reads (`abiMismatchReads`), so not again here;
* `sret(T)`: "This pointer must be guaranteed by the caller to be valid: loads and stores to the
  structure may be assumed by the callee not to trap and to be properly aligned" (LangRef `sret`):
  the first `allocSize T` bytes are checked as a store, aligned to the source's `align`, or to
  `T`'s ABI alignment without one, by the alignment rule (`Mem.check`, `Mem.alignedAt`); UB
  otherwise;
* `writable` (without `byval`): "the first `N` bytes will be (non-atomically) loaded and stored back
  on entry to the function" (LangRef `writable`), `N` the dereferenceable bytes: a store check of
  `need` bytes (UB if one is not writable: read-only, freed, out of its lifetime), then the
  store-back's read as the caller's access through `p` (`storeBackRead`), its write left to the
  later passes (`ArgPre.storeBack`);
* `byval(T)`: "a hidden copy of the pointee is made between the caller and the callee" (LangRef
  `byval`): a fresh block of `allocSize T` bytes (`Mem.allocCopy`, made by the write pass,
  `makeCopies`), aligned to the sources' `align`
  ("the alignment of the stack slot to form"; their maximum: the two sides' are equal, or the call
  site's stands for both, `byvalSiteAligns`, in a call refused after its checks), holding the
  source's bytes
  (`Mem.byvalBytes`: "interpreted as a call to memcpy", so a read of the source, which that `align`
  also constrains: "the known alignment of the pointer specified to the call site"). The read is the
  caller's access through `p` (`checkEffect`): its roots,
  its activations' `memory(...)` and its parameters' shadows judge it, and unmarked `initializes`
  bytes are poison in the copy, as are the bytes it reads before the write of an activation that
  restricts the read to its own writes (`Mem.maskUnread`; the source keeps them). A zero-size copy
  reads nothing. Without an `align`, "the code generator makes a target-specific assumption"
  (x86-64: at least 8, more than `T`'s ABI alignment), which is not modelled: the call refuses it
  after its other checks (`argsRefusal?`; Clang always emits `align`), and the source is
  judged here at alignment 1, by the rules every alignment shares. The callee
  receives the copy, which it may write without changing the source; the caller ends it (dead, not
  freed) when the call ends (`freeCopy`). A copy is "known to be writable" (LangRef `writable`), and the source is
  only read, so `writable` adds nothing to a `byval` argument.

  **A copy the callee cannot read** in this semantics: when the callee
  declares its `byval` parameter `readnone` or `writeonly` (marked `readnone` on the callee's
  source by `ParamAttrs.valueChecks`), a read through the copy's root is UB (`readnone`) or poison
  before the callee's write (`writeonly`, `Act.unreadAt`) in the callee, so the copy is not an
  access of the caller (LLVM's `CallBase::doesNotAccessMemory(OpNo)`): no `checkEffect`, the source
  still checked readable on its records (`checkR`, the record check of `Mem.byvalBytes`; none for a
  zero-size copy; more UB than LLVM), and the copy's bytes are poison.
  `as` is the call site's attributes then the callee's (`evalCallArgs`);
  a call-site `byval readnone` claim is not checked: the call refuses it after its other checks
  (`argsRefusal?`), and the copy is judged here as without it.

  **A read the caller's `memory(...)` or a `readnone` root forbids** (`byvalForbidden`): whose
  rights judge the copy LangRef does not say, and LLVM does not count it as the caller's (it infers
  `memory(none)` for a caller of a `memory(none)` callee, `fa.ll`, `memory(write)` for one of a
  callee that only writes its copy, `fa3.ll`): the argument is refused (`ArgPre.refused`), after
  the rules that judge the read whoever makes it, which stay UB (pinned by tests,
  `LLVM2Lean/Tests/IR/Sem/Abi.lean`), and the call answers `unsupported` after its other arguments' checks
  and its store-backs' (`evalCallArgs`). -/
def abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) : MG H ArgPre := do
  for a in as do
    if let some t := a.sret then
      discard <| checkR p t.allocSize (a.align.getD t.abiAlign) .write
  match as.findSome? (·.byval) with
  | some t =>
    let al := max 1 (as.foldl (fun n a => max n (a.align.getD 0)) 0)
    if (as.drop 1).any (·.readnone) then
      let bs ← (if t.allocSize = 0 then pure (Byte.poisons t.allocSize)
        else (fun _ => Byte.poisons t.allocSize) <$> checkR p t.allocSize al .read)
      return .copy t.allocSize al bs none p
    if t.allocSize ≠ 0 then
      if ← byvalForbidden p t.allocSize al then return .refused (byvalForbiddenWhy what)
    let (ur, pz) ← if t.allocSize ≠ 0 then checkRead (.val p) t.allocSize else pure ([], none)
    let bs ← LHeap.access ‹Who› (.byvalBytes (.val p) t.allocSize al ur)
    return .copy t.allocSize al bs pz p
  | none =>
    if as.any (·.writable) then
      discard <| checkR p need 1 .write
      return .storeBack p need (← storeBackRead p need)
    return .val (.ptr (.val p))

/-- `dereferenceable(deref)` and `dereferenceable_or_null(orNull)` on a boundary pointer `v`: the
first `max deref orNull` bytes are dereferenceable at the boundary (checked as a read), and null
(the null block at offset 0 whatever its roots, or the address 0 without provenance) is allowed only
when `deref = 0` (LangRef "Parameter Attributes"); UB otherwise (`checkDerefBytes`: the attribute's
implied read is an access, `LangRef c46feed:1613-1616`, and "Memory access through a
non-dereferenceable pointer is undefined behavior", `:4874-4876`: UB by composition, an accepted
reading, through a pointer without provenance at a nonzero address, `unsupported`
unless the range wraps, as any access through one, `Mem.noprovAccess`; `deref` includes the bytes
`sret`/`byval` imply, `ParamAttrs.derefBytes`; docs: attributes and operand bundles, "Value
checks"). The ABI attributes of an argument are acted on after it (`checkAbi`). With `pend` (a
call's argument, `checkArg`), the pointer without provenance passes, and its refusal is left to
`argPre`, which the call raises after its other checks (`evalCallArgs`).
-/
def checkDeref (what : String) (deref orNull : Nat) (v : Val) (as : List ParamAttrs := [])
    (pend : Bool := false) : MG H Val := do
  let need := max deref orNull
  -- A `byval` copy is made whatever its size: a zero-size one too, which the call ends at its end
  -- (`freeCopy`); without the copy that would end the caller's own block.
  let byval := as.any (·.byval.isSome)
  if need ≠ 0 || byval then
    match v with
    | .ptr (.val p) =>
      if deref = 0 && p.blk == 0 && p.off == 0 && !byval then return v
      checkDerefBytes what (derefAttrName as deref orNull) p need
      return v
    | .ptr (.noprov x r sl st) =>
      if deref = 0 && x == 0 && !byval then return v
      -- The implied read through a pointer without provenance (`Mem.noprovAccess`, as `checkAttrs`).
      if x == 0 then ub s!"{what} violates {derefAttrName as deref orNull}: null pointer"
      if 2 ^ 64 < x.toNat + need then
        ub s!"{what} violates {derefAttrName as deref orNull}: out-of-bounds access"
      -- Resolved to its contributor's block (`PPtr.resolveR`, docs: pointers, "Resolving a pointer
      -- made from an integer"): the bytes' UB there. The argument stays without provenance, so its
      -- refusal follows (`argPre`).
      if let .val q ← (PPtr.noprov x r sl st).resolveP need then
        checkDerefBytes what (derefAttrName as deref orNull) q need
      if pend then return v
      unsupported (noprovDerefWhy what as deref orNull)
    | .ptr _ => ub s!"{what} violates {derefAttrName as deref orNull}: poison pointer"
    | _ => throwIllFormed s!"{what}: dereferenceable on a non-pointer"
  else return v

/-- Why the attribute and metadata checks of `checkAttrsAll` (sources `as`, metadata `md`) make the
boundary value `v` a poison pointer, as `ValMd.applyLeaf` tests it: `nonnull` on the address 0, or
an `align n` that the run's address misses (`Mem.alignedRun`). `none` when they do not, or `v` is not a pointer with an address. For the message
of the UB that the poison pointer then raises (`checkDeref`), which cannot tell a pointer the program
made poison from one an attribute did. -/
def ptrPoisonCause (mm : Mem) (as : List ParamAttrs) (md : ValMd) : Val → Option String
  | .ptr p =>
    match p.addr? mm with
    | some a =>
      if (md.nonnull || as.any (·.nonnull)) && a == 0 then some "nonnull: the pointer is null"
      else ((md.align.toList ++ as.filterMap (·.align)).find? (!mm.alignedRun p ·)).map
        fun n => s!"align {n}: the pointer's address is misaligned"
    | none => none
  | _ => none

/-- `ptrPoisonCause` from the fixed fields `k` of the pointer's block (`Mem.fixedP`), as the record
request `fixedOf` answers them (`ptrPoisonCauseF_fixedP`). -/
def ptrPoisonCauseF (k : Option Fixed) (as : List ParamAttrs) (md : ValMd) : Val → Option String
  | .ptr p =>
    match p.addrF k with
    | some a =>
      if (md.nonnull || as.any (·.nonnull)) && a == 0 then some "nonnull: the pointer is null"
      else ((md.align.toList ++ as.filterMap (·.align)).find? (!Mem.alignedRunF k p ·)).map
        fun n => s!"align {n}: the pointer's address is misaligned"
    | none => none
  | _ => none

end

theorem ptrPoisonCauseF_fixedP (mm : Mem) (as : List ParamAttrs) (md : ValMd) (p : PPtr) :
    ptrPoisonCauseF (mm.fixedP p) as md (.ptr p) = ptrPoisonCause mm as md (.ptr p) := by
  simp only [ptrPoisonCauseF, ptrPoisonCause, PPtr.addrF_fixedP, Mem.alignedRunF_fixedP]

section
variable [Who]

/-- **One check of a boundary value against every source of attributes and metadata**
("the intersection of their implied semantics applies", `LangRef c46feed:1325-1326`; docs:
attributes and operand bundles, "Value checks"): the call site's and the callee's parameter
attributes on an argument; the callee's and the call site's return attributes and the call's
`!range` on a result (the only value metadata a call keeps: the front end rejects `!nonnull`,
`!noundef`, `!align` and `!nofpclass` on a call, `callMdInvalid`, and the checker `!nofpclass` too,
`Call.shapeOk`; `ValMd`'s other fields are for loads). Every poison condition of every source first
(the empty range, `nofpclass`, `range`, `nonnull`, `align`, then the metadata's), then the UB ones:
`noundef` from any source, `dereferenceable(_or_null)` at the largest size.
Checking the sources one after the other would let a `noundef` of an earlier one miss poison made by
a later one. `checkAttrs` is the one-source case. The
intersection is LangRef's rule for the optimisation attributes; the ABI attributes
(`:1317-1319`) must agree instead, "otherwise the behavior may be undefined" (`:1323-1324`): a
call where they differ is refused (`abiMismatch`), before the arguments are evaluated when the
difference changes what their passes read (`abiMismatchReads`), else after the UB they decide,
a call-site attribute's own included (`byvalSiteAligns`; an accepted reading, docs: attributes and
operand bundles, "ABI attributes agree at a call").

**Metadata with the attributes.** The call's `!range` makes the result poison ("a poison value
is returned instead", `LangRef c46feed:7852-7854`), and a `noundef` of either side makes a poison
result UB (`:1728-1730`): UB by composition, an accepted reading (docs: attributes and operand
bundles, "A call's result: one combined check"). llubi applies the metadata after the callee's and
the call site's `noundef` (a defined callee returning `noundef 7` under `!range !{0, 1}` exits 0
there), an order of its implementation that the text does not give (an llubi difference). The
message says the metadata made the value poison.

**Messages.** A poison value under `noundef` is "`what` violates noundef"; a pointer that `nonnull`
or `align` made poison and that `dereferenceable` or `byval` then needs names the attribute that
poisoned it (`ptrPoisonCause`: a `byval` source whose address is misaligned says `align n`).

**A call's argument** (`pend`, `checkArg`): an attribute not modelled and bytes asked of a pointer
without provenance are not refused here; the call refuses them after every check of its arguments
and of its store-backs (`argsRefusal?`, `argPre`, `evalCallArgs`). -/
def checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool := false) : MG H Val := do
  for a in as do
    if let some attr := a.unchecked then
      unless pend do unsupported s!"{what}: attribute {attr} not modelled"
  let va ← as.foldlM (init := v) fun v a =>
    ({ range := a.range.map ([·]), nonnull := a.nonnull, align := a.align } : ValMd).applyPoison
      ((if a.rangeEmpty then v.poisonInts else v).noFPClass a.nofpclass)
  let vm ← md.applyPoison va
  if (md.noundef || as.any (·.noundef)) && vm.hasPoison then
    ub s!"{what} violates noundef{if va.hasPoison then "" else " (poison from the call's metadata)"}"
  let deref := as.foldl (fun n a => max n a.derefBytes) 0
  let orNull := as.foldl (fun n a => max n a.derefOrNull) 0
  if (vm matches .ptr .poison) && (max deref orNull ≠ 0 || as.any (·.byval.isSome)) then
    let k ← match v with
      | .ptr p => p.fixedR
      | _ => pure none
    if let some why := ptrPoisonCauseF k as md v then ub s!"{what} violates {why}"
  checkDeref what deref orNull vm as pend

/-- A source attribute the call acts on (`abiCheck`): `byval`, `sret` or `writable`. -/
def ParamAttrs.abiAction (a : ParamAttrs) : Bool := a.byval.isSome || a.sret.isSome || a.writable

/-- The bytes `checkAttrsAll` checks dereferenceable on a boundary value with the sources `as`
(`checkDeref`'s `need`). -/
def ParamAttrs.needOf (as : List ParamAttrs) : Nat :=
  max (as.foldl (fun n a => max n a.derefBytes) 0) (as.foldl (fun n a => max n a.derefOrNull) 0)

/-- Whether `checkDeref` checked the pointer `p` with provenance against the sources `as` (bytes
needed, or a `byval` copy to make), rather than let it pass as an allowed null. -/
def ParamAttrs.derefChecked (as : List ParamAttrs) (p : Ptr) : Bool :=
  (decide (ParamAttrs.needOf as ≠ 0) || as.any (·.byval.isSome)) &&
    !(decide (as.foldl (fun n a => max n a.derefBytes) 0 = 0) && p.blk == 0 && p.off == 0 &&
      !as.any (·.byval.isSome))

omit [Who] in
theorem ParamAttrs.derefChecked_of_byval {as : List ParamAttrs} {p : Ptr}
    (h : as.any (·.byval.isSome) = true) : ParamAttrs.derefChecked as p = true := by
  simp [ParamAttrs.derefChecked, h]

/-- **What the check pass leaves for an argument the call does not act on** (`checkAbi`): its
value; or, for a pointer without provenance at a nonzero address that the sources ask bytes of
(`dereferenceable(_or_null)`, `byval`, `sret`), a refusal (`ArgPre.refused`, the object it is based
on not being tracked), which the call answers after its other checks (`evalCallArgs`, docs:
semantics, "Refusals come after decided UB"); `checkDeref` has judged its decided UB first (address
0, a range that wraps). -/
def argPre (what : String) (as : List ParamAttrs) : Val → ArgPre
  | .ptr (.noprov a r s st) =>
    if a != 0 && (ParamAttrs.needOf as != 0 || as.any (·.byval.isSome)) then
      .refused (noprovDerefWhy what as (as.foldl (fun n a => max n a.derefBytes) 0)
        (as.foldl (fun n a => max n a.derefOrNull) 0))
    else .val (.ptr (.noprov a r s st))
  | v => .val v

omit [Who] in
/-- An argument whose sources ask no bytes and make no copy is never refused (`argPre`). -/
theorem argPre_eq_val {what : String} {as : List ParamAttrs} {v : Val}
    (h : (ParamAttrs.needOf as != 0 || as.any (·.byval.isSome)) = false) :
    argPre what as v = .val v := by
  unfold argPre
  split
  · simp_all
  · rfl

/-- **The ABI attributes of an argument** `v`, already checked (`checkAttrsAll`) against its sources
`as`, in the check pass (`abiCheck`): on a pointer with provenance that `checkDeref` checked
dereferenceable, so not on an allowed null. Nothing for an argument without `byval`, `sret` or
`writable` (`ParamAttrs.abiAction`): its value, or its refusal (`argPre`). -/
def checkAbi (what : String) (as : List ParamAttrs) (v : Val) : MG H ArgPre :=
  if as.any (·.abiAction) then
    match v with
    | .ptr (.val p) =>
      if ParamAttrs.derefChecked as p then abiCheck what as (ParamAttrs.needOf as) p
      else pure (.val v)
    | _ => pure (argPre what as v)
  else pure (argPre what as v)

/-- **One argument of a call in the check pass**: its value checks against every source
(`checkAttrsAll`), then its ABI attributes (`checkAbi`). What the semantics does not model waits
for the call's other checks (`evalCallArgs`, docs: semantics, "Refusals come after decided UB"): a
pointer without provenance at a nonzero address that the sources ask bytes of (`argPre`) and a
`byval` copy only the caller's rights forbid reading (`abiCheck`) are refused (`ArgPre.refused`);
the attributes refused whatever the value are the call's (`argsRefusal?`). -/
def checkArg (what : String) (as : List ParamAttrs) (v : Val) : MG H ArgPre := do
  checkAbi what as (← checkAttrsAll what as {} v true)

/-- **The runs an `initializes` shadow's return makes poison**, in a block of `size` bytes: the
range's runs in the block (`initializesRuns`), less the bytes a store marked (`ivGaps`), as
`ParamShadow.finalize` and `poisonInitializes` write them; empty when the marks cover every
range. -/
def ParamShadow.exitGaps (pr : ParamShadow) (size : Nat) : List (Nat × Nat) :=
  pr.inits.flatMap fun (st, len) =>
    (initializesRuns size st len).flatMap fun (o, n) => ivGaps o n pr.marked

/-- What a normal return does with an `initializes` shadow's exit write (`StG.exitAt`). -/
inductive ExitAt where
  /-- The write happens, judged first (`checkFinalize`); also where there is nothing to write. -/
  | write
  /-- A limit forbids writing the argument and the write would write bytes: LLVM's passes read
  such a write two ways, so the return is `unsupported`. -/
  | twoWays
  deriving DecidableEq, Inhabited

/-- Activation `a` forbids writing block `b` (metadata `k`) through a pointer with the roots `T`:
its `memory(...)` right of the kind does not allow it (`Act.forbids`: the `argmem` kind when `T` is
based on one of its parameters; its own allocas exempt), or `T` is based on one of its `readonly`
or `readnone` parameters. -/
def Act.forbidsWrite (a : Act) (since : Nat → BlockId → Bool) (b : BlockId) (k : BlockMeta)
    (T : List Root) : Bool :=
  a.forbids since (a.basedOn T) b k true ||
    a.params.any fun sh => (sh.readonly || sh.readnone) && T.any (Root.isArg a.id sh.idx)

/-- **What the normal return does with shadow `pr`'s `initializes` exit write**, its argument `x`,
in state `s`. `.twoWays` where the write would write bytes and a limit forbids writing the
argument's memory: an activation of the running thread, the returning one included, whose
`memory(...)` or `readonly`/`readnone` parameter forbids the write through `x`
(`Act.forbidsWrite`) under some root set `x` may carry (`StG.rootSets`); or, with `own`, the
callee's own limits, which an environment frame passes (`envRelease`: its declaration's, popped by
then). LangRef's "write an undef value to all bytes that are part of the range and have not been
marked" (`LangRef c46feed:1885-1886`) does not say whether the write is the function's access
(`readonly`, `:1825-1831`; `memory`, `:2309-2361`), and LLVM 23.1.6's passes read it two ways:
* DSE deletes a store before a call whose own limits forbid writing the argument, the call's
  `initializes` killing it (`Transforms/Scalar/DeadStoreElimination.cpp:2525-2603`,
  `getInitializesArgMemLoc`), which needs the write; InstCombine and Sink move a load of the range
  across such a call, or across a call to its `memory(argmem: read)` caller (case `c97`), which
  needs no write;
* FunctionAttrs' `initializes` inference counts a call to a `memory(none)` callee as writing the
  range (`Transforms/IPO/FunctionAttrs.cpp:738-757`), which needs the write; its memory inference
  makes a function whose exit write happens `memory(none)` or `readnone`, and its caller `readonly`
  and `memory(argmem: read)` (`FunctionAttrs.cpp:225-243, 934-956`; case `c100`), which needs none.
Every reading breaks one of them, so LLVM's code gives no answer: `unsupported`. `.write`
elsewhere, and where there is nothing to write (no provenance, a block without a record or freed,
no unmarked byte, `ParamShadow.exitGaps`). -/
def StG.exitAt (s : StG H) (pr : ParamShadow) (x : Option Val) (own : Bool := false) : ExitAt :=
  match x with
  | some (.ptr (.val q)) =>
    match HeapReg.recsOf s.mem pr.blk with
    | some k =>
      if k.live == .freed || (pr.exitGaps k.size).isEmpty then .write
      else if own || (s.rootSets q).any (fun T =>
          s.acts.any (·.forbidsWrite (HeapReg.since s.mem) pr.blk k T)) then .twoWays
      else .write
    | none => .write
  | _ => .write

/-- The reason an exit write a limit forbids is `unsupported` (`ExitAt.twoWays`). -/
def exitAtWhy : String :=
  "initializes: an exit write that a limit forbids (memory(...), readonly, readnone): LLVM's \
    passes read it two ways"

/-- **The `initializes` poison of shadow `pr` judged as writes through its argument `x`**, at the
normal return of the activation on top (a defined function's, `finalizeInit`; an environment
frame's `initializes` activation, `envRelease`). Each run the return makes poison
(`ParamShadow.exitGaps`) is a write through the parameter, "write an undef value to all bytes that
are part of the range and have not been marked as \"initialized\"" (`LangRef c46feed:1885-1886`),
judged as a store through `x` is (`checkEffect`): by the other threads' live and ended activations
(`checkForeign`, their `noalias` parameters; `LangRef c46feed:1523-1527`) and by the running
thread's activations below the returning one, seen through `Act.exitView`, whose notes of the write
stay (`Act.unexit`).

It runs only where no limit forbids the write (`StG.exitAt` is `.write`): where a limit of the
thread's activations forbids writing the argument, LLVM 23.1.6's passes read the write two ways and
the return is `unsupported`. Where it happens, the callers judge it through what LangRef and LLVM's
code make of a write, and only that:
* not by their `memory(...)` rights, nor by their `readonly`, `readnone` or `writeonly`
  parameters: where these forbid the write, the return is `unsupported` before (`StG.exitAt`), and
  they note nothing of a write they allow (`Act.exitView`);
* by a caller's `noalias` parameter the write is based on: a byte "modified, by any means, during
  the execution of the function" (`LangRef c46feed:1511-1514`), and LLVM infers `noalias` only on
  returns (`FunctionAttrs.cpp:1494`, `addNoAliasAttrs`), so no inference reads it otherwise;
* by a caller's `initializes` parameter, whose marks the write sets: FunctionAttrs counts a call's
  `initializes` range as written when it infers the caller's (`FunctionAttrs.cpp:742-757`);
* by a caller's `dead_on_*` record, which the write joins, and by the roots of `x` (`inrange`, an
  ended activation's `captures`). Open question: LangRef calls the exit poison a write, which these
  judge, and no LLVM code read for 23.1.6 decides whether they should.

The returning activation's own attributes do not judge its exit write as UB: neither its `memory(...)`, nor its
parameters' shadows (`noalias`, `readonly`, `initializes`), nor its roots on `x` (dropped, so that
the root of a `captures(none)` parameter does not read as ended). Where its `memory(...)`,
`readonly` or `readnone` forbids the write, the return is `unsupported` (`StG.exitAt`); elsewhere its other
parameters' `noalias` does not judge it either: dead-store elimination uses the attribute only to
kill the caller's earlier stores, and drops it when another argument may alias
(`DeadStoreElimination.cpp:2525-2603`, `getInitializesArgMemLoc`). llubi does not model
`initializes` (`tools/llubi/lib/Interpreter.cpp:2037`). Nothing for an argument without
provenance, a block without a record, a freed block (`finalize` writes nothing there) or no
unmarked byte. -/
def checkFinalize (pr : ParamShadow) (x : Option Val) : MG H Unit := do
  let some (.ptr (.val q)) := x | return
  let s ← get
  let a :: rest := s.acts | return
  let some k := HeapReg.recsOf s.mem pr.blk | return
  if k.live == .freed then return
  let gs := pr.exitGaps k.size
  if gs.isEmpty then return
  let tags := q.tags.filter fun | .arg b _ _ => b != a.id | _ => true
  modify (·.setActs (rest.map Act.exitView))
  for (g, c) in gs do
    discard <| checkEffect (.val { blk := pr.blk, off := BitVec.ofNat 64 g, tags }) c true
  modify fun s => s.setActs (a :: Act.unexit rest s.acts)

/-- `initializes` of parameter `i` of the returning activation, the innermost one, at a normal
return (`ParamShadow.finalize`), its argument `x` (the parameter's value): `unsupported` where a
limit forbids writing the argument and the write would write bytes (`StG.exitAt`), else the poison,
judged as writes through `x` first (`checkFinalize`). Unwinding writes nothing (LangRef: the stores "may not
happen"). A parameter without a shadow (an argument without provenance, or null) changes nothing:
no access went through it. This replaces poisoning the ranges at entry, which was more defined than
LangRef when a byte is written through another pointer and then read through the argument. -/
def finalizeInit (i : Nat) (x : Option Val) : MG H Unit := do
  let s ← get
  let some a := s.acts.head? | return
  let some pr := a.params.find? (·.idx == i) | return
  match s.exitAt pr x with
  | .twoWays => unsupported exitAtWhy
  | .write =>
    checkFinalize pr x
    LHeap.access ‹Who› (.finalize pr)

/-- **`initializes` of an external function's pointer argument at the call's normal return** (an
environment frame, `envRelease`), its shadow `pr` (`envInits`): "if the function returns normally,
write an undef value to all bytes that are part of the range and have not been marked as
\"initialized\"" (`LangRef c46feed:1885-1886`; poison here; docs: readings of LangRef, "undef read
as poison"), the marks being the stores based on the argument while the call ran, the environment's
(`checkEnvAccess`) and its callbacks' (`ParamShadow.access`). During the call, and when it does not
return, the bytes keep what was stored in them. The block's size is read through the heap's record
request `fixedOf`; each poisoned run is a write of the
calling thread through the content request `poisonRun`, so a heap that judges accesses sees it
(the logging heap logs it, the registry's clocks note it): another thread's unsynchronised access
of the range races with it. Its caller has found the block alive (`envRelease`), so that the
record reads of every shadow come before the first write. -/
def poisonInitializes (pr : ParamShadow) : MG H Unit := do
  if pr.inits.isEmpty then return
  let some k ← LHeap.access ‹Who› (.fixedOf pr.blk) | return
  for (st, len) in pr.inits do
    for (o, n) in initializesRuns k.size st len do
      for (g, c) in ivGaps o n pr.marked do
        LHeap.access ‹Who› (.poisonRun pr.blk g c)

/-- **Bytes a `dead_on_return`/`dead_on_unwind` exit leaves dead, made poison**: the block `v`
points into (`n = none`), or its bytes `[v, v + N)` (`n = some N`), `Mem.poisonArg`; a pointer
without provenance, or into a freed or read-only block, changes nothing. The exits pass the runs
LangRef poisons, "any memory written through the pointer during the execution of the function"
(`LangRef c46feed:1913-1916, 1929-1934`): a defined function's the runs its activation recorded
(`poisonRecorded`), an environment frame's its whole extent (`poisonParam`), a call site's the bytes
its `writable` stores back (`argAtExit`). -/
def poisonArg (n : Option Nat) (v : Val) : MG H Unit :=
  LHeap.access ‹Who› (.poisonArg n v)

/-- The reason a `dead_on_*` exit is `unsupported` when a write that may or may not be based on the
parameter touched its block (`ParamShadow.split`). -/
def deadSplitWhy : String :=
  "dead_on_return/dead_on_unwind: a write through a pointer that may or may not be based on the \
    parameter (one the environment produced) touched its memory, so which bytes were written \
    through the parameter is not known"

/-- A parameter `x` with attributes `a` at an environment frame's or a built-in's exit
(`ParamAttrs.poisonMem`): the whole extent, which one environment the declaration allows may write
through the pointer; a built-in with such a parameter is refused at its call (`siteDeadRefusal?`). -/
def poisonParam (a : ParamAttrs) (unwind : Bool) (x : Option Val) : MG H Unit :=
  LHeap.access ‹Who› (.poisonParam a unwind x)

/-- **The runs a defined function's exit poisons for parameter `i`** with attributes `a`
(`unwind`: by unwinding), its argument `x`, the live activations being `acts` (the exiting one on
top): within the extent `a` names (`ParamAttrs.deadExtent`), the bytes its shadow recorded as
written through the parameter (`ParamShadow.wrote`, `deadRunsOf`), in the block they lie in; none
without a shadow (a null argument: no access went through it). The reason it is `unsupported` when
the record is not known: a write that may or may not be based on the parameter
(`ParamShadow.split`), or an argument without provenance, whose block an access resolved without a
root may write. -/
def deadRunsAt (acts : List Act) (i : Nat) (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    Except String (BlockId × List (Nat × Nat)) :=
  match a.byval, x, a.deadExtent unwind with
  | none, some (.ptr (.val q)), some n =>
    match acts.head?.bind (·.params.find? (·.idx == i)) with
    | some pr =>
      if pr.split then .error deadSplitWhy else .ok (pr.blk, deadRunsOf q.off.toNat n pr.wrote)
    | none => .ok (0, [])
  | none, some (.ptr (.noprov _ (some _) _ _)), some _ =>
    .error "dead_on_return/dead_on_unwind: an argument without provenance, whose writes are not \
      recorded"
  | _, _, _ => .ok (0, [])

/-- **Parameter `i` with attributes `a` at its defined function's exit** (`unwind`: by unwinding),
its argument `x`: exactly the bytes written through the parameter while the activation ran, within
the extent (`deadRunsAt`), each run a write of the exiting thread (`poisonArg`). LangRef: "the
behavior is as-if any memory written through the pointer during the execution of the function is
overwritten with a poison value" (`LangRef c46feed:1913-1916, 1929-1934`); LLVM 23.1.6's DSE treats
such an argument as an `alloca`, its stores dead at the return, bounded by the byte count
(`DeadStoreElimination.cpp:1210-1225`). An unknown record is `unsupported`. -/
def poisonRecorded (i : Nat) (a : ParamAttrs) (unwind : Bool) (x : Option Val) : MG H Unit := do
  match deadRunsAt (← get).acts i a unwind x with
  | .error why => unsupported why
  | .ok (b, rs) =>
    for (o, c) in rs do
      poisonArg (some c) (.ptr (.val ⟨b, BitVec.ofNat 64 o, []⟩))

/-- **A function's parameters at its exit** (`unwind`: by unwinding), parameter `i` being `arg i`:
the one rule of every function end: the memory of each `dead_on_*`
parameter is poisoned (a defined function's, `fin`, as its activation recorded, `poisonRecorded`;
an environment frame's whole extent, `poisonParam`), then, at a defined function's return (`fin`), the
`initializes` shadow of each is finalized (`finalizeInit`; an environment frame's are its own,
`envRelease`).
Used by `leave`, `fnResume`, the environment frame, the built-ins and the C++ runtime, and by the
block view (`Spec/Block.lean`). Each parameter is tested on its fields first, so that the loop
evaluates on a literal function (`vcgen`). -/
def exitParams (fin unwind : Bool) (arg : Nat → Option Val) : List ParamAttrs → Nat → MG H Unit
  | [], _ => pure ()
  | a :: as, i => do
    if a.deadOnReturn || a.deadOnUnwind then
      if fin then poisonRecorded i a unwind (arg i) else poisonParam a unwind (arg i)
    if fin && !unwind && !a.initializes.isEmpty then finalizeInit i (arg i)
    exitParams fin unwind arg as (i + 1)

/-- End the `byval` copy `v` a call made (`makeCopies`) when the call ends: "the hidden copy" lives
only during the call (the callee's stack slot, LangRef `byval`), so a pointer to it kept past the
call dangles. The copy is left dead, not freed (`Mem.freeCopy`, `Mem.endAll`): a stack object
outside its lifetime, whose load reads poison and whose store is UB (`LangRef c46feed:3830-3832`). The copy then leaves the stack's list of the pending calls' copies
(`Stack.dropCopy`). -/
def freeCopy (v : Val) : MG H Unit := do
  LHeap.access ‹Who› (.freeCopy v)
  stackWrite (Stack.dropCopy v)

/-- **The bytes a call-site `dead_on_*` attribute `a` leaves dead that the caller poisons**, at the
call's end (`unwind`: by unwinding), as `poisonArg`'s extent: those its `writable` stores back at
entry (`ParamAttrs.entryWrite`), within the attribute's extent (`ParamAttrs.deadExtent`); `none`
when there are none. The other bytes written through the argument during the call are the callee's
to poison (`poisonRecorded`, under its own parameter's attribute), a call whose callee's attribute does
not reach as far being refused (`siteDeadRefusal?`). -/
def ParamAttrs.siteExtent (a : ParamAttrs) (unwind : Bool) : Option (Option Nat) :=
  match a.deadExtent unwind, a.entryWrite 0 with
  | some none, [(_, m)] => some (some m)
  | some (some n), [(_, m)] => some (some (min n m))
  | _, _ => none

/-- Extent `e` of a call-site `dead_on_*` attribute lies within `c` (`none`: none; `some none`: the
whole block; `some (some N)`: `N` bytes from the argument). -/
def deadWithin (e : Option Nat) : Option (Option Nat) → Bool
  | some none => true
  | some (some m) => match e with
    | some n => decide (n ≤ m)
    | none => false
  | none => false

/-- Call-site attributes `a` against the callee's parameter attributes `p` at one exit (`unwind`):
the extent `a` leaves dead lies within the callee's (whose exit poisons what was written through the
parameter, `poisonRecorded`) or within what `a`'s `writable` stores back (`ParamAttrs.siteExtent`). -/
def deadCovered (a p : ParamAttrs) (unwind : Bool) : Bool :=
  match a.deadExtent unwind with
  | none => true
  | some e => deadWithin e (p.deadExtent unwind) || deadWithin e (a.siteExtent unwind)

/-- **An argument whose dead bytes nobody records**, from position `i`, the first one, the callee's
declared parameter attributes being `ps` (`unwinds`: its unwinding is modelled; `builtin`: a
built-in the semantics runs). The bytes the call writes through the argument are recorded by the
callee's activation under its own parameter's attribute only (`ParamShadow.wrote`, `bindRoots`), so
a call-site extent beyond both the callee's and its own `writable` range (`deadCovered`) is
`unsupported` (Clang emits the same attributes on the call site and the callee); so is a built-in's
`dead_on_*` parameter, whose writes no activation records (its exit would poison a superset of
them). The flags are read last, only for such an argument (`Decl.isEnvFrame` reads names). -/
def siteDeadRefusal? (unwinds builtin : Bool) (ps : List ParamAttrs) : Nat → List Arg → Option String
  | _, [] => none
  | i, ⟨_, _, a⟩ :: as =>
    let p := ps.getD i {}
    if a.byval.isNone && (!deadCovered a p false || (!deadCovered a p true && unwinds)) then
      some s!"argument {i}: a call-site dead_on_return or dead_on_unwind beyond the callee's own \
        attribute (the bytes the call writes through the argument are not recorded)"
    else if (p.deadOnReturn || p.deadOnUnwind) && builtin then
      some s!"argument {i}: dead_on_return or dead_on_unwind on a built-in's parameter (the bytes \
        it writes through the argument are not recorded)"
    else siteDeadRefusal? unwinds builtin ps (i + 1) as

/-- **The memory a `dead_on_return` or `dead_on_unwind` argument `x` with attributes `a` leaves
dead when its call ends** (`unwind`: by unwinding) that the caller poisons (`ParamAttrs.siteExtent`,
`poisonArg`); nothing for another argument. -/
def poisonDead (a : ParamAttrs) (unwind : Bool) (x : Val) : MG H Unit :=
  match a.siteExtent unwind with
  | some n => poisonArg n x
  | none => pure ()

/-- **A call-site argument `x` with attributes `a` when the call ends** (`unwind`: by unwinding),
in the caller: its `byval` copy is ended (`freeCopy`), else the memory its `dead_on_*` attributes
leave dead and the caller poisons (`ParamAttrs.siteExtent`). Tested on the fields first
(`vcgen`). -/
def argAtExit (a : ParamAttrs) (unwind : Bool) (x : Val) : MG H Unit :=
  if a.byval.isSome then freeCopy x
  else match a.siteExtent unwind with
    | some n => poisonArg n x
    | none => pure ()

/-- Push the defined function `f` on the active call stack (`St.active`), checking `norecurse`
(LangRef: "the function never occurs inside a cycle in the dynamic call graph") on the current
stack. Entering `f` while it is active closes a cycle through every activation from the outermost
activation of `f` to the top of the stack: UB if `f` or any of them is `norecurse`. LangRef states
no consequence for the violation (`LangRef c46feed:2520-2523`), but LLVM 23.1.6 exploits it, a
recorded reading (docs: readings of LangRef, "norecurse cycles on the call stack"): GlobalOpt turns
a global that only a `norecurse` function accesses into a local of that function
(`GlobalOpt.cpp:1482-1489`), which a second activation of it does not share, and FunctionAttrs makes
an internal function whose every use is a call from a `norecurse` function `norecurse` too
(`addNoRecurseAttrsTopDown`, `FunctionAttrs.cpp:2321-2346`), so a `norecurse` function anywhere on
the cycle reaches the re-entered one.

Calls back from the environment into the module enter through `initFn` as well, so a cycle through
an external function is seen through its defined members; so is a cycle whose re-entered function
is not `norecurse` but an activation above it is (`c79`: FunctionAttrs infers the attribute for it
and GlobalOpt localises its global, `lto<O2>` changes the exit). A cycle that no stack holds runs
defined, and that is exact. Closed over time (`f` calls `g`, returns, later `g` calls `f`, on one
thread or across two): GlobalOpt localises the global of such a function, but activations that
never overlap cannot tell the local from the global (`c80`: the exit stays 6), so no LLVM 23.1.6
pass changes the run, and llubi reads no `norecurse` (step 3). Two activations at once on two threads close no cycle at all, as LangRef reads it; each thread has
its own stack (`StG.child`). GlobalOpt's local breaks such a run all the same (`c76`), also where
FunctionAttrs inferred the attribute at `-O2` (`c77`) or only inlining builds the pattern (`c109`): a
read of a global's byte that the reader's activation of a function wrote first, after another
thread wrote it inside an activation of the same function, is `unsupported`, judged over the
registry (`Reg.armedForeign`, `IR/Concurrency/Registry.lean`, section "Globals an activation wrote
first"; ledger R09; docs: threads and GPU launches, "A global read across overlapping
activations"), not here; the claim judges it on the graph of its localized runs (`NoLocUnsup`,
`Bind/LocViol.lean`), from the windows every activation entered here logs over the guessing heap
(`gPush`, `gExit`). -/
def enterActive (m : Module) (f : FnId) : MG H Unit := do
  -- `active` is innermost first: reversed, it runs from the bottom; from the outermost `f` on, it
  -- is the cycle (empty when `f` is not active).
  for g in (← get).active.reverse.dropWhile (· != f) do
    let fn ← m.func? g
    if fn.attrs.norecurse then
      ub s!"norecurse: {fn.name} is on a cycle of the call graph (LLVM localises its globals)"
  modify fun s => s.setActive (f :: s.active)

/-- The stack bytes of the `byval` copies whose attributes are `ps`, the call site's
(`Call.copyCharge`; a variadic extra argument's own `byval` included, whatever the callee, defined
or external; `makeCopies` makes one copy per `byval` attribute): each copy's `allocSize`, charged
as a static `alloca` (`FrameCost.alloca true`): by its size at IR level, where LangRef makes insufficient stack for an
allocation UB; nothing with a backend cost model (`FrameCost.x86` charges no static `alloca`),
where the copies are pushed arguments. Nothing ties a model's sizes to them: under a backend model
the copies must be inside the stated `sf`/`extra`, as part of its frame-size hypothesis (docs:
termination and progress, "IR stack bounds and the machine stack"). -/
def byvalBytes (cost : FrameCost) (ps : List ParamAttrs) : Nat :=
  ps.foldl (fun n a => n + (a.byval.map fun t => cost.alloca true t.allocSize).getD 0) 0

/-- **The charge of a call's `byval` copies** (docs: memory, "The stack budget"): `n` bytes
(`byvalBytes` of the call site's attributes, `Call.copyCharge`) charged to the caller's stack at
once, after every check of the arguments and before the first copy is placed (`evalCallArgs`), so
that copies over the budget overflow before any placement, as an `alloca` does (`allocaStep`). The
callee's frame is pushed above them; the caller gives the bytes back when the call ends
(`releaseCopies` in `fnResume`), an external callee's included. Nothing for a call without a
copy. -/
def chargeCopies (cfg : SemCfg) (n : Nat) : MG H Unit :=
  unless n = 0 do stackWrite (Stack.charge cfg.budget n)

/-- Give back the charge `n` of a call's `byval` copies (`chargeCopies`) when the call ends. -/
def releaseCopies (n : Nat) : MG H Unit :=
  unless n = 0 do stackWrite (Stack.uncharge n)

end

@[simp] theorem chargeCopies_zero (cfg : SemCfg) : (chargeCopies cfg 0 : MG H Unit) = pure () := rfl

@[simp] theorem releaseCopies_zero : (releaseCopies 0 : MG H Unit) = pure () := rfl

/-- At `Mem` giving stack bytes back is the memory's `uncharge` (`stackWrite_charge`'s twin). -/
theorem stackWrite_uncharge (n : Nat) :
    (stackWrite (Stack.uncharge n) : M Unit) = memWrite (·.uncharge n) := by
  refine SemM.ext fun o s => ?_
  have hget : (get : M St).run o s = T.ret [] (.ok s, s) := rfl
  have hgm : (getMem : M Mem).run o s = T.ret [] (.ok s.mem, s) := rfl
  unfold stackWrite memWrite
  rw [SemM.run_bind, SemM.run_bind, hget, hgm, T.ret_bind, T.ret_bind, T.prepend_nil,
    T.prepend_nil]
  dsimp only
  rw [Mem.uncharge_stack]
  rfl

section
variable [Who]

/-- Enter the defined function `f` with `args` from a call site with function attributes `site`
(docs: calls, "Entering a function and resuming its caller"): check `norecurse` and push `f` on the
active call stack (`enterActive`) with the activation's limits (`pushAct`: the definition's
attributes met with the call site's) and its "based on" roots (`bindRoots`), push its memory frame
(charging the frame's stack cost, the call's `byval` copies are charged to the caller,
`chargeCopies`; docs: memory, "The stack budget") and bind the arguments as the entry block's
parameters; the frame starts at the entry block, `pc = 0` (docs: semantics, "A jump enters its basic
block at the start"). The charge is the last effect, which the budget's completeness argument uses
(`Progress/Budget.lean`). -/
def initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs := {}) :
    MG H FnFrame := do
  let fn ← m.func? f
  unless args.length = fn.ty.params.length do throwIllFormed "call: argument count"
  -- The callee's declared parameter attributes hold as well as the call site's (LangRef: "the
  -- intersection of their implied semantics applies", docs: attributes and operand bundles, "Call
  -- site attributes").
  let args ← (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs))).mapM fun (v, a) =>
    checkAttrs "parameter" a.forEntry v
  enterActive m f
  pushAct (fn.attrs.meet site)
  let args ← bindRoots cfg (fn.attrs.meet site).mem fn.paramAttrs args
  LHeap.access ‹Who› (.pushFrame cfg f)
  return { fn := f, blk := 0, pc := 0, env := Env.jump #[] 0 args }

/-- **Enter the variadic definition `f`** with `args` (docs: calls, "Variable arguments"): the extra
arguments its call noted on the caller's activation are taken (`vaTakeCall`), their layout and the
areas' images prepared (`vaPrep`, which reads the `byval` copies), the fixed arguments entered
(`initFn`), then the layout recorded on the new activation (`Act.vaPrep`), for its first `va_start`,
which makes the areas (`vaAreas`). Entered without a call instruction (from the environment), the
layout is refused (`VaPrep.refused`): the activation runs, and its first `va_start` answers
`unsupported` after its UB checks. -/
def vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs := {}) :
    MG H FnFrame := do
  let fn ← m.func? f
  let pr ← match ← vaTakeCall with
    | none => pure (VaPrep.refused "llvm.va_start in a variadic definition entered without a call \
        instruction (from the environment): its variable arguments are not known")
    | some ins => vaPrep fn args ins
  let fr ← initFn cfg m f (args.take fn.ty.params.length) site
  modify fun s => s.setActs (Act.vaSetPrep pr s.acts)
  return fr

/-- Set up the callee's frame: a defined function's activation (`vaInit` for a variadic one), or an
environment frame for an external declaration. A block address is not callable (UB, docs: calls,
"Function pointers and code blocks"). -/
def init (cfg : SemCfg) (m : Module) (c : CallTarget) : MG H CallFrame :=
  match c.code with
  | .fn f => do
    -- A call-site `norecurse` would make this one activation `norecurse`, which `St.active`
    -- cannot record; dropping it would make the program more defined (docs: attributes and operand
    -- bundles, "Attributes the semantics does not judge").
    if c.site.norecurse && !(← m.func? f).attrs.norecurse then
      unsupported "call-site norecurse on a call to a function that is not norecurse"
    if (← m.func? f).ty.varargs then return .fn (← vaInit cfg m f c.args c.site)
    else return .fn (← initFn cfg m f c.args c.site)
  | .decl d => do
    let dc ← m.decl? d
    -- Both the declaration's and the call site's attributes hold (docs: attributes and operand
    -- bundles, "Call site attributes"): the environment keeps only the behaviours both allow.
    return .env { decl := d, args := c.args, argTys := c.argTys, attrs := dc.attrs.meet c.site }
  | .block .. => ub "call: the callee is a block address"

end

end LLVM2Lean.IR
