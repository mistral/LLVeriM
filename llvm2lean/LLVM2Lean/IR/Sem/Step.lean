import LLVM2Lean.IR.Sem.Frame
import LLVM2Lean.IR.Syntax.Call
import LLVM2Lean.IR.Syntax.Builtin
import LLVM2Lean.IR.Syntax.StdLib

/-!
# The LLVM frame step (docs: semantics, "The machine"; semantics, "The LLVM frame")

`fstep` runs a defined function's frame by **one** instruction or terminator (call-free and
loop-free; docs: what LLVM2Lean takes from FVM, "Each frame step terminates") and `resume` takes a
callee's result back into a suspended frame. With `init` (`Sem/Frame.lean`) they form
`sem cfg m : FrameSem M CallTarget CallFrame Ret`, and the semantics of a call is the generic big
step `callBig (sem cfg m)` (docs: semantics, "The machine").

* **Blocks** are entered at `pc = 0` (rule 3): a jump builds the target's environment
  `Env.jump ρ target.inherit args` with the phi values read in the source scope (docs: reading a
  module, "Phis as block parameters").
* **A call** at `pc` suspends the frame with `RetK.inst`; `resume` binds the result in the call's
  slot and continues at `pc + 1`. An `invoke` suspends with `RetK.invoke normal unwind`. A call to
  an intrinsic suspends nothing: it runs inline, within the step (`beginCall`).
* **One exit path**: `ret` and unwinding out of a frame both pop its memory frame
  (`Mem.popFrame`, which leaves exactly its blocks dead, not freed) and its entry in `St.active`
  (`norecurse`).
* **Unwinding** is a frame result (`Ret.unwind`), never an outcome (docs: calls, "How a frame ends:
  return or unwind"): an `invoke` catches it in its landing pad; otherwise it passes through the
  frame, which is UB if the function is `nounwind` (LangRef `nounwind`).
* **External calls** are environment frames (docs: calls, "External calls are environment frames"):
  the environment oracle chooses how the call ends; see `envStep`.
* **`tail`/`musttail`**: the caller's stack blocks and its `byval` copies are hidden while the
  callee runs (`hideFrame`) and revealed when it ends (docs: calls, "Tail calls"); for a memory
  intrinsic, while it runs.
* **Attributes** (docs: attributes and operand bundles, "ABI attributes agree at a call"): the call
  site's ABI attributes should be the callee's, on every declared parameter and on the result, else
  the call is `unsupported` ("may be undefined", `abiMismatch`, LangRef c46feed:1323-1325); an
  argument is checked once against the call site's and the callee's parameter attributes
  (`evalCallArgs`); a result against the callee's return attributes (a definition's after its frame
  is popped, a declaration's too: `Code.retAttrs`), the call site's and the call's metadata, all at
  once (`callResult`). A call-site `noreturn` whose callee returns is UB, and so is a call-site
  `returned` argument that is not the result. The function attributes that limit what an activation
  does (`memory(...)`, `nofree`) are recorded by `initFn` (`St.acts`, beside `nocallback`, which
  forbids nothing on a definition) and checked by every access (`checkInstEffect`, `checkEffect`)
  and every free (`checkFree`).
* **Structs by value** (`checkAbi`, `abiCheck`): `sret` and `writable` are checked at the call; a
  `byval` argument is copied there once every argument is checked (`evalCallArgs`), before a `tail` call hides the caller's stack (so an alloca or `byval`
  argument may be forwarded as `byval`), and the copy is left dead (not freed) when the call ends
  (`checkReturnedArgs`, `unwindCopies`). The memory of a `dead_on_return`/`dead_on_unwind`
  argument is poisoned when the call ends: for the call site's attributes by the caller, for a
  definition's by `leave` (or when unwinding past it), for a declaration's by the environment frame.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H]

section
variable [Who]

/-- The result of one step of a frame (the generic `fstep`'s codomain). -/
abbrev StepRes := CallFrame ⊕ (Ret ⊕ (CallTarget × CallFrame))

/-- Pop the current function's memory frame, its activation from `St.active` and its limits from
`St.acts` (`enterActive`, `pushAct`; docs: calls, "How a frame ends: return or unwind"). A
`tail`/`musttail` call keeps its caller's frame suspended, so the caller stays active during the
callee: a tail call is still an edge of the call graph. The pop leaves the frame's blocks dead (the
object "is marked as dead again when [...] the function returns", `LangRef c46feed:24666-24668`),
which is not a free: another thread's live activation that holds one of them by `nofreeobj` or
through an exact `noalias` parameter does not forbid it, and no free is noted for the `nofree`
exits. Only `pthread_exit` frees a thread's stack (`freeThreadStack`). The activation's exit
(`actExit`, which a heap that judges `nofree` on the graph logs for a `nofree` activation) comes
before the frame's pop, and so before the caller ends the call's `byval` copies (`freeCopy`), which
existed before the entry. -/
def popFrame : MG H Unit := do
  LHeap.access ‹Who› .actExit
  LHeap.access ‹Who› .popFrame
  modify fun s => (s.setActive s.active.tail).setActs s.acts.tail

end

/-- **The frame pop over the whole memory**: the memory's pop and the activation's. -/
theorem popFrame_mem {w : Who} : (popFrame : M Unit) = (do
    memWrite Mem.popFrame
    modify fun s => (s.setActive s.active.tail).setActs s.acts.tail) := by
  simp only [popFrame, pure_bind, access_mem, memAccess_actExit,
    memAccess_popFrame]

section
variable [Who]

/-- Take the jump `j` from a frame whose scope is `ρ`, entering `j.target` at `pc = 0` (docs:
semantics, "A jump enters its basic block at the start"; reading a module, "Phis as block
parameters"): the jump's arguments are read in `ρ ++ visible` and become the target's parameters
after `pushed`.

* An ordinary edge: `visible = pushed = []`.
* An `invoke`'s normal edge: the call result is `visible` (the arguments may read it, at level
  `ρ.size`) but not pushed — the elaborator passes it on as an explicit argument (`Ast.lean`,
  `Term.invoke`).
* A landing-pad edge: the exception payload is `pushed` as the pad's first parameter.

The last call's `site` is reset here and when a call's result is bound (`fnResume`), so a running
frame always has `site = default`: a block entry is determined by its function, label and
environment (the block view, `Spec/Block.lean`). -/
def takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (visible pushed : List Val) (j : Jump) :
    MG H CallFrame := do
  let tgt ← fn.block? j.target
  let args ← Opd.evalList (ρ ++ visible.toArray) j.args
  return .fn { fr with blk := j.target, pc := 0, env := Env.jump ρ tgt.inherit (pushed ++ args),
                       k := .inst, tail := false, site := default, calleeRet := {}, callArgs := [],
                       copyCharge := 0, calleeLate := {} }

/-- The function type of the code a call enters. -/
def codeTy (m : Module) : Code → MG H FnTy
  | .fn f => do return (← m.func? f).ty
  | .decl d => do return (← m.decl? d).ty
  | .block .. => ub "call through a block address"

/-- The calling convention of the code a call enters (`none`: the C convention, or no such code). -/
def Code.callConv (m : Module) : Code → Option CallConv
  | .fn f => (m.funcs[f]?).bind (·.cc)
  | .decl d => (m.decls[d]?).bind (·.cc)
  | .block .. => none

/-- **The code a call enters is a built-in library function** (`Decl.builtin?`), which runs only
at its C prototype. -/
def Code.isBuiltin (m : Module) : Code → Bool
  | .decl d => ((m.decls[d]?).bind (·.builtin?)).isSome
  | _ => false

/-- **Entering `code` from a call site with attributes `site` may return twice** (LangRef
`returns_twice`, `LangRef c46feed:2705-2709`): `code` is a declaration, and it or the call site is
`returns_twice` (`FnAttrs.returnsTwice`). A defined function returns at most once in the semantics. -/
def Code.returnsTwice (m : Module) (site : FnAttrs) : Code → Bool
  | .decl d => site.returnsTwice || ((m.decls[d]?).map (·.attrs.returnsTwice)).getD false
  | _ => false

/-- The name of the declaration `code` enters, for a message (`?` for other code). -/
def Code.declName (m : Module) : Code → String
  | .decl d => ((m.decls[d]?).map (·.name)).getD "?"
  | _ => "?"

/-- **Resolve the callee of call `c`** (docs: calls, "Calls at another type"): the code it enters
(`.inl`), checked to run at the callee's type, or why the semantics cannot judge the call (`.inr`,
which `beginCall` answers `unsupported` after the call site's own checks).

* **The callee.** A poison callee is UB (`LangRef c46feed:5560-5561`), and so is a label address
  (`:5620-5621`: defined only under `indirectbr` and in comparisons with null). A null callee (LangRef:
  "associated with no address", `:3849-3850`; a provenance-less 0 included) is UB too: LangRef states
  no consequence for the call (a call is not a memory access, the subject of `:4874-4878`), but LLVM
  23.1.6 turns a call through null into `unreachable` (InstCombine, `InstCombineCalls.cpp:4975-4980`,
  for a null or `undef` callee in an address space where null is not defined), a recorded reading
  (docs: readings of LangRef, "Calls through a null pointer"). LangRef gives a call through
  another pointer no meaning and no pass acts on one, so LLVM's interpreter settles it (ledger row
  R13): it resolves a callee by the address alone (`tools/llubi/lib/Context.cpp:1133-1141` at
  `llvmorg-23.1.6`) and reports any other as UB ("Indirect call through invalid function pointer",
  `Interpreter.cpp:2063-2067`). So a pointer into a block that is not code, inside it, is UB, and so
  is a pointer without provenance whose address a block of the module holds (`StG.blocksAt`); one
  at a function's or a declaration's address calls it (`StG.codePtrsAt`; llubi does not check the
  provenance, `Context.cpp:1139`). Three are `unsupported`: a pointer outside its block, whose
  address may be a function's, which llubi would then call; an address no block of the module
  holds, where the environment may have code (`:3853-3855`), which llubi, having no environment,
  cannot see; and an address two blocks of code share (blocks of size 0 may, `Layout.Disjoint`).
  C17's omission rule (4p2, 6.5.2.2p3) makes a call through a data object UB for a C call
  expression too.
  An indirect call whose calling convention is not its callee's is UB
  (`:14311-14312`; a direct one is ill formed, `Call.shapeOk`).
* **The type.** LangRef `call` makes a mismatch "target-specific", likely UB when "significant"
  (`:14346-14350`), for a direct call as for an indirect one (`:14353`). On x86-64, the SysV
  psABI defines two K&R shapes at a C call site (`Call.knrOk`: `FnTy.knrCompatible`,
  `FnTy.knrCallOk`), which then run at the callee's type (`beginCall`); any other mismatch is
  `unsupported` here. A K&R shape into a built-in library function (`Code.isBuiltin`) resolves
  too, and is `unsupported` later, after the declaration's checks (`Call.targetRefusal?`). Into a
  built-in, LangRef's library rule (`:14373-14377`, calls "with names and arguments that match")
  reads two ways: a mismatched call is not a recognised library call, so the target decides it (a
  shape runs as into any declaration); or C's UB of the call expression carries over (C17
  6.5.2.2p6 for shape 2 into `printf`, p9 for another type; shape 1 then depends on the source's C
  types, which the IR does not carry). No mismatch into a built-in is UB under both readings, so
  each is `unsupported`. An intrinsic is never reached here: it has no address and its direct call
  is not a frame. The elaborator keeps a direct K&R call direct, at its callee's type, unless the
  callee is a built-in, and turns any other direct call at another type into an indirect one so
  that it reaches this check.

The UB of the callee is raised here, before any `unsupported`. A call that enters a declaration
that may return twice is `unsupported` later, after the callee's checks
(`Call.targetRefusal?`). -/
def Callee.resolve (m : Module) (ρ : Env) (c : Call) (callee : Callee) :
    MG H (Code ⊕ String) := do
  let r : Code ⊕ String ← match callee with
    | .defined f => pure (.inl (Code.fn f))
    | .external d => pure (.inl (Code.decl d))
    | .intrinsic _ => throwIllFormed "call: an intrinsic is not a frame"
    | .indirect p => do
      let enter (c' : Code) : MG H (Code ⊕ String) := do
        if c.cc != c'.callConv m then
          ub "call with a calling convention other than its callee's"
        pure (.inl c')
      match ← (← p.eval ρ).asPtr with
      | .val q =>
        if q.blk == Ptr.null.blk && q.off == Ptr.null.off then
          ub "call through a null pointer (LLVM makes it unreachable)"
        match (← getAddrs).codeAt q with
        | some c' => enter c'
        | none =>
          let k ← LHeap.access ‹Who› (.fixedOf q.blk)
          if (k.map fun k => decide (q.off.toNat < k.size)).getD false then
            ub "call through a pointer into a block that is not code"
          pure (.inr "call through a pointer outside its block, whose address may be a function's")
      | .noprov a .. =>
        if a == 0 then ub "call through a null pointer (LLVM makes it unreachable)"
        match (← get).codePtrsAt a with
        | some [p'] =>
          match (← getAddrs).codeAt p' with
          | some c' => enter c'
          | none => pure (.inr "call through a pointer without provenance: no code at its address")
        | some [] =>
          match (← get).blocksAt a with
          | some (_ :: _) => ub "call through a pointer without provenance into a block that is not code"
          | _ => pure (.inr "call through a pointer without provenance at an address no block of the \
              module holds (the environment may have code there)")
        | some _ => pure (.inr "call through a pointer without provenance at the address of two blocks \
            of code")
        | none => pure (.inr "call through a pointer without provenance where the state does not see \
            every block")
      | .poison => ub "call through a poison pointer"
  match r with
  | .inr why => pure (.inr why)
  | .inl code =>
    let t ← codeTy m code
    if t == c.fty || c.knrOk m t (code.callConv m) then pure (.inl code)
    else pure (.inr "call through a mismatched function type (target-specific in LangRef)")

/-- **The call-site attributes refused on every call**, answered after the call's decided UB
(`beginCall`): a return attribute the semantics does not model (`ParamAttrs.unchecked`), and a
call-site `initializes` (on a definition it would need the
callee's activation to carry its shadow, `bindRoots`, and on an intrinsic or a declaration the
deterministic callee would leave the bytes it does not write unchanged, where LangRef makes them
undef; Clang emits it on definitions only). -/
def Call.refusal? (c : Call) : Option String :=
  match c.retAttrs.unchecked with
  | some attr => some s!"call result: attribute {attr} not modelled"
  | none =>
    if c.args.any (fun a => !a.attrs.initializes.isEmpty) then some "call-site initializes"
    else none

/-- **The write refusals of an intrinsic call** (`beginCall`): a call-site `writable`, or a `byval`
on an extra argument (`abiMismatchReads` refuses one on a declared parameter), a write before the
intrinsic's own reads (Clang emits neither). Answered after the call's ABI and argument checks: for
a `writable` one, after its store-back, written as for any call (`evalCallArgs`), the intrinsic's
own run on the memory it leaves and its result's checks (`Call.intrinsicRefusal?`); for a `byval`
one (the copy is another block than the one the intrinsic would read), before the run, whose UB is
then not judged (a named residual, docs: semantics, "Refusals come after decided UB"). -/
def Call.intrinsicWriteRefusal? (c : Call) : Option String :=
  if c.args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) then
    some "call-site writable or byval on an intrinsic call"
  else none

/-- **The refusals of an intrinsic call** (`beginCall`), answered after the intrinsic has run and
its result is checked (`Intrinsic.exec`, `callResult`): its write refusal
(`Call.intrinsicWriteRefusal?`, when the run could be made); `Call.refusal?`; a call-site
`memory(...)`, `nofree` or `speculatable`, which would limit the intrinsic's own effects, not
checked (an intrinsic is not an activation; Clang emits none of them). -/
def Call.intrinsicRefusal? (c : Call) : Option String :=
  match c.intrinsicWriteRefusal? with
  | some why => some why
  | none =>
  match c.refusal? with
  | some why => some why
  | none =>
    if c.attrs.mem != {} || c.attrs.nofree || c.attrs.speculatable then
      some "call-site memory(...), nofree or speculatable on an intrinsic call"
    else none

/-- **The refusals of a call that resolved to `code` and runs at type `t`** (`beginCall`), after the
callee's and the arguments' checks: `Call.refusal?`; a call at another type
into a built-in library function (`Code.isBuiltin`; a K&R shape, `Callee.resolve` refusing the
other mismatches): LangRef's library rule reads two ways for it (`Callee.resolve`), and no reading
makes it UB, apart from the declaration's own checks, made first; a call that enters a declaration
that may return twice (`Code.returnsTwice`: the declaration or the call site is `returns_twice`),
since the semantics has no non-local jump, so the second return could not happen (a primitive the
front end recognises is `unsupported` wherever its semantics does not run; the exit handlers'
entry, `exitStep`, checks the same). -/
def Call.targetRefusal? (m : Module) (c : Call) (code : Code) (t : FnTy) : Option String :=
  match c.refusal? with
  | some why => some why
  | none =>
    if t != c.fty && code.isBuiltin m then
      some "call to a built-in library function at another type (a K&R shape): the two readings \
        of LangRef's library rule differ"
    else if code.returnsTwice m c.attrs then
      some s!"call to @{code.declName m}, which may return twice (returns_twice): non-local \
        jumps are not modelled"
    else none

/-- The value conditions of parameter attributes, the caller's obligations at a call (docs:
attributes and operand bundles, "Value checks"): `noundef`, `nonnull`, `align`, `range`,
`nofpclass`, `dereferenceable(_or_null)`, and the ABI attributes `sret`, `writable`, `byval`
(`abiCheck`: a `byval` the callee declares makes the copy whatever the call site says, and must
agree with it). On a `byval` source, `readnone` marks a copy the callee cannot read in this
semantics (its parameter is `readnone` or `writeonly`: a read through the copy's root is UB, or
poison before the callee's write), which `abiCheck` then does not read. The others are the callee's
guarantees: checked on entering a definition (`initFn`), modelled by the environment for a
declaration; `dead_on_return`/`dead_on_unwind` act when the callee ends (`leave`, `EnvFrame.step`,
`builtinResult`). The ABI attributes without meaning of their own (`abi`) are kept for the call to
compare (`abiMismatch`). -/
def ParamAttrs.valueChecks (a : ParamAttrs) : ParamAttrs :=
  { noundef := a.noundef, nonnull := a.nonnull, align := a.align, range := a.range,
    rangeEmpty := a.rangeEmpty, nofpclass := a.nofpclass, deref := a.deref,
    derefOrNull := a.derefOrNull,
    writable := a.writable, sret := a.sret, byval := a.byval,
    readnone := a.byval.isSome && (a.readnone || a.writeonly), abi := a.abi }

/-- The value conditions (`ParamAttrs.valueChecks`) of the parameter attributes a call's callee
declares, obligations of the caller at the call (docs: attributes and operand bundles, "Value
checks"): a defined function's or an external declaration's. -/
def Code.paramAttrs (m : Module) : Code → MG H (List ParamAttrs)
  | .fn f => do return (← m.func? f).paramAttrs.map ParamAttrs.valueChecks
  | .decl d => do return (← m.decl? d).paramAttrs.map ParamAttrs.valueChecks
  | .block .. => pure []

/-- The callee's side of the arguments of a call through a variadic function type with `n`
declared parameters, whose declared attributes are `ps`: `ps`, `{}` for
a declared parameter without attributes, then for each extra argument its own call-site `byval`
and `align`. LangRef asks the ABI attributes to match only where a parameter is declared ("the
extra arguments can be specified"): an extra argument's `byval` is the caller's to honour, so the
caller makes the copy it asks for. -/
def varargSources (n : Nat) (ps : List ParamAttrs) (args : List Arg) : List ParamAttrs :=
  ps ++ List.replicate (n - ps.length) ({} : ParamAttrs) ++
    (args.drop n).map fun a => { byval := a.attrs.byval, align := a.attrs.align }

/-- **The refusals a call's arguments' attributes give whatever their values**, from position `i`,
against the callee's side `ps` (`varargSources` for the extra arguments), the first one: an
attribute the semantics does not model (`ParamAttrs.unchecked`: a call site's `readonly`,
`writeonly`, `readnone`, `nofree`, `captures`, `initializes`; a callee's value conditions carry
none, `ParamAttrs.valueChecks`), a call-site `readnone` on a `byval` argument (a claim on the
callee's use of its copy, not checked), and a `byval` without `align` on either side (the copy's
alignment is then the target's: "the code generator makes a target-specific assumption", LangRef
`byval`). `beginCall` passes it to `evalCallArgs`, which answers it after every argument's check and
the store-backs' (docs: semantics, "Refusals come after decided UB"): the argument's decided UB, and
a later argument's, come first. -/
def argsRefusal? (ps : List ParamAttrs) : Nat → List Arg → Option String
  | _, [] => none
  | i, ⟨_, _, a⟩ :: as =>
    let p := ps.getD i {}
    match a.unchecked, p.unchecked with
    | some attr, _ | none, some attr => some s!"argument {i}: attribute {attr} not modelled"
    | none, none =>
      if a.byval.isSome && a.readnone then
        some s!"argument {i}: a call-site readnone on a byval argument"
      else if (a.byval.isSome || p.byval.isSome) && max (a.align.getD 0) (p.align.getD 0) = 0 then
        some s!"argument {i}: byval without align (a target-specific alignment)"
      else argsRefusal? ps (i + 1) as

/-- The callee's return attributes a call result is checked against in the caller, in one check
with the call site's and the call's metadata (`callResult`; "the intersection of their implied
semantics applies", `LangRef c46feed:1325-1326`): a defined function's, re-checked once its frame is
popped (`dereferenceable` holds "at the point of the call", `LangRef c46feed:1664-1666`), and an
external declaration's, for a built-in, the C++ runtime and an environment frame alike. The
declaration's attributes alone hold of the callee's result (the built-in's semantics, the
environment's choices, `envVal`), but a call-site `range` or `!range` can still make that result
poison, which the declaration's `noundef` then makes UB: checking the declaration's attributes in
the callee and the call site's in the caller, one after the other, missed it (`@puts` declared
`noundef`, called with `range(i32 0, 1)`). -/
def Code.retAttrs (m : Module) : Code → MG H ParamAttrs
  | .fn f => do return (← m.func? f).retAttrs
  | .decl d => do return (← m.decl? d).retAttrs
  | .block .. => pure {}

/-- The callee's return attributes of the call target `t` (`Code.retAttrs`). -/
def CallTarget.retAttrs (m : Module) (t : CallTarget) : MG H ParamAttrs := t.code.retAttrs m

/-- The stack bytes of call `c`'s `byval` copies (`byvalBytes` of its call-site attributes): a copy
is made exactly where the call site's attribute is `byval`, which on a declared parameter is the
callee's (`abiMismatchReads` refuses the call otherwise), and on an extra argument is its own source
(`varargSources`). -/
def Call.copyCharge (c : Call) (cfg : SemCfg) : Nat := byvalBytes cfg.cost (c.args.map (·.attrs))

/-- **The check pass of a call's arguments** from position `i`, left to right in `ρ` (docs: calls,
"A call's arguments in three passes"): each is checked once against its call-site attributes and the
callee's parameter attributes `ps` (`checkArg`; an extra argument of a variadic call against its
own, `varargSources`). It reads memory and writes none: a `byval` copy is left to the write pass
(`ArgPre.copy`), and an argument's refusal to the end of the checks (`ArgPre.refused`,
`evalCallArgs`). -/
def checkCallArgs (ρ : Env) (ps : List ParamAttrs) : Nat → List Arg → MG H (List ArgPre)
  | _, [] => pure []
  | i, ⟨_, o, a⟩ :: as => do
    let x ← checkArg s!"argument {i}" [a, ps.getD i {}] (← o.eval ρ)
    let xs ← checkCallArgs ρ ps (i + 1) as
    pure (x :: xs)

/-- **The second pass of a call's arguments** (docs: calls, "A call's arguments in three passes"):
the write check of each `writable` argument's store-back (`checkEffect` as a write: UB under a
`readonly`/`readnone` root, a `memory(...)` without the right to write, an ended `captures` root,
outside an `inrange` window; it marks `initializes` bytes and the activations' written bytes). After
every argument's reads (`checkCallArgs`): a store-back's write noted before a later argument's read
would let that read see as written a byte memory does not hold yet. -/
def checkStoreBacks : List ArgPre → MG H Unit
  | [] => pure ()
  | .val _ :: xs => checkStoreBacks xs
  | .copy .. :: xs => checkStoreBacks xs
  | .storeBack p n _ :: xs => do
    unless n = 0 do discard <| checkEffect (.val p) n true
    checkStoreBacks xs
  | .refused _ :: xs => checkStoreBacks xs

/-- **The refusals a call's checks left pending**, answered `unsupported` once every argument is
checked and every store-back's write (`evalCallArgs`): the first argument the check pass refused
(`ArgPre.refused`), else the call's own (`pend`); nothing when there is none. -/
def raiseRefused (pend : Option String) : List ArgPre → MG H Unit
  | [] =>
    match pend with
    | some why => unsupported why
    | none => pure ()
  | .val _ :: xs => raiseRefused pend xs
  | .copy .. :: xs => raiseRefused pend xs
  | .storeBack .. :: xs => raiseRefused pend xs
  | .refused why :: _ => unsupported why

/-- Whether `x` is a `writable` argument's store-back that writes byte `y` of block `blk` poison
(its mask, `ArgPre.storeBack`). -/
def ArgPre.poisonsAt (blk : BlockId) (y : Nat) : ArgPre → Bool
  | .storeBack p _ mask => p.blk == blk && mask.contains y
  | _ => false

/-- The bytes `bs` of a `byval` copy read from `src` as a read made after the store-backs among
`pre` would see them: those a store-back writes poison are poison (`ArgPre.poisonsAt`). -/
def copyAfterStoreBacks (pre : List ArgPre) (src : Ptr) (bs : List Byte) : List Byte :=
  bs.mapIdx fun i b => if pre.any (·.poisonsAt src.blk (src.off.toNat + i)) then Byte.poison else b

/-- **The write pass of a call's arguments** `pre`, in argument order (docs: calls, "A call's
arguments in three passes"): each `byval` copy is made, a fresh block holding the bytes read from
its source (`Mem.allocCopy`, its placement an internal choice), noted on the thread's stack with the
caller's frame (`Stack.noteCopy`) (the unmarked `initializes` bytes its source read are poison in
the copy, through the read's mask; the source keeps them, `poisonInits` writes nothing); each
`writable` argument's store-back writes its bytes back, the masked ones poison (`CReq.storeBack`;
its mask holds its own unmarked `initializes` bytes). The result is the values the callee receives.

LangRef orders neither a `writable` store-back ("stored back on entry to the function",
`LangRef c46feed:1848-1849`) nor a `byval` copy ("between the caller and the callee", `:1363-1364`)
before the other, and the two differ when the store-back writes poison on a byte the copy reads as a
value: the store-back reads through another pointer, whose activations mask the byte. Such a copy
(`copyAfterStoreBacks` changes its bytes) is `unsupported`: which bytes the callee receives is not
the standard's to say. Nothing after it on the step is UB the standard decides (the rest of the
pass places and writes what the check passes checked). The bytes the copy's own read masked stay
poison. A copy no store-back changes is made as read. -/
def makeCopies (pre : List ArgPre) : List ArgPre → MG H (List Val)
  | [] => pure []
  | .val v :: xs => do
    let vs ← makeCopies pre xs
    pure (v :: vs)
  | .copy n al bs pz src :: xs => do
    let after := copyAfterStoreBacks pre src bs
    let bs ← (if after == bs then pure bs else
      unsupported "a byval copy that a writable store-back of the same call overlaps: LangRef \
        orders neither" : MG H (List Byte))
    let c ← chooseInt
    let q ← LHeap.access ‹Who› (.allocCopy n al bs c)
    stackWrite (Stack.noteCopy q.blk)
    poisonInits pz
    let vs ← makeCopies pre xs
    pure (.ptr (.val q) :: vs)
  | .storeBack p n mask :: xs => do
    LHeap.access ‹Who› (.storeBack (.val p) n mask)
    let vs ← makeCopies pre xs
    pure (.ptr (.val p) :: vs)
  | .refused why :: _ => unsupported why

/-- **The arguments of a call** from position `i` (docs: calls, "A call's arguments in three
passes"), in three passes: every argument is checked and read (`checkCallArgs`), then the
store-backs' writes are checked (`checkStoreBacks`), then the copies' stack charge `n` is made
(`chargeCopies`, the call's `Call.copyCharge`), then the copies and the store-backs are written
(`makeCopies`: a copy whose bytes an overlapping store-back changes is `unsupported`). A call that
is UB writes nothing before its UB, copies over the budget overflow before any placement, and, at
the logging heap, the log is reads, then writes; over the guessing heap each store-back reads its
bytes just before its write (`gStoreBack`), so the log has that shape only when the call makes at
most one store-back and no copy before it (`ModOk`, docs: calls, "A call's arguments in three
passes"; memory model and atomic orderings, "From whole runs to in-order runs").

**Refusals wait for the checks** (docs: semantics, "Refusals come after decided UB"): the first
argument the check pass refused, else the call's own, given as `pend` (`beginCall`: an ABI
difference that changes no pass, `abiMismatch`; an attribute refused whatever the argument,
`argsRefusal?`), are answered `unsupported` (`raiseRefused`) after every argument's check and every
store-back's write check, which decide UB, and before the charge and the writes. -/
def evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (args : List Arg) (pend : Option String := none) : MG H (List Val) := do
  let pre ← checkCallArgs ρ ps i args
  checkStoreBacks pre
  raiseRefused pend pre
  chargeCopies cfg n
  makeCopies pre pre

/-- An external declaration the semantics runs as an environment frame (`envStep`'s last case,
`EnvFrame.step`): no built-in, no C++ runtime function (modelled or refused, `Eh.Fn.ofDecl?`,
`Eh.unmodelled?`), no C library name (`Decl.isStdLib`, refused when called). -/
def Decl.isEnvFrame (d : Decl) : Bool :=
  d.builtin?.isNone && (Eh.unmodelled? d.name).isNone && (Eh.Fn.ofDecl? d).isNone && !d.isStdLib

/-- **The call site's function attributes `a` a call target carries** (`CallTarget.site`), with
the call site's return attributes `r` under their `noalias` (`FnAttrs.siteRet`) when the callee is a
declaration the environment runs (`Decl.isEnvFrame`), their `dereferenceable` and
`dereferenceable_or_null` the larger of the two sides': the result is then null or a fresh block of
that size (`EnvFrame.retAttrs`, `envResult`), `unsupported` when non-null without one
(`siteSizeRefused?`). -/
def Code.siteAttrs (m : Module) (a : FnAttrs) (r : ParamAttrs) : Code → FnAttrs
  | .decl d =>
    if r.noalias then
      match m.decls[d]? with
      | some dc =>
        if dc.isEnvFrame then
          { a with siteRet := some { r with
              deref := max r.deref dc.retAttrs.deref,
              derefOrNull := max r.derefOrNull dc.retAttrs.derefOrNull } }
        else a
      | none => a
    else a
  | _ => a

/-- **The module may run another thread** while its code runs: it declares `pthread_create`
(by name; `Module.spawns` reads it at its prototype), it targets `nvptx64`, whose kernels run as
launched threads, or it declares an external function run as an environment frame
(`Decl.isEnvFrame`), which may start a thread of its own (a library's worker). The other thread
starters (C11's `thrd_create`, `clone`, C++'s `std::thread`, the OpenMP runtimes) are C library or
runtime names, `unsupported` when called (`Decl.isStdLib`). -/
def Module.mayRunThreads (m : Module) : Bool :=
  m.target == .nvptx || m.decls.toList.any fun d => d.name == "pthread_create" || d.isEnvFrame

/-- **The module's thread steps raise a deferred refusal at their end** (`raiseDeferred`,
`StG.deferWhy`): it declares `pthread_create` at its prototype, which is how `Module.spawns`
(`IR/Concurrency/ThreadLib.lean`) reads it, so its threads run through the thread step that raises
it (`tstep`). -/
def Module.defers (m : Module) : Bool :=
  m.decls.toList.any fun d =>
    d.name == "pthread_create" && d.ty == ⟨[.ptr, .ptr, .ptr, .ptr], .int 32, false⟩

/-- `x : t` and `y : u` have the same bits: equal values at one type, else equal encodings (a
`returned` parameter may differ from the return type by a same-size vector bitcast, which is all
`Func.wf` allows). -/
def sameBits (t u : Ty) (x y : Val) : Bool :=
  if t == u then x.untag == y.untag else encode t x.untag == encode u y.untag

/-- **The `returned` rule** (LangRef `returned`: "the function always returns the argument as its
return value"), one test for the call site (`returnedArgsBad`) and the callee, a definition or a
built-in (`CalleeLate.why?`), both judged in the caller after its checks of the result
(`callResult`, `fnResume`): parameter `x` of type
`t` (absent: no such parameter) is the result `v` of type `u` (`sameBits`, without "based on"
roots: the callee's parameter is the argument plus its root, and a result passed through a callee
that roots it carries that root). -/
def isReturned (t : Option Ty) (u : Ty) (x : Option Val) (v : Val) : Bool :=
  match t, x with
  | some t, some x => sameBits t u x v
  | _, _ => false

/-- **The arguments of a call that returned** `v` of type `ret`, each (of type `t`, value `x`, the
checked one) against its call-site attributes: the argument ends (`argAtExit`: a `byval` copy is
ended, the memory of a `dead_on_return` one is poisoned). A `returned` one that is not the result
is judged after the result's checks (`returnedArgsBad`, `callResult`). By recursion on the
arguments, one equation per shape (`vcgen`); the attribute tests are on fields, so that they
evaluate on a literal call. -/
def checkReturnedArgs (ret : Ty) (v : Val) : List Arg → List Val → MG H Unit
  | [], _ => pure ()
  | _ :: _, [] => pure ()
  | ⟨_, _, a⟩ :: as, x :: xs => do
    argAtExit a false x
    checkReturnedArgs ret v as xs

/-- **A call-site `returned` argument that is not the result** `v` of type `ret` (`sameBits`, as
`isReturned`), the arguments (of type `t`, value `x`, the checked one) against their call-site
attributes. By recursion on the arguments, its tests on fields, so that it evaluates on a literal
call. UB at a call in the module, a reading that follows LLVM 23.1.6 (docs: readings of LangRef, "A
result other than the returned argument"): LangRef states no consequence (`returned` is "not checked
or enforced", `LangRef c46feed:1625-1633`), and InstCombine replaces the call's result by the
argument (`InstCombineCalls.cpp:5026-5031`, through `getReturnedArgOperand`). -/
def returnedArgsBad (ret : Ty) (v : Val) : List Arg → List Val → Bool
  | [], _ => false
  | _ :: _, [] => false
  | ⟨t, _, a⟩ :: as, x :: xs => (a.returned && !sameBits t ret x v) || returnedArgsBad ret v as xs

/-- The `returned` parameters of a function of type `t` with parameter attributes `ps` (parameter
`i` from index `i`), with their types and the arguments `args` it received. -/
def returnedParams (t : FnTy) (args : List Val) : List ParamAttrs → Nat → List (Option Ty × Option Val)
  | [], _ => []
  | a :: as, i =>
    if a.returned then (t.params[i]?, args[i]?) :: returnedParams t args as (i + 1)
    else returnedParams t args as (i + 1)

/-- The claims `l` of a callee, or none (`{}`) when it makes none: a frame suspended on a call to a
callee without claims is the one it was before claims were kept (`CalleeLate.of`). -/
def CalleeLate.norm (l : CalleeLate) : CalleeLate :=
  if l.retd.isEmpty && !l.noalias then {} else l

/-- **A built-in whose result is a block it makes** (`Sem/Libc.lean`): `malloc`, `calloc`,
`realloc`, `operator new` and `new[]`, and the string functions that allocate (`strdup`,
`strndup`). A call site's `noalias` on its result holds (`CalleeLate.of`). -/
def Libc.Fn.freshResult : Libc.Fn → Bool
  | .malloc | .calloc | .realloc | .new | .newArr => true
  | .strWrite op => op.allocates
  | _ => false

/-- **The claims of a call's callee** (`CalleeLate`), the callee `code` of module `m` receiving
`args`, `site` the call site's `noalias` on the result: a definition's `returned` parameters and
its `noalias` result, written on the definition or at the call site (LLVM 23.1.6's
`isNoAliasCall` reads either side, `CallBase::hasRetAttr`); a declaration's `returned` parameters
when the semantics runs it (a built-in, a C++ runtime or thread-library function: their behaviour
is fixed, docs: library functions, "Attributes on built-in library functions"), nothing else for an
external the environment runs (`Decl.isEnvFrame`), whose answer under a call site's `noalias` is
null or a fresh block (`Code.siteAttrs`, `EnvFrame.retAttrs`); a call site's `noalias` on a
declaration the semantics runs itself that makes no new block (`CalleeLate.site`: a built-in or a
C++ runtime function, neither `noalias`, an `allockind("alloc,…")` nor a built-in allocator,
`Libc.Fn.freshResult`), whose result is fixed and may point into older storage (`strcpy` returns
its destination); nothing for an intrinsic. -/
def CalleeLate.of (m : Module) (args : List Val) (site : Bool) : Code → CalleeLate
  | .fn f =>
    match m.funcs[f]? with
    | some fn => CalleeLate.norm { retd := returnedParams fn.ty args fn.paramAttrs 0,
                                   ret := fn.ty.ret, noalias := fn.retAttrs.noalias || site }
    | none => {}
  | .decl d =>
    match m.decls[d]? with
    | some dc =>
      -- The parameters first: `Decl.isEnvFrame` reads the C library's names, which a declaration
      -- without `returned` need not, nor a call without a call-site `noalias`.
      let retd := returnedParams dc.ty args dc.paramAttrs 0
      let s := site && !(dc.retAttrs.noalias || dc.attrs.allocNew || dc.attrs.allocZeroed ||
        dc.builtin?.any Libc.Fn.freshResult) && !dc.isEnvFrame
      if s then { retd := if dc.isEnvFrame then [] else retd, ret := dc.ty.ret, noalias := true,
                  site := true }
      else if retd.isEmpty then {} else if dc.isEnvFrame then {} else { retd, ret := dc.ty.ret }
    | none => {}
  | .block .. => {}

/-- **A `returned` parameter of the callee's that is not the result** `v` (`isReturned`; the callee's
claims `l`): UB at a call in the module (`callResult`), which LLVM 23.1.6 replaces by the argument
(InstCombine, `InstCombineCalls.cpp:5026-5031`; docs: readings of LangRef, "A result other than the
returned argument"). -/
def CalleeLate.retdBad (l : CalleeLate) (v : Val) : Bool :=
  l.retd.any (fun x => !isReturned x.1 l.ret x.2 v)

/-- Why the result `v` breaks the callee's claims `l` (`CalleeLate`): a `returned` parameter that
is not `v` (`isReturned`), then a non-null result of a definition marked `noalias`. At a call in
the module the first is UB before this is read (`CalleeLate.retdBad`, `callResult`); a callback's
caller, the environment, judges both here (`EnvFrame.resume`). A non-null `noalias` result is
`unsupported` whatever block it points into (docs: readings of LangRef, "noalias results into
storage the caller knows"): LangRef states no consequence (`LangRef c46feed:1535-1538`), and LLVM
23.1.6 reads the result as a new object (`isNoAliasCall`), so it forwards loads across stores
through a result into storage older than the call. -/
def CalleeLate.why? (l : CalleeLate) (v : Val) : Option String :=
  if l.retd.any (fun x => !isReturned x.1 l.ret x.2 v) then
    some "returned: the result is not the argument (no consequence in LangRef)"
  else if l.noalias && v.nonNullPtr then
    if l.site then
      some "noalias at a call site of a library function the semantics runs: a non-null result \
        it does not make new (no consequence in LangRef)"
    else
      some "noalias on a defined function's result: a non-null result (no consequence in LangRef)"
  else none

/-- **The arguments of a call that unwound**, each against its call-site attributes: the memory a
`dead_on_return` or `dead_on_unwind` one leaves dead is poisoned (`poisonDead`, as `argAtExit`).
A `byval` copy is left to `unwindCopies`. -/
def unwindArgs : List Arg → List Val → MG H Unit
  | [], _ => pure ()
  | _ :: _, [] => pure ()
  | ⟨_, _, a⟩ :: as, x :: xs => do
    if a.byval.isNone then poisonDead a true x
    unwindArgs as xs

/-- **The `byval` copies of a call that unwound**, left dead (`argAtExit`, `freeCopy`). -/
def unwindCopies : List Arg → List Val → MG H Unit
  | [], _ => pure ()
  | _ :: _, [] => pure ()
  | ⟨_, _, a⟩ :: as, x :: xs => do
    if a.byval.isSome then argAtExit a true x
    unwindCopies as xs

/-- The result `v` of call `c` with (checked) arguments `args` back in its caller (docs: attributes
and operand bundles, "A call's result: one combined check"): a call-site `noreturn` is UB (LangRef
`noreturn`), the arguments end (`checkReturnedArgs`), then the result is checked once against the
callee's return attributes `callee` (a definition's or a declaration's, `Code.retAttrs`; none for an
intrinsic), the call site's and the call's metadata (`checkAttrsAll`). A call-site `returned`
argument that is not the result is then UB (`returnedArgsBad`), then a `returned` parameter of the
callee's that is not
(`CalleeLate.retdBad`): LangRef gives `returned` no consequence ("it is not checked or enforced when
generating the callee", `LangRef c46feed:1629-1630`), but LLVM 23.1.6 replaces the call's result by
the argument (InstCombine, `InstCombineCalls.cpp:5026-5031`, through `getReturnedArgOperand`,
which reads the call site's attributes and the callee's): a recorded reading (docs: readings of
LangRef, "A result other than the returned argument"). Then a broken claim of the callee's about its
result that stays without a consequence is `unsupported` (`late`, the callee's `CalleeLate`: a
definition's `noalias` result; `CalleeLate.why?`). -/
def callResult (c : Call) (callee : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate := {}) : MG H Val := do
  if c.attrs.noreturn then ub "a noreturn call returned"
  checkReturnedArgs c.fty.ret v c.args args
  let w ← checkAttrsAll "call result" [callee, c.retAttrs] c.md v
  if returnedArgsBad c.fty.ret v c.args args then
    ub "returned: the call's result is not its argument (LLVM replaces the result by it)"
  if late.retdBad v then
    ub "returned: the result is not the argument (LLVM replaces the call's result by it)"
  match late.why? v with
  | some why => unsupported why
  | none => return w

/-- Hide (`true`) or reveal (`false`) the `byval` copies of the function `fn` whose scope is `ρ`
(parameter `i` at level `i`), with its frame, while it makes a `tail` call: "Both markers imply
that the callee does not access any value derived from the caller's stack frame, which is torn
down before the callee runs. That covers allocas, va_args, and byval arguments" (LangRef `call`,
`LangRef c46feed:14193-14200`). A copy is not in the frame's blocks (`Mem.allocCopy`), so
`Mem.setFrameHidden` does not reach it. -/
def hideByval (fn : Func) (ρ : Env) (h : Bool) : MG H Unit := do
  for (a, i) in fn.paramAttrs.zip (List.range fn.paramAttrs.length) do
    if a.byval.isSome then
      if let some (.ptr (.val p)) := ρ[i]? then LHeap.access ‹Who› (.setHidden p.blk h)

/-- The blocks of the innermost frame of stack `k` (`Frame.blks`). -/
def Stack.topBlks (k : Stack) : List BlockId :=
  match k.frames with
  | [] => []
  | fr :: _ => fr.blks

/-- **Block `b` is one of the variable argument areas of activation `a`** (`Act.va`: the register
save area and the overflow area its first `va_start` made, `vaAreas`). -/
def Act.vaHas (a : Act) (b : BlockId) : Bool :=
  a.va.any fun r => r.save.blk == b || r.over.blk == b

/-- **The blocks of the innermost frame of stack `k` LLVM reads a `tail` call of that frame as not
accessing** (docs: calls, "Tail calls"; readings of LangRef, "Tail callees reading the caller's
alloca"): none if the call passes a `byval` argument, which a copy noted at the frame's depth tells
(`Stack.copiesAt`: a call's copies are made before it hides the frame, `makeCopies`, and end after
it reveals it, `checkReturnedArgs`; an intrinsic call with one is refused before); otherwise its IR
`alloca`s: the frame's blocks but its `stacksave` tokens (`Frame.saves`) and the variable argument
areas of an activation of `acts` (`Act.vaHas`: `va_start` makes its areas in the frame, `vaBuild`).
LLVM 23.1.6's alias analysis answers `NoModRef` for a call marked `tail` or `musttail` without a
`byval` argument and a location whose underlying object is an `alloca` of the caller
(`BasicAliasAnalysis.cpp:938-947` at `llvmorg-23.1.3`, unchanged at 23.1.6); a `byval` parameter of
the caller, a `va_start` area (reached through a load) and an intrinsic's result are not `alloca`s,
and a call with a `byval` argument is left out for every `alloca`
(`corpus/llvm-readings/c41-tail-byval-call.ll`, `c42-tail-va-area.ll`,
`c43-tail-byval-param.ll`). -/
def Stack.tailAllocas (k : Stack) (acts : List Act) : List BlockId :=
  if (k.copiesAt k.frames.length).isEmpty then
    match k.frames with
    | [] => []
    | fr :: _ => fr.blks.filter fun b => !fr.saves.any (·.1 == b) && !acts.any (·.vaHas b)
  else []

/-- **Mark the hide LLVM exploits** (`Mem.setNoModRef`): at a `tail` call's hide (`h`), the innermost
frame's blocks LLVM reads the call as not accessing (`Stack.tailAllocas`); at its reveal, every block
of the frame unmarked. A load from a block the hide marks is UB (`Mem.tailAllocaMsg`), from another
hidden block `unsupported` (`Mem.hiddenRead`). -/
def markNoModRef (h : Bool) : MG H Unit := do
  let s ← get
  LHeap.access ‹Who› (.setNoModRef (if h then s.stack.tailAllocas s.acts else s.stack.topBlks) h)

/-- The callee `code` is a declaration the environment runs (`Decl.isEnvFrame`), whose unwinding is
`unsupported` (`siteDeadRefusal?` judges only its return). -/
def Code.envDecl (m : Module) : Code → Bool
  | .decl d => (m.decls[d]?.map (·.isEnvFrame)).getD false
  | _ => false

/-- The parameter attributes the callee `code` declares, as written (`Code.paramAttrs` keeps only
their value conditions, `ParamAttrs.valueChecks`): `siteDeadRefusal?` reads their `dead_on_*`. -/
def Code.declParams (m : Module) : Code → List ParamAttrs
  | .fn f => (m.funcs[f]?.map (·.paramAttrs)).getD []
  | .decl d => (m.decls[d]?.map (·.paramAttrs)).getD []
  | _ => []

/-- Hide (`true`) or reveal (`false`) the stack of the frame of `fn` (scope `ρ`) around a `tail`
call: its memory frame (`Mem.setFrameHidden`), its `byval` copies (`hideByval`), and the mark of
the frame's blocks LLVM reads the call as not accessing (`markNoModRef`). -/
def hideFrame (fn : Func) (ρ : Env) (h : Bool) : MG H Unit := do
  LHeap.access ‹Who› (.setFrameHidden h)
  hideByval fn ρ h
  markNoModRef h

/-- **A `tail` call of `llvm.va_start`** (`tl`, for intrinsic `i` with arguments `args`) checks its
tag's 24-byte write with the stack of the frame of `fn` (scope `ρ`) hidden (`hideFrame`), as a
`tail` `va_end` or `va_copy` runs: UB when the tag lies in the caller's frame (LangRef `call`,
"allocas, va_args", `LangRef c46feed:14193-14200`). The intrinsic itself then runs with the frame
visible: its first call makes the variable argument areas in that frame (`vaAreas`). Nothing for
another call. -/
def vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) : MG H Unit :=
  if tl && i == .vaStart then
    match args with
    | [.ptr (.val q)] => do
      hideFrame fn ρ true
      let _ ← checkR q 24 1 .write
      hideFrame fn ρ false
    | _ => pure ()
  else pure ()

/-- Begin a call from a frame of `fn` whose scope is `ρ`: an intrinsic runs inline and its result
is the step's value (`.inr`); any other callee resolves to a call target (`.inl`). Arguments are
checked once against the call site's and the callee's attributes (`evalCallArgs`, which makes the
`byval` copies the callee receives and the `writable` arguments' store-backs). An intrinsic's result
is checked as any call result (`callResult`), and a `tail` memory intrinsic runs with the caller's
stack hidden, its `byval` copies included (`hideFrame`; `LangRef c46feed:14193-14200`: "allocas,
va_args, and byval arguments"), as does a `tail` `va_start`'s tag write
(`vaTailTag`).

**ABI attributes** that differ between the call site and the callee "may be undefined" (`LangRef
c46feed:1323-1325`; `abiMismatch`, an intrinsic's declaration has none): `unsupported`. A difference
that changes what the argument passes read or check (`byval` on one side or at another size, `sret`:
`abiMismatchReads`) is refused before them; any other (`zeroext`, `inreg`, …) waits for them
(`evalCallArgs`'s `pend`), and a `byval` at another `align` too, its source judged at the call
site's own `align` (`byvalSiteAligns`).

**The check order** (docs: coverage, "Exact, or unsupported"; semantics, "Refusals come after
decided UB"): a call the semantics refuses answers `unsupported` only after the UB the step decides
by itself: the callee's own (in `resolve`), and its arguments' checks and store-backs' writes
(`checkCallArgs`, against the callee's parameter attributes once the callee is known and the call
runs at its type, else against the call site's alone; `checkStoreBacks`), for `Callee.resolve`'s
`.inr` and `Call.targetRefusal?`, which make no copy and write nothing, and for the refusals
`evalCallArgs` raises (an argument's, `argsRefusal?`, an ABI difference that changes no pass); and,
on an intrinsic call, the intrinsic's own run and its result's checks (`Intrinsic.exec`,
`callResult`) for `Call.intrinsicRefusal?`. A `writable` argument of an intrinsic call
(`Call.intrinsicWriteRefusal?`) is refused after the run, its store-back written first as for any
call (`evalCallArgs`): under a `writeonly` parameter or `memory(write)`, "reading the location prior
to writing it results in a poison value" (`LangRef c46feed:2339-2340`), so the store-back writes
poison there, and the intrinsic runs on that memory; a `byval` one before the run: the intrinsic's
own UB is then not judged (a named residual). -/
def beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    MG H (CallTarget ⊕ Val) := do
  match c.callee with
  | .intrinsic i =>
    let site := c.args.map (·.attrs)
    if let some why := abiMismatchReads site [] c.fty.params.length then
      unsupported (abiMismatchWhy why)
    let pend : Option String := match abiMismatch site c.retAttrs [] {} c.fty.params.length with
      | some why => some (abiMismatchWhy why)
      | none => argsRefusal? [] 0 c.args
    -- A copy is another block than the one the intrinsic would read: refused before the run.
    if c.args.any (·.attrs.byval.isSome) then
      checkStoreBacks (← checkCallArgs ρ [] 0 c.args)
      unsupported "call-site byval on an intrinsic call"
    else
    -- A `writable` argument's store-back is written as for any call (the bytes read as poison
    -- written poison): the intrinsic runs on that memory, and is refused after its UB
    -- (`Call.intrinsicRefusal?`).
    let args ← evalCallArgs cfg 0 ρ [] 0 c.args pend
    let hide := (c.tail == .tail || c.tail == .musttail) && i.accessesMemory
    if hide then hideFrame fn ρ true
    else vaTailTag fn ρ (c.tail == .tail || c.tail == .musttail) i args
    let v ← Intrinsic.exec i args c.fty cfg
    if hide then hideFrame fn ρ false
    let w ← callResult c {} args v
    match c.intrinsicRefusal? with
    | some why => unsupported why
    | none => return .inr w
  | callee =>
    match ← callee.resolve m ρ c with
    | .inr why =>
      -- The callee is unknown, or not one the call runs at: the call site's own checks.
      checkStoreBacks (← checkCallArgs ρ [] 0 c.args)
      unsupported why
    | .inl code =>
      -- The call runs at its callee's type: its own, or the one a K&R call reaches (`Call.knrOk`).
      let fty ← codeTy m code
      let ps ← code.paramAttrs m
      let r ← code.retAttrs m
      let site := c.args.map (·.attrs)
      if let some why := abiMismatchReads site ps fty.params.length then
        unsupported (abiMismatchWhy why)
      let abi := abiMismatch site c.retAttrs ps r fty.params.length
      let ps := if fty.varargs then varargSources fty.params.length ps c.args else ps
      let pend : Option String := match abi with
        | some why => some (abiMismatchWhy why)
        | none => (argsRefusal? ps 0 c.args).orElse fun _ =>
            (if code matches .fn _ then siteAddrRefusal? 0 c.args else none).orElse fun _ =>
              siteDeadRefusal? (!code.envDecl m) (code matches .decl _ && !code.envDecl m)
                (code.declParams m) 0 c.args
      -- A refused call's `byval` at another `align` than the callee's: its source is judged at the
      -- call site's own (`byvalSiteAligns`).
      let ps := if abi.isSome then byvalSiteAligns site ps else ps
      match c.targetRefusal? m code fty with
      | some why =>
        checkStoreBacks (← checkCallArgs ρ ps 0 c.args)
        unsupported why
      | none =>
        let args ← evalCallArgs cfg (c.copyCharge cfg) ρ ps 0 c.args pend
        -- A variadic definition's entry lays out the extra arguments (`vaInit`, docs: calls,
        -- "Variable arguments").
        vaNoteCall fty code c.args
        return .inl { code, args, argTys := c.args.map (·.ty),
                      site := code.siteAttrs m c.attrs c.retAttrs }

/-- An `alloca` the backend places in the fixed-size frame (LLVM `AllocaInst::isStaticAlloca`):
in the entry block, with an integer-literal count. A constant-expression or poison count is
dynamic, and so is a variable one (a VLA at `-O0`), whatever the block. -/
def allocaStatic (l : Label) (count : Opd) : Bool := l == 0 && count matches .const (.int ..)

/-- Run an `alloca` with its stack charge (docs: memory, "The stack budget") and its initial
liveness (`startsDead`, recorded on the instruction by the front end). The size is checked before
the address is chosen (`Mem.alloca` checks it again, for its other callers): an `alloca` of `2^63`
bytes or more is UB at every oracle (`LangRef c46feed:3799-3800`), so it reads no internal choice,
and a run that ends there counts none (the difftest's `internal_choices`). Then the stack charge
(`Stack.charge`), a step of its own, and then the placement (`Mem.alloca`; `Mem.allocaB` is the two
in this order): an `alloca` over the budget ends in `stackOverflow` whatever the placement would
give, an `alloca` that no address below the target's bound holds included, and a failed placement
(`oom`) ends in the charged state, so the run's peak counts the block (`StackBound`,
`IR/Progress/Budget.lean`). -/
def allocaStep (cfg : SemCfg) (ρ : Env) (static startsDead : Bool) (t : Ty) (cw : Nat)
    (count : Opd) (align : Nat) : MG H Val := do
  let n ← PVal.getDefined "alloca: poison element count" (← (← count.eval ρ).asInt cw)
  let size := n.toNat * t.allocSize
  if Mem.maxAlloc ≤ size then ub "alloca of 2^63 bytes or more"
  let c ← chooseInt
  stackWrite (Stack.charge cfg.budget (cfg.cost.alloca static size))
  let p ← LHeap.access ‹Who› (.alloca size (alignOr t align) startsDead c)
  return .ptr (.val p)

/-- **The effect check's `nosync` hook** for an atomic access or fence of ordering `a`: nothing.
The module's own `nosync` is judged at the end of the instruction's step (`nosyncLate`), after the
UB the access decides. -/
def syncCheck (_a : Atomic) : MG H Unit := pure ()

/-- The atomic part a `cmpxchg` is checked against `nosync` with (`syncCheck`): its success
ordering when that may synchronise, else its failure ordering. A failed `cmpxchg` is an atomic load
at the failure ordering (`LangRef c46feed:12711-12713`), and LLVM accepts a failure ordering
stronger than the success one (`monotonic seq_cst`), so either may synchronise: the check may
synchronise when either does (`cmpxchgSync_maySync`). It is static, as LangRef's `nosync` is
("in the presence of `atomic` accesses that enforce an order", `LangRef c46feed:2552-2554`): the
outcome is not known when the effect check runs. One `Atomic`, so the check keeps one `syncCheck`. -/
def cmpxchgSync (s f : AtomicOrd) (sc : SyncScope) : Atomic :=
  if Atomic.maySync ⟨s, sc⟩ then ⟨s, sc⟩ else ⟨f, sc⟩

end

theorem cmpxchgSync_maySync (s f : AtomicOrd) (sc : SyncScope) :
    (cmpxchgSync s f sc).maySync = (Atomic.maySync ⟨s, sc⟩ || Atomic.maySync ⟨f, sc⟩) := by
  unfold cmpxchgSync
  split <;> simp_all

/-- The atomic ordering by which instruction `i` is judged against `nosync` (`nosyncLate`): an
atomic access's, a `cmpxchg`'s at both its orderings (`cmpxchgSync`), a fence's; none for any other
instruction. Every constructor is listed, so that each equation is unconditional. -/
def Inst.syncAtomic? : Inst → Option Atomic
  | .load _ _ _ _ _ a _ => a
  | .store _ _ _ _ _ a _ => a
  | .cmpxchg _ _ _ _ _ _ _ s f sc _ => some (cmpxchgSync s f sc)
  | .atomicrmw _ _ _ _ _ _ a _ => some a
  | .fence a => some a
  | .bin .. | .icmp .. | .cast .. | .fbin .. | .fneg .. | .fcmp .. | .fcast .. | .select ..
  | .freeze .. | .extractValue .. | .insertValue .. | .extractElement .. | .insertElement ..
  | .shuffleVector .. | .bitextract .. | .bitinsert .. | .alloca .. | .gep .. | .call _ => none

/-- The answer to an atomic access or fence that may synchronise under a `nosync` activation, in
a module that may run another thread (`nosyncLate`). -/
def nosyncWhy : String :=
  "nosync: an atomic access or fence that may synchronize, in a nosync function, in a module that \
    may run another thread (whether it synchronizes with that thread is not modelled)"

section
variable [Who]

/-- **`nosync` and atomics** (LangRef `nosync`: "If a `nosync` function does ever synchronize with
another thread, the behavior is undefined", `LangRef c46feed:2561-2562`), judged at the end of
instruction `i`'s step in module `m`: an atomic access or fence that may synchronise
(`Inst.syncAtomic?`, `Atomic.maySync`: stronger than `monotonic`, at a scope beyond the thread)
while a `nosync` activation is live.
* In a module that cannot run another thread (`Module.mayRunThreads`), nothing: there is no other
  thread to synchronise with.
* In one that can, in a callback of a live `nosync` external call (whose limits make an activation
  `nosync`, `Act.pushExt`), the run is cut (the callback cut, `StG.extSyncCut?`, the named
  assumption `callbacks-within-attributes`): the external's declared `nosync` excludes it, and the
  callback is part of the call.
* Otherwise, in one that can, `unsupported`: whether the access synchronises with another thread
  depends on what that thread does, which the step does not see. It comes after the UB the step
  decides: the access's own (`checkInstEffect`, `Inst.exec`); in a module whose threads raise a
  deferred refusal (`Module.defers`), noted for the end of the thread step (`StG.deferNote`), after
  the registry's verdicts. -/
def nosyncLate (m : Module) (i : Inst) : MG H Unit :=
  match i.syncAtomic? with
  | none => pure ()
  | some a =>
    -- The ordering and the module first, so that an access that cannot synchronise with another
    -- thread reads nothing.
    if a.maySync && m.mayRunThreads then do
      -- The live `nosync` activations of the module's functions (a `nosync` external's callback
      -- runs under one, `Act.pushExt`).
      if (← get).acts.any (·.nosync) then
        -- In a callback of a live `nosync` external call, the callback cut (`StG.extSyncCut?`).
        if let some why := (← get).extSyncCut? m.mayRunThreads then throw (.cut why)
        if m.defers then modify (·.deferNote nosyncWhy) else unsupported nosyncWhy
    else pure ()

end

section
variable [Who]

/-- The effect check of a `load`, a `store` or a read-modify-write (`checkEffect`): its pointer, read
in `ρ`, against the active functions' `memory(...)`. The result is a read's mask, the offsets of
the bytes it reads as poison (`Inst.exec`): those it reads before the write of an activation that
restricts the read to its own writes, and the unmarked `initializes` bytes, which memory keeps (the
second component lists them, `checkRead`; `poisonInits` writes nothing). Skipped when no
activation restricts memory (`StG.accessFree`). An atomic `store` and a volatile one are UB on an
unmarked `initializes` byte (`checkAtomicWrite`; LangRef `initializes`: "If the byte is stored
with a volatile or atomic write, the behavior is undefined", `LangRef c46feed:1879-1882`). An
`atomicrmw` is checked as its read, then as its write, UB on such a byte (`checkAtomicRmw`: it
always writes); a `cmpxchg` as its read only (`checkRmw`), its write judged after the step's memory
operation when it succeeded (`checkCasWrite`): it reads such a byte as poison (its mask), and
`Inst.exec` answers `unsupported` after the access's decided UB (one that fails only reads it). An
atomic access and a fence first run the `nosync` hook (`syncCheck`, at both orderings of a
`cmpxchg`, `cmpxchgSync`), which judges nothing: `nosync` is judged at the end of the instruction's
step (`nosyncLate`); other instructions access no memory.
A volatile access outside the module's memory (`StG.volatileReaches`: null, an address without
provenance, a freed or dead block, one hidden by a `tail` call that LLVM does not read as
unaccessed, out of bounds) skips the check:
LangRef lets a volatile operation use "addresses which do not point to memory", with the target's
semantics (`LangRef c46feed:4059-4063`), so no root of its pointer (`inrange`, `captures`), no
activation's `memory(...)` or parameter shadow and no other thread's activation judges it, and
`Inst.exec` answers `unsupported` after the access's own decided UB (a poison pointer, an
overestimated alignment: `volatilePre`).
The plain and the atomic `load` and `store` have separate equations, so that a plain access's is the
one it had before atomics; so do the plain store's non-volatile and volatile forms. In the others the
volatile test comes after the pointer's evaluation, so that at `vol = false` the arm reduces to the
check it ran before the skip. -/
def checkInstEffect (ρ : Env) : Inst → MG H (List Nat × Option InitPz)
  | .load t p al vol _ none _ => do
    if (← get).accessFree then pure ([], none) else
      let q := (← (← (← p.eval ρ).asPtr).resolveR t.storeSize (alignOr t al)).1
      if vol then
        if (← get).volatileReaches q t.storeSize then checkRead q t.storeSize else pure ([], none)
      else checkRead q t.storeSize
  | .load t p al vol _ (some a) _ => do
    syncCheck a
    if (← get).accessFree then pure ([], none) else
      let q := (← (← (← p.eval ρ).asPtr).resolveR t.storeSize (alignOr t al)).1
      if vol then
        if (← get).volatileReaches q t.storeSize then checkRead q t.storeSize else pure ([], none)
      else checkRead q t.storeSize
  | .store t _ p al false none _ => do
    if (← get).accessFree then pure ([], none) else
      checkWrite (← (← (← p.eval ρ).asPtr).resolveR t.storeSize (alignOr t al)).1 t.storeSize
  | .store t _ p al true none _ => do
    if (← get).accessFree then pure ([], none) else
      let q := (← (← (← p.eval ρ).asPtr).resolveR t.storeSize (alignOr t al)).1
      if (← get).volatileReaches q t.storeSize then checkAtomicWrite q t.storeSize
      else pure ([], none)
  | .store t _ p al vol (some a) _ => do
    syncCheck a
    if (← get).accessFree then pure ([], none) else
      let q := (← (← (← p.eval ρ).asPtr).resolveR t.storeSize (alignOr t al)).1
      if vol then
        if (← get).volatileReaches q t.storeSize then checkAtomicWrite q t.storeSize
        else pure ([], none)
      else checkAtomicWrite q t.storeSize
  | .cmpxchg t p _ _ al _ vol s f sc _ => do
    syncCheck (cmpxchgSync s f sc)
    if (← get).accessFree then pure ([], none) else
      let q := (← (← (← p.eval ρ).asPtr).resolveR t.storeSize (cmpxchgAlign t al)).1
      if vol then
        if (← get).volatileReaches q t.storeSize then checkRmw q t.storeSize else pure ([], none)
      else checkRmw q t.storeSize
  | .atomicrmw _ t p _ al vol a _ => do
    syncCheck a
    if (← get).accessFree then pure ([], none) else
      let q := (← (← (← p.eval ρ).asPtr).resolveR t.storeSize (alignOr t al)).1
      if vol then
        if (← get).volatileReaches q t.storeSize then checkAtomicRmw q t.storeSize
        else pure ([], none)
      else checkAtomicRmw q t.storeSize
  | .fence a => do syncCheck a; pure ([], none)
  -- Every other constructor, listed so that each equation is unconditional (`vcgen`).
  | .bin .. | .icmp .. | .cast .. | .fbin .. | .fneg .. | .fcmp .. | .fcast .. | .select ..
  | .freeze .. | .extractValue .. | .insertValue .. | .extractElement .. | .insertElement ..
  | .shuffleVector .. | .bitextract .. | .bitinsert .. | .alloca .. | .gep .. | .call _ =>
    pure ([], none)

/-- **A `cmpxchg` wrote**: its result `{ value read, success }` (`cmpxchgUpd`) has the flag `1`. -/
def casWrote : Val → Bool
  | .agg [_, .int _ (.val b)] => b.toNat == 1
  | _ => false

/-- **The effect check of a `cmpxchg`'s write**, after its memory operation, `v` its result: when it
succeeded (`casWrote`), the write of its bytes through its pointer, read in `ρ` as `checkInstEffect`
reads it (`checkWrite`: `memory(...)`, `readonly`, the `noalias` shadows, which record it), with
`checkInstEffect`'s fast path and volatile skip; nothing when it failed, which writes nothing and
is an atomic load (LangRef `cmpxchg`: "if the values are equal, '`<new>`' is written to the
location", "A failed `cmpxchg` is equivalent to an atomic load", `LangRef c46feed:12699-12702`,
`:12711-12713`), judged as its read before (`checkRmw`). So a `cmpxchg` that fails under
`memory(read)` or through a `readonly` parameter (`:1830-1831`, `:2334-2336`) is defined, and one
that succeeds there is UB, after the access's own decided UB (`Inst.exec`: `Mem.rmw` judges the
write's own rules once it succeeds) and before the step's `poisonInits` and `nosyncLate`. Nothing
for any other instruction; every constructor is listed, so that each equation is unconditional. -/
def checkCasWrite (ρ : Env) : Inst → Val → MG H Unit
  | .cmpxchg t p _ _ al _ vol _ _ _ _, v => do
    if casWrote v then
      if (← get).accessFree then pure () else
        let q := (← (← (← p.eval ρ).asPtr).resolveR t.storeSize (cmpxchgAlign t al)).1
        if vol then
          if (← get).volatileReaches q t.storeSize then
            let _ ← checkWrite q t.storeSize
            pure ()
        else
          let _ ← checkWrite q t.storeSize
          pure ()
  | .load .., _ | .store .., _ | .atomicrmw .., _ | .fence .., _ | .bin .., _ | .icmp .., _
  | .cast .., _ | .fbin .., _ | .fneg .., _ | .fcmp .., _ | .fcast .., _ | .select .., _
  | .freeze .., _ | .extractValue .., _ | .insertValue .., _ | .extractElement .., _
  | .insertElement .., _ | .shuffleVector .., _ | .bitextract .., _ | .bitinsert .., _
  | .alloca .., _ | .gep .., _ | .call _, _ => pure ()

/-- A `returned` parameter that is not the result `v` (`isReturned`, without roots), by recursion on
the parameter attributes (parameter `i` at level `i`, of type
`t.params[i]`). -/
def retViol (t : FnTy) (ρ : Env) (v : Val) : List ParamAttrs → Nat → Bool
  | [], _ => false
  | a :: as, i =>
    (a.returned && !isReturned t.params[i]? t.ret ρ[i]? v) || retViol t ρ v as (i + 1)

/-- **The claims of definition `fn` about its result `v`** that LangRef gives no consequence, its
parameters at the levels of `ρ`: a `returned` parameter that is not `v` (`retViol`), then a non-null
result marked `noalias` (`Val.nonNullPtr`); the reason, or `none`. As `CalleeLate.why?`, for a
caller outside the module (`leave`). -/
def Func.outerWhy? (fn : Func) (ρ : Env) (v : Val) : Option String :=
  if retViol fn.ty ρ v fn.paramAttrs 0 then
    some "returned: the result is not the argument (no consequence in LangRef)"
  else if fn.retAttrs.noalias && v.nonNullPtr then
    some "noalias on a defined function's result: a non-null result (no consequence in LangRef)"
  else none

/-- Leave a function frame with result `r`, from a frame whose scope is `ρ` (docs: calls, "How a
frame ends: return or unwind"). An unwind out of a `nounwind` function is UB (LangRef `nounwind`); a
`ret` from a `noreturn` function is UB (LangRef `noreturn`); the memory of the `dead_on_*`
parameters is poisoned, and at a return the `initializes` shadows are finalized (`exitParams`). A
result based on a parameter whose `captures` keeps the address private is UB: the `ret` captures it
(`StG.retCaptured`). Then the memory frame is popped (one exit path). The function's other claims
about its result that LangRef gives no consequence (`returned`, a `noalias` result) are judged by a
caller in the module after its own checks of the result (`CalleeLate`, `fnResume`), and by the
environment's frame after a callback (`Act.cbLate`, `EnvFrame.resume`). With no defined function
left below (`St.active` empty after the pop: the entry function, a thread's start routine, a
launched kernel), the caller is outside the module and judges nothing, so the frame answers them
itself (`Func.outerWhy?`): `unsupported`, after the UB of its exit, since the text gives a broken
claim no consequence and does not say what such a caller does. The function's parameters are the
entry block's, and every block inherits the entry block's scope, so parameter `i` is at level `i` of
`ρ`. A variadic definition with a `va_list` still live is UB first (`vaExit`). -/
def leave (fn : Func) (ρ : Env) (r : Ret) : MG H StepRes := do
  vaExit fn
  match r with
  | .unwind _ =>
    if fn.attrs.nounwind then ub "unwinding out of a nounwind function"
    exitParams true true (ρ[·]?) fn.paramAttrs 0
    popFrame
  | .ret v =>
    if fn.attrs.noreturn then ub "return from a noreturn function"
    exitParams true false (ρ[·]?) fn.paramAttrs 0
    (if capRestr fn.paramAttrs && v.argRooted then (do
      if (← get).retCaptured v then ub retCapturedWhy) else pure () : MG H Unit)
    popFrame
    (if (fn.outerWhy? ρ v).isSome then (do
      if (← get).active.isEmpty then unsupported ((fn.outerWhy? ρ v).getD "")) else pure () :
      MG H Unit)
  return .inr (.inl r)

/-- One step of a defined function's frame (docs: semantics, "The LLVM frame"): the instruction at
`pc`, or the block's terminator when `pc` is past the last instruction. Call-free and loop-free
(rule 2). -/
def fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) : MG H StepRes := do
  let fn ← m.func? fr.fn
  let b ← fn.block? fr.blk
  let ρ := fr.env
  match b.insts[fr.pc]? with
  | some (.call c) =>
    match ← beginCall cfg m fn ρ c with
    | .inr v => return .inl (.fn { fr with pc := fr.pc + 1, env := ρ.push v })
    | .inl tgt =>
      let tail := c.tail == .tail || c.tail == .musttail
      if tail then hideFrame fn ρ true
      let cr ← tgt.retAttrs m
      return .inr (.inr (tgt, .fn { fr with k := .inst, tail := tail, site := c, calleeRet := cr,
                                            callArgs := tgt.args, copyCharge := c.copyCharge cfg,
                                            calleeLate := CalleeLate.of m tgt.args
                                              c.retAttrs.noalias tgt.code }))
  | some (.alloca t cw count align sd) => do
    let v ← allocaStep cfg ρ (allocaStatic fr.blk count) sd t cw count align
    return .inl (.fn { fr with pc := fr.pc + 1, env := ρ.push v })
  | some i => do
    let (ur, pz) ← checkInstEffect ρ i
    let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn fr.blk) m.target
    checkCasWrite ρ i v
    poisonInits pz
    nosyncLate m i
    return .inl (.fn { fr with pc := fr.pc + 1, env := ρ.push v })
  | none =>
    match b.term with
    | .br j => return .inl (← takeJump fn fr ρ [] [] j)
    | .condBr c t e => do
      let cv ← (← c.eval ρ).asCond 1 "br on poison"
      return .inl (← takeJump fn fr ρ [] [] (if cv == 1#1 then t else e))
    | .switch w c dflt cases => do
      let cv ← (← c.eval ρ).asCond w "switch on poison"
      let j := ((cases.find? (·.1 == cv)).map (·.2)).getD dflt
      return .inl (← takeJump fn fr ρ [] [] j)
    | .ret none => leave fn ρ (.ret .unit)
    | .ret (some o) => do
      -- Named after the function: llubi checks a callee's return attributes in its caller, so
      -- never the entry function's own (allowlist rule 5 keys on `@main`'s).
      let v ← checkAttrs s!"return value of @{fn.name}" fn.retAttrs (← o.eval ρ)
      leave fn ρ (.ret v)
    | .unreachable => ub "unreachable"
    | .resume e => do
      let e ← e.eval ρ
      -- LangRef `resume`: an existing (in-flight) exception, whatever catches it later.
      Eh.checkResume e
      leave fn ρ (.unwind e)
    | .indirectbr a targets => do
      let jump (c : Option Code) : MG H StepRes :=
        match c with
        | some (.block f l) =>
          if f ≠ fr.fn then ub "indirectbr to a block of another function" else
          match targets.find? (·.target == l) with
          | some j => return .inl (← takeJump fn fr ρ [] [] j)
          | none => ub "indirectbr to a block not in its target list"
        | _ => ub "indirectbr through a pointer that is not a block address"
      match ← (← a.eval ρ).asPtr with
      | .val q => jump ((← getAddrs).codeAt q)
      | .noprov x .. =>
        -- A label address rebuilt from its integer (`ptrtoint`, arithmetic, `inttoptr`): LangRef
        -- allows it "so long as the original value is reconstituted before the indirectbr"
        -- (`LangRef c46feed:5624-5627`), and LLVM's interpreter resolves the target by the address
        -- alone (`tools/llubi/lib/Context.cpp:1142-1150` at `llvmorg-23.1.6`; docs: readings of
        -- LangRef, "Inspecting a label address"). Two blocks of code at the address (blocks of
        -- size 0 may share one, `Layout.Disjoint`) leave the target undetermined.
        match (← get).codePtrsAt x with
        | some [] => ub "indirectbr on a pointer without provenance at no block address"
        | some [p'] => jump ((← getAddrs).codeAt p')
        | some _ => unsupported "indirectbr on a pointer without provenance at the address of two \
            blocks of code"
        | none => unsupported "indirectbr on a pointer without provenance where the state does not \
            see every block"
      | .poison => ub "indirectbr on a poison pointer"
    | .invoke c normal unwind =>
      match ← beginCall cfg m fn ρ c with
      | .inr v => return .inl (← takeJump fn fr ρ [v] [] normal)
      | .inl tgt =>
        let cr ← tgt.retAttrs m
        return .inr (.inr (tgt, .fn { fr with k := .invoke normal unwind, site := c, calleeRet := cr,
                                              callArgs := tgt.args, copyCharge := c.copyCharge cfg,
                                              calleeLate := CalleeLate.of m tgt.args
                                                c.retAttrs.noalias tgt.code }))

/-- The landing pad an unwinding callee enters from a frame suspended with `k`, and the payload
the pad receives (docs: calls, "Exceptions"): an `invoke`'s pad, when the personality selects it for
the exception (`Eh.landing?`: a matching clause, or a cleanup). `none` for a `call`, or a pad that
does not select the exception: unwinding continues past the frame (LangRef `landingpad`). -/
def padFor (m : Module) (fn : Func) (k : RetK) (e : Val) : MG H (Option (Jump × Val)) := do
  match k with
  | .inst => return none
  | .invoke _ unwind =>
    match (← fn.block? unwind.target).landing with
    | none => throwIllFormed "invoke: unwind target is not a landing pad"
    | some lp => return (← Eh.landing? m lp e).map (unwind, ·)

/-- A callee ended with `r` into the suspended frame `fr` (docs: calls, "Entering a function and
resuming its caller"). A returned value goes through `callResult`: call-site `noreturn`, `byval` and
`dead_on_return` (`checkReturnedArgs`), then the callee's return attributes, the call site's and its
`!range` (the only value metadata a call keeps) at once, then a call-site `returned` argument that
is not the result, then a `returned` parameter of the callee's, then its other claims about its
result (`FnFrame.calleeLate`, `unsupported`, a non-null `noalias` result among them); call-site
`nounwind` makes an unwinding callee UB, then the call-site `dead_on_return` and `dead_on_unwind`
arguments end (`unwindArgs`, which poisons the memory they leave dead), then the landing pad is
found (`padFor`, which reads the exception), then the call's `byval` copies end (`unwindCopies`).
The copies end after the pad's reads, so that the step's log is reads before writes, which end
blocks; the personality reads only the exception's heap block, never a copy made for the call, so
the order of the two changes no run. Unwinding past the frame poisons its own `dead_on_*`
parameters, as `leave`. The stack charge of the call's `byval` copies is given back first
(`releaseCopies`), whatever the callee was. -/
def fnResume (m : Module) (fr : FnFrame) (r : Ret) : MG H (CallFrame ⊕ Ret) := do
  releaseCopies fr.copyCharge
  let fn ← m.func? fr.fn
  let ρ := fr.env
  if fr.tail then hideFrame fn ρ false
  match r with
  | .ret v => do
    let w ← callResult fr.site fr.calleeRet fr.callArgs v fr.calleeLate
    match fr.k with
    | .inst => return .inl (.fn { fr with pc := fr.pc + 1, env := ρ.push w, tail := false,
                                          site := default, calleeRet := {}, callArgs := [],
                                          copyCharge := 0, calleeLate := {} })
    | .invoke normal _ => return .inl (← takeJump fn fr ρ [w] [] normal)
  | .unwind e => do
    if fr.site.attrs.nounwind then ub "a nounwind call unwound"
    unwindArgs fr.site.args fr.callArgs
    let pad ← padFor m fn fr.k e
    unwindCopies fr.site.args fr.callArgs
    match pad with
    | some (unwind, e') => return .inl (← takeJump fn fr ρ [] [e'] unwind)
    | none =>
      vaExit fn
      if fn.attrs.nounwind then ub "unwinding out of a nounwind function"
      exitParams true true (ρ[·]?) fn.paramAttrs 0
      popFrame
      return .inr (.unwind e)

end

/-- An intrinsic call without a write refusal (`Call.intrinsicWriteRefusal?`) has no call-site
`writable` and no `byval`. -/
theorem Call.intrinsicWriteRefusal?_none {c : Call} (h : c.intrinsicWriteRefusal? = none) :
    c.args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) = false := by
  unfold Call.intrinsicWriteRefusal? at h
  split at h <;> simp_all

end LLVM2Lean.IR
