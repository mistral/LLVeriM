import LLVM2Lean.IR.Sem.Libc
import LLVM2Lean.IR.Sem.Callback

/-!
# External calls: environment frames and the LLVM `FrameSem`

(docs: calls, "External calls are environment frames")

An external function is not code the module defines, so its activation is an **environment
frame**: the environment oracle (`Orc.env`, docs: semantics, "Environment answers and their
positions") answers what the call does, and the answers are shared by the two sides of a refinement.

Any declaration that is neither a built-in library function (`Decl.builtin?`, docs: library
functions, "Built-in C library functions") nor a C++ runtime function (`Eh.Fn.ofDecl?`) is an
attribute contract (`EnvFrame.step`, `Sem/Callback.lean`), unless it names a standard-library
function, which is `unsupported` (`Decl.isStdLib`: its contract is the standard's). A built-in whose
default form calls a replaceable C++ allocation function that the module defines
(`operator delete(void*, size_t)` in a module that replaces `operator delete(void*)`:
`Module.replaces?`) is `unsupported`, since the built-in would skip the replacement. Built-ins are
checked against the attributes of their declaration and call site (`Libc.prelude`, `builtinResult`;
their result's return attributes in the caller, `callResult`). Exit processing (`exit`, or
the entry function returning into the start frame) runs the `__cxa_atexit` handlers
(`exitStep`). Each step escapes the captured arguments and
what they reach, havocs the memory the callee's `memory(...)` lets it write (`Sem/Havoc.lean`),
then returns (emitting `extCall` unless `memory(...)` excludes every write), exits, aborts, takes a
silent step (forever: divergence), or
calls back an exported function, after which the frame resumes (`EnvFrame.resume`). Each
attribute removes choices. **Not modelled, and `unsupported` rather than dropped** (docs: reading a
module, "What the front end refuses"): an unwinding environment; an aggregate, vector or byte value,
or a pointer of an address space other than 0, that the environment gives (a result or a callback
argument, `envVal`).

`sem cfg m` assembles `initFn`/`init` (`Sem/Frame.lean`), `fnStep`/`fnResume` (`Sem/Step.lean`)
and `envStep`/`EnvFrame.resume` into the generic machine's `FrameSem`; `Module.call cfg m :=
callBig (sem cfg m)` is the semantics of a call (docs: semantics, "The machine").
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H] [Who]

/-- The result `v` of a built-in or C++ runtime function of declaration `dc` (environment frame
`e`, checked arguments `args`), checked against the claims about it (docs: library functions,
"Attributes on built-in library functions"): its behaviour is fixed, so a claim it breaks is UB
where LangRef gives the claim a consequence. `noreturn` (effective: the declaration's and the call
site's) makes a return UB (LangRef `noreturn`); the memory of a `dead_on_return` parameter is
poisoned (`exitParams`). A `returned` parameter that is not the result is judged in the caller,
after its checks of the result (`CalleeLate`, `fnResume`). The declaration's return attributes are
checked in the caller, in one check with the call site's and the call's metadata (`Code.retAttrs`,
`callResult`): checked here first, on the raw result, its `noundef` missed the poison a call-site
`range` makes. -/
def builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) : MG H Val := do
  if e.attrs.noreturn then ub s!"@{dc.name} returned, but is noreturn"
  exitParams false false (args[·]?) dc.paramAttrs 0
  return v

/-- **The exit of the activation `withLimits` pushed**, unless it `stays` open: its exit request
(`actExit`, which a heap that judges `nofree` on the graph logs with the verdict),
then its limits popped. -/
def exitLimits (stays : Bool) : MG H Unit :=
  if stays then pure () else do
    LHeap.access ‹Who› .actExit
    modify fun s => s.setActs s.acts.tail

/-- Run a built-in or C++ runtime function under the limits of its own attributes (`e.attrs`, the
declaration's met with the call site's by `init`), pushed as an activation (`FnAttrs.envAct`): its
accesses and frees are checked like a defined function's (`checkEffect` in `Libc.cArea`,
`checkFree`). A `memory(...)` that tells location kinds apart has no uniform part and binds
nothing here; `Libc.prelude` judges it statically (`MemEffects.covers`). The activation's mark is
the heap's record request `actMark`, which is also its entry for a heap that judges `nofree` on the
graph; its exit is `exitLimits`, when the function returns, unless its result `stays` it open:
`exit`'s activation stays open while the exit handlers run as its callbacks (`envStep`), so their
frees are judged against its `nofree` (`checkFree`) and their accesses against its `memory(...)`,
and it never exits, as an activation the run ends inside. -/
def withLimits {α : Type} (e : EnvFrame) (x : MG H α) (stays : α → Bool := fun _ => false) :
    MG H α := do
  let mark ← LHeap.access ‹Who› (.actMark e.attrs.nofree)
  modify fun s => s.setActs (e.attrs.envAct mark :: s.acts)
  let r ← x
  exitLimits (stays r)
  return r

/-- One step of an environment frame (docs: calls, "External calls are environment frames"). A frame
in exit processing runs the exit handlers (`exitStep`). Otherwise a built-in library function runs
its semantics (`Decl.builtin?`, after `Libc.prelude`; `unsupported` when its default form calls a
function the module replaces, `Module.replaces?`; `exit` begins exit processing, `beginExit`, and
`abort`, `std::terminate` and `__assert_fail` end the run with a trap, their activation left open,
`Libc.Res.endsRun`, and an output call the environment blocks never returns, `Libc.Res.hang`: its
frame then steps silently for ever; a system call that goes on, `Libc.Res.next`, keeps its next
phase in its frame, `EnvFrame.sys`, and runs it at the frame's next step,
`IR/Sem/Sys/Posix.lean`), and so does a C++ runtime function (`Eh.Fn.ofDecl?`, which may end the
frame by unwinding: `__cxa_throw`), both under their own limits (`withLimits`) and with their result
checked (`builtinResult`). A runtime function's effects (`Eh.Fn.effects`, the named target fact
`cxx-runtime-effects`) are judged before it runs, as a built-in's are by `Libc.prelude`: a write
its call's `memory(...)` excludes, or an access of a kind a live activation excludes
(`kindExcluded?`), is UB. A built-in's `unsupported` answers (`Libc.pending`: a read its
`memory(...)` excludes, a read of inaccessible memory a live activation lets be written but not
read, a call that may synchronise under `nosync`) and a runtime function's (`Libc.runtimePending`:
the reads those rules exclude, a call that may synchronise under `nosync`), read from the
activations live when it starts, are raised after the UB its step decides: after the result's
checks, or after `nounwind` when the runtime function unwinds, before exit processing, before the
trap. Otherwise the environment acts (`EnvFrame.step`),
which refuses the runtime's unmodelled exit functions (`Eh.unmodelled?`) after the boundary checks
of its first step. -/
def envStep (cfg : SemCfg) (m : Module) (e : EnvFrame) : MG H StepRes := do
  if let some how := e.exit then return ← exitStep m e how
  let dc ← m.decl? e.decl
  if let some f := dc.builtin? then
    -- A call that never returns (`Libc.Res.hang`) steps silently for ever.
    if e.started then return .inl (.env e)
    let args ← Libc.prelude f e dc
    if let some n := m.replaces? f then
      -- The default deallocation of a block the module's replacement may have made frees it
      -- (C++ "reclaims the storage") and returns: LangRef's `nofree` on the parameter, the live
      -- activations' rules and `noreturn` decide first. Where the default form calls a function
      -- the module defines, what that function does is the module's: no such check.
      if f.frees && !m.callsReplaced f then
        if let some (.ptr (.val q)) := args.head? then
          if q ≠ Ptr.null then
            let pa := paramAt dc.paramAttrs 0
            if pa.nofree || pa.nofreeobj then ub s!"@{dc.name}: frees its argument, but it is nofree"
            checkFree q.blk (some q) (some .new)
        if e.attrs.noreturn then ub s!"@{dc.name} returned, but is noreturn"
      unsupported s!"call to @{dc.name}: the module defines @{n}, which its default form calls or \
        whose blocks it may be handed"
    -- The activations alone, not the state: a state kept across the call holds its memory twice,
    -- so the call's allocations and frees would copy the block records
    -- (`FVM/Core/Memory/InPlace.lean`, "When the write runs in place").
    let acts := (← get).acts
    -- Terms, not `do` branches: what follows stays out of their alternatives.
    match ← withLimits e (Libc.exec cfg m f e dc args) Libc.Res.endsRun with
    | .ret v =>
      let v ← builtinResult e dc args v
      let _ ← (match Libc.pending f e dc acts m with
        | some why => unsupported why
        | none => pure () : MG H Unit)
      return .inr (.inl (.ret v))
    | .exit c =>
      let _ ← (match Libc.pending f e dc acts m with
        | some why => unsupported why
        | none => pure () : MG H Unit)
      return ← beginExit e (.status c)
    | .trap =>
      let _ ← (match Libc.pending f e dc acts m with
        | some why => unsupported why
        | none => pure () : MG H Unit)
      return ← (throw .trap : MG H StepRes)
    | .hang =>
      let _ ← (match Libc.pending f e dc acts m with
        | some why => unsupported why
        | none => pure () : MG H Unit)
      return .inl (.env { e with started := true })
    | .next c =>
      let _ ← (match Libc.pending f e dc acts m with
        | some why => unsupported why
        | none => pure () : MG H Unit)
      return .inl (.env { e with sys := some c })
  if let some f := Eh.Fn.ofDecl? dc then
    let args ← checkArgs "library call argument" Libc.builtinChecks dc.paramAttrs e.args
    -- The runtime's effects (`Eh.Fn.effects`, the named target fact `cxx-runtime-effects`), judged
    -- as a built-in's (`Libc.prelude`): a write the call's own `memory(...)` excludes, a read under
    -- its right `none` (LLVM's reading), and an access of a kind no block holds that a live
    -- activation excludes, are UB; the reads under `write` and a
    -- call under `nosync` that may synchronise are `unsupported` after the call's decided UB
    -- (`Libc.runtimePending`).
    unless e.attrs.mem.coversWrites f.effects && (e.attrs.mem.readNoneExcluded? f.effects).isNone do
      ub s!"@{dc.name}: its memory(...) excludes what the C++ runtime function accesses"
    let acts := (← get).acts
    let _ ← (match kindExcluded? acts f.effects with
      | some k => ub s!"memory(...): @{dc.name} accesses {k}, which the calling function may not"
      | none => pure () : MG H Unit)
    match ← withLimits e (Eh.exec f args) with
    | .ok v =>
      let v ← builtinResult e dc args v
      let _ ← (match Libc.runtimePending f e dc acts m with
        | some why => unsupported why
        | none => pure () : MG H Unit)
      return .inr (.inl (.ret v))
    | .error p =>
      if e.attrs.nounwind then ub s!"@{dc.name} unwound, but is nounwind"
      exitParams false true (args[·]?) dc.paramAttrs 0
      let _ ← (match Libc.runtimePending f e dc acts m with
        | some why => unsupported why
        | none => pure () : MG H Unit)
      return .inr (.inl (.unwind p))
  EnvFrame.step cfg m dc e

/-- The LLVM frame semantics for configuration `cfg` and module `m` (docs: semantics, "The machine";
semantics, "The LLVM frame"). -/
def sem (cfg : SemCfg) (m : Module) : FrameSem (MG H) CallTarget CallFrame Ret where
  init := init cfg m
  fstep
    | .fn fr => fnStep cfg m fr
    | .env e => envStep cfg m e
  resume
    | .fn fr, r => fnResume m fr r
    | .env e, r => EnvFrame.resume e r

/-- The semantics of a call (docs: semantics, "The machine"): the big step of the frame semantics,
run by the thread `Who` (the entry points supply the main thread's, `Who.main`). -/
def Module.call (cfg : SemCfg) (m : Module) : CallTarget → MG H Ret :=
  callBig (sem cfg m)

end LLVM2Lean.IR
