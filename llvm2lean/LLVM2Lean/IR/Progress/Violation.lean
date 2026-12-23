import FVM.Core.Trace.Activation
import FVM.Core.Effects.SafeRun
import LLVM2Lean.IR.Progress.Rule2
import LLVM2Lean.IR.Progress.Loop
import FVM.Core.Trace.StepQuietProgress

/-!
# The `mustprogress` and `willreturn` violations on the LLVM machine

(docs: termination and progress, "Violations of mustprogress and willreturn")

The frame-aware violations of `FVM/Core/Trace/StepActivation.lean`, instantiated on the LLVM machine
at fixed oracles: the step sequence `SemM.machineStep (sem cfg m) o` over configurations `MCfg`,
with the machine's depth (the number of frames; a call state counts its callee).

**Who owes what** (`attrAt`, `mpAt`, `wrAt`). The activation at depth `k` of a configuration,
whether running, suspended under its callees, or about to be entered by a call state, owes what
its function's attributes or its call site's say (call-site function attributes strengthen the
callee's, docs: attributes and operand bundles, "Call site attributes"). The call site of an
activation is the `site` of the frame below it (the suspended frame records the call it waits on),
and at a call state the call itself. An environment frame reads its effective attributes, which
`init` sets to the declaration's met with the call site's (`FnAttrs.meet`: call site ∧ declaration).
The start frame below a whole-program run (`rootStack`) has none: it owes nothing and excuses its
callee. `willreturn` implies `mustprogress` (LangRef `mustprogress`), so a `willreturn` activation
owes progress too; it also owes
its own obligation, to return (`WillRetViol`). Both are LangRef's: `willreturn` implies
`mustprogress`, and a call site's function attributes add to the callee's.

**Who excuses.** An activation that is not `mustprogress` (`mpAt m d x = false`), as a callee
that never returns: "If a `mustprogress` function calls a function not marked `mustprogress`, and
that function never returns, the program is well-defined" (`LangRef c46feed:2969-2972`). The text
does not say whether only the direct callee excuses its caller (the literal reading, `.direct`)
or any deeper callee does too (the transitive one, `.transitive`). A run with UB
under both readings has UB; a run with UB under the literal reading only is one the text does not
decide (`MPUndecided`): no claim (docs: readings of LangRef, "The two readings of the mustprogress
carve-out"). `SafeCallAt`, stated under the literal reading, excludes both (`safeCallAt_iff_exact`).
`llvm2lean-run`'s detector answers `ub` only for violations both readings find (`detectMP_sound`);
an undecided run ends there in `unsupported` when the only steps of its silent cycle that may count
as progress are ones not every reading counts, or when it stays in an open loop (`Exec.mpAfterU`),
and in `timeout` otherwise.

**Steps that count as progress without an event** (`progAt`). LangRef's `mustprogress` asks
the function to "return, unwind, or interact with the environment in an observable way e.g., via a
volatile memory access, I/O, or other synchronization" (`LangRef c46feed:2961-2963`). External
calls, output, `llvm.sideeffect` and volatile accesses are events; an atomic access or a fence is a
memory operation and emits none, so it counts through `progAt` on the step's state
(`TStep.ActQuietDiv`, `FVM/Core/Trace/StepQuietProgress.lean`). Which ones count is read
two ways. LangRef's own
definition of synchronisation, in `nosync`, counts "`atomic` accesses that enforce an order, thus
not "unordered" and "monotonic"" (`:2552-2554`; `Atomic.maySync`, which also leaves out
`syncscope("singlethread")`). C++ [intro.progress], whose first section `mustprogress` models,
counts every atomic operation and synchronisation operation, fences included. So under the reading
with more UB only the accesses that may synchronise count (`progAt .direct`), and under the reading
with less UB every atomic access and fence does (`progAt .transitive`). A silent cycle with an
access of the first kind is no violation; one whose only such steps are of the second kind
(`monotonic` or `unordered` accesses, fences, single-thread scopes) is a run the readings do not
decide, `unsupported` at the interpreter (`Exec.mpAfterU`); a silent cycle with neither is UB. A
built-in that may synchronise with another thread (`Libc.Fn.maySync`: the allocation functions, of
which C17 says a deallocation "synchronizes with" the next allocation of the region, 7.22.3p2, the
output functions, which lock their stream, POSIX XSH 2.5, `exit`, which flushes the streams, and
`__assert_fail`, which writes on standard error) emits no event when it writes nothing; it counts
under the reading with less UB only (`Decl.countsAs`): LangRef's synchronisation is the ordered
atomics', and LLVM removes such calls. Under `allockind` it counts under neither:
"for each allocation there is a non-deterministic choice between calling the allocator as usual, or
using a virtual, side-effect-free allocator instead" (`LangRef c46feed:2155-2160`), and the choice
that elides every call leaves the cycle silent.
The two choices, the carve-out's reach and this set, are read together: UB grows along both, so
the UB every reading finds is the one at `.transitive` in both and the runs the readings disagree
on are those `.direct` adds (`MPUndecided`). One definition holds the choice (`Atomic.countsAs`).
A thread-library call (`pthread_mutex_trylock`, ...) is no step of this machine: it is an external
call to a standard-library name, `unsupported` (`Decl.envRefusal?`), so a run that reaches one
halts. A module that declares one runs in the pool, whose judgement owes no progress
(`Module.noProgressDuties`); counting its steps as progress is for a progress judgement over the
pool's runs (`LLVM2Lean/Tests/IR/Progress/ThreadLib.lean`, which also pins the built-ins' readings).

**Loops that owe progress** (`LoopMPViol`; LangRef `llvm.loop.mustprogress`, "This corresponds to
the `mustprogress` function attribute", `c46feed:8785-8789`). A loop whose latch carries the
metadata owes progress in its own right, in a function that does not (`Module.mpLoop`,
`IR/Syntax/Loop.lean`). The violation is the function's, confined to the loop: a reachable state
whose activation at depth `k` is in the loop, from which the run is silent forever, never goes
below `k` and keeps that activation in the loop (`SilentIn`, `IR/Progress/Loop.lean`), with the
attribute's carve-out. A run that leaves the loop and comes back infinitely often is no violation:
each time, the loop ended. In a `mustprogress` activation it is a function violation
(`loopMPViol_imp_mpViol_of_owes`), so the metadata adds UB only in functions that do not owe
progress.

**How the UB enters the behaviour: a predicate on runs, not an outcome.** A violation is a
property of an infinite run (deciding it is the halting problem), and divergence is not an
outcome (docs: termination and progress, "Violations of mustprogress and willreturn"), so neither is
ever thrown by a step. They enter through the safety statement instead: `HasUB` is "the run ends
with `Outcome.ub`, or it violates `mustprogress` (a function's or a loop's), or it violates
`willreturn`", and a call is `SafeCallAt` when, at every oracle (safety is demonic, docs: semantics,
"Safety at every oracle"), its run has no UB and never leaves the modelled fragment (no
`unsupported` or `illFormed` outcome, those are `False`, never `⊤`; docs: termination and progress,
"The safety claims"). Read as a behaviour, a `mustprogress` violation is *UB after the events before
its silent suffix*: its value is a divergence with exactly that finite trace (`mpViol_run`): those
events are kept, the reading of LLVM's UB guide, where UB without `willreturn` does not travel back
over observable behaviour (`UndefinedBehavior.md:104-106` at `c46feed91da4`). The guide lets
immediate UB travel around a `willreturn` call's observable behaviour
(`UndefinedBehavior.md:78-83`); a violation keeps those events too (docs: readings of LangRef, "UB
after the events before a silent suffix"). A `willreturn` violation does not protect the events of
the activation (LangRef `willreturn`); the safety statement does not need to say which events
survive.

**`willreturn`** (`WillRetViol`; LangRef: "If an invocation of an annotated function does not
return control back to a point in the call stack, the behavior is undefined"): an activation that
owes it is in violation when, from one of its states, the run never goes below its depth (events
allowed, no carve-out), or ends with `exit` or a trap while it is live. An unwind returns control
to the call stack ("may still raise an exception"), so it counts as a return.

**Routes to safety.** The frame-blind violation over-approximates the `mustprogress` one and the
loop one, so a progress `wp` on the big step refutes both (`noMPViol_of_wp_progress`,
`noLoopMPViol_of_wp_progress`, docs: termination and progress, "Proving progress through wp") and so
does total correctness (`noMPViol_of_wp_total`, `noLoopMPViol_of_wp_total`).
`safeCallAt_of_wp_total` packages total correctness, which also rules out the `willreturn`
violation; `safeCallAt_of_wp` packages the progress route, which needs the `willreturn` obligation
separately (`noWillRetViol_of_not_wr` when no live activation owes it). Both are the generic routes
(`SafeRun.of_wp_total`, `SafeRun.of_wp`, `FVM/Core/Effects/SafeRun.lean`) at the LLVM instance:
`SafeCallAt` is a safe run whose bad outcomes are `Outcome.isBad`, whose activations owe by `mpAt`
and `wrAt`, whose leaving ends are `exit` and the traps, and whose steps without an event that count
as progress are `progAt`'s at the literal reading, with no loop violation besides
(`safeCallAt_iff`). Activations that rely on the carve-out need the modular rule
(`Progress/Modular.lean`). The adequacy theorems rest on FVM's rule 2 for the LLVM frames,
`sem_total` (`Progress/Rule2.lean`; docs: what LLVM2Lean takes from FVM, "Each frame step
terminates").

The root call's own call-site attributes are read at its call state only (no frame records them
afterwards).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM Std.WP

/-! ## Steps that count as progress without an event -/

/-- **An atomic access counts as progress under reading `rd`** (module doc): under `.direct`, the
reading with more UB, only one that may synchronise (`Atomic.maySync`: an ordering stronger than
`monotonic`, LangRef `nosync`, `LangRef c46feed:2552-2554`, at a scope other than the thread
alone); under `.transitive`, every one (C++ [intro.progress]). -/
def Atomic.countsAs (rd : Excuse) (a : Atomic) : Bool :=
  match rd with
  | .direct => a.maySync
  | .transitive => true

/-- **The instruction counts as progress under reading `rd`**, though it emits no event: an atomic
`load`, `store`, `atomicrmw`, a `cmpxchg` whose two orderings both count (it reads at the failure
ordering when it fails), and a `fence` under `.transitive` only (not an access, so not in LangRef's
`nosync` set). -/
def Inst.countsAs (rd : Excuse) : Inst → Bool
  | .load _ _ _ _ _ (some a) _ => a.countsAs rd
  | .store _ _ _ _ _ (some a) _ => a.countsAs rd
  | .cmpxchg _ _ _ _ _ _ _ s f sc _ =>
    Atomic.countsAs rd { ord := s, scope := sc } && Atomic.countsAs rd { ord := f, scope := sc }
  | .atomicrmw _ _ _ _ _ _ a _ => a.countsAs rd
  | .fence _ => rd == .transitive
  | _ => false

/-- **A call of the declaration counts as progress under reading `rd`** though it emits no event:
a built-in that may synchronise with another thread (`Libc.Fn.maySync`; C17 7.22.3p2 for the
allocation functions), under `.transitive` only, and not when the declaration carries `allockind`,
whose calls LangRef lets the compiler serve from a side-effect-free allocator (`LangRef
c46feed:2155-2160`; module doc): written on it, or given by LLVM to the C library's allocation
names (`Decl.allocKindLib`, a reading that follows LLVM 23.1.6, docs: readings of LangRef,
"Allocation calls and progress"). -/
def Decl.countsAs (rd : Excuse) (dc : Decl) : Bool :=
  rd == .transitive && dc.builtin?.any Libc.Fn.maySync &&
    !(dc.attrs.allocNew || dc.attrs.allocZeroed || dc.attrs.allocRealloc || dc.attrs.allocFree ||
      dc.allocKindLib)

/-- **The step from `x` counts as progress under reading `rd`** though it emits no event: the
running frame is a defined function's and the instruction at its position counts
(`Inst.countsAs`), or an environment frame, not in exit processing, of a declaration that counts
(`Decl.countsAs`: the step runs the built-in). -/
def progAt (rd : Excuse) (m : Module) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.fn fr) _ =>
    (((m.funcs[fr.fn]?).bind (·.blocks[fr.blk]?)).bind (·.insts[fr.pc]?)).any (·.countsAs rd)
  | .exec (.env e) _ => e.exit.isNone && (m.decls[e.decl]?).any (·.countsAs rd)
  | _ => false

theorem Atomic.countsAs_transitive {rd : Excuse} {a : Atomic} (_ : a.countsAs rd = true) :
    a.countsAs .transitive = true := rfl

theorem Inst.countsAs_transitive {rd : Excuse} {i : Inst} (h : i.countsAs rd = true) :
    i.countsAs .transitive = true := by
  cases rd
  · unfold Inst.countsAs at h ⊢
    split at h <;> simp_all [Atomic.countsAs]
  · exact h

theorem Decl.countsAs_transitive {rd : Excuse} {dc : Decl} (h : dc.countsAs rd = true) :
    dc.countsAs .transitive = true := by
  cases rd
  · simp [Decl.countsAs] at h
  · exact h

/-- **Every step that counts under a reading counts under `.transitive`**: the readings' sets are
nested, so the UB `.transitive` finds is UB under every reading. -/
theorem progAt_transitive {rd : Excuse} {m : Module} {x : MCfg} (h : progAt rd m x = true) :
    progAt .transitive m x = true := by
  unfold progAt at h ⊢
  split at h
  · simp only [Option.any_eq_true] at h ⊢
    obtain ⟨i, hi, hc⟩ := h
    exact ⟨i, hi, Inst.countsAs_transitive hc⟩
  · simp only [Bool.and_eq_true, Option.any_eq_true] at h ⊢
    obtain ⟨he, dc, hd, hc⟩ := h
    exact ⟨he, dc, hd, Decl.countsAs_transitive hc⟩
  · cases h

/-- **The module has an instruction or a declaration whose step may count as progress without an
event** under some reading (`Inst.countsAs .transitive`: an atomic access or a fence;
`Decl.countsAs .transitive`: a built-in that may synchronise). Without one, every reading's
violation is the one that counts only events (`MPViol.of_mpViolFA`). -/
def Module.hasProgSteps (m : Module) : Bool :=
  (m.funcs.toList.any fun fn => fn.blocks.toList.any fun b => b.insts.any (·.countsAs .transitive))
    || m.decls.toList.any (·.countsAs .transitive)

/-- In a module without such an instruction, no step counts as progress without an event. -/
theorem progAt_eq_false {rd : Excuse} {m : Module} (h : m.hasProgSteps = false) (x : MCfg) :
    progAt rd m x = false := by
  cases hp : progAt rd m x
  · rfl
  have ht := progAt_transitive hp
  unfold progAt at ht
  split at ht
  · rename_i fr _ _
    simp only [Option.any_eq_true, Option.bind_eq_some_iff] at ht
    obtain ⟨i, ⟨b, ⟨fn, hfn, hb⟩, hi⟩, hc⟩ := ht
    have hfn' := Array.mem_of_getElem? hfn
    have hb' := Array.mem_of_getElem? hb
    have hi' := List.mem_of_getElem? hi
    have ht : m.hasProgSteps = true := by
      unfold Module.hasProgSteps
      simp only [Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨fn, Array.mem_def.mp hfn', b, Array.mem_def.mp hb', i, hi', hc⟩
    rw [h] at ht; cases ht
  · simp only [Bool.and_eq_true, Option.any_eq_true] at ht
    obtain ⟨-, dc, hd, hc⟩ := ht
    have hd' := Array.mem_of_getElem? hd
    have ht : m.hasProgSteps = true := by
      unfold Module.hasProgSteps
      simp only [Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨dc, Array.mem_def.mp hd', hc⟩
    rw [h] at ht; cases ht
  · cases ht

theorem progAt_rd_false {rd : Excuse} {m : Module} {x : MCfg}
    (h : progAt .transitive m x = false) : progAt rd m x = false := by
  cases hp : progAt rd m x
  · rfl
  · rw [progAt_transitive hp] at h; cases h

/-! ## LLVM's `willreturn` inference

(docs: readings of LangRef, "willreturn inferred past the carve-out")

LLVM 23.1.6's FunctionAttrs marks `willreturn` every definition that is `mustprogress` and only
reads memory, whatever its callees do ("Must-progress function without side-effects must return",
`functionWillReturn`, `FunctionAttrs.cpp:2161-2163` at `llvmorg-23.1.3`, a function unchanged at
23.1.6), after inferring the memory effects of its body (`addMemoryAttrs`, run before
`addWillReturn`, `:2230`, `:2235`); then a call of it whose result is unused is deleted, a spin under
it included. `Module.wrInferred` is an under-approximation of that inference: every definition it
accepts, FunctionAttrs marks `willreturn`. It accepts a `mustprogress` definition that LLVM
analyses (`FnAttrs.noInfer` false: not `optnone`, an exact definition) and that only reads memory
(`Module.readsOnly`): its own `memory(...)` allows no write, or every instruction of its body only
reads (a load that is neither volatile nor atomic, no store, `cmpxchg`, `atomicrmw` or `fence`, no
landing pad, no `resume`), and every call in it is to a definition it accepts as only reading, at
any earlier round, or carries, on its call site or on its callee, a `memory(...)` that allows no
write. A store to an `alloca`, which FunctionAttrs ignores (`addLocAccess`, `:136-137`), a call of
an intrinsic, of a recursive definition, or of a library function InferFunctionAttrs marks only
reading keeps the definition out: no claim where LLVM may infer more. -/

/-- An access right of `memory(...)` that allows no write. -/
def Access.readsOnly : Access → Bool
  | .none | .read => true
  | .write | .readwrite => false

/-- **`memory(...)` allows no write** to any location (`MemoryEffects::onlyReadsMemory`). -/
def MemEffects.readsOnly (me : MemEffects) : Bool :=
  me.argmem.readsOnly && me.inaccessiblemem.readsOnly && me.errnomem.readsOnly && me.other.readsOnly

/-- The call only reads memory, the definitions `ro` holds of only reading: its call site's
`memory(...)` or its callee's allows no write, or it calls a definition of `ro`. -/
def Call.readsOnlyWith (m : Module) (ro : FnId → Bool) (c : Call) : Bool :=
  c.attrs.mem.readsOnly ||
    match c.callee with
    | .defined f => ro f || (m.funcs[f]?).any (·.attrs.mem.readsOnly)
    | .external d => (m.decls[d]?).any (·.attrs.mem.readsOnly)
    | .indirect _ | .intrinsic _ => false

/-- The instruction only reads memory (`Module.readsOnly`): a load that is neither volatile nor
atomic, a call that only reads (`Call.readsOnlyWith`), or an instruction that accesses no memory. -/
def Inst.readsOnlyWith (m : Module) (ro : FnId → Bool) : Inst → Bool
  | .load _ _ _ vol _ none _ => !vol
  | .load .. | .store .. | .cmpxchg .. | .atomicrmw .. | .fence _ => false
  | .call c => c.readsOnlyWith m ro
  | .bin .. | .icmp .. | .cast .. | .fbin .. | .fneg .. | .fcmp .. | .fcast .. | .select ..
  | .freeze .. | .extractValue .. | .insertValue .. | .extractElement .. | .insertElement ..
  | .shuffleVector .. | .bitextract .. | .bitinsert .. | .alloca .. | .gep .. => true

/-- The terminator only reads memory: an `invoke` that only reads, or a jump, a return or
`unreachable`; not `resume`. -/
def Term.readsOnlyWith (m : Module) (ro : FnId → Bool) : Term → Bool
  | .invoke c .. => c.readsOnlyWith m ro
  | .resume _ => false
  | .br _ | .condBr .. | .switch .. | .ret _ | .unreachable | .indirectbr .. => true

/-- One round of the inference: definition `fn` only reads memory, given `ro` of the others. -/
def Module.readsOnlyStep (m : Module) (ro : FnId → Bool) (fn : Func) : Bool :=
  fn.attrs.mem.readsOnly ||
    (!fn.attrs.noInfer && fn.blocks.toList.all fun b =>
      b.landing.isNone && b.insts.all (·.readsOnlyWith m ro) && b.term.readsOnlyWith m ro)

/-- Rounds of `Module.readsOnlyStep` from `a` (by definition index), at most `n`, stopping when a
round changes nothing. Over lists, so that `decide` evaluates it. -/
def Module.readsOnlyIter (m : Module) : Nat → List Bool → List Bool
  | 0, a => a
  | n + 1, a =>
    let a' := m.funcs.toList.map (m.readsOnlyStep (a.getD · false))
    if a' == a then a else m.readsOnlyIter n a'

/-- **The definitions LLVM infers only read memory** (module section), by index: the least
fixpoint of `Module.readsOnlyStep`, which a definition's own recursion never enters. -/
def Module.readsOnly (m : Module) : List Bool :=
  m.readsOnlyIter (m.funcs.size + 1) (List.replicate m.funcs.size false)

/-- **LLVM infers `willreturn` for definition `f`** (module section): it is `mustprogress`, LLVM
analyses it (`FnAttrs.noInfer`), and it only reads memory (`Module.readsOnly`). An
under-approximation of FunctionAttrs' `functionWillReturn` (`FunctionAttrs.cpp:2161-2163` at
`llvmorg-23.1.6`), which marks such a function `willreturn` whatever its callees (docs: readings of
LangRef, "willreturn inferred past the carve-out"). -/
def Module.wrInferred (m : Module) (f : FnId) : Bool :=
  (m.funcs[f]?).any (fun fn => fn.attrs.mustprogress && !fn.attrs.noInfer) &&
    m.readsOnly.getD f false

/-! ## Reading the attributes of the activation at a depth -/

section
variable [Who]

/-- The attributes oblige the activation to make progress: `mustprogress`, or `willreturn`, which
implies it (LangRef `mustprogress`). -/
def FnAttrs.mustProgress (a : FnAttrs) : Bool := a.mustprogress || a.willreturn

/-- `p` holds of the attributes of the code a call enters. A block address is not callable (`init`
is UB): it counts as having every attribute, so it always owes and never excuses. -/
def Module.codeAttr (m : Module) (p : FnAttrs → Bool) : Code → Bool
  | .fn f => (m.funcs[f]?).any (p ·.attrs)
  | .decl d => (m.decls[d]?).any (p ·.attrs)
  | .block .. => true

/-- `p` holds of the call site of the activation directly above the frames `below`: the call the
frame below waits on (`FnFrame.site`). An environment frame below records no call site. -/
def siteAttr (p : FnAttrs → Bool) : List CallFrame → Bool
  | .fn susp :: _ => p susp.site.attrs
  | _ => false

/-- `p` holds of the activation `fr` above the frames `below`, by its function's attributes or its
call site's: a defined function's, or an environment frame's effective attributes (the
declaration's met with the call site's, set by `init`; the declaration is not read again, since
the start frame `EnvFrame.start` names no real declaration). -/
def frameAttr (m : Module) (p : FnAttrs → Bool) (fr : CallFrame) (below : List CallFrame) : Bool :=
  (match fr with
    | .fn f => m.codeAttr p (.fn f.fn)
    | .env e => p e.attrs) || siteAttr p below

/-- `p` holds of the frame at depth `d` (`1` is the bottom) of the stack `st` (innermost first). -/
def stackAttr (m : Module) (p : FnAttrs → Bool) (st : List CallFrame) (d : Nat) : Bool :=
  if 1 ≤ d ∧ d ≤ st.length then
    match st.drop (st.length - d) with
    | fr :: below => frameAttr m p fr below
    | [] => false
  else false

/-- **`p` holds of the activation at depth `k` of a configuration**: running, suspended, or (at a
call state's depth) about to be entered, read off the call: its code's attributes and the call
site's. `false` at a depth with no activation. -/
def attrAt (m : Module) (p : FnAttrs → Bool) (k : Nat) : MCfg → Bool
  | (.call c st, _) =>
    if k = st.length + 1 then p c.site || m.codeAttr p c.code || siteAttr p st
    else stackAttr m p st k
  | (.exec fr st, _) => if k = st.length + 1 then frameAttr m p fr st else stackAttr m p st k
  | (.ret _ st, _) => stackAttr m p st k

/-- **The activation at depth `k` owes progress**; when it
does not, it excuses its caller (docs: termination and progress, "Activations that owe
progress"). -/
def mpAt (m : Module) (k : Nat) (x : MCfg) : Bool := attrAt m FnAttrs.mustProgress k x

/-- **The activation at depth `k` owes `willreturn`.** -/
def wrAt (m : Module) (k : Nat) (x : MCfg) : Bool := attrAt m (·.willreturn) k x

/-- The frame is a defined function's for which LLVM infers `willreturn` (`Module.wrInferred`). -/
def frameInf (m : Module) : CallFrame → Bool
  | .fn f => m.wrInferred f.fn
  | .env _ => false

/-- **The activation at depth `k` is of a definition for which LLVM infers `willreturn`**
(`Module.wrInferred`): running, suspended, or about to be entered by a call state, read off its
function only (a call site's attributes do not enter the inference). -/
def wrInfAt (m : Module) (k : Nat) : MCfg → Bool
  | (.call c st, _) =>
    if k = st.length + 1 then (match c.code with | .fn f => m.wrInferred f | _ => false)
    else stackInf st
  | (.exec fr st, _) => if k = st.length + 1 then frameInf m fr else stackInf st
  | (.ret _ st, _) => stackInf st
where
  /-- At depth `k` of the stack `st` (innermost first). -/
  stackInf (st : List CallFrame) : Bool :=
    if 1 ≤ k ∧ k ≤ st.length then
      match st.drop (st.length - k) with
      | fr :: _ => frameInf m fr
      | [] => false
    else false

/-- The machine's depth on configurations. -/
abbrev cfgDepth (x : MCfg) : Nat := x.1.depth

/-! ## The violations -/

/-- **The frame-aware `mustprogress` violation of an LLVM run** (docs: termination and progress,
"Violations of mustprogress and willreturn"), at oracles `o` from configuration `x₀`, under reading
`rd`: of the carve-out, and of the steps that count as progress without an event (`progAt`). -/
def MPViol (cfg : SemCfg) (m : Module) (o : Orc) (rd : Excuse) (x₀ : MCfg) : Prop :=
  (SemM.machineStep (sem cfg m) o).ActQuietDiv cfgDepth (progAt rd m · = true) (mpAt m · · = true)
    (mpAt m · · = false) rd x₀

/-- **Blame**: the activation at depth `k` is in violation. -/
def ActMPViol (cfg : SemCfg) (m : Module) (o : Orc) (rd : Excuse) (k : Nat) (x₀ : MCfg) :
    Prop :=
  (SemM.machineStep (sem cfg m) o).ActQuietDivAt cfgDepth (progAt rd m · = true) (mpAt m · · = true)
    (mpAt m · · = false) rd k x₀

/-- **The per-loop `mustprogress` violation of an LLVM run** (LangRef `llvm.loop.mustprogress`,
`c46feed:8785-8789`), at oracles `o` from configuration `x₀`, under carve-out reading `rd`: a
reachable state `x` and a depth `k` such that the run from `x` is silent forever, never goes below
`k` and keeps the activation at depth `k` in the loop of header `h` that owes progress
(`loopAtR`: under `.direct`, an open loop too), with no step that counts as progress under the
reading (`progAt`), and no callee the
reading covers excuses it (the attribute's carve-out: a callee that is not `mustprogress` and
never returns). -/
def LoopMPViol (cfg : SemCfg) (m : Module) (o : Orc) (rd : Excuse) (x₀ : MCfg) : Prop :=
  ∃ h k t x, (SemM.machineStep (sem cfg m) o).Star x₀ t x ∧ k ≤ cfgDepth x ∧
    SilentIn (SemM.machineStep (sem cfg m) o) cfgDepth k
      (fun y => loopAtR rd m h k y = true ∧ progAt rd m y = false) x ∧
    ¬ (SemM.machineStep (sem cfg m) o).Excused cfgDepth (mpAt m · · = false) rd k x

/-- **The `mustprogress` violation LLVM's `willreturn` inference adds to the UB both readings
find** (docs: readings of LangRef, "willreturn inferred past the carve-out"): the literal reading's
violation (only the direct callee excuses) of an activation whose function LLVM marks `willreturn`
(`wrInfAt`, `Module.wrInferred`; FunctionAttrs, `FunctionAttrs.cpp:2161-2163`), so that a call of
it that never returns is UB for LLVM 23.1.6
whatever the reading (`corpus/llvm-readings/c04a-mp-transitive-noinline.ll`: `-O2` deletes the call
of the chain `mp → mp → non-mp spin`). The steps that count as progress are the reading with less
UB's (`progAt .transitive`). Every such run violates the literal reading (`MPInfViol.mpViol`), so
`SafeCallAt` is unchanged; it is UB, no longer a run the readings leave undecided (`MPUndecided`).
-/
def MPInfViol (cfg : SemCfg) (m : Module) (o : Orc) (x₀ : MCfg) : Prop :=
  (SemM.machineStep (sem cfg m) o).ActQuietDiv cfgDepth (progAt .transitive m · = true)
    (fun k x => mpAt m k x = true ∧ wrInfAt m k x = true) (mpAt m · · = false) .direct x₀

/-- The defined ends of the run, `exit` and the traps (`abort`, `llvm.trap`), which leave the live
activations without returning to them: a `willreturn` violation for a live activation that owes
it. -/
def Outcome.leaves : Outcome → Bool
  | .exit _ | .trap => true
  | _ => false

/-- A machine run's end that leaves the live activations (`Outcome.leaves`). -/
def MEnd.Leaves : MEnd → Prop
  | (.error e, _) => e.leaves = true
  | (.ok _, _) => False

/-- **The `willreturn` violation of an LLVM run** (LangRef `willreturn`; docs: termination and
progress, "The willreturn obligation"): a live activation that owes `willreturn` (by its function or
its call site) does not come back from one of its states: the run never goes below its depth, or
ends with `exit` or a trap while it is live. No carve-out: a callee that never returns does not
excuse it. -/
def WillRetViol (cfg : SemCfg) (m : Module) (o : Orc) (x₀ : MCfg) : Prop :=
  (SemM.machineStep (sem cfg m) o).ActNoReturn cfgDepth (wrAt m · · = true) MEnd.Leaves x₀

/-- **A run has undefined behaviour** under carve-out reading `rd`: its step sequence ends with an
immediate UB outcome, or it violates `mustprogress` (a function's, or a loop's), or it violates
`willreturn`, or it has the literal reading's violation of an activation LLVM marks `willreturn`
(`MPInfViol`, a reading that follows LLVM 23.1.6, under every `rd`). The UB is `HasUB` at
`.transitive`, where both readings agree (`hasUB_literal_iff`). -/
def HasUB (cfg : SemCfg) (m : Module) (o : Orc) (rd : Excuse) (x₀ : MCfg) : Prop :=
  (∃ t why s, (SemM.machineStep (sem cfg m) o).Halts x₀ t (.error (.ub why), s)) ∨
    MPViol cfg m o rd x₀ ∨ LoopMPViol cfg m o rd x₀ ∨ WillRetViol cfg m o x₀ ∨
    MPInfViol cfg m o x₀

/-- **A run the carve-out's text does not decide**: it has UB under the literal reading, where
only the direct callee excuses, and none under the transitive one, where any deeper callee
that is not `mustprogress` and never returns does (module doc; `LangRef c46feed:2969-2972`):
exactly the runs on which the two readings disagree. The readings differ only in their
`mustprogress` violations, so such a run has no immediate UB, no `willreturn` violation, and a
`mustprogress` violation the literal reading alone finds (`MPUndecided.mustprogress`). No claim
is made on it (docs: readings of LangRef, "The two readings of the mustprogress carve-out"):
`SafeCallAt` excludes it, and `llvm2lean-run` answers `unsupported` where its search at the literal
reading finds it (`Exec.mpAfterU`) and `timeout` elsewhere, its detector answering `ub` only for the
violations both readings find. -/
def MPUndecided (cfg : SemCfg) (m : Module) (o : Orc) (x₀ : MCfg) : Prop :=
  HasUB cfg m o .direct x₀ ∧ ¬ HasUB cfg m o .transitive x₀

/-- **A run ends with a bad outcome** (`Outcome.isBad`): UB, a construct outside the modelled
fragment (`unsupported`), or a failed well-formedness check (`illFormed`). The safety theorem is
`False` on all three (`IR/Outcome.lean`; docs: termination and progress, "The safety claims"); only
`ub` is UB proper. -/
def HaltsBad (cfg : SemCfg) (m : Module) (o : Orc) (x₀ : MCfg) : Prop :=
  ∃ t e s, (SemM.machineStep (sem cfg m) o).Halts x₀ t (.error e, s) ∧ e.isBad = true

/-- **A call is safe** from state `s₀`: at every oracle (safety is demonic, docs: semantics, "Safety
at every oracle") its run has no UB, `mustprogress` violations, a function's or a loop's, included
under the literal carve-out and `willreturn` violations included, *and* it never ends with an
`unsupported` or `illFormed` outcome: a run that leaves the modelled fragment is not safe, never
vacuously so (an outcome distinct from UB; docs: termination and progress, "The safety claims"). The
literal reading's violations are the UB both readings agree on and the runs the carve-out's text
does not decide, on which no claim is made (`MPUndecided`): the claim is no UB, no undecided run and
no bad outcome (`safeCallAt_iff_exact`; docs: readings of LangRef, "The two readings of the
mustprogress carve-out"). `oom`, `stackOverflow`, `cut`, `exit` and `trap` are allowed, the last two
unless a live activation owes `willreturn`.

This is the claim at any configuration `cfg`. At the default `{}`, `noalias` on a definition's
parameters is checked exactly (`SemCfg.noaliasExact`, docs: attributes and operand bundles,
"noalias"): that claim is `SafeCallStrip`, and with the alias metadata's judgement `SafeCall`
(`IR/Progress/AliasMd.lean`), the safety claim. With `cfg.noaliasExact = false`, as at
`SemCfg.relaxed` (`SafeCallRelaxed`), `noalias` is an unchecked assumption on callers (docs:
attributes and operand bundles, "noalias as a caller assumption"), and this claim may hold of a call
that breaks it (`accum_alias_safe`); a module without `noalias` definitions moves from it to the
default (`SafeCallStrip.of_relaxed`). -/
def SafeCallAt (cfg : SemCfg) (m : Module) (c : CallTarget) (s₀ : St) : Prop :=
  ∀ o, ¬ HasUB cfg m o .direct (.call c [], s₀) ∧ ¬ HaltsBad cfg m o (.call c [], s₀)

end

variable {cfg : SemCfg} {m : Module} {o : Orc} {rd : Excuse} {x₀ : MCfg}

section
variable {w : Who}

/-- Safety under the literal reading implies it under the transitive one. -/
theorem MPViol.ofTransitive (h : MPViol cfg m o .transitive x₀) : MPViol cfg m o rd x₀ :=
  (TStep.ActQuietDiv.anti (fun _ hs => progAt_transitive hs) h).of_transitive

/-- **In a module without a step that counts as progress without an event** (no atomic access or
fence, no built-in that may synchronise, `Module.hasProgSteps`), a silent run is a quiet one. -/
theorem quietAbove_of_noProg (h : m.hasProgSteps = false) {k : Nat} {x : MCfg}
    (hs : (SemM.machineStep (sem cfg m) o).SilentAbove cfgDepth k x) :
    (SemM.machineStep (sem cfg m) o).QuietAbove cfgDepth (progAt rd m · = true) k x :=
  ⟨hs, fun _ y _ => by simp [progAt_eq_false h y]⟩

/-- ... so its violations are those that count only events. -/
theorem MPViol.of_mpViolFA (h : m.hasProgSteps = false)
    (hv : (SemM.machineStep (sem cfg m) o).ActSilentDiv cfgDepth (mpAt m · · = true) (mpAt m · · = false)
      rd x₀) : MPViol cfg m o rd x₀ :=
  let ⟨k, t, x, hs, hk, ho, hsil, hb⟩ := hv
  ⟨k, t, x, hs, hk, ho, quietAbove_of_noProg h hsil, hb⟩

/-- A violation is "some activation is in violation". -/
theorem mpViol_iff_act : MPViol cfg m o rd x₀ ↔ ∃ k, ActMPViol cfg m o rd k x₀ :=
  TStep.actQuietDiv_iff_at

/-- The frame-blind violation over-approximates the LLVM violation. -/
theorem MPViol.mpViolation (h : MPViol cfg m o rd x₀) :
    (SemM.machineStep (sem cfg m) o).ReachesSilentDiv x₀ :=
  TStep.ActSilentDiv.reachesSilentDiv h.actSilentDiv

/-- No reachable live activation owes progress (e.g. no function is `mustprogress`), no
violation. -/
theorem noMPViol_of_not_mp
    (h : ∀ t x k, (SemM.machineStep (sem cfg m) o).Star x₀ t x → k ≤ cfgDepth x → mpAt m k x = false) :
    ¬ MPViol cfg m o rd x₀ :=
  TStep.not_actQuietDiv_of_not_owes fun t x k hs hk hm => by simp [h t x k hs hk] at hm

/-- No reachable live activation owes `willreturn`, no `willreturn` violation. -/
theorem noWillRetViol_of_not_wr
    (h : ∀ t x k, (SemM.machineStep (sem cfg m) o).Star x₀ t x → k ≤ cfgDepth x → wrAt m k x = false) :
    ¬ WillRetViol cfg m o x₀ :=
  TStep.not_actNoReturn_of_not_owesReturn fun t x k hs hk hm => by simp [h t x k hs hk] at hm

/-- A run that halts with an outcome other than `exit` or a trap has no `willreturn` violation. -/
theorem noWillRetViol_of_halts {t : List Event} {r : MEnd}
    (hh : (SemM.machineStep (sem cfg m) o).Halts x₀ t r) (hr : ¬ MEnd.Leaves r) :
    ¬ WillRetViol cfg m o x₀ :=
  TStep.not_actNoReturn_of_halts hh hr

/-! ### The loop violation -/

/-- Safety under the literal reading implies it under the transitive one. -/
theorem LoopMPViol.ofTransitive (h : LoopMPViol cfg m o .transitive x₀) :
    LoopMPViol cfg m o rd x₀ :=
  let ⟨h, k, t, x, hs, hk, hsil, hb⟩ := h
  ⟨h, k, t, x, hs, hk,
    hsil.mono fun _ hy => ⟨loopAtR_of_loopAt (by simpa using hy.1), progAt_rd_false hy.2⟩,
    fun hb' => hb hb'.to_transitive⟩

/-- **The frame-blind violation over-approximates the loop violation.** -/
theorem LoopMPViol.mpViolation (h : LoopMPViol cfg m o rd x₀) :
    (SemM.machineStep (sem cfg m) o).ReachesSilentDiv x₀ :=
  let ⟨_, _, t, x, hs, _, hsil, _⟩ := h
  ⟨t, x, hs, hsil.silentAbove.silentForever⟩

/-- **In an activation that owes progress, a loop violation is the function's**: the loop's
obligation is contained in the attribute's, so the metadata adds UB only in functions that do not
owe progress. -/
theorem loopMPViol_imp_mpViol_of_owes
    (hmp : ∀ h k x, loopAtR rd m h k x = true → mpAt m k x = true)
    (h : LoopMPViol cfg m o rd x₀) : MPViol cfg m o rd x₀ :=
  let ⟨h, k, t, x, hs, hk, hsil, hb⟩ := h
  ⟨k, t, x, hs, hk, hmp h k x hsil.here.1,
    ⟨hsil.silentAbove, fun t y hy => by simp [(hsil.2 t y hy).2]⟩, hb⟩

/-- No reachable live activation is in a loop that owes progress, no loop violation. -/
theorem noLoopMPViol_of_not_loop
    (h : ∀ hd t x k, (SemM.machineStep (sem cfg m) o).Star x₀ t x → k ≤ cfgDepth x →
      loopAtR rd m hd k x = false) :
    ¬ LoopMPViol cfg m o rd x₀ := fun ⟨hd, k, t, x, hs, hk, hsil, _⟩ => by
  have hx : loopAtR rd m hd k x = true := hsil.here.1
  rw [h hd t x k hs hk] at hx; cases hx

/-- **No loop owes progress** (no flagged back edge, `Module.owesLoopProgress`), no loop
violation. -/
theorem noLoopMPViol_of_noLoops (hm : m.owesLoopProgress = false) :
    ¬ LoopMPViol cfg m o rd x₀ :=
  noLoopMPViol_of_not_loop fun hd _ x k _ _ => loopAtR_eq_false hm hd k x

/-- A halting run has no loop violation. -/
theorem noLoopMPViol_of_halts {t : List Event} {r : MEnd}
    (hh : (SemM.machineStep (sem cfg m) o).Halts x₀ t r) : ¬ LoopMPViol cfg m o rd x₀ :=
  fun ⟨_, _, _, _, hs, _, hsil, _⟩ => by
    obtain ⟨u, hu⟩ := TStep.Halts.of_star hs hh
    exact hsil.silentAbove.divAbove.not_halts hu

/-- **Two step sequences that agree** on a closed set of states (`TStep.AgreeOn`, as a budgeted
machine and the unbounded one) have the same loop violations from a state of the set. -/
theorem LoopMPViol.of_agreeOn {cfg₂ : SemCfg} {P : MCfg → Prop}
    (hag : TStep.AgreeOn (SemM.machineStep (sem cfg m) o) (SemM.machineStep (sem cfg₂ m) o) P)
    (h : LoopMPViol cfg m o rd x₀) (hx : P x₀) : LoopMPViol cfg₂ m o rd x₀ := by
  obtain ⟨hd, k, t, x, hs, hk, hsil, hb⟩ := h
  obtain ⟨hs', hxP⟩ := hag.star hs hx
  exact ⟨hd, k, t, x, hs', hk, hsil.of_agreeOn hag hxP, fun hb' => hb (hag.symm.excused hb' hxP)⟩

/-! ### The carve-out's readings: UB where they agree, no claim where they differ -/

/-- **The violation LLVM's inference adds is one the literal reading finds**: its activation owes
progress and is not excused by its direct callee. -/
theorem MPInfViol.mpViol (h : MPInfViol cfg m o x₀) : MPViol cfg m o .direct x₀ := by
  obtain ⟨k, t, x, hs, hk, ⟨hmp, -⟩, hq, hex⟩ := h
  exact ⟨k, t, x, hs, hk, hmp, hq.anti fun _ hp => progAt_transitive hp, hex⟩

/-- No definition LLVM marks `willreturn` (`Module.wrInferred`), no such violation. -/
theorem noMPInfViol_of_not_inferred (h : ∀ f, m.wrInferred f = false) : ¬ MPInfViol cfg m o x₀ := by
  rintro ⟨k, t, x, -, -, ⟨-, hinf⟩, -⟩
  obtain ⟨sh, σ⟩ := x
  have hfr : ∀ fr : CallFrame, frameInf m fr = false := fun
    | .fn f => h f.fn
    | .env _ => rfl
  have hst : ∀ st : List CallFrame, wrInfAt.stackInf m k st = false := by
    intro st
    unfold wrInfAt.stackInf
    split
    · split
      · exact hfr _
      · rfl
    · rfl
  cases sh with
  | call c st =>
    simp only [wrInfAt] at hinf
    split at hinf
    · split at hinf
      · rw [h] at hinf; cases hinf
      · cases hinf
    · rw [hst] at hinf; cases hinf
  | exec fr st =>
    simp only [wrInfAt] at hinf
    split at hinf
    · rw [hfr] at hinf; cases hinf
    · rw [hst] at hinf; cases hinf
  | ret r st =>
    simp only [wrInfAt] at hinf
    rw [hst] at hinf; cases hinf

/-- UB under the transitive reading is UB under any reading. -/
theorem HasUB.ofTransitive (h : HasUB cfg m o .transitive x₀) : HasUB cfg m o rd x₀ := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h.ofTransitive)
  · exact .inr (.inr (.inl h.ofTransitive))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- **The literal reading's UB is LangRef's UB or an undecided run**: a run has UB under the
literal reading exactly when it has UB under the transitive one, where both readings agree, or
the two readings disagree on it (`MPUndecided`). -/
theorem hasUB_literal_iff :
    HasUB cfg m o .direct x₀ ↔ HasUB cfg m o .transitive x₀ ∨ MPUndecided cfg m o x₀ := by
  constructor
  · intro h
    by_cases ht : HasUB cfg m o .transitive x₀
    · exact .inl ht
    · exact .inr ⟨h, ht⟩
  · rintro (h | ⟨h, _⟩)
    · exact h.ofTransitive
    · exact h

/-- **An undecided run is a `mustprogress` disagreement**: a function's or a loop's violation
under the literal reading, and no immediate UB, no `willreturn` violation, no transitive
`mustprogress` violation, which both readings would share, and no literal violation of an
activation LLVM marks `willreturn` (`MPInfViol`). -/
theorem MPUndecided.mustprogress (h : MPUndecided cfg m o x₀) :
    (MPViol cfg m o .direct x₀ ∨ LoopMPViol cfg m o .direct x₀) ∧
      ¬ (∃ t why s, (SemM.machineStep (sem cfg m) o).Halts x₀ t (.error (.ub why), s)) ∧
      ¬ WillRetViol cfg m o x₀ ∧
      ¬ (MPViol cfg m o .transitive x₀ ∨ LoopMPViol cfg m o .transitive x₀) ∧
      ¬ MPInfViol cfg m o x₀ := by
  obtain ⟨hl, ht⟩ := h
  refine ⟨?_, fun hu => ht (.inl hu), fun hw => ht (.inr (.inr (.inr (.inl hw)))),
    fun hv => hv.elim (fun h => ht (.inr (.inl h))) (fun h => ht (.inr (.inr (.inl h)))),
    fun hi => ht (.inr (.inr (.inr (.inr hi))))⟩
  rcases hl with hu | hv | hv | hw | hi
  · exact (ht (.inl hu)).elim
  · exact .inl hv
  · exact .inr hv
  · exact (ht (.inr (.inr (.inr (.inl hw))))).elim
  · exact (ht (.inr (.inr (.inr (.inr hi))))).elim

end

/-! ## The UB reading: a violating run keeps the events before its silent suffix -/

section Adequacy

section
variable {w : Who}

/-- **A violating run is UB after the events before its silent suffix**: if the run reaches,
with events `t`, a state from which an activation runs silently forever above its depth, the
machine's value is a divergence with trace exactly `t` (docs: readings of LangRef, "UB after the
events before a silent suffix"). -/
theorem mpViol_run {t : List Event} {x : MCfg} {k : Nat}
    (hstar : (SemM.machineStep (sem cfg m) o).Star x₀ t x)
    (hsil : (SemM.machineStep (sem cfg m) o).SilentAbove cfgDepth k x) :
    (runM (sem cfg m) x₀.1).run o x₀.2 = .div (Str.ofList t) := by
  rw [llvm_runM_run_eq]; exact TStep.run_eq_of_silentAbove hstar hsil

/-- A violation makes the run diverge with a finite trace. -/
theorem MPViol.run_div (h : MPViol cfg m o rd x₀) :
    ∃ t, (runM (sem cfg m) x₀.1).run o x₀.2 = .div (Str.ofList t) := by
  rw [llvm_runM_run_eq]; exact TStep.ActSilentDiv.run_div h.actSilentDiv

/-- A loop violation makes the run diverge with a finite trace. -/
theorem LoopMPViol.run_div (h : LoopMPViol cfg m o rd x₀) :
    ∃ t, (runM (sem cfg m) x₀.1).run o x₀.2 = .div (Str.ofList t) := by
  rw [llvm_runM_run_eq]; exact TStep.run_div_of_reachesSilentDiv _ h.mpViolation

/-- **The progress route** (docs: termination and progress, "Proving progress through wp"): a `wp`
on the big step with divergence postcondition `DivPost.eventful` ("a diverging run has an infinite
trace") rules the violation out. It accepts servers that never return but keep emitting. -/
theorem noMPViol_of_wp_progress {c : CallTarget} {s₀ : St}
    (h : wp (callBig (sem cfg m) c) (fun _ _ _ _ => True) ((fun _ _ _ => True), DivPost.eventful)
      o s₀ []) : ¬ MPViol cfg m o rd (.call c [], s₀) := fun hv =>
  (llvm_callBig_noMP_iff_wp cfg m o c s₀).mpr h hv.mpViolation

/-- Total correctness rules the violation out. -/
theorem noMPViol_of_wp_total {c : CallTarget} {s₀ : St} {Q : Ret → SemM.Assn St Event}
    {EU : Outcome → St → List Event → Prop}
    (h : wp (callBig (sem cfg m) c) Q (EU, DivPost.total) o s₀ []) :
    ¬ MPViol cfg m o rd (.call c [], s₀) := fun hv => by
  refine absurd hv.mpViolation ?_
  rw [SemM.machineStep_at]
  refine SemT.callBig_not_reachesSilentDiv_of_total ((sem_total cfg m).at o) c s₀
    (Q := fun r => Q r o) (EU := EU) ?_
  rw [← callBig_run_reader]; exact h

/-- **The progress route rules the loop violation out** too: a loop violation is a silent
divergence. -/
theorem noLoopMPViol_of_wp_progress {c : CallTarget} {s₀ : St}
    (h : wp (callBig (sem cfg m) c) (fun _ _ _ _ => True) ((fun _ _ _ => True), DivPost.eventful)
      o s₀ []) : ¬ LoopMPViol cfg m o rd (.call c [], s₀) := fun hv =>
  (llvm_callBig_noMP_iff_wp cfg m o c s₀).mpr h hv.mpViolation

/-- Total correctness rules the loop violation out. -/
theorem noLoopMPViol_of_wp_total {c : CallTarget} {s₀ : St} {Q : Ret → SemM.Assn St Event}
    {EU : Outcome → St → List Event → Prop}
    (h : wp (callBig (sem cfg m) c) Q (EU, DivPost.total) o s₀ []) :
    ¬ LoopMPViol cfg m o rd (.call c [], s₀) := fun hv => by
  refine absurd hv.mpViolation ?_
  rw [SemM.machineStep_at]
  refine SemT.callBig_not_reachesSilentDiv_of_total ((sem_total cfg m).at o) c s₀
    (Q := fun r => Q r o) (EU := EU) ?_
  rw [← callBig_run_reader]; exact h

/-- Two halting runs of the same step sequence end with the same result. -/
theorem halts_unique {x : MCfg} {t t' : List Event} {r r' : MEnd}
    (h : (SemM.machineStep (sem cfg m) o).Halts x t r) (h' : (SemM.machineStep (sem cfg m) o).Halts x t' r') :
    r = r' := TStep.halts_unique _ h h'

/-- **A total-correctness `wp` on the big step** makes the run halt, with an outcome satisfying
the outcome postcondition (`SemT.callBig_halts_of_wp_total`). -/
theorem halts_of_wp_total {c : CallTarget} {s₀ : St} {EU : Outcome → St → List Event → Prop}
    (h : wp (callBig (sem cfg m) c) (fun _ _ _ _ => True) (EU, DivPost.total) o s₀ []) :
    ∃ t r, (SemM.machineStep (sem cfg m) o).Halts (.call c [], s₀) t r ∧
      ∀ e s, r = (.error e, s) → EU e s t := by
  rw [SemM.machineStep_at]
  refine SemT.callBig_halts_of_wp_total ((sem_total cfg m).at o) ?_
  rw [← callBig_run_reader]; exact h

/-- **A safe run is safe for `SafeCallAt`** (`SafeRun`, `FVM/Core/Effects/SafeRun.lean`): a safe
run of the LLVM machine with no loop violation, whose bad outcomes are `Outcome.isBad` (`ub` among
them), whose activations owe progress and `willreturn` by their attributes (`mpAt`, `wrAt`), where
`exit` and the traps leave (`MEnd.Leaves`), where the steps without an event that count as
progress are `progAt`'s at the literal reading, and where no loop that owes progress spins
silently (`LoopMPViol`, LLVM's own). The converse holds too (`safeCallAt_iff`). -/
theorem safeCallAt_of_safeRun {c : CallTarget} {s₀ : St}
    (h : SafeRun (sem cfg m) (·.isBad = true) (mpAt m) (wrAt m) MEnd.Leaves (.call c [], s₀)
        (progAt .direct m · = true) ∧
      ∀ o, ¬ LoopMPViol cfg m o .direct (.call c [], s₀)) :
    SafeCallAt cfg m c s₀ := by
  obtain ⟨hs, hl⟩ := h
  intro o
  obtain ⟨hb, hv, hw⟩ := hs o
  refine ⟨?_, hb⟩
  rintro (⟨t, why, s, hh⟩ | h | h | h | h)
  · exact hb ⟨t, _, s, hh, rfl⟩
  · exact hv (TStep.actQuietDivIn_top_iff.mpr h)
  · exact hl o h
  · exact hw h
  · exact hv (TStep.actQuietDivIn_top_iff.mpr h.mpViol)

/-- **`SafeCallAt` is a safe run with no loop violation** (docs: termination and progress, "The
safety claims"): the generic safety statement (`SafeRun`) at the LLVM instance, its progress steps
without an event `progAt`'s at the literal reading, together with LLVM's own loop violation
(`LoopMPViol`), which `SafeRun` does not read. -/
theorem safeCallAt_iff {c : CallTarget} {s₀ : St} :
    SafeCallAt cfg m c s₀ ↔
      SafeRun (sem cfg m) (·.isBad = true) (mpAt m) (wrAt m) MEnd.Leaves (.call c [], s₀)
          (progAt .direct m · = true) ∧
        ∀ o, ¬ LoopMPViol cfg m o .direct (.call c [], s₀) := by
  refine ⟨fun h => ⟨fun o => ?_, fun o hl => (h o).1 (.inr (.inr (.inl hl)))⟩,
    safeCallAt_of_safeRun⟩
  obtain ⟨hu, hb⟩ := h o
  exact ⟨hb, fun hv => hu (.inr (.inl (TStep.actQuietDivIn_top_iff.mp hv))), fun hw => hu (.inr (.inr (.inr (.inl hw))))⟩

/-- **A safe run that counts no step without an event as progress** (`SafeRun`'s default) is safe
for `SafeCallAt`: it refutes every spin `safeCallAt_of_safeRun`'s does, and more, such as a spin
on an ordered atomic load (`SafeRun.mono_prog`). -/
theorem safeCallAt_of_safeRun_bot {c : CallTarget} {s₀ : St}
    (h : SafeRun (sem cfg m) (·.isBad = true) (mpAt m) (wrAt m) MEnd.Leaves (.call c [], s₀) ∧
      ∀ o, ¬ LoopMPViol cfg m o .direct (.call c [], s₀)) :
    SafeCallAt cfg m c s₀ :=
  safeCallAt_of_safeRun ⟨h.1.mono_prog fun _ h => h.elim, h.2⟩

/-- **`SafeCallAt` in the exact reading** (docs: readings of LangRef, "The two readings of the
mustprogress carve-out"): at every oracle the run has no UB where the carve-out's readings agree
(`HasUB` at `.transitive`), is not a run the carve-out's text leaves undecided (`MPUndecided`, no
claim), and never ends with a bad outcome. The literal reading in `SafeCallAt` makes no claim about
either of the first two. -/
theorem safeCallAt_iff_exact {c : CallTarget} {s₀ : St} :
    SafeCallAt cfg m c s₀ ↔ ∀ o, ¬ HasUB cfg m o .transitive (.call c [], s₀) ∧
      ¬ MPUndecided cfg m o (.call c [], s₀) ∧ ¬ HaltsBad cfg m o (.call c [], s₀) := by
  constructor
  · intro h o
    obtain ⟨hu, hb⟩ := h o
    exact ⟨fun h' => hu (hasUB_literal_iff.mpr (.inl h')),
      fun h' => hu (hasUB_literal_iff.mpr (.inr h')), hb⟩
  · intro h o
    obtain ⟨ht, hd, hb⟩ := h o
    exact ⟨fun h' => (hasUB_literal_iff.mp h').elim ht hd, hb⟩

/-- **Safety from one total-correctness `wp`**: at every oracle, the big step terminates, never
with a bad outcome (`ub`, `unsupported`, `illFormed`: `Outcome.isBad`) and never with `exit` or a
trap (`Outcome.leaves`), so no activation fails to return (`SafeRun.of_wp_total`). -/
theorem safeCallAt_of_wp_total {c : CallTarget} {s₀ : St}
    (h : ∀ o, wp (callBig (sem cfg m) c) (fun _ _ _ _ => True)
      ((fun e _ _ => e.isBad = false ∧ e.leaves = false), DivPost.total) o s₀ []) :
    SafeCallAt cfg m c s₀ :=
  safeCallAt_of_safeRun ⟨SafeRun.of_wp_total (sem_total cfg m)
    (fun _ _ _ he => ⟨by simp [he.1], by simp [MEnd.Leaves, he.2]⟩) (fun _ _ => id) h,
    fun o => noLoopMPViol_of_wp_total (h o)⟩

/-- **Safety from one `wp`** (the frame-blind progress route): at every oracle, the big step never
ends with a bad outcome (`ub`, `unsupported`, `illFormed`: `Outcome.isBad`) and never diverges with
a finite trace. The `willreturn` obligation is separate (`hwr`; `noWillRetViol_of_not_wr`): a
progress `wp` accepts runs that never return (`SafeRun.of_wp`). -/
theorem safeCallAt_of_wp {c : CallTarget} {s₀ : St}
    (h : ∀ o, wp (callBig (sem cfg m) c) (fun _ _ _ _ => True)
      ((fun e _ _ => e.isBad = false), DivPost.eventful) o s₀ [])
    (hwr : ∀ o, ¬ WillRetViol cfg m o (.call c [], s₀)) :
    SafeCallAt cfg m c s₀ := by
  refine safeCallAt_of_safeRun ⟨SafeRun.of_wp (sem_total cfg m) (fun _ _ _ he => by simp [he]) h hwr,
    fun o hl => ?_⟩
  have hw := h o
  rw [SemM.wp_eq, ← Module.call, llvm_callBig_run_eq] at hw
  obtain ⟨t, ht⟩ := TStep.run_div_of_reachesSilentDiv _ hl.mpViolation
  rw [ht] at hw
  exact DivPost.not_eventful_ofList t (by simpa [Str.prepend] using hw)

end

end Adequacy

end LLVM2Lean.IR
