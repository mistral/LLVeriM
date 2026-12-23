import LLVM2Lean.IR.Concurrency.ThreadLib
import FVM.Libraries.Concurrency.Pool.Single
import FVM.Libraries.Concurrency.Pool.PostUB
import FVM.Libraries.Concurrency.Pool.Machine
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Run.Ids

/-!
# LLVM threads: the LLVM machine as a pool program

(docs: threads and GPU launches, "The machine as a pool program"; threads and GPU launches, "The
thread library")

A multithreaded LLVM program runs in the pool of `FVM/Libraries/Concurrency/Pool`, under sequential
consistency: the pool interleaves the threads' steps over one shared heap. One pool step of a
thread is **one step of the LLVM machine** (`mstep (sem cfg m)`; docs: semantics, "The
explicit-stack machine") for that thread, or one step of a thread-library call the pool implements.

**The three modules.** The thread library, its calls and blocking primitives, and the control a
thread holds around them (`TCtlG`) are `IR/Concurrency/ThreadLib.lean`; the thread step and the
pool program (`tstepT`, `sstep`, `tprogG`, `tprog`) are this module; the step over the registry of
live rooted activations (`tstepR`, `tprogR`) is `IR/Concurrency/ThreadReg.lean`.

**What a thread holds, and what is shared.** The language state is `St`; the pool shares its
memory component through `heapL` (`IR/Spec/MemModel/Split.lean`) and keeps the rest per thread:

* shared, in the heap: the blocks and their contents, so the globals, the heap allocations and
  every stack block (another thread may reach one through an escaped pointer, docs: what LLVM2Lean
  takes from FVM, "A stack per thread beside the shared part");
* the thread's own: its stack (`stackL`: frames, `used`, `peak`, `copies`; one stack budget per
  thread), its
  control (the machine's call stack, `TCtl`), its oracle counters (`St.ticks`: each thread reads
  its own oracle, `POrc.thr i`), its active functions and their limits (`active`, `acts`), and the
  C++ runtime's caught exceptions (`eh`; the ABI's `__cxa_eh_globals` is per thread);
* copied at the spawn (`St.child`), each thread then holding its own copy:
  * the address table (`addrs`, fixed by `initModule` before any thread exists, and only read
    afterwards), so the copies are the one table;
  * the exit handlers (`atexit`): C17 keeps one list per process. The main thread's copy is the
    process's: a step of another thread that registers a handler or begins exit processing
    (`exit`, or the environment's exit) is `unsupported` (`tstepT`), so no other copy changes or
    runs;
  * the environment's state (`envHeld`, the pointers the environment may hold): over the
    registry (`tprogR`, `IR/Concurrency/ThreadReg.lean`) one set for the process, which each step reads and writes back
    (`StG.regEnter`, `StG.regLeave`); in `tprog` the copies diverge, a loss, listed below;
* the activation ids (`nextAct`, the id of the next activation that makes roots) are per thread,
  in disjoint spaces (`threadActBase`, `threadActStride`: the ids of the thread whose id has the
  code `n` (`Tid.enc`, injective) are `2^(n+1)·(2c+1)`),
  so a root names one activation of one thread. Over the registry, another thread's live
  activation is live (`HeapReg.liveActs`), so a pointer that carries its root is judged by its
  limits as that thread's own would be; once it has ended, its root is a root of an ended
  activation: harmless, or revoked if its `captures` withdrew a right (an access through the
  argument after the call ended, UB, `LangRef c46feed:3908-3918`). In `tprog` every other thread's
  activation counts as ended, live or not. No thread's id is `1`, and every thread has `tagged` set
  (`StG.enterThread`): both mean "no root was made yet" to the sequential fast paths
  (`St.accessFree`, `St.noteHeld`), which another thread's roots make wrong.

**Modules that never spawn.** All of the above is for a module that declares `pthread_create`
(`Module.spawns`), the only way to a second thread. A module that does not, whatever else of the
thread library it declares (a C++ program's guards of function-local statics, a mutex), runs one
thread with the sequential step `sstep`: the LLVM machine's step (`sstep_mach`), with its own
activation ids, `tagged` flag and end, but at a thread-library call, which runs as in the pool on
the main thread (`oneThreadNext`: a block waits on the heap, `TCtlG.wait`, for good unless its condition
already holds). Its pool program is that sequential loop (`tprog_seq`), so its pool run is the
loop's run (`runThreads_seq`, `IR/Concurrency/ThreadSingle.lean`), and in a module that declares
no thread-library function the loop is the machine (`runThreads_single`).

**Granularity and the atomicity obligation** (docs: threads and GPU launches, "One instruction per
pool step"). A machine step executes one instruction, one terminator, one call or one return (docs:
semantics, "The explicit-stack machine"), so a `load`, a `store`, a `cmpxchg` and an `atomicrmw` are
each one shared access in one pool step. The steps that make several shared accesses, and lose the
interleavings between them:

* a built-in library call (`memcpy`, `memmove`, `memset`, `printf`, `puts`, `strlen`, `realloc`)
  and an LLVM memory intrinsic run whole in one step: a racing access cannot observe a torn copy;
* an environment frame's step (an external call) escapes and havocs memory in one step;
* entering a function copies its `byval` arguments, and leaving it ends every block of its frame
  (dead, not freed) in one step;
* `pthread_exit` frees every block of every frame of the thread in one step (`freeThreadStack`);
* `initModule` runs in the main thread's first step, before any other thread exists, so nothing
  is lost there.

A program whose threads race only through such steps has fewer interleavings here than on a real
machine; a program free of data races has the same behaviours (a race-free access is ordered by
synchronisation with every conflicting one, so no other thread's access falls between).

**The end of the process.** When the main thread's entry function returns, the start frame runs
the exit handlers (`exitStep`), and then the process ends, the other threads with it
(C17 5.1.2.2.3, 7.22.4.4). The pool keeps running after a thread finishes, so in a module that
spawns the main thread's last step ends in the outcome `exit c`, `c` the entry function's result
(`threadEnd`): a thread's error is the pool's last move, the other threads frozen where they are
(docs: threads and GPU launches, "A thread's error ends the run"). `exit(c)` already ends in that
outcome, from the main thread. The outcome is not UB (`MemInst.kind`, `tprog`), so it ends the run
under both post-UB rules: arbitrary continuation (`PostUB.arb`) continues only UB, never `main` past
its return (`PostUB.FaultRun.arb_end`). In a module that does not spawn, the main thread is the only
one and finishes as the sequential run does (`sstep`).

**Losses** (docs: threads and GPU launches, "What cross-thread checks miss"): the multi-access steps
above. In `tprog`, without the registry: the environment's held pointers are per thread, so an
environment step of one thread does not see the parameter roots another thread's pointers carry, an
activation's `noalias`, `nofreeobj` and parameter `nofree` limits and its function's `nofree` are
checked on its own thread's accesses and frees only (another thread's free through synchronisation
is judged by no step; LLVM's safety judgement, over the guessing heap, judges such parameters on the
graph of the run, `NoXViol`, `Bind/XThread.lean`, and the function's `nofree` too, `llvmNofreeOk`),
the escape stops at a stored copy that carries another thread's live `captures(none)` root, which
counts as ended there (`StG.liveModAct`, `Ptr.revokedFor`), so a block only such a copy leads to
stays out of the environment's reach (over the registry the root is live and the escape follows it),
and the whole
memory does not know its blocks are shared, so `memory(...)`'s exemption counts another thread's
`alloca` made during the call as the activation's own (defined there, `unsupported` over the heaps
that know the threads share the blocks, `StG.exemptUnknown`,
`LLVM2Lean/Tests/IR/Concurrency/Registry/OwnAlloca.lean`).
Over the registry (`tprogR`), whose clocks bound a call in happens-before from the run's first
spawn (`Reg.hb`, `IR/Concurrency/Registry.lean`): an environment step's synchronisation is not seen
(a verdict it could change is `unsupported`: `Reg.envSyncs`, `RegEntry.enter`, `RegEntry.exitWhy`,
`Reg.goneAccess`), nor its reads, which a later entry's exact
`noalias` shadow does not get (an environment read before the entry, unordered with it, of a byte
the call modifies through the parameter is not caught); the
limits on the function's own accesses (`readonly`, `writeonly`, `memory(...)`, `initializes`,
`nosync`) stay per thread, as LangRef words them; a launched GPU thread (`IR/Concurrency/Launch.lean`)
steps by `tstepT` without the registry. The armed foreign read, a read of a global's byte that the
reader's activation of a function wrote first and another thread then wrote inside an activation of
the same function (`Reg.armedForeign`, `unsupported`: GlobalOpt may make the global a local of the
function; docs: threads and GPU launches, "A global read across overlapping activations"), is
judged over the registry only, and on the module's accesses: the environment's writes are not
noted, which a global LLVM can make a local never takes (one function accesses it, by loads and
stores only). In `tprog` it is not judged; a launch refuses at its start a module with a writable
global of space 0, the one LLVM may make a local on NVPTX (`Module.launchLocalizable`,
`IR/Gpu/Globals.lean`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels LLVM2Lean.IR.MemInst

variable {H : Type} [LShared H]

/-! ## Activation ids per thread -/

section
variable [Who]

/-- Thread `i`'s first activation id, `2^(i+1)`: thread `i`'s ids are the multiples of `2^(i+1)`
that are not multiples of `2^(i+2)`, disjoint from every other thread's, and never `1` (nor `0`,
"no root made"). -/
def threadActBase (i : Nat) : Nat := 2 ^ (i + 1)

/-- The gap between two of thread `i`'s activation ids. -/
def threadActStride (i : Nat) : Nat := 2 ^ (i + 2)

/-- Whether `n` is one of thread `i`'s activation ids. -/
def threadActOf (i n : Nat) : Bool := n % threadActStride i == threadActBase i

/-- **Thread `i`'s state as a step begins**: its next activation id in its own space (a child's, copied
from its parent, moves to its thread's first id), and `tagged` set, since a pointer it holds may
carry another thread's root. -/
def StG.enterThread {H : Type} (i : Nat) (s : StG H) : StG H :=
  { s with nextAct := if threadActOf i s.nextAct then s.nextAct else threadActBase i, tagged := true }

/-- The next activation id of thread `i` after a machine step that began at `n₀` and left the
machine's counter at `n₁`: the machine takes one id per step at most (`bindRoots`, at the entry of a
definition), as `n₀` then `n₀ + 1`; the next id of the thread's space follows it. -/
def threadActNext (i n₀ n₁ : Nat) : MG H Nat :=
  if n₁ = n₀ then pure n₀
  else if n₁ = n₀ + 1 then pure (n₀ + threadActStride i)
  else unsupported "a step that roots several activations"

end

theorem threadActOf_base (i : Nat) : threadActOf i (threadActBase i) = true := by
  have : threadActBase i < threadActStride i := by
    simp only [threadActBase, threadActStride]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  simp [threadActOf, Nat.mod_eq_of_lt this]

theorem threadActOf_next {i n : Nat} (h : threadActOf i n = true) :
    threadActOf i (n + threadActStride i) = true := by
  simpa [threadActOf] using h

/-- **The threads' id spaces are disjoint.** -/
theorem threadActOf_disjoint {i j n : Nat} (hi : threadActOf i n = true)
    (hj : threadActOf j n = true) : i = j := by
  simp only [threadActOf, threadActBase, threadActStride, beq_iff_eq] at hi hj
  -- an id of the larger thread is `0` modulo the smaller thread's stride
  have key : ∀ {a b : Nat}, a < b → n % 2 ^ (b + 2) = 2 ^ (b + 1) → n % 2 ^ (a + 2) ≠ 2 ^ (a + 1) := by
    intro a b hab hb ha
    have h1 := (Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (show a + 2 ≤ b + 2 by omega))).symm
    rw [hb, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show a + 2 ≤ b + 1 by omega)), ha] at h1
    exact Nat.ne_of_gt (Nat.two_pow_pos _) h1
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd hi (key h hj)
  · exact h
  · exact absurd hj (key h hi)

/-! ## The thread step -/

section
variable [Who]

/-- The exit status of the main thread's result: an integer, truncated or extended to 32 bits as
the C runtime passes `main`'s `int` to `exit`. -/
def mainStatus : Val → MG H (BitVec 32)
  | .int _ (.val x) => pure (x.setWidth 32)
  | .int _ .poison => unsupported "the entry function returned poison: the exit status is unknown"
  | _ => unsupported "the entry function's result is not an integer"

/-- How thread `i`'s machine ends with `r`, in a module that spawns (`Module.spawns`): the main
thread ends the process with its result as the exit status (`Outcome.exit`, which stops
the pool); another thread finishes with its result, its own `errno` block released (`errnoEnd`);
an exception that leaves a thread's entry is `trap` (the C++ runtime calls `std::terminate`). -/
def threadEnd (t : Tid) (r : Ret) : MG H (Next (StG H) (LShared.Sh H) (TCtlG H) Ret) :=
  match r with
  | .unwind _ => throw .trap
  | .ret v => if t = .root then do throw (.exit (← mainStatus v)) else do errnoEnd; pure (.done r)

/-- **A thread's first step.** The main thread's: the setup (module initialisation, the entry
call), then the entry call above the start frame (`rootStack`), as `IR.run` and `Exec.run` do.
A spawned thread's, in a module with an `errno` object (`threadCall`): its own object (C17 7.5p2,
one per thread), then its start routine's call, which the setup gives, on an empty stack. The block
is allocated before the setup and written after it (`errnoNew`, `errnoInit`), so that the step
reads, then writes (`IR/Concurrency/Bind/LogShape.lean`). -/
def initStep (setup : MG H CallTarget) : MG H (TCtlG H) := do
  if ‹Who›.tid = .root then return .mach (.call (← setup) rootStack)
  else
    let p ← errnoNew
    let ct ← setup
    errnoInit p
    return .mach (.call ct [])

/-- **The initial thread's set-up step**: the set-up's computation, then its call target above the
start frame. Proofs about the set-up read it here rather than unfolding `initStep`. -/
theorem initStep_eq (setup : MG H CallTarget) (h : ‹Who›.tid = .root) :
    initStep setup = (setup >>= fun ct => pure (.mach (.call ct rootStack))) := by
  unfold initStep; split
  · rfl
  · contradiction

/-- **A spawned thread's set-up step**: its own `errno` block allocated (`errnoNew`), the set-up's
computation, the block written (`errnoInit`), then the start routine's call on an empty stack. -/
theorem initStep_eq_child (setup : MG H CallTarget) (h : ‹Who›.tid ≠ .root) :
    initStep setup = (do
      let p ← errnoNew
      let ct ← setup
      errnoInit p
      pure (.mach (.call ct []))) := by
  unfold initStep; split
  · contradiction
  · rfl

/-- The setup of a call of `f` with `args`: initialise the module, as `IR.run` does, as the main
thread (`Who.main`), whose setup it is. -/
def entrySetup (m : Module) (f : FnId) (args : List Val) : MG H CallTarget :=
  haveI : Who := Who.main
  do
    initModule m
    return { code := .fn f, args }

/-- A pool request of the only thread of a module that does not spawn, as a step of the sequential
loop (`sstep`): going on and finishing are the loop's; a block on the heap is the wait
`TCtlG.wait`; a join can only name the thread itself or a thread that does not exist, the pool's
join fault, here UB as an outcome (an over-approximation of POSIX's UB, as the fault is); a spawn
cannot be requested (`threadCallAt?` never answers `pthread_create` in such a module). -/
def oneThreadNext : Next (StG H) (LShared.Sh H) (TCtlG H) Ret → MG H (TCtlG H ⊕ Ret)
  | .cont c => pure (.inl c)
  | .done r => pure (.inr r)
  | .block (.cond p k) => pure (.inl (.wait p k))
  | .block (.join t _) =>
    ub s!"pthread_join: thread {t} is the calling thread or does not exist (the module never spawns)"
  | .spawn .. => throwIllFormed "a spawn in a module that does not declare pthread_create"
  | .block (.bar _) => throwIllFormed "a barrier request in a module that does not spawn"
  | .block (.detach _ _) => throwIllFormed "a detach request in a module that does not spawn"

/-- **The sequential step** on the thread control: the only thread of a module that does not spawn
(`Module.spawns`). It is the LLVM machine's step (`sstep_mach`), but at a thread-library call,
which runs as the main thread's would (`threadCall` and the steps after it, the root id) with its
pool request read by `oneThreadNext`; a wait goes on once its condition holds of the heap. In a
module that declares no thread-library function no call is one (`threadCallAt?_eq_none`), so the
step is the machine's everywhere. Unlike the pool's thread step (`tstepT`), the machine's state is
untouched: the activation ids and the `tagged` flag are the sequential ones (no other thread makes
roots), and the end of the entry function is the machine's end, not the process's exit. -/
def sstep (cfg : SemCfg) (m : Module) : TCtlG H → MG H (TCtlG H ⊕ Ret)
  | .init setup => Sum.inl <$> initStep setup
  | .mach s =>
    match threadCallAt? m s with
    | some (f, dc, e, st) => threadCall m .root f dc e st >>= oneThreadNext
    | none => Sum.map .mach id <$> mstep (sem cfg m) s
  | .answer a e st => answerStep m a e st >>= oneThreadNext
  | .sync s e st => syncStep m .root e st s >>= oneThreadNext
  | .wait p k => do return if p (shLens.get (← get)) then .inl k else .inl (.wait p k)

end

/-- **Away from the thread library, the sequential step is the machine's.** -/
theorem sstep_mach {w : Who} (cfg : SemCfg) (m : Module) {s : MState CallTarget CallFrame Ret}
    (h : threadCallAt? m s = none) :
    sstep (H := H) cfg m (.mach s) = Sum.map .mach id <$> mstep (sem cfg m) s := by
  simp only [sstep, h]

/-- **The refusal of a `tail` call of a declaration over the guessing heap**, in a module that spawns
(`tailDeclHides`, `tailDeclNote`). The call hides the caller's frame for its whole span (`fnStep`'s `hideFrame`, revealed by `fnResume`),
and other threads run during it. A store there is UB (the frame "is torn down before the callee
runs", LangRef c46feed:14193-14194; c46feed:3830-3832), and so is a load from an `alloca` LLVM reads
the call as not accessing (`Mem.tailAllocaMsg`, `BasicAliasAnalysis.cpp:943-947` at
`llvmorg-23.1.6`: `dse` deletes the caller's store that another thread reads,
`corpus/llvm-readings/c98-tail-decl-thread.ll`). The whole memory judges these accesses. The
guessing heap logs a hide only when a callee's frame is pushed (`gHide`, `gPush`), and a
declaration pushes none, so it would answer them defined. Over a heap without the whole memory
(`LHeap.wholeMem H = none`, the guessing heap alone, `wholeMem_gmem`), the step that starts the call
therefore notes this reason (`tailDeclNote`), which the thread step raises at its end
(`raiseDeferred`, in `tstep` and `rstep`), before another thread can run, as `printf` refuses off
the whole memory. The whole memory (`Mem`, and the heaps that hold it: the logging, partitioned
and registry heaps) judges the hidden frame itself, so its runs note nothing. A launched GPU
thread's step (`kstep`) notes it over its regioned heap, which holds no whole memory, but nothing
on that path raises a noted reason. The exact form, which logs each step's hides at its end, is an
open item. -/
def tailDeclWhy : String :=
  "a tail call of a declaration while another thread may run, from a frame with stack objects: \
    another thread's access to the frame the call hides is not judged over the guessing heap"

/-- **Whether a call of declaration `d` (call-site attributes `site`) of module `m` can start a
thread before it returns**: `pthread_create`, the only call that starts one (`Module.spawns`);
`exit`, whose exit processing calls the module's handlers; an environment frame that may call the
module back (`nocallback` neither declared nor at the call site); any other declaration that is
neither a thread-library function nor a built-in (a C++ runtime function, whose destructor calls
reach the module). The other thread-library functions and built-ins call no function of the
module. -/
def Module.declMayStart (m : Module) (d : DeclId) (site : FnAttrs) : Bool :=
  match m.decls[d]? with
  | none => true
  | some dc =>
    match dc.threadFn? with
    | some f => f == .create
    | none =>
      match dc.builtin? with
      | some b => b == .exit
      | none => !(dc.isEnvFrame && (dc.attrs.nocallback || site.nocallback))

/-- **Whether a machine step of thread `t` whose result is `x` starts a `tail` call of a
declaration that hides blocks while another thread may run** (`tailDeclWhy`). The step suspended
a frame with `tail` set (`fnStep`) above a declaration's call, and that frame holds a block
(`Stack.topBlks` of the thread's stack `k`: its `alloca`s, `stacksave` regions and variable
argument areas) or its function has a `byval` parameter, whose copy the call hides too
(`hideByval`). Another thread may run during the call unless `t` is the main thread, it has started
no thread (`spawned`, `StG.spawned`), and the declaration cannot start one (`Module.declMayStart`):
then nobody but the caller runs until it returns, and the caller's own accesses are judged by its
reader, as at `Mem`. A thread other than the main one always has the main thread beside it; once
the main thread has started one, it is refused even after every thread is joined (the flag stays
set). An intrinsic's `tail` call hides and reveals within its step (`beginCall`), so it never
suspends a frame. -/
def tailDeclHides (m : Module) (t : Tid) (spawned : Bool) (k : Stack) :
    MState CallTarget CallFrame Ret ⊕ Ret → Bool
  | .inl (.call tgt (.fn fr :: _)) =>
    fr.tail &&
      (match tgt.code with
        | .decl d => t != .root || spawned || m.declMayStart d tgt.site
        | _ => false) &&
      (!k.topBlks.isEmpty ||
        ((m.funcs[fr.fn]?).map fun fn => fn.paramAttrs.any (·.byval.isSome)).getD true)
  | _ => false

/-- **The thread step's pending refusal `d` after a machine step of thread `t` whose result is
`x`**, the thread's stack `k`, whether it started a thread `spawned`, over a heap that holds no whole memory when `noWhole` (`LHeap.wholeMem H = none`):
`tailDeclWhy` noted after a refusal noted before (`StG.deferNote`) when the heap holds none and the
step starts a `tail` call of a declaration that hides blocks (`tailDeclHides`), else `d`. -/
def tailDeclNote (m : Module) (noWhole : Bool) (t : Tid) (spawned : Bool) (k : Stack)
    (x : MState CallTarget CallFrame Ret ⊕ Ret) (d : Option String) : Option String :=
  if noWhole && tailDeclHides m t spawned k x then d <|> some tailDeclWhy else d

section
variable [Who]

/-- **Thread `t`'s machine step** away from the thread library: one step of the LLVM machine, and
the checks of a thread of the pool around it. A thread other than the main one may not touch the
exit handlers (registration, exit processing): `unsupported`. The thread's activation ids stay in
its own space (`threadActNext`). Over a heap without the whole memory (the guessing heap), a step
that starts a `tail` call of a declaration with blocks in the caller's frame notes `tailDeclWhy`
for the end of the thread step (`tailDeclNote`; `raiseDeferred` raises it after every UB of the
step). A step of `tstepT`, and the loop body of a
launched thread (`kstep`, `IR/Concurrency/Launch.lean`). -/
def machStep (cfg : SemCfg) (m : Module) (t : Tid) (s : MState CallTarget CallFrame Ret) :
    MG H (MState CallTarget CallFrame Ret ⊕ Ret) := do
  let s₀ ← get
  let x ← mstep (sem cfg m) s
  let s₁ ← get
  if t ≠ .root then
    unless s₁.atexit == s₀.atexit do
      unsupported "exit handlers or exit processing in a thread other than the main one"
  let n ← threadActNext t.enc s₀.nextAct s₁.nextAct
  set { s₁ with nextAct := n, deferWhy := tailDeclNote m (LHeap.wholeMem H).isNone t s₁.spawned s₁.stack x s₁.deferWhy }
  return x

/-- **Thread `i`'s step** in a module that spawns: a thread-library call becomes a pool request
(`threadCall`), an answered one finishes (`answerStep`); otherwise one machine step (`machStep`),
and the machine's end is the thread's (`threadEnd`). The thread's activation ids stay in its own
space (`StG.enterThread`, `machStep`). -/
def tstepT (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) : MG H (Next (StG H) (LShared.Sh H) (TCtlG H) Ret) := do
  modify (StG.enterThread t.enc)
  match c with
  | .init setup => .cont <$> initStep setup
  | .mach s =>
    match threadCallAt? m s with
    | some (f, dc, e, st) => threadCall m t f dc e st
    | none => do
      match ← machStep cfg m t s with
      | .inl s' => pure (.cont (.mach s'))
      | .inr r => threadEnd t r
  | .answer a e st => answerStep m a e st
  | .sync s e st => syncStep m t e st s
  | .wait p k => return .block (.cond p k)

/-- **The thread step**: `tstepT` in a module that spawns, the sequential step otherwise (the main
thread is then the only thread). In a module that spawns, the step's deferred refusal is raised at
its end (`raiseDeferred`, `StG.deferWhy`), after every UB the step decides: an access only
`memory(...)`'s exemption of allocas could allow, to another thread's stack block, which one
thread's step never notes (`StG.exemptUnknown` asks for another thread's block); over a heap
without the whole memory, a `tail` call of a declaration from a frame with stack objects while
another thread may run (`tailDeclWhy`, noted by `machStep`). -/
def tstep (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) : MG H (Next (StG H) (LShared.Sh H) (TCtlG H) Ret) :=
  if m.spawns then haveI : Who := Who.ofTid t; tstepT cfg m t c >>= raiseDeferred
  else haveI : Who := Who.main; Next.ofSum <$> sstep cfg m c

/-- **The LLVM machine as a pool program over a shared heap `H`** (`LShared`,
`IR/Concurrency/Shared.lean`): the heap's shared part shared through `shLens`, one thread step per
pool step (`tstep`), the memory events the heap logs (`LShared.ext`) as the pool's `ext`, the
outcomes classified as the memory instance classifies them (`MemInst.kind`, `Outcome.kind`).
Under arbitrary continuation (`Pool/PostUB.lean`) only a `ub` outcome, the one of kind `ub`, is
continued: the process's end (`exit`, so the main thread's return in a module that spawns,
`threadEnd`), `trap`, `oom`, `stackOverflow`, `unsupported` and `illFormed` end the run with every
thread (`PostUB.FaultRun.arb_end`), and are not reported as UB (`PostUB.Reports` counts faults of kind `ub`
only), so `arb_sound` keeps a threaded program's exits. -/
def tprogG (cfg : SemCfg) (m : Module) :
    Prog (StG H) (LShared.Sh H) Outcome Event (TCtlG H) Ret (LShared.Ev H) :=
  { L := shLens, step := tstep cfg m, ext := LShared.ext, kind := MemInst.kind }

/-- **The LLVM machine as a pool program over the whole memory**: `tprogG` at `Mem`, whose shared
part is the heap (`shLens` is `heapL` there, `shLens_mem`) and which logs no memory event
(`LShared.Ev Mem` is `Empty`). -/
abbrev tprog (cfg : SemCfg) (m : Module) : Prog St Heap Outcome Event TCtl Ret Empty :=
  tprogG (H := Mem) cfg m

end

theorem tprogG_mem_L (cfg : SemCfg) (m : Module) :
    (tprogG (H := Mem) cfg m).L = (tprog cfg m).L := rfl

theorem tprogG_mem_step (cfg : SemCfg) (m : Module) :
    (tprogG (H := Mem) cfg m).step = (tprog cfg m).step := rfl

/-- **The process's end is never continued**: under either post-UB rule, the faults a run takes and
continues are of kind `ub` (`PostUB.Reach.kind_ub`), and an exit is not (`MemInst.kind`), so neither the
main thread past its return nor a thread past a call of `exit` moves again. -/
theorem tprog_exit_not_taken {cfg : SemCfg} {m : Module} {u : PostUB} {po : POrc}
    {k₀ k : Cfg St Heap Event TCtl Ret} {L : List (Ev Event Empty)} {A : List (Tid × Fault Outcome)}
    (h : PostUB.Reach u (tprog cfg m) po k₀ L k A) (i : Tid) (c : BitVec 32) :
    (i, Fault.err (Outcome.exit c)) ∉ A := fun hx => nomatch h.kind_ub _ hx

/-- **The process's end ends the run under arbitrary continuation**, as under truncation: a run of
arbitrary continuation with an exit is a run of `PostUB.Reach .arb` followed by the move that exits, with
no event after it (`PostUB.FaultRun.arb_end`), whatever the other threads were doing. -/
theorem tprog_exit_ends {cfg : SemCfg} {m : Module} {po : POrc}
    {k₀ : Cfg St Heap Event TCtl Ret} {L : List (Ev Event Empty)} {i : Tid} {c : BitVec 32}
    (h : PostUB.FaultRun .arb (tprog cfg m) po k₀ L i (.err (.exit c))) :
    ∃ l k A l' k', PostUB.Reach .arb (tprog cfg m) po k₀ l k A ∧
      MoveFault (tprog cfg m) po k i l' (.err (.exit c)) k' ∧ L = l ++ l' :=
  h.arb_end fun h => nomatch h

section
variable [Who]

/-- The pool's start: the main thread alone, about to run `setup` (`entrySetup`, or the
interpreter's, which also allocates `argv`) from the empty memory. -/
def threadsInit (setup : M CallTarget) : Cfg St Heap Event TCtl Ret :=
  let s : St := { mem := Mem.empty }
  Cfg.init (heapL.get s) s (.init setup)

/-- **A threaded run** of `f` with `args`: the pool from `threadsInit`, scheduled and answered by
`po`. -/
def runThreads (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (po : POrc) :
    T (Ev Event Empty) (Out St Heap Outcome Event TCtl Ret) :=
  Concurrency.run (tprog cfg m) po (threadsInit (entrySetup m f args))

end

/-- **In a module that does not spawn, the pool program is the sequential one** (`Prog.ofSeq`), its
outcomes classified by `MemInst.kind`: one thread, whose every step is `sstep`, the machine's step
away from the thread library (`sstep_mach`). -/
theorem tprog_seq (cfg : SemCfg) (m : Module) (hm : m.spawns = false) :
    tprog cfg m = Prog.ofSeq heapL (haveI : Who := Who.main; sstep cfg m) MemInst.kind := by
  have : tstep (H := Mem) cfg m = fun _ c => haveI : Who := Who.main; Next.ofSum <$> sstep cfg m c := by
    funext i c; simp [tstep, hm]
  show tprogG (H := Mem) cfg m = _
  unfold tprogG Prog.ofSeq
  rw [this]
  rfl

/-! ## The Core's thread semantics of the LLVM machine

The steps above are the Core's adapter from a frame semantics to a pool program (`ThreadSem`,
`FVM/Libraries/Concurrency/Pool/Machine.lean`) at the LLVM machine `sem cfg m`, by equations: the
interception is `threadCallAt?`, a request's step is `threadCall`; in a module that spawns
(`threadSemT`) the machine's end is `threadEnd`, the step begins with `StG.enterThread` and the
machine step runs inside `threadAround` (`machStep_eq`, `tstepT_eq`); in a module that does not
(`threadSemS`) the thread semantics is plain, with the thread-library call on one thread
(`sstep_eq`). So `tstep` and `tprogG` are its step and program (`tstep_eq`, `tprogG_eq`), and the
adapter's theorems apply: a step away from the thread library is the machine step
(`ThreadSem.step_mach_plain`), and a module without the thread library runs as the machine
(`ThreadSem.run_machine`, the statement of `tprog_single_mach`). -/

section
variable [Who]

/-- A thread-library call a machine state is about to run, as `threadCallAt?` gives it: the
function, its declaration, its environment frame, and the stack under it. -/
abbrev ThreadReq := ThreadFn × Decl × EnvFrame × List CallFrame

/-- The machine state a thread control is, if it is one (`TCtlG.mach`). -/
def TCtlG.mach? : TCtlG H → Option (MState CallTarget CallFrame Ret)
  | .mach s => some s
  | _ => none

/-- **Thread `t`'s checks around a machine step `x`** of module `m`, in a module that spawns: a
thread other than the main one may not touch the exit handlers, the thread's activation ids stay in
its own space (`threadActNext`), and over a heap without the whole memory a `tail` call of a
declaration with blocks in the caller's frame notes its refusal (`tailDeclNote`). `machStep` is the machine step inside it
(`machStep_eq`). -/
def threadAround (m : Module) (t : Tid) (x : MG H (MState CallTarget CallFrame Ret ⊕ Ret)) :
    MG H (MState CallTarget CallFrame Ret ⊕ Ret) := do
  let s₀ ← get
  let v ← x
  let s₁ ← get
  if t ≠ .root then
    unless s₁.atexit == s₀.atexit do
      unsupported "exit handlers or exit processing in a thread other than the main one"
  let n ← threadActNext t.enc s₀.nextAct s₁.nextAct
  set { s₁ with nextAct := n, deferWhy := tailDeclNote m (LHeap.wholeMem H).isNone t s₁.spawned s₁.stack v s₁.deferWhy }
  return v

/-- **Thread `t`'s step at a control that is not a machine state**, in a module that spawns, as
`tstepT` takes it after `StG.enterThread`: the setup, an answered thread-library call, a blocking
primitive's next step, a wait. A machine state is no such control (`TCtlG.mach?`): the adapter
never runs this function at one, and it goes on there. -/
def otherStepT (m : Module) (t : Tid) : TCtlG H → MG H (Next (StG H) (LShared.Sh H) (TCtlG H) Ret)
  | .init setup => .cont <$> initStep setup
  | .mach s => pure (.cont (.mach s))
  | .answer a e st => answerStep m a e st
  | .sync s e st => syncStep m t e st s
  | .wait p k => pure (.block (.cond p k))

/-- **The LLVM machine's threads in a module that spawns**: the machine `sem cfg m`, intercepted at
the thread library (`threadCallAt?`, `threadCall`), ended by `threadEnd`, each step entered by
`StG.enterThread` and each machine step checked by `threadAround`. Its step is `tstepT`
(`tstepT_eq`). -/
def threadSemT (cfg : SemCfg) (m : Module) :
    ThreadSem (StG H) (LShared.Sh H) Outcome Event CallTarget CallFrame Ret (TCtlG H) ThreadReq Ret where
  F := sem cfg m
  mach := .mach
  view := TCtlG.mach?
  view_mach _ := rfl
  req := threadCallAt? m
  call t q := threadCall m t q.1 q.2.1 q.2.2.1 q.2.2.2
  fin := threadEnd
  other := otherStepT m
  enter t := modify (StG.enterThread t.enc)
  around := threadAround m

/-- **The LLVM machine's only thread in a module that does not spawn**: the machine `sem cfg m`,
intercepted at the thread library, whose call runs on the main thread (`oneThreadNext`); a plain
thread semantics (`threadSemS_plain`): nothing around the machine step, and its end is the thread's.
Its step is `sstep`'s (`sstep_eq`). -/
def threadSemS (cfg : SemCfg) (m : Module) :
    ThreadSem (StG H) (LShared.Sh H) Outcome Event CallTarget CallFrame Ret (TCtlG H) ThreadReq Ret where
  F := sem cfg m
  mach := .mach
  view := TCtlG.mach?
  view_mach _ := rfl
  req := threadCallAt? m
  call _ q := Next.ofSum <$> (threadCall m .root q.1 q.2.1 q.2.2.1 q.2.2.2 >>= oneThreadNext)
  fin _ r := pure (.done r)
  other _ c := Next.ofSum <$> sstep cfg m c

/-- **The LLVM machine's threads**: `threadSemT` in a module that spawns, `threadSemS` otherwise. Its
step is `tstep` and its program `tprogG` (`tstep_eq`, `tprogG_eq`). -/
def threadSem (cfg : SemCfg) (m : Module) :
    ThreadSem (StG H) (LShared.Sh H) Outcome Event CallTarget CallFrame Ret (TCtlG H) ThreadReq Ret :=
  if m.spawns then threadSemT cfg m else threadSemS cfg m

end

/-- The sequential thread semantics is plain. -/
theorem threadSemS_plain {w : Who} (cfg : SemCfg) (m : Module) : (threadSemS (H := H) cfg m).Plain :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- In a module that declares no thread-library function, the sequential thread semantics makes no
request. -/
theorem threadSemS_noReq {_ : Who} (cfg : SemCfg) {m : Module} (hm : m.threaded = false) :
    (threadSemS (H := H) cfg m).NoReq :=
  threadCallAt?_eq_none hm

/-- **`machStep` is the machine step inside the thread's checks.** -/
theorem machStep_eq {w : Who} (cfg : SemCfg) (m : Module) (t : Tid) (s : MState CallTarget CallFrame Ret) :
    machStep (H := H) cfg m t s = (threadSemT cfg m).around t (mstep (sem cfg m) s) := rfl

/-- **`tstepT` is the step of the threads of a module that spawns.** -/
theorem tstepT_eq {w : Who} (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    tstepT cfg m t c = (threadSemT cfg m).step t c := by
  cases c with
  | mach s =>
    show _ = (modify (StG.enterThread t.enc) >>= fun _ => (threadSemT (H := H) cfg m).machNext t s)
    unfold tstepT
    congr 1
    funext _
    dsimp only [ThreadSem.machNext, threadSemT]
    cases threadCallAt? m s with
    | none =>
      dsimp only
      rw [machStep_eq]
      congr 1
      funext x
      cases x <;> rfl
    | some q =>
      obtain ⟨f, dc, e, st⟩ := q
      rfl
  | _ => rfl

/-- **`sstep`, read as the pool's, is the step of the only thread of a module that does not
spawn**, whatever the thread's id. -/
theorem sstep_eq {w : Who} (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    Next.ofSum <$> sstep cfg m c = (threadSemS cfg m).step t c := by
  cases c with
  | mach s =>
    cases h : threadCallAt? m s with
    | none =>
      rw [sstep_mach cfg m h, Functor.map_map]
      exact (ThreadSem.step_mach_plain (threadSemS_plain cfg m) t h).symm
    | some q =>
      obtain ⟨f, dc, e, st⟩ := q
      show _ = (pure () >>= fun _ => (threadSemS (H := H) cfg m).machNext t s)
      rw [pure_bind, ThreadSem.machNext_req _ h]
      simp only [sstep, h]
      rfl
  | _ =>
    show _ = (pure () >>= fun _ => _)
    rw [pure_bind]
    rfl

/-- **`tstep` is the step of the LLVM machine's threads**, followed in a module that spawns by the
step's deferred refusal (`raiseDeferred`). -/
theorem tstep_eq (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    tstep cfg m t c =
      ((haveI : Who := if m.spawns then Who.ofTid t else Who.main; threadSem cfg m).step t c >>=
        fun n => if m.spawns then raiseDeferred n else pure n) := by
  unfold tstep threadSem
  cases m.spawns
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_pure]
    exact sstep_eq cfg m t c
  · simp only [↓reduceIte]
    rw [tstepT_eq cfg m t c]

/-- **`tprogG`'s step is the step of the LLVM machine's threads**, each at its own `Who`
(`Who.ofTid` in a module that spawns, `Who.main` otherwise): not one `ThreadSem`'s program, whose
frame semantics is the same for every thread; in a module that spawns, followed by the step's
deferred refusal (`raiseDeferred`). -/
theorem tprogG_step (cfg : SemCfg) (m : Module) (t : Tid) (c : TCtlG H) :
    (tprogG (H := H) cfg m).step t c =
      ((haveI : Who := if m.spawns then Who.ofTid t else Who.main; threadSem cfg m).step t c >>=
        fun n => if m.spawns then raiseDeferred n else pure n) :=
  tstep_eq cfg m t c

/-- **In a module that does not spawn, `tprogG` is the sequential thread semantics' program**
(`threadSemS`) at the main thread, over the shared heap, with the heap's memory events and the
memory instance's classifier. -/
theorem tprogG_eq_seq (cfg : SemCfg) (m : Module) (hm : m.spawns = false) :
    tprogG (H := H) cfg m =
      (haveI : Who := Who.main; threadSemS cfg m).prog shLens LShared.ext MemInst.kind := by
  unfold tprogG ThreadSem.prog
  congr 1
  funext t c
  simp only [tstep, hm, Bool.false_eq_true, ↓reduceIte]
  exact sstep_eq cfg m t c

end LLVM2Lean.IR
