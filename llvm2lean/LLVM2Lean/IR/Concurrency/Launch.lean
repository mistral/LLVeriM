import LLVM2Lean.IR.Concurrency.ThreadExec
import LLVM2Lean.IR.Gpu.Globals
import LLVM2Lean.IR.Gpu.Barrier
import FVM.Libraries.Concurrency.Pool.Barrier.Uniform.Phase
import FVM.Core.Effects.TickRead
import FVM.Core.Effects.Rets
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# A GPU launch as a pool program (docs: threads and GPU launches, "A launch")

A kernel's launch runs in the pool of `FVM/Libraries/Concurrency/Pool`, beside the threads of
`pthread_create` (`tprogG`, `IR/Concurrency/Thread.lean`): the pool interleaves the steps of the
launch's threads over one shared heap.

**Launch results, without and with the race rule.** `runLaunch` and `runLaunchN` (and so the record
of the interpreter's `--launch`) run over the sequentially consistent heap `Regioned Mem`, with no
race rule: a read that races with a write reads the last write of the interleaving. Such a result is
LangRef's only for a **race-free** kernel. For a racy one, LangRef makes the racing read `undef` per
byte (`LangRef c46feed:4155-4162`), which LLVM2Lean models as poison, so what LangRef makes UB through
that read (a branch on it, say) is defined in such a run. The program is generic in its heap
(`launchProg`), and the race rule's executable sample runs it over the poisoning heap
(`pLaunchWith`, `ruleLaunchWith`, `IR/Concurrency/Bind/RuleLaunch.lean`; the interpreter's `--races`
and `--race-rule` with `--launch`): the launch's data races, and a run whose racing reads read
poison, where that UB is UB. Its happens-before has the host's spawns and joins of the launched
threads, and the barrier: each arrival at a phase of a group's barrier happens before each leave of
that phase (`HbRun.step`), so a group's accesses on either side of a barrier are ordered, and two
groups', whose barriers are distinct, are ordered by atomics alone. That sample is one schedule's
run, not the program's: a race of a schedule not run is not found, and the bindings' whole-run
judgement has no bridge to launches yet (`tprogG_greaches` is `tprogG`'s).

**The host.** The pool's first thread (`root`) is the host. Its steps (`LCtl.start`,
`LCtl.spawning`, `LCtl.joining`):

1. read the launch's configuration (`LaunchCfg`: the grid's and the group's extents, the dynamic
   shared bytes) from the environment, seven answers (`readLaunchCfg`): the host program that
   chooses it is not modelled;
2. check it against PTX's limits and the kernel's `reqntid`/`maxntid` (`LaunchCfg.failure?`). A
   violation is a **launch failure**: the host's launch returns the failure status
   (`launchFailVal`) and no thread runs. It is not UB: CUDA reports it to the host as an error;
3. initialise the module's memory as a launch does (`initLaunchModule`: externally initialised
   globals from the environment, built-in variables null, no block for per-group globals;
   `unsupported` for a module with a writable global of space 0, which LLVM may make a local of a
   function the threads run at once, `Module.launchLocalizable`) and
   give each group its blocks (`allocGroup`: region `group g`, so the region rule of
   `IR/Gpu/Region.lean` keeps the groups apart);
4. compute the kernel's arguments (the caller's setup, as `entrySetup`'s arguments for `main`,
   run after the module's memory exists so that it may allocate the buffers they point to);
5. if the module calls the barrier (`Module.usesBarrier`), create one **strict** barrier per
   group, expecting the group's size (`BarReq.new`, `LCtl.creating`), group after group, so that
   group `g`'s is the host's `g`-th child, `root.child g` (`LaunchCfg.bars`);
6. spawn the grid's threads one per step, in their linear order, so that thread `i` of the launch
   (`LaunchCfg.ctx i`) is the host's child after the barriers, of tree id `root.child (G + i)` for
   `G` barriers (`Tid.child`; `root.child i` without barriers); each starts on an empty stack
   (`StG.child`) and its group's address table, its place (`LaunchCfg.ctx`) and barrier bookkeeping
   (`LaunchCfg.book`) in its control (`LCtl.thr`), at the call of the kernel with the arguments;
7. join them in the same order, and finish with the success status (`launchOkVal`): the run ends
   when every thread has ended.

**The launch's status** is the host's result: `launchOkVal` (`i32 0`) once every thread has
ended, `launchFailVal` (`i32 1`) for a launch failure. It is what the launch API returns to the
host program, never a value a kernel returns (a kernel is `void`, and its threads' results are
joined and dropped), and a failure is neither UB nor an ordinary return: the interpreter reports it
as its own verdict (`launch-failure`, `Interp.lean`).

**The threads.** A launched thread's steps are the pool's thread steps (`tstepT`): one step of the
LLVM machine, its activation ids in its own space; its end is the kernel's return (a kernel is
`void`). Each step runs as the thread at its place (`Who.launched`), which its control carries
(`LCtl.thr`): the special registers and the region check read it there, and no step can change
it.

**Barriers** (`IR/Gpu/Barrier.lean`). In a module that calls the barrier, a launched thread's step
is `gstep`:

* at a barrier call (`barrierAt?`), the thread arrives at its group's barrier (`barArrive`): the
  barrier id must be `i32 0` (another is `unsupported`, a poison one UB), no live activation may
  be `nosync` (a barrier synchronises: UB, `LangRef c46feed:2548-2562`), and the arrival carries
  the key of the barrier's dynamic instance (`barKey`: the sites of the call and of the calls
  below it, each with its activation's iteration vector). The thread then waits for the phase
  (`Wait.bar`, `Cfg.barMove`), and resumes at the same call, marked answered
  (`BarBook.passed`), which then runs as a no-op (`Intrinsic.exec`, under the step flag
  `Who.passed`);
* when the kernel returns, the thread drops its slot at the barrier (`BarReq.drop`, then
  `LCtl.fin`). The drop is silent (`DropKind.unsync`): a thread's exit orders nothing, as in PTX,
  where a barrier waiting only on exited threads is released as a guarantee of progress only
  (PTX ISA 9.5 §9.7.14.7), so the graph of a run has no edge from it (`Graph.barE`, docs: what
  LLVM2Lean takes from FVM, "Barriers and a thread's exit"). The barrier keeping exit order
  (`hostCreate`'s `exitOrd`), a drop while another member waits in the phase, or an
  arrival after a member has gone, is a fault (`BarFail.exit`): a thread that returns early while
  the others reach a barrier. It is UB: `.aligned` "indicates that all threads in CTA will execute
  the same barrier{.cta} instruction", and in conditionally executed code the threads must
  "evaluate the condition identically, otherwise behavior is undefined" (PTX ISA 9.5 §9.7.15.1).
  The barrier waits "for all non-exited threads" (the same section) and "Barriers exclusively
  waiting on arrivals from exited threads are always released" (§9.7.14.7), but `.aligned`
  restricts the program that uses it. The pool's classifier reads the fault so (`Fault.kind`)
  under the launch's pool kinds (`launchKinds`), where FVM's default makes it `unsupported`
  (`BarFail.defaultKind`; docs: threads and GPU launches, "Barrier exit-order breaches");
* after each other step, the edge it took inside an activation (`stepEdge`) is counted in the
  thread's iteration counts (`BarBook.take`): a back edge completes an iteration of its header's
  loop, any other edge into a header enters that loop afresh;
* when a call enters a new activation, the thread forgets the counts of the ended activations at
  that depth or deeper (`BarBook.enter`), so that the new activation counts its own;
* a module with a barrier and a function whose control flow is irreducible (`Module.reducible`)
  is `unsupported` at the launch: its cycles are not all natural loops, so the iteration vector
  would not tell its visits of a site apart (`IR/Gpu/Barrier.lean`).

Arrivals of a phase with different keys fault (`BarFail.diverge`): threads of a group at
different barrier instances are UB. A pool stuck with a thread at a strict barrier is UB
(`BarFail.stuck`). The drop's label in the execution graph (`Lab.drop`,
`FVM/Libraries/Concurrency/Graph`) carries its kind, silent, so it orders nothing there, and the
race rule's vector clocks order nothing by it either. A module that calls no barrier has no barrier
and no drop; without the thread library either, a launched thread's step is its machine step
(`lstep_mach`) and a one-thread launch is the loop of it (`launch_one`).

**The heap** is `Regioned H` (`IR/Gpu/Region.lean`) over the shared heap `H` of the pool
(`LShared`): every request first passes the launch's guard (below), and every content request
then checks the regions of the blocks it touches against the running thread's place, so an access to another group's shared block, or to another thread's
`alloca`, is UB, through any address space.

**The launch's guard.** A launched thread steps without the registry of live activations
(`tstepT`, not `WithReg`), so nothing judges its frees and accesses against the other launched
threads' `nofreeobj`, `nofree` and `noalias`. The launch's heap answers `unsupported` before any
can matter (`launchGuard`, `IR/Gpu/Region.lean`; docs: threads and GPU launches, "Launched GPU
threads without the registry"): a launched thread's free (`free`, `operator delete` and
`operator delete[]`, an exception's release by `__cxa_free_exception` or `__cxa_end_catch`, a
`realloc` that succeeds, and the free of its stack at its `pthread_exit` unless the stack holds no
block, `freeThreadStack`), and, under `SemCfg.noaliasExact`, a launched thread's activation with a
`noalias` parameter, at its entry, whichever function it is. A frame's pop frees nothing and is not
guarded. The host is not guarded.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races FVM.GpuKit

variable {H : Type}

/-! ## The launch's statuses and configuration -/

/-- **The launch's status when every thread of the launch has ended**: `i32 0`, CUDA's success.
It is the host's result (`hostJoin`), the status the launch API returns to the host program: not
anything a kernel returns, since a kernel is `void` (`Module.wf`) and its threads' results are
joined and dropped. -/
def launchOkVal : Val := .int 32 (.val 0)

/-- **The launch's status when the launch failed** (`LaunchCfg.failure?`): `i32 1`, one failure
status for every reason (CUDA's distinct error codes are not modelled). The host's result, as
`launchOkVal`, and the only status of a run where no thread was spawned: not a return of the kernel,
which never ran, and not UB. The interpreter reports it as its own verdict (`launch-failure`). -/
def launchFailVal : Val := .int 32 (.val 1)

/-- **The barrier bookkeeping launched thread `i` starts with**: its group's barrier, if the launch
has made barriers (`LaunchCfg.bars`); no iteration counted, no call answered. -/
def LaunchCfg.book (c : LaunchCfg) (i : Nat) : BarBook := { bars := c.bars[i / c.groupSize]?.toList }

section
variable [LHeap H]

section
variable [Who]

/-- Three environment answers, as extents `x`, `y`, `z`. -/
def readDims : MG H Dims := do
  let x ← chooseEnv
  let y ← chooseEnv
  let z ← chooseEnv
  return { x, y, z }

/-- **The launch's configuration, as the host chooses it**: seven environment answers, the grid's
extents, the group's, then the dynamic shared bytes. -/
def readLaunchCfg : MG H LaunchCfg := do
  let grid ← readDims
  let block ← readDims
  let dynShared ← chooseEnv
  return { grid, block, dynShared }

/-- **The address tables of the groups** `g, g+1, …, g+n-1`: each `allocGroup`'s, from the host's
table `base`. -/
def allocGroups (m : Module) (dyn : Nat) (base : Addrs) : Nat → Nat → MG H (List Addrs)
  | _, 0 => pure []
  | g, n + 1 => do
    let a ← allocGroup m dyn g base
    return a :: (← allocGroups m dyn base (g + 1) n)

end

end

/-! ## The program -/

/-- The LLVM machine's state. -/
abbrev KSt := MState CallTarget CallFrame Ret

/-- **A thread's control in a launch**: the host before the launch (`start`, with the setup of the
kernel's arguments), the host creating the groups' barriers (`creating`, in a module that calls
the barrier), the host spawning thread `i` (`spawning`: the configuration, the kernel's call, the
groups' address tables), the host joining thread `i` of `n` (`joining`), a launched thread's
control (`thr`: its place, its barrier bookkeeping and its `TCtlG`), or a launched thread that has
dropped its barrier slot and ends (`fin`). A launched thread's place and bookkeeping are here, not
in its state: no step of the LLVM machine can change them. -/
inductive LCtl (H : Type) [LShared H] where
  /-- the host before the launch, the kernel's arguments to be computed by `args` -/
  | start (args : MG H (List Val))
  /-- the host about to spawn thread `i` of the launch of configuration `c`, at the call `ct`, with
  group `g`'s address table at `tabs[g]` -/
  | spawning (c : LaunchCfg) (ct : CallTarget) (tabs : List Addrs) (i : Nat)
  /-- the host about to join thread `i` of the `n` threads of the launch -/
  | joining (n i : Nat)
  /-- a launched thread at place `p` (read by its steps through `Who.place`), with barrier
  bookkeeping `g`, at control `c` -/
  | thr (p : GpuCtx) (g : BarBook) (c : TCtlG H)
  /-- the host creating the groups' barriers, those of `c.bars` made, before spawning at the call
  `ct` with the groups' address tables `tabs` -/
  | creating (c : LaunchCfg) (ct : CallTarget) (tabs : List Addrs)
  /-- a launched thread whose kernel has returned `r` and which has dropped its barrier slot -/
  | fin (r : Ret)

instance [LShared H] : Inhabited (LCtl H) := ⟨.joining 0 0⟩

section
variable [LShared H]

section
variable [Who]

/-- **The host's setup of a launch at configuration `c`** that passed its check: the module's
memory at a launch (`initLaunchModule`), each group's address table (`allocGroups`), the kernel's
arguments (`args`); the kernel's call and the tables. -/
def launchSetup (m : Module) (k : FnId) (c : LaunchCfg) (args : MG H (List Val)) :
    MG H (CallTarget × List Addrs) := do
  initLaunchModule m
  let tabs ← allocGroups m c.dynShared (← get).addrs 0 c.groups
  let as ← args
  return ({ code := .fn k, args := as }, tabs)

/-- **The host's first step**: the kernel `k`'s annotations, the configuration from the
environment and its check (a failure ends the host with `launchFailVal`), the module's memory at a
launch, each group's table, the kernel's arguments; then the spawns. `unsupported` when `k` is
not a kernel of the module. -/
def hostStart (m : Module) (k : FnId) (args : MG H (List Val)) :
    MG H (Next (StG H) (LShared.Sh H) (LCtl H) Ret) := do
  let some kd := m.kernel? k | unsupported "a launch of a function that is not a kernel"
  let c ← readLaunchCfg
  if (c.failure? kd.launch).isSome then return .done (.ret launchFailVal)
  let (ct, tabs) ← launchSetup m k c args
  if m.usesBarrier then
    unless m.reducible do unsupported "barrier: a function with irreducible control flow"
    return .cont (.creating c ct tabs)
  return .cont (.spawning c ct tabs 0)

/-- **The host's creation of the next group's barrier**: strict, expecting the group's size,
keeping exit order (a thread that ends while others wait at it is the fault `BarFail.exit`); its id
is recorded in `c.bars`. After the last group's, the spawns. -/
def hostCreate (c : LaunchCfg) (ct : CallTarget) (tabs : List Addrs) :
    Next (StG H) (LShared.Sh H) (LCtl H) Ret :=
  FVM.GpuKit.hostCreate c.groups c.groupSize true true c.bars (fun bars => .creating { c with bars } ct tabs)
    (.spawning c ct tabs 0)

/-- **Launched thread `i`'s initial state**, made from the host's `s`: a child's (`StG.child`: an
empty stack, its own oracle counters), its group's address table. Its place and bookkeeping are in
its control (`hostSpawn`); not the host's `errno` object (`StG.child`). -/
def launchChild (c : LaunchCfg) (tabs : List Addrs) (i : Nat) (s : StG H) : StG H :=
  s.child.setAddrs { tabs.getD (i / c.groupSize) s.addrs with errno := none }

/-- **The host's spawn of thread `i`**: the kernel's call `ct` on an empty stack in the state
`launchChild`, at its place (`LaunchCfg.ctx`) with its bookkeeping (`LaunchCfg.book`: its group's
barrier); after the last thread, the joins, of the host's children after its barriers. -/
def hostSpawn (c : LaunchCfg) (ct : CallTarget) (tabs : List Addrs) (i : Nat) :
    MG H (Next (StG H) (LShared.Sh H) (LCtl H) Ret) := do
  let s ← get
  return FVM.GpuKit.hostSpawn c.threads c.bars.length i (.thr (c.ctx i) (c.book i) (.mach (.call ct [])))
    (launchChild c tabs i s) (.spawning c ct tabs (i + 1)) .joining

/-- **The host's join of thread `i` of `n`** (the host's `i`-th child); after the last, the
success status. -/
def hostJoin (n i : Nat) : Next (StG H) (LShared.Sh H) (LCtl H) Ret :=
  FVM.GpuKit.hostJoin n i (.joining n) (.ret launchOkVal)

/-! ## Barriers -/

/-- **Thread `t`'s arrival at its group's barrier**, about to run the barrier call `c` of frame `f`
above `st` (machine state `s`), at place `p` with bookkeeping `g`: the barrier id `i32 0` (another
`unsupported`, poison UB), no live `nosync` activation (UB), then the arrival with the key of the
dynamic instance (`barKey`); the thread resumes at `s` once the phase completes, the call marked
answered (`BarBook.pass`). -/
def barArrive (m : Module) (t : Tid) (p : GpuCtx) (g : BarBook) (s : KSt) (f : FnFrame)
    (st : List CallFrame) (c : Call) : MG H (Next (StG H) (LShared.Sh H) (LCtl H) Ret) := do
  modify (StG.enterThread t.enc)
  let some b := g.bars.head? | unsupported "barrier: the launch made no barrier"
  let some a := c.args.head? | throwIllFormed "barrier: argument count"
  match ← (← a.val.eval f.env).asInt 32 with
  | .poison => ub "barrier: the barrier id is poison"
  | .val x => unless x = 0 do unsupported "barrier: a barrier id other than 0"
  if (← get).acts.any (·.nosync) then ub "barrier: a barrier call in a live nosync activation"
  return .block (.bar (.arrive b (barKey m g f st) (.thr p g.pass (.mach s))))

end

/-- **The bookkeeping after a step from `ms` to `ms'`**: the edge the step took inside an
activation counted (`stepEdge`, `BarBook.take`). -/
def edgeBook (m : Module) (ms ms' : KSt) (g : BarBook) : BarBook :=
  match stepEdge m ms ms' with
  | some e => BarBook.take m g e
  | none => g

/-- **The bookkeeping of a thread about to start a call** at `ms'`: the counts of the ended
activations at the new one's depth or deeper forgotten (`BarBook.enter`). -/
def callBook (ms' : KSt) (g : BarBook) : BarBook :=
  match ms' with
  | .call _ st => g.enter (st.length + 1)
  | _ => g

/-- **The bookkeeping after a thread's step** from machine state `s` that ended in `n`: the edge
the step took inside an activation, counted (`edgeBook`). -/
def countEdge (m : Module) (s : KSt) (g : BarBook) :
    Next (StG H) (LShared.Sh H) (TCtlG H) Ret → BarBook
  | .cont (.mach s') => edgeBook m s s' g
  | _ => g

/-- **A launched thread's pool request, after its step, in a module with barriers**, at place `p`
with bookkeeping `g`: the kernel's return drops the thread's barrier slot first, a silent drop
(then `LCtl.fin`); a call that starts an activation at depth `d` forgets the counts of the ended
ones at that depth or deeper (`callBook`). -/
def gafter (p : GpuCtx) (g : BarBook) :
    Next (StG H) (LShared.Sh H) (TCtlG H) Ret → Next (StG H) (LShared.Sh H) (LCtl H) Ret
  | .done r =>
    match g.bars.head? with
    | some b => .block (.bar (.drop b .unsync (.fin r)))
    | none => .done r
  | .cont (.mach ms') => .cont (.thr p (callBook ms' g) (.mach ms'))
  | n => n.mapCtl (LCtl.thr p g)

/-- **A launched thread's step in a module with barriers**, thread `t` at place `p` with
bookkeeping `g`: at a barrier call not yet answered, the arrival (`barArrive`); at an answered one,
the machine's step with the flag `Who.passed`, which runs the call as a no-op, the mark cleared
(`BarBook.unpass`); otherwise the pool's thread step (`tstepT`), its edge counted (`countEdge`);
each lifted by `gafter`. -/
def gstep (cfg : SemCfg) (m : Module) (t : Tid) (p : GpuCtx) (g : BarBook) (c : TCtlG H) :
    MG H (Next (StG H) (LShared.Sh H) (LCtl H) Ret) :=
  haveI : Who := Who.launched t p
  match c with
  | .mach s =>
    match barrierAt? m s with
    | some (f, st, call) =>
      if g.passed then
        gafter p g.unpass <$> (haveI : Who := { Who.launched t p with passed := true }
          tstepT cfg m t c)
      else barArrive m t p g s f st call
    | none => do
      let n ← tstepT cfg m t c
      return gafter p (countEdge m s g n) n
  | c => gafter p g <$> tstepT cfg m t c

/-- **A step of the launch of kernel `k`** by thread `t`: the host's steps, as a thread outside the
launch (`Who.ofTid`), or a launched thread's pool step (`tstepT`) at its place (`Who.launched`),
its controls mapped to `LCtl.thr` (`Next.mapCtl`); in a module that calls the barrier, the
barrier-aware step `gstep`. -/
def lstep (cfg : SemCfg) (m : Module) (k : FnId) (t : Tid) :
    LCtl H → MG H (Next (StG H) (LShared.Sh H) (LCtl H) Ret)
  | .start args => haveI : Who := Who.ofTid t; hostStart m k args
  | .spawning c ct tabs i => hostSpawn c ct tabs i
  | .joining n i => pure (hostJoin n i)
  | .creating c ct tabs => pure (hostCreate c ct tabs)
  | .fin r => pure (.done r)
  | .thr p g c =>
    if m.usesBarrier then gstep cfg m t p g c
    else haveI : Who := Who.launched t p; Next.mapCtl (LCtl.thr p g) <$> tstepT cfg m t c

end

/-- **The launch of kernel `k` as a pool program over the shared heap `H`**: the steps `lstep`
over the heap of the launch `Regioned H` (the region check on every content request), sharing
`H`'s shared part, logging `H`'s events, the outcomes classified as `tprog`'s, the pool's faults
by the launch's kinds (`launchKinds`). -/
def launchProg [LShared H] [HeapMem H] (cfg : SemCfg) (m : Module) (k : FnId) :
    Prog (StG (Regioned H)) (LShared.Sh (Regioned H)) Outcome Event (LCtl (Regioned H)) Ret
      (LShared.Ev (Regioned H)) :=
  { L := shLens, step := lstep cfg m k, ext := LShared.ext,
    kind := MemInst.kind, poolKinds := launchKinds }

/-- The pool's start for a launch: the host alone in state `s`, about to launch with the kernel's
arguments `args`. -/
def launchInit [LShared H] [HeapMem H] (args : MG (Regioned H) (List Val)) (s : StG (Regioned H)) :
    Cfg (StG (Regioned H)) (LShared.Sh (Regioned H)) Event (LCtl (Regioned H)) Ret :=
  Cfg.init (shLens.get s) s (.start args)

/-! ### Compiling the semantics at `Regioned Mem` in stages

The compiler specialises the thread step at each heap it runs on, and charges the whole of it to
the first declaration that runs there, against that declaration's heartbeats; it then reuses the
specialisation. The definitions below run the step's parts at `Regioned Mem`, a part each, so that
`runLaunch` and each of them stay well within the limit. They only stage the compilation. -/

/-- Launched thread `t`'s machine step at `Regioned Mem`, at place `p` (`tstepT`'s and
`kstep`'s). -/
def lMachThread (cfg : SemCfg) (m : Module) (t : Tid) (p : GpuCtx)
    (s : MState CallTarget CallFrame Ret) :
    MG (Regioned Mem) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.launched t p; machStep cfg m t s

/-- Launched thread `t`'s step at `Regioned Mem`, at place `p` (`lstep`'s, without barriers). -/
def lThreadStep (cfg : SemCfg) (m : Module) (t : Tid) (p : GpuCtx) (c : TCtlG (Regioned Mem)) :
    MG (Regioned Mem)
      (Next (StG (Regioned Mem)) (LShared.Sh (Regioned Mem)) (TCtlG (Regioned Mem)) Ret) :=
  haveI : Who := Who.launched t p; tstepT cfg m t c

/-- **A launch of kernel `k`** over the whole memory, from the empty memory, the kernel's arguments
computed by `args`, scheduled and answered by `po` (the host reads the configuration from its
environment answers, `po.thr root`). -/
def runLaunch (cfg : SemCfg) (m : Module) (k : FnId) (args : MG (Regioned Mem) (List Val))
    (po : POrc) :
    T (Ev Event Empty) (Out (StG (Regioned Mem)) Heap Outcome Event (LCtl (Regioned Mem)) Ret) :=
  Concurrency.run (launchProg (H := Mem) cfg m k) po (launchInit args { mem := Mem.empty })

/-! ## Running a launch -/

/-- **The environment answers that choose configuration `c`** (`readLaunchCfg`): the grid's
extents, the group's, the dynamic shared bytes. -/
def LaunchCfg.answers (c : LaunchCfg) : List Nat :=
  [c.grid.x, c.grid.y, c.grid.z, c.block.x, c.block.y, c.block.z, c.dynShared]

/-- **The pool's oracle of a launch**: the host's environment answers are `c`'s
(`LaunchCfg.answers`), then `rest` (the bytes of the `externally_initialized` globals, in the
module's order, `initLaunchModule`), then zeros; every other answer is zero; the scheduler is
`sched`. -/
def launchPOrc (c : LaunchCfg) (rest : List Nat := []) (sched : Nat → Nat := fun _ => 0) : POrc :=
  { thr := fun t => if t = .root then { Orc.zero with env := fun i => (c.answers ++ rest).getD i 0 }
      else Orc.zero
    sched }

/-- **A buffer the host allocates for a kernel argument**: a fresh block of global memory (home
space 1, as `cudaMalloc`'s), of region `all`, holding the bytes `bytes`; the argument is its
address. -/
def launchBuffer [LHeap H] [HeapMem H] (bytes : List Nat) : MG H Val := do
  let c ← chooseInt
  let p ← liftMem (·.allocGlobal bytes.length 16 false c false 1)
  memWrite fun mm => .ok (mm.writeBytes p.blk 0 (bytes.map fun b => Byte.ofBits (BitVec.ofNat 8 b)))
  return .ptr (.val p)

/-- The pool's state between two steps of a launch over the whole memory. -/
abbrev LCfg := Cfg (StG (Regioned Mem)) Heap Event (LCtl (Regioned Mem)) Ret

/-- How a launch over the whole memory ends. -/
abbrev LOut := Out (StG (Regioned Mem)) Heap Outcome Event (LCtl (Regioned Mem)) Ret

/-- **The executable launch**: at most `fuel` pool steps (`Exec.loop` over `poolStep`, as
`runPoolN`). -/
def runLaunchN (cfg : SemCfg) (m : Module) (k : FnId) (po : POrc) (fuel : Nat) (k₀ : LCfg) :
    Exec.Halt (Ev Event Empty) (Nat × LCfg) LOut :=
  (Exec.loop (poolStep (launchProg (H := Mem) cfg m k) po) id (fun _ _ _ => ()) fuel #[] ()
    (0, k₀)).1

/-- **A launch that finishes within its fuel is the pool's run** of the launch, with the same
events and end. -/
theorem runLaunchN_done (cfg : SemCfg) (m : Module) (k : FnId) (po : POrc) (fuel : Nat)
    (k₀ : LCfg) {out : Array (Ev Event Empty)} {y : LOut}
    (h : runLaunchN cfg m k po fuel k₀ = .done out y) :
    Concurrency.run (launchProg (H := Mem) cfg m k) po k₀ = .ret out.toList y := by
  unfold runLaunchN at h
  generalize hl : Exec.loop (poolStep (launchProg (H := Mem) cfg m k) po) id (fun _ _ _ => ()) fuel
    #[] () (0, k₀) = r at h
  obtain ⟨h₁, ⟨⟩⟩ := r
  subst h
  obtain ⟨t, ht, hi⟩ := Exec.loop_done _ _ _ fuel #[] () (0, k₀) out y () hl
  simp only [List.nil_append] at ht
  rw [ht]
  exact hi

/-! ## Conservative extension -/

/-- A module without kernels has nothing to launch. -/
theorem Module.kernel?_eq_none {m : Module} (h : m.kernels = []) (k : FnId) :
    m.kernel? k = none := by
  simp [Module.kernel?, h]

/-- A module with a kernel is one only a launch initialises (`Module.launchOnly`). -/
theorem Module.launchOnly_of_kernel {m : Module} (h : m.kernels ≠ []) : m.launchOnly = true := by
  cases hk : m.kernels with
  | nil => exact absurd hk h
  | cons _ _ => simp [Module.launchOnly, hk]

/-- **A function that is not a kernel is not launched**: the host's first step is `unsupported`,
before it reads anything. So the launch of a module without kernels (`Module.kernel?_eq_none`),
every x86-64 module among them (`Module.x86_noGpu`), never runs: such a module runs as before,
by `IR.run` or the pool of `tprog`, which this file does not change. -/
theorem hostStart_noKernel {w : Who} [LShared H] {m : Module} {k : FnId} (h : m.kernel? k = none)
    (args : MG H (List Val)) (o : Orc) (s : StG H) :
    (hostStart m k args).run o s =
      .ret [] (.error (.unsupported "a launch of a function that is not a kernel"), s) := by
  unfold hostStart; rw [h]; rfl

/-- **The sequential guard**: the sequential initialisation of a module only a launch initialises
(a kernel, or a global the launch gives) is `unsupported`, before any allocation. -/
theorem initModule_launchOnly {w : Who} [LHeap H] {m : Module} (h : m.launchOnly = true) (o : Orc)
    (s : StG H) :
    (initModule (H := H) m).run o s = .ret [] (.error (.unsupported
      "a module with a GPU kernel or a global the launch gives: initialised by a launch"), s) := by
  unfold initModule; simp only [h, ↓reduceIte]; rfl

/-- **A sequential run of a module with a kernel is `unsupported`** (`IR.run`, the reference run of
`main` or of any function): only a launch runs a kernel module. -/
theorem run_launchOnly [LHeap H] (cfg : SemCfg) {m : Module} (h : m.launchOnly = true) (f : FnId)
    (args : List Val) (o : Orc) (s : StG H) :
    (IR.run (H := H) cfg m f args).run o s = .ret [] (.error (.unsupported
      "a module with a GPU kernel or a global the launch gives: initialised by a launch"), s) := by
  rw [IR.run, SemM.run_bind, initModule_launchOnly h]; rfl

/-! ### Barriers: what a module without them keeps, what a module with them gets -/

/-- **A module that calls no barrier runs its launched threads as before**: a launched thread's
step is the pool's thread step (`tstepT`), its controls lifted, with no barrier request. -/
theorem lstep_thr_noBarrier [LShared H] (cfg : SemCfg) {m : Module} (hb : m.usesBarrier = false)
    (k : FnId) (t : Tid) (p : GpuCtx) (g : BarBook) (c : TCtlG H) :
    lstep cfg m k t (.thr p g c) =
      (haveI : Who := Who.launched t p; Next.mapCtl (LCtl.thr p g) <$> tstepT cfg m t c) := by
  simp [lstep, hb]

/-- **A module that calls no barrier sets up its launch as before**: the host's first step never
creates a barrier; after the setup it spawns. -/
theorem hostStart_noBarrier {w : Who} [LShared H] {m : Module} (hb : m.usesBarrier = false) (k : FnId)
    (args : MG H (List Val)) :
    hostStart m k args = (do
      let some kd := m.kernel? k | unsupported "a launch of a function that is not a kernel"
      let c ← readLaunchCfg
      if (c.failure? kd.launch).isSome then return .done (.ret launchFailVal)
      let (ct, tabs) ← launchSetup m k c args
      return .cont (.spawning c ct tabs 0)) := by
  simp [hostStart, hb]

/-- **The host creates the next group's barrier**, strict, keeping exit order and expecting the
group's size, while some group has none; then it spawns. -/
theorem hostCreate_new [LShared H] {c : LaunchCfg} (ct : CallTarget) (tabs : List Addrs)
    (h : c.bars.length < c.groups) :
    hostCreate (H := H) c ct tabs = .block (.bar (.new c.groupSize true
      (fun b => .creating { c with bars := c.bars ++ [b] } ct tabs) true)) := by
  simp [hostCreate, FVM.GpuKit.hostCreate, h]

/-- **A launched thread's arrival at a barrier call** (`barArrive`): when the call's barrier id is
the constant `i32 0`, the thread's bookkeeping names its group's barrier `b`, and no live
activation is `nosync`, the step emits no event and blocks on an arrival at `b` with the key of the
call's dynamic instance (`barKey`: the sites of the call and of the calls below it, each with its
activation's iteration vector), resuming at the same call, which its bookkeeping now marks answered
(`BarBook.pass`). -/
theorem barArrive_run {w : Who} [LShared H] {m : Module} {t : Tid} {p : GpuCtx} {g : BarBook}
    {s₀ : KSt} {f : FnFrame} {st : List CallFrame} {c : Call} {a : Arg} {b : Tid} (o : Orc)
    (s : StG H) (ha : c.args.head? = some a) (hv : a.val = .const (.int 32 0))
    (hb : g.bars.head? = some b) (hn : (StG.enterThread t.enc s).acts.any (·.nosync) = false) :
    (barArrive m t p g s₀ f st c).run o s =
      .ret [] (.ok (.block (.bar (.arrive b (barKey m g f st) (.thr p g.pass (.mach s₀))))),
        StG.enterThread t.enc s) := by
  have hm : (modify (StG.enterThread t.enc) : MG H Unit).run o s =
    .ret [] (.ok (), StG.enterThread t.enc s) := rfl
  have hget : ∀ s' : StG H, (get : MG H (StG H)).run o s' = .ret [] (.ok s', s') := fun _ => rfl
  simp only [List.any_eq_false, Bool.not_eq_true] at hn
  simp only [barArrive, SemM.run_bind, hm]
  simp [ha, hv, hb, SemM.run_bind, hget]
  have hn' : ¬ ∃ x, x ∈ (StG.enterThread t.enc s).acts ∧ x.nosync = true := fun ⟨x, hx, h⟩ => by
    rw [hn x hx] at h; cases h
  simp only [hn', ↓reduceIte]
  rfl

/-- **Launched thread `i`'s barrier is its group's** (`LaunchCfg.bars`). -/
theorem LaunchCfg.book_bar (c : LaunchCfg) (i : Nat) :
    (c.book i).bars.head? = c.bars[i / c.groupSize]? := by
  simp [LaunchCfg.book]

/-- **A thread whose kernel returns drops its slot at its group's barrier**, a silent drop, then
ends. -/
theorem gafter_done [LShared H] {r : Ret} {b : Tid} {p : GpuCtx} {g : BarBook}
    (hs : g.bars.head? = some b) :
    gafter (H := H) p g (.done r) = .block (.bar (.drop b .unsync (.fin r))) := by
  simp [gafter, hs]

section
variable [LShared H]

section
variable [Who]

/-- **How launched thread `t` ends with `r`**, as a loop's result: `threadEnd`'s ends. -/
def kend (t : Tid) (r : Ret) : MG H (KSt ⊕ Ret) :=
  match r with
  | .unwind _ => throw .trap
  | .ret v => if t = .root then do throw (.exit (← mainStatus v)) else pure (.inr r)

/-- **Launched thread `t`'s step on the machine, as a loop body**: the pool's thread step away from
the thread library (`tstepT`: the thread's activation ids, `machStep`), its end `kend`. -/
def kstep (cfg : SemCfg) (m : Module) (t : Tid) (s : KSt) : MG H (KSt ⊕ Ret) := do
  modify (StG.enterThread t.enc)
  match ← machStep cfg m t s with
  | .inl s' => pure (.inl s')
  | .inr r => kend t r

/-- A loop step's end as the launch's pool request, for a thread at place `p` with bookkeeping
`g`. -/
def kNext (p : GpuCtx) (g : BarBook) : KSt ⊕ Ret → Next (StG H) (LShared.Sh H) (LCtl H) Ret
  | .inl s => .cont (.thr p g (.mach s))
  | .inr r => .done r

end

/-- **In a module without the thread library, a launched thread's step is its loop's**
(`kstep`): no thread-library call (`threadCallAt?_eq_none`), so no pool request. -/
theorem lstep_mach (cfg : SemCfg) (m : Module) (k : FnId) (hm : m.threaded = false)
    (hb : m.usesBarrier = false) (t : Tid) (p : GpuCtx) (g : BarBook) (s : KSt) :
    lstep (H := H) cfg m k t (.thr p g (.mach s)) =
      (haveI : Who := Who.launched t p; kNext p g <$> kstep cfg m t s) := by
  simp only [lstep, hb, Bool.false_eq_true, ↓reduceIte, tstepT, kstep, threadCallAt?_eq_none hm,
    map_bind]
  congr 1; funext _; congr 1; funext x
  rcases x with s' | r
  · rfl
  · cases r with
    | unwind _ => rfl
    | ret v =>
      by_cases ht : t = .root
      · simp only [threadEnd, kend, ht, ↓reduceIte, map_bind]; rfl
      · simp only [threadEnd, kend, ht, ↓reduceIte, errnoEnd_launched, pure_bind]; rfl

end

/-- The thread of a one-thread launch: the host's first child. -/
abbrev kTid : Tid := Tid.root.child 0

/-- **The host of a one-thread launch, waiting for its thread** (`hostJoin 1 0`), in state `hs`
with history `hh`, its one child spawned. -/
def hostWaiting (hs : StG (Regioned Mem)) (hh : List Event) :
    Thr (StG (Regioned Mem)) Heap Event (LCtl (Regioned Mem)) Ret :=
  { id := .root, st := hs, status := .blocked (.join kTid fun _ => .joining 1 (0 + 1)), hist := hh,
    kids := 1 }

/-- **A one-thread launch while its thread runs**: the host waiting (`hostWaiting`), the thread at
place `p` with bookkeeping `g`, at machine state `s` in state `st` with history `h`, the shared
memory `st`'s. -/
def kCfg (p : GpuCtx) (g : BarBook) (hs : StG (Regioned Mem)) (hh h : List Event) (s : KSt)
    (st : StG (Regioned Mem)) : LCfg :=
  { mem := shLens.get st,
    thr := [hostWaiting hs hh, { id := kTid, st, status := .run (.thr p g (.mach s)), hist := h }] }

/-- **The end of a one-thread launch, read as its thread's**: the thread's result in its state, once
the host has finished with the success status; or the thread's error in its state. -/
def Out.kernel : LOut → Option (Except Outcome Ret × StG (Regioned Mem))
  | (.ok (), k) =>
    match (k.get .root).map (·.status), k.get kTid with
    | some (Status.done (Ret.ret v)), some th =>
      if v = launchOkVal then
        match th.status with
        | .done r => some (.ok r, shLens.set k.mem th.st)
        | _ => none
      else none
    | _, _ => none
  | (.error (i, .err e), k) =>
    if i = kTid then (k.get kTid).map fun th => (.error e, shLens.set k.mem th.st) else none
  | (.error (_, .join _ _), _) => none
  | (.error (_, .bar _ _), _) => none

/-- An event of the launched thread. -/
def tagK (e : Event) : Ev Event Empty := (kTid, .ev e)

/-- What follows the thread's loop in the pool: after its result, the host's join (an event);
after its error, nothing. -/
def kernelEnd : Except Outcome Ret × StG (Regioned Mem) →
    T (Ev Event Empty) (Option (Except Outcome Ret × StG (Regioned Mem)))
  | (.ok r, s) => .ret [(.root, .join kTid)] (some (.ok r, s))
  | (.error e, s) => .ret [] (some (.error e, s))

/-- The pool states the host finishes through, once its thread has ended (`comp`). -/
def kDone (x : Nat × LCfg) : Bool :=
  match x.2.get kTid with
  | some th => (th.status matches .done _)
  | none => false

/-- The launch over the whole memory logs no memory event. -/
@[simp] theorem ext_regionedMem (a b : Heap) : LShared.ext (H := Regioned Mem) a b = [] := rfl

/-- A pool step of a one-thread launch while its thread runs: the thread moves (the host waits). -/
theorem poolStep_kCfg (cfg : SemCfg) (m : Module) (k : FnId) (po : POrc) (n : Nat) (p : GpuCtx)
    (g : BarBook) (hs : StG (Regioned Mem)) (hh h : List Event) (s : KSt)
    (st : StG (Regioned Mem)) :
    poolStep (launchProg (H := Mem) cfg m k) po (n, kCfg p g hs hh h s st) =
      onMove n kTid <$> (Cfg.answerT (launchProg (H := Mem) cfg m k) (kCfg p g hs hh h s st) kTid
        { id := kTid, st, status := .run (.thr p g (.mach s)), hist := h }
        ((lstep cfg m k kTid (.thr p g (.mach s))).run (po.thr kTid) st) : T (Ev Event Empty) _) := by
  simp [poolStep, Cfg.pick, Cfg.readyList, Cfg.ready, Cfg.get, kCfg, hostWaiting, move,
    Cfg.stateOf, Cfg.wakes, Cfg.joinWakes, Cfg.joinPending, Status.joins, launchProg, kTid,
    Tid.child, Tid.root, Nat.mod_one, (shLens (H := Regioned Mem)).set_get]

/-- **A one-thread launch runs its kernel as a loop** (docs: threads and GPU launches, "A launch"):
from the launch's state while its thread runs (`kCfg`), the pool's run, read as the thread's
(`Out.kernel`), is the loop of the thread's step (`kstep`) at the thread's oracle, its events tagged
with the thread, followed by the host's join after a result (`kernelEnd`): the same result or error
in the same state, or the same divergence. -/
theorem launch_one (cfg : SemCfg) (m : Module) (k : FnId) (hm : m.threaded = false)
    (hb : m.usesBarrier = false) (po : POrc) (n : Nat) (p : GpuCtx) (g : BarBook)
    (hs : StG (Regioned Mem)) (hh h : List Event) (s : KSt) (st : StG (Regioned Mem)) :
    Out.kernel <$> iter (poolStep (launchProg (H := Mem) cfg m k) po) (n, kCfg p g hs hh h s st) =
      T.mapEv tagK ((iter (haveI : Who := Who.launched kTid p; kstep cfg m kTid) s).run
        (po.thr kTid) st) >>= kernelEnd := by
  rw [← iter_comp kDone (poolStep (launchProg (H := Mem) cfg m k) po), SemM.run_iter,
    (T.mapEv_iterMorph tagK).map_iter, map_eq_pure_bind,
    congrFun (iter_natural _ _) (n, _), congrFun (iter_natural _ _) (s, st)]
  refine iter_sim (fun (x : Nat × LCfg) (y : KSt × StG (Regioned Mem)) =>
    ∃ n h, x = (n, kCfg p g hs hh h y.1 y.2)) _ _ ?_ (n, kCfg p g hs hh h s st) (s, st)
    ⟨n, h, rfl⟩
  rintro ⟨n₁, k₁⟩ ⟨c, s₁⟩ ⟨n', h', hk⟩
  simp only [Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  rw [comp.eq_1, poolStep_kCfg, lstep_mach cfg m k hm hb, SemM.run_map]
  simp only [SemM.cstep]
  cases hr : (haveI : Who := Who.launched kTid p; kstep cfg m kTid c).run (po.thr kTid) s₁ with
  | div t => exact ⟨.div (t.map tagK), rfl, rfl⟩
  | ret l q =>
    obtain ⟨r, s'⟩ := q
    cases r with
    | error e =>
      refine ⟨.ret (l.map tagK) (.inr (some (.error e, s'))), ?_, ?_⟩
      · simp [T.map_ret, Except.map, Cfg.answerT, Cfg.answer, onMove, Out.kernel, Cfg.save,
          Cfg.upd, Cfg.get, kCfg, hostWaiting, tagEv, tagMem, tagAccs, tagK, launchProg, kNext,
          kTid, Tid.child, Tid.root, (shLens (H := Regioned Mem)).set_get]
      · simp [T.map_ret, T.mapEv, route, kernelEnd]
    | ok x =>
      cases x with
      | inl c' =>
        refine ⟨.ret (l.map tagK) (.inl ⟨((n₁ + 1, kCfg p g hs hh (h' ++ l) c' s'), (c', s')),
          ⟨n₁ + 1, h' ++ l, rfl⟩⟩), ?_, ?_⟩
        · simp [T.map_ret, Except.map, Cfg.answerT, Cfg.answer, onMove, Cfg.after, Cfg.save,
            Cfg.upd, Cfg.get, kCfg, hostWaiting, tagEv, tagMem, tagAccs, tagK, launchProg, kNext,
            Next.fault, Next.evs, Next.child, Next.status, Next.kids, Cfg.readyList, Cfg.ready,
            kDone, kTid, Tid.child, Tid.root]
        · simp [T.map_ret, T.mapEv, route]
      | inr r =>
        refine ⟨.ret (l.map tagK ++ [(.root, .join kTid)]) (.inr (some (.ok r, s'))), ?_, ?_⟩
        · -- the thread's last step, then the host's join and its end (`kDone`, `comp`)
          simp [Cfg.readyList, Cfg.ready, Cfg.get, Cfg.wakes, Cfg.joinWakes, T.map_ret, Except.map,
            Cfg.answerT, Cfg.answer, onMove, Cfg.after, Cfg.save, Cfg.upd, kCfg, hostWaiting, tagEv,
            tagMem, tagAccs, launchProg, kNext, Next.fault, Next.evs, Next.child, Next.status,
            Next.kids, kDone, Out.kernel, kTid, Tid.child, Tid.root]
          rw [comp.eq_1]
          simp [poolStep, Cfg.pick, Cfg.readyList, Cfg.ready, Cfg.get, Cfg.wakes, Cfg.joinWakes,
            move, Cfg.resume, Cfg.wake, T.map_ret, onMove, Cfg.upd, kDone, kTid, Tid.child,
            Tid.root, Nat.mod_one]
          rw [comp.eq_1]
          simp [poolStep, Cfg.pick, Cfg.readyList, Cfg.ready, Cfg.get, move, Cfg.stateOf, T.map_ret,
            Cfg.answerT, Cfg.answer, onMove, Cfg.after, Cfg.save, Cfg.upd, tagEv, tagMem, tagAccs,
            tagK, lstep, hostJoin, FVM.GpuKit.hostJoin, Next.fault, Next.evs, Next.child, Next.status, Next.kids, kDone,
            Tid.child, Tid.root, Nat.mod_one, launchOkVal]
          rw [(shLens (H := Regioned Mem)).get_set, (shLens (H := Regioned Mem)).set_get]
        · simp [T.map_ret, T.mapEv, route, kernelEnd]

/-! ### From the launch's start -/

/-- The host's spawn of thread `i`, before the last: one spawn, the host's state unchanged. -/
theorem hostSpawn_run (c : LaunchCfg) (ct : CallTarget) (tabs : List Addrs) (i : Nat) (o : Orc)
    (s : StG (Regioned Mem)) (hi : i < c.threads) :
    (hostSpawn c ct tabs i).run o s = .ret [] (.ok (.spawn (.thr (c.ctx i) (c.book i)
      (.mach (.call ct [])))
      (launchChild c tabs i s) fun _ => .spawning c ct tabs (i + 1)), s) := by
  unfold hostSpawn FVM.GpuKit.hostSpawn; simp only [hi, ↓reduceIte]; rfl

/-- After the last spawn, the host turns to the joins, of its children after its barriers. -/
theorem hostSpawn_run_end (c : LaunchCfg) (ct : CallTarget) (tabs : List Addrs) (i : Nat)
    (o : Orc) (s : StG (Regioned Mem)) (hi : ¬ i < c.threads) :
    (hostSpawn c ct tabs i).run o s =
      .ret [] (.ok (.cont (.joining (c.bars.length + c.threads) c.bars.length)), s) := by
  unfold hostSpawn FVM.GpuKit.hostSpawn; simp only [hi, ↓reduceIte]; rfl

/-- **The start of a one-thread launch**: when the host's first step (`hostStart`) reads a
configuration of one thread and sets up the launch, the pool's next three steps, if the scheduler
picks the host at steps 2 and 3 (as the lowest-first scheduler `schedOf 0` does; at step 1 only
the host can move), spawn the thread at the kernel's call in its state `launchChild` and leave the
host waiting for it: the configuration `kCfg` of `launch_one`, after the host's events and the
spawn. -/
theorem launch_one_start (cfg : SemCfg) (m : Module) (k : FnId) (po : POrc)
    (args : MG (Regioned Mem) (List Val)) (s₀ : StG (Regioned Mem)) (c : LaunchCfg)
    (hc : c.threads = 1) (hbs : c.bars = []) (h2 : po.sched 2 % 2 = 0) (h3 : po.sched 3 % 2 = 0)
    {l : List Event} {ct : CallTarget} {tabs : List Addrs} {s₁ : StG (Regioned Mem)}
    (hst : (haveI : Who := Who.ofTid .root; hostStart m k args).run (po.thr .root) s₀ =
      .ret l (.ok (.cont (.spawning c ct tabs 0)), s₁)) :
    iter (poolStep (launchProg (H := Mem) cfg m k) po) (0, launchInit args s₀) =
      T.prepend (tagEv .root l ++ [(.root, .spawn kTid)])
        (iter (poolStep (launchProg (H := Mem) cfg m k) po)
          (4, kCfg (c.ctx 0) (c.book 0) s₁ l [] (.call ct []) (launchChild c tabs 0 s₁))) := by
  rw [iter_unfold]
  simp [poolStep, Cfg.pick, Cfg.readyList, Cfg.ready, Cfg.get, launchInit, Cfg.init, move,
    Cfg.stateOf, launchProg, lstep, (shLens (H := Regioned Mem)).set_get, hst, Cfg.answerT,
    Cfg.answer, Next.fault, Next.evs, onMove, Cfg.after, Cfg.save, Cfg.upd, Next.status,
    Next.child, Next.kids, tagEv, tagMem, tagAccs, Nat.mod_one]
  rw [iter_unfold]
  simp [poolStep, Cfg.pick, Cfg.readyList, Cfg.ready, Cfg.get, move, Cfg.stateOf, lstep,
    (shLens (H := Regioned Mem)).set_get, Cfg.answerT, Cfg.answer, Next.fault, Next.evs, onMove,
    Cfg.after, Cfg.save, Cfg.upd, Next.status, Next.child, Next.kids, tagEv, tagMem, tagAccs,
    Nat.mod_one, hostSpawn_run _ _ _ 0 _ _ (show 0 < c.threads by omega), Thr.next, Tid.child,
    Tid.root]
  rw [iter_unfold (poolStep _ po) (2, _)]
  simp [poolStep, Cfg.pick, Cfg.readyList, Cfg.ready, Cfg.get, move, Cfg.stateOf, lstep,
    (shLens (H := Regioned Mem)).set_get, Cfg.answerT, Cfg.answer, Next.fault, Next.evs, onMove,
    Cfg.after, Cfg.save, Cfg.upd, Next.status, Next.child, Next.kids, tagEv, tagMem, tagAccs,
    h2, hostSpawn_run_end _ _ _ 1 _ _ (show ¬ 1 < c.threads by omega), hc, hbs]
  rw [iter_unfold (poolStep _ po) (3, _)]
  simp [poolStep, Cfg.pick, Cfg.readyList, Cfg.ready, Cfg.get, move, Cfg.stateOf, lstep,
    (shLens (H := Regioned Mem)).set_get, Cfg.answerT, Cfg.answer, Next.fault, Next.evs, onMove,
    Cfg.after, Cfg.save, Cfg.upd, Next.status, Next.child, Next.kids, tagEv, tagMem, tagAccs,
    h3, hostJoin, FVM.GpuKit.hostJoin, Cfg.wakes, Cfg.joinWakes, Tid.child, Tid.root]
  rfl

/-- **A one-thread launch runs its thread's step loop with nothing interleaved** (docs: threads and
GPU launches, "A launch"): for a module without the thread library and without barrier calls
(`Module.usesBarrier`), when the host's first step reads a configuration of one thread and sets up
the launch (`hostStart`, its events `l`, the kernel's call `ct`, no barrier made), the launch's run
(`Concurrency.run`) under a scheduler that picks the host at steps 2 and 3 (`launch_one_start`),
read as its thread's (`Out.kernel`), is the host's events and the spawn, then the loop of the
thread's step (`kstep`: `enterThread` and `machStep` over `Regioned Mem`) from the call in the
thread's initial state (`launchChild`), at the thread's oracle, event for event, then the host's
join after a result (`kernelEnd`): the same result or error in the same state, or the same
divergence. It is not a statement about `IR.run` (see the section's note). -/
theorem launch_one_run (cfg : SemCfg) (m : Module) (k : FnId) (hm : m.threaded = false)
    (hb : m.usesBarrier = false)
    (po : POrc) (args : MG (Regioned Mem) (List Val)) (s₀ : StG (Regioned Mem)) (c : LaunchCfg)
    (hc : c.threads = 1) (hbs : c.bars = []) (h2 : po.sched 2 % 2 = 0) (h3 : po.sched 3 % 2 = 0)
    {l : List Event} {ct : CallTarget} {tabs : List Addrs} {s₁ : StG (Regioned Mem)}
    (hst : (haveI : Who := Who.ofTid .root; hostStart m k args).run (po.thr .root) s₀ =
      .ret l (.ok (.cont (.spawning c ct tabs 0)), s₁)) :
    Out.kernel <$> Concurrency.run (launchProg (H := Mem) cfg m k) po (launchInit args s₀) =
      T.prepend (tagEv .root l ++ [(.root, .spawn kTid)])
        (T.mapEv tagK ((iter (haveI : Who := Who.launched kTid (c.ctx 0); kstep cfg m kTid)
          (.call ct [])).run (po.thr kTid)
          (launchChild c tabs 0 s₁)) >>= kernelEnd) := by
  rw [Concurrency.run, launch_one_start cfg m k po args s₀ c hc hbs h2 h3 hst, map_eq_pure_bind,
    T.prepend_bind, ← map_eq_pure_bind, launch_one cfg m k hm hb]

/-! ## A launch whose arrivals are uniform never diverges

FVM's theory of uniform arrivals (`FVM/Libraries/Concurrency/Pool/Barrier/Uniform.lean`) holds of
any pool program: if every reachable configuration has uniform arrivals under a key function `κ`
(`ArrUniform`), no run diverges (`no_diverge`). A kernel whose control flow is uniform across the
group gives it, each thread reaching the same dynamic instance of a barrier call (`barKey`) at each
phase. A launch starts with no barrier (`launchInit`), so a launch whose arrivals stay uniform never
diverges (`launch_no_diverge`).

The uniformity follows from a property of each thread's steps (`GoodSteps`, `arrUniform_of_good`),
which a kernel's code gives when each thread reaches each barrier at one dynamic instance
(`launch_arrUniform_leaf`) or no barrier at all (`launch_arrUniform_noBarrier`). A barrier reached
at several instances (a call in a loop) needs the key of each phase: it follows from each thread's
steps with the slots it holds (`PhSteps`, `arrUniform_of_phSteps`), the barrier supplying the
group's count (`launch_phSteps`, below). -/

/-- **A launch whose arrivals stay uniform never diverges** (docs: threads and GPU launches,
"Barriers"): when every configuration the launch of kernel `k` reaches has uniform arrivals under
`κ`, no thread of any reachable configuration faults with `BarFail.diverge`, whatever the
schedule. -/
theorem launch_no_diverge [LShared H] [HeapMem H] (cfg : SemCfg) (m : Module) (k : FnId) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H)) (κ : Tid → Nat → BKey)
    (hu : ∀ l k', Reach (launchProg cfg m k) po (launchInit args s) l k' → ArrUniform κ k')
    {l l' : List (Ev Event (LShared.Ev (Regioned H)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg m k) po (launchInit args s) l k₁)
    (he : MoveFault (launchProg cfg m k) po k₁ i l' (.bar b .diverge) k₂) : False :=
  no_diverge (KeysOk.of_nil rfl) hu hr he

/-! ## Uniform arrivals from a kernel's code

The launch's steps keep a predicate on its controls (`GoodSteps`) that a kernel's code gives, for
two kinds of kernel:

* **a kernel with no barrier call** (`Module.usesBarrier` false, and no thread-library call): no
  thread ever waits at a barrier, so the arrivals are uniform under any `κ`
  (`launch_arrUniform_noBarrier`), the smoke instance of `launch_no_diverge`'s hypothesis;
* **a kernel that calls only intrinsics** (`Module.leafCalls`: no `call` or `invoke` of a defined
  or external function), so that each launched thread's machine runs the kernel's one activation
  and never pushes another (`LeafSt`, `mstep_leaf`), **and whose barrier calls all have one key**
  `K` (`barKey_of_site`: one barrier site, in a block no loop contains). Every arrival then carries
  `K` (`gstep_leaf`), so the arrivals are uniform under `κ b n = K` (`launch_arrUniform_leaf`), and
  no run diverges, under any schedule (`launch_no_diverge_leaf`). `swap`, written as a module
  term, is one (`LLVM2Lean/Tests/IR/Concurrency/Launch/Uniform.lean`).

A thread's step is read through `Yields` (every value a computation returns satisfies a
predicate), at every oracle and state, so the other threads' interleaving never enters. Not
covered: a kernel that calls a defined or external function (its activations push frames, whose
sites enter the keys, `barKey`), and a barrier call inside a loop (its key changes with the
iteration, so an arrival's key depends on the phase: `PhSteps`, and the section `PhaseLaunch`
below). -/

/-- **Every value `x` returns satisfies `P`**, whatever the oracle and the state: a partial
correctness postcondition on the values only (errors and divergence are unconstrained). It is
`Rets P x` (`FVM/Core/Effects/Rets.lean`) with the computation first, as a `do` block reads; its
lemmas follow the shape of one (`bind`, `pure`, `throw`, branches). -/
abbrev Yields {ε σ E α : Type} (x : SemM ε σ E α) (P : α → Prop) : Prop :=
  Rets P x

namespace Yields

variable {ε σ E α β : Type} {x : SemM ε σ E α} {P : β → Prop}

theorem pure' {a : β} (h : P a) : Yields (pure a : SemM ε σ E β) P :=
  Rets.pure h

theorem throw' {e : ε} : Yields (throw e : SemM ε σ E β) P :=
  Rets.throw e

theorem bind {f : α → SemM ε σ E β} {Q : α → Prop} (hx : Yields x Q)
    (hf : ∀ a, Q a → Yields (f a) P) : Yields (x >>= f) P :=
  Rets.bind_of hx hf

theorem bind_any {f : α → SemM ε σ E β} (hf : ∀ a, Yields (f a) P) : Yields (x >>= f) P :=
  Rets.bind hf

theorem map {g : α → β} {Q : α → Prop} (hx : Yields x Q) (hg : ∀ a, Q a → P (g a)) :
    Yields (g <$> x) P := by
  rw [map_eq_pure_bind]; exact bind hx fun a ha => pure' (hg a ha)

theorem ite' {c : Prop} [Decidable c] {a b : SemM ε σ E β} (ha : c → Yields a P)
    (hb : ¬ c → Yields b P) : Yields (if c then a else b) P := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem dite' {c : Prop} [Decidable c] {a : c → SemM ε σ E β} {b : ¬ c → SemM ε σ E β}
    (ha : ∀ h, Yields (a h) P) (hb : ∀ h, Yields (b h) P) :
    Yields (if h : c then a h else b h) P := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]; exact ha h
  · simp only [h, ↓reduceDIte]; exact hb h

end Yields

/-- Steps through a `do` block whose every value satisfies the goal's predicate: throws, binds
whose intermediate value the predicate does not need, branches, and the final `pure`, leaving the
predicate on each returned value. -/
local macro "yields_steps" : tactic => `(tactic| repeat' (first
  | exact Yields.throw'
  | refine Yields.bind_any fun _ => ?_
  | refine Yields.pure' ?_
  | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | (dsimp only; done)
  | split))

theorem Yields.mono {ε σ E α : Type} {x : SemM ε σ E α} {P Q : α → Prop} (h : Yields x P)
    (hpq : ∀ a, P a → Q a) : Yields x Q :=
  fun o s l a s' hr => hpq a (h o s l a s' hr)

theorem Yields.run {ε σ E α : Type} {x : SemM ε σ E α} {P : α → Prop} (h : Yields x P) {o : Orc}
    {s s' : σ} {l : List E} {a : α} (hr : x.run o s = .ret l (.ok a, s')) : P a :=
  h o s l a s' hr

section Leaf
variable [LHeap H]

/-- `Module.func?` returns the module's function. -/
theorem func?_yields (m : Module) (f : FnId) :
    Yields (m.func? (H := H) f) (fun fn => m.funcs[f]? = some fn) := by
  unfold Module.func?
  split
  · rename_i fn h; exact Yields.pure' h
  · exact Yields.throw'

/-- `Func.block?` returns the function's block. -/
theorem block?_yields (fn : Func) (l : Label) :
    Yields (fn.block? (H := H) l) (fun b => fn.blocks[l]? = some b) := by
  unfold Func.block?
  split
  · rename_i b h; exact Yields.pure' h
  · exact Yields.throw'

/-- A jump stays in a defined function's frame. -/
theorem takeJump_yields {w : Who} (fn : Func) (fr : FnFrame) (ρ : Env) (v p : List Val) (j : Jump) :
    Yields (takeJump (H := H) fn fr ρ v p j) (fun r => ∃ x, r = .fn x) := by
  unfold takeJump
  yields_steps
  all_goals exact ⟨_, rfl⟩

/-- **A call of an intrinsic runs in its caller's step**: `beginCall` returns its value, never a
call to push. -/
theorem beginCall_intrinsic {w : Who} (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) {c : Call}
    {x : Intrinsic} (hc : c.callee = .intrinsic x) :
    Yields (beginCall (H := H) cfg m fn ρ c) (fun r => ∃ v, r = .inr v) := by
  unfold beginCall
  simp only [hc]
  yields_steps
  all_goals exact ⟨_, rfl⟩

/-- The call of a defined function starts that function's frame. -/
theorem init_yields {w : Who} (cfg : SemCfg) (m : Module) {ct : CallTarget} {f : FnId}
    (h : ct.code = .fn f) : Yields (init (H := H) cfg m ct) (fun r => ∃ x, r = .fn x) := by
  unfold init
  simp only [h]
  yields_steps
  all_goals exact ⟨_, rfl⟩

/-- A return ends the frame with a result. -/
theorem leave_yields {w : Who} (fn : Func) (ρ : Env) (r : Ret) :
    Yields (leave (H := H) fn ρ r) (fun x => ∃ r', x = .inr (.inl r')) := by
  unfold leave
  yields_steps
  all_goals exact ⟨_, rfl⟩

section
variable [Who]

/-- Whether a callee is an intrinsic, run in its caller's step (`beginCall`). -/
def Callee.isIntrinsic : Callee → Bool
  | .intrinsic _ => true
  | _ => false

/-- An instruction that calls nothing but an intrinsic. -/
def Inst.leafCall : Inst → Bool
  | .call c => c.callee.isIntrinsic
  | _ => true

/-- A terminator that calls nothing but an intrinsic. -/
def Term.leafCall : Term → Bool
  | .invoke c _ _ => c.callee.isIntrinsic
  | _ => true

/-- **The module calls only intrinsics**: every `call` instruction and every `invoke` names an
intrinsic, which runs in its caller's step, so no step pushes an activation. -/
def Module.leafCalls (m : Module) : Bool :=
  m.funcs.toList.all fun fn => fn.blocks.toList.all fun b =>
    b.insts.all Inst.leafCall && b.term.leafCall

end

theorem Callee.isIntrinsic_eq {c : Callee} (h : c.isIntrinsic = true) : ∃ x, c = .intrinsic x := by
  cases c with
  | intrinsic x => exact ⟨x, rfl⟩
  | _ => cases h

theorem Module.leafCalls_block {m : Module} (h : m.leafCalls = true) {f : FnId} {fn : Func}
    {l : Label} {b : Block} (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) :
    (∀ i ∈ b.insts, i.leafCall = true) ∧ b.term.leafCall = true := by
  simp only [Module.leafCalls, List.all_eq_true, Bool.and_eq_true] at h
  exact h fn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf)) b
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))

theorem Module.leafCalls_call {m : Module} (h : m.leafCalls = true) {f : FnId} {fn : Func}
    {l : Label} {b : Block} {pc : Nat} {c : Call} (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) (hc : b.insts[pc]? = some (.call c)) :
    ∃ x, c.callee = .intrinsic x :=
  Callee.isIntrinsic_eq ((Module.leafCalls_block h hf hb).1 _ (List.mem_of_getElem? hc))

theorem Module.leafCalls_invoke {m : Module} (h : m.leafCalls = true) {f : FnId} {fn : Func}
    {l : Label} {b : Block} {c : Call} {n u : Jump} (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) (ht : b.term = .invoke c n u) :
    ∃ x, c.callee = .intrinsic x := by
  have := (Module.leafCalls_block h hf hb).2
  rw [ht] at this
  exact Callee.isIntrinsic_eq this

section
variable [Who]

/-- **A step of a defined function's frame that pushes nothing**: a frame of a defined function,
or a result. -/
def LeafRes : StepRes → Prop
  | .inl (.fn _) => True
  | .inr (.inl _) => True
  | _ => False

end

/-- `yields_steps` through `fnStep`'s jumps (`takeJump`) and returns (`leave`). -/
local macro "leaf_steps" : tactic => `(tactic| repeat' (first
  | exact Yields.throw'
  | exact (leave_yields _ _ _).mono fun _ ⟨_, h⟩ => h ▸ trivial
  | (refine Yields.bind (takeJump_yields _ _ _ _ _ _) fun _ h => ?_; obtain ⟨_, h⟩ := h; subst h)
  | refine Yields.bind_any fun _ => ?_
  | refine Yields.pure' ?_
  | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | split
  | trivial
  | dsimp only))

/-- **A frame step of a module that calls only intrinsics pushes no frame.** -/
theorem fnStep_leaf {w : Who} (cfg : SemCfg) {m : Module} (hl : m.leafCalls = true) (fr : FnFrame) :
    Yields (fnStep (H := H) cfg m fr) LeafRes := by
  unfold fnStep
  refine Yields.bind (func?_yields m fr.fn) fun fn hfn => ?_
  refine Yields.bind (block?_yields fn fr.blk) fun b hb => ?_
  split
  · rename_i c hc
    obtain ⟨x, hx⟩ := Module.leafCalls_call hl hfn hb hc
    refine Yields.bind (beginCall_intrinsic cfg m fn _ hx) fun r hr => ?_
    obtain ⟨v, rfl⟩ := hr
    exact Yields.pure' trivial
  · exact Yields.bind_any fun _ => Yields.pure' trivial
  · exact Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.pure' trivial
  · split
    case h_9 c n u ht =>
      obtain ⟨x, hx⟩ := Module.leafCalls_invoke hl hfn hb ht
      refine Yields.bind (beginCall_intrinsic cfg m fn _ hx) fun r hr => ?_
      obtain ⟨v, rfl⟩ := hr
      leaf_steps
    all_goals leaf_steps


section
variable [Who]

/-- **A launched thread's machine state in a kernel that calls only intrinsics**: the call of a
defined function on an empty stack, its activation running alone, or its result. -/
def LeafSt : KSt → Prop
  | .call ct [] => ∃ f, ct.code = .fn f
  | .exec (.fn _) [] => True
  | .ret _ [] => True
  | _ => False

end

/-- **A machine step from a state of depth one stays at depth one**, in a module that calls only
intrinsics. -/
theorem mstep_leaf {w : Who} (cfg : SemCfg) {m : Module} (hl : m.leafCalls = true) {s : KSt}
    (hs : LeafSt s) :
    Yields (mstep (sem (H := H) cfg m) s) (fun x => ∀ s', x = .inl s' → LeafSt s') := by
  rcases s with ⟨ct, _ | _⟩ | ⟨fr | fr, _ | _⟩ | ⟨r, _ | _⟩
  · obtain ⟨f, hf⟩ := hs
    rw [mstep_call]
    exact Yields.map (init_yields cfg m hf) fun _ ⟨x, hx⟩ s' h => by subst hx; cases h; trivial
  · exact False.elim hs
  · rw [mstep_exec]
    refine Yields.map (Q := LeafRes) (fnStep_leaf cfg hl fr) fun r hr s' h => ?_
    rcases r with (f' | e) | (r | ⟨c, susp⟩)
    · cases h; trivial
    · exact False.elim hr
    · cases h; trivial
    · exact False.elim hr
  · exact False.elim hs
  · exact False.elim hs
  · exact False.elim hs
  · rw [mstep_ret_nil]
    exact Yields.pure' fun _ h => by cases h
  · exact False.elim hs

end Leaf

section LeafThread
variable [LShared H]

/-- A machine state of depth one is at no thread-library call (that needs an environment
frame). -/
theorem threadCallAt?_leaf (m : Module) {s : KSt} (hs : LeafSt s) : threadCallAt? m s = none := by
  rcases s with ⟨ct, _ | _⟩ | ⟨fr | fr, _ | _⟩ | ⟨r, _ | _⟩
  all_goals first | rfl | exact False.elim hs

/-- **A launched thread's machine step stays at depth one** (`machStep`, `mstep_leaf`). -/
theorem machStep_leaf {w : Who} (cfg : SemCfg) {m : Module} (hl : m.leafCalls = true) (t : Tid) {s : KSt}
    (hs : LeafSt s) :
    Yields (machStep (H := H) cfg m t s) (fun x => ∀ s', x = .inl s' → LeafSt s') := by
  unfold machStep
  refine Yields.bind_any fun _ => Yields.bind (mstep_leaf cfg hl hs) fun x hx => ?_
  yields_steps
  all_goals exact hx

section
variable [Who]

/-- **A launched thread's step's end, in a kernel that calls only intrinsics**: a machine state
of depth one, or the end. -/
def TGood : Next (StG H) (LShared.Sh H) (TCtlG H) Ret → Prop
  | .cont (.mach s) => LeafSt s
  | .done _ => True
  | _ => False

end

/-- **A launched thread's pool step from depth one** goes on at depth one or ends. -/
theorem tstepT_leaf {w : Who} (cfg : SemCfg) {m : Module} (hl : m.leafCalls = true) (t : Tid) {s : KSt}
    (hs : LeafSt s) : Yields (tstepT (H := H) cfg m t (.mach s)) TGood := by
  unfold tstepT
  refine Yields.bind_any fun _ => ?_
  simp only [threadCallAt?_leaf m hs]
  refine Yields.bind (machStep_leaf cfg hl t hs) fun x hx => ?_
  rcases x with s' | r
  · exact Yields.pure' (hx s' rfl)
  · unfold threadEnd
    yields_steps
    all_goals trivial

section
variable [Who]

/-- **The launch's controls in a kernel that calls only intrinsics**: the host's, at the kernel's
call of a defined function, and the launched threads' machine states of depth one. -/
def LGood : LCtl H → Prop
  | .start _ => True
  | .spawning _ ct _ _ => ∃ f, ct.code = .fn f
  | .creating _ ct _ => ∃ f, ct.code = .fn f
  | .joining _ _ => True
  | .thr _ _ (.mach s) => LeafSt s
  | .thr _ _ _ => False
  | .fin _ => True

/-- **The launch's barrier requests with the key `K`**: every arrival carries `K`; no test,
free or rendezvous request (the launch makes none). -/
def LBar (K : BKey) : BarReq (LCtl H) → Prop
  | .new _ _ f _ => ∀ b, LGood (f b)
  | .arrive _ key c _ => key = K ∧ LGood c
  | .phase _ _ c => LGood c
  | .drop _ _ c => LGood c
  | .test .. => False
  | .free .. => False
  | .rdv _ => False

end

/-- The pool's answers to the launch's barrier requests resume at the launch's controls. -/
theorem lBar_good (K : BKey) : GoodBar (LGood (H := H)) (LBar K) := by
  intro q hq
  cases q with
  | new n s f e => exact hq
  | arrive b key c opt =>
    show if opt.wait then ∀ n, LBar K (.phase b n c) else LGood c
    split
    · exact fun _ => hq.2
    · exact hq.2
  | phase b n c => exact hq
  | drop b kd c => exact hq
  | test b sel k => exact hq.elim
  | free b c => exact hq.elim
  | rdv q => exact hq.elim

/-- `gafter` lifts a thread's step's end to the launch's controls: a return drops the barrier slot
then ends (`LCtl.fin`). -/
theorem gafter_leaf (K : BKey) {p : GpuCtx} {g : BarBook}
    {n : Next (StG H) (LShared.Sh H) (TCtlG H) Ret} (hn : TGood n) :
    GoodNext (LGood (H := H)) (LBar K) (gafter p g n) := by
  rcases n with c | r | _ | _
  · rcases c with _ | s | _ | _ | _
    · exact False.elim hn
    · exact hn
    · exact False.elim hn
    · exact False.elim hn
    · exact False.elim hn
  · simp only [gafter]
    split <;> trivial
  · exact False.elim hn
  · exact False.elim hn

/-- **An arrival carries the key of its call's dynamic instance** (`barKey`) at the thread's
bookkeeping, and resumes at the same machine state with the call marked answered. -/
theorem barArrive_yields {w : Who} (m : Module) (t : Tid) (p : GpuCtx) (g : BarBook) (s : KSt)
    (f : FnFrame) (st : List CallFrame) (c : Call) :
    Yields (barArrive (H := H) m t p g s f st c) (fun n => ∃ b, g.bars.head? = some b ∧
      n = .block (.bar (.arrive b (barKey m g f st) (.thr p g.pass (.mach s))))) := by
  unfold barArrive
  yields_steps
  all_goals exact ⟨_, by assumption, rfl⟩

/-- `barrierAt?` returns the running frame and the stack below it. -/
theorem barrierAt?_exec {m : Module} {f₀ f : FnFrame} {st₀ st : List CallFrame} {c : Call}
    (h : barrierAt? m (.exec (.fn f₀) st₀) = some (f, st, c)) : f = f₀ ∧ st = st₀ := by
  unfold barrierAt? at h
  revert h
  repeat' split
  all_goals intro h
  all_goals simp_all

/-- A machine state of depth one at a barrier call: the kernel's frame, nothing below it. -/
theorem barrierAt?_leaf {m : Module} {s : KSt} {f : FnFrame} {st : List CallFrame} {c : Call}
    (hs : LeafSt s) (hb : barrierAt? m s = some (f, st, c)) :
    s = .exec (.fn f) [] ∧ st = [] := by
  rcases s with ⟨ct, _ | _⟩ | ⟨fr | fr, _ | _⟩ | ⟨r, _ | _⟩
  · cases hb
  · exact False.elim hs
  · exact ⟨by rw [(barrierAt?_exec hb).1], (barrierAt?_exec hb).2⟩
  · exact False.elim hs
  · exact False.elim hs
  · exact False.elim hs
  · cases hb
  · exact False.elim hs

/-- **A launched thread's barrier-aware step from depth one** (`gstep`): its arrivals carry `K`,
every other end goes on at depth one, drops its slot or ends. -/
theorem gstep_leaf (cfg : SemCfg) {m : Module} (hl : m.leafCalls = true) {K : BKey}
    (hK : ∀ f g c, barrierAt? m (.exec (.fn f) []) = some (f, [], c) → barKey m g f [] = K)
    (t : Tid) (p : GpuCtx) (g : BarBook) {s : KSt} (hs : LeafSt s) :
    Yields (gstep (H := H) cfg m t p g (.mach s)) (GoodNext (LGood (H := H)) (LBar K)) := by
  unfold gstep
  dsimp only
  split
  · rename_i f st call hb
    obtain ⟨rfl, rfl⟩ := barrierAt?_leaf hs hb
    refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
    · exact Yields.map (tstepT_leaf cfg hl t hs) fun _ hn => gafter_leaf K hn
    · exact (barArrive_yields m t p g _ f [] call).mono fun _ ⟨b, _, h⟩ => h ▸ ⟨hK f g call hb, hs⟩
  · exact Yields.bind (tstepT_leaf cfg hl t hs) fun _ hn => Yields.pure' (gafter_leaf K hn)

end LeafThread

section LeafLaunch
variable [LShared H] [HeapMem H]

omit [HeapMem H] in
/-- The host's setup calls the kernel, a defined function. -/
theorem launchSetup_yields {w : Who} (m : Module) (k : FnId) (c : LaunchCfg) (args : MG H (List Val)) :
    Yields (launchSetup m k c args) (fun p => p.1.code = .fn k) := by
  unfold launchSetup
  yields_steps
  all_goals rfl

omit [HeapMem H] in
/-- The host's first step goes on at the kernel's call (`creating`, `spawning`) or fails the
launch. -/
theorem hostStart_leaf {w : Who} (m : Module) (k : FnId) (args : MG H (List Val)) (K : BKey) :
    Yields (hostStart m k args) (GoodNext (LGood (H := H)) (LBar K)) := by
  unfold hostStart
  split
  · refine Yields.bind_any fun c => ?_
    refine Yields.ite' (fun _ => Yields.pure' trivial) (fun _ => ?_)
    refine Yields.bind (launchSetup_yields m k c args) fun ⟨ct, tabs⟩ hp => ?_
    yields_steps
    all_goals exact ⟨k, hp⟩
  · exact Yields.throw'

omit [HeapMem H] in
/-- The host's spawns start the threads at the kernel's call. -/
theorem hostSpawn_leaf (c : LaunchCfg) {ct : CallTarget} (tabs : List Addrs) (i : Nat) (K : BKey)
    (h : ∃ f, ct.code = .fn f) :
    Yields (hostSpawn (H := H) c ct tabs i) (GoodNext (LGood (H := H)) (LBar K)) := by
  unfold hostSpawn FVM.GpuKit.hostSpawn
  yields_steps
  all_goals first | trivial | exact ⟨h, fun _ => h⟩

/-- **The launch's steps keep the controls of a kernel that calls only intrinsics**, every
arrival carrying `K` when every barrier call the kernel's activation can be at has key `K`. -/
theorem launch_goodSteps (cfg : SemCfg) {m : Module} (k : FnId) (hl : m.leafCalls = true)
    {K : BKey}
    (hK : ∀ f g c, barrierAt? m (.exec (.fn f) []) = some (f, [], c) → barKey m g f [] = K) :
    GoodSteps (launchProg (H := H) cfg m k) LGood (LBar K) := by
  intro i c o s l nx s' hc hrun
  refine Yields.run ?_ hrun
  show Yields (lstep cfg m k i c) _
  rcases c with args | ⟨c, ct, tabs, j⟩ | ⟨n, j⟩ | ⟨p, g, c⟩ | ⟨c, ct, tabs⟩ | r
  · exact hostStart_leaf m k args K
  · exact hostSpawn_leaf c tabs j K hc
  · refine Yields.pure' ?_
    unfold hostJoin FVM.GpuKit.hostJoin
    split
    · exact fun _ => trivial
    · trivial
  · rcases c with _ | s | _ | _ | _
    all_goals try exact False.elim hc
    refine Yields.ite' (fun _ => gstep_leaf cfg hl hK i p g hc) (fun _ => ?_)
    refine Yields.map (tstepT_leaf cfg hl i hc) fun n hn => ?_
    rcases n with c | r | _ | _
    · rcases c with _ | s | _ | _ | _
      all_goals first | exact False.elim hn | exact hn
    · trivial
    · exact False.elim hn
    · exact False.elim hn
  · refine Yields.pure' ?_
    unfold hostCreate FVM.GpuKit.hostCreate
    split
    · exact fun _ => hc
    · exact hc
  · exact Yields.pure' trivial

/-- **The launch of a kernel that calls only intrinsics, whose barrier calls all have key `K`,
has uniform arrivals in every reachable configuration**, under `κ b n = K`. -/
theorem launch_arrUniform_leaf (cfg : SemCfg) {m : Module} (k : FnId) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H)) {K : BKey}
    (hl : m.leafCalls = true)
    (hK : ∀ f g c, barrierAt? m (.exec (.fn f) []) = some (f, [], c) → barKey m g f [] = K)
    {l : List (Ev Event (LShared.Ev (Regioned H)))} {k' : Cfg _ _ _ _ _}
    (hr : Reach (launchProg cfg m k) po (launchInit args s) l k') :
    ArrUniform (fun _ _ => K) k' :=
  arrUniform_of_good (B := LBar K) (K := fun _ => K) (fun _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
    (goodCfg_reach (lBar_good K) (launch_goodSteps cfg k hl hK)
      (GoodCfg.init (c₀ := LCtl.start args) trivial) hr)

/-- **A launch of a kernel that calls only intrinsics, whose barrier calls all have one key,
never diverges** (`launch_no_diverge`, its uniformity discharged by `launch_arrUniform_leaf`). -/
theorem launch_no_diverge_leaf (cfg : SemCfg) {m : Module} (k : FnId) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H)) {K : BKey}
    (hl : m.leafCalls = true)
    (hK : ∀ f g c, barrierAt? m (.exec (.fn f) []) = some (f, [], c) → barKey m g f [] = K)
    {l l' : List (Ev Event (LShared.Ev (Regioned H)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg m k) po (launchInit args s) l k₁)
    (he : MoveFault (launchProg cfg m k) po k₁ i l' (.bar b .diverge) k₂) : False :=
  launch_no_diverge cfg m k po args s _
    (fun _ _ h => launch_arrUniform_leaf cfg k po args s hl hK h) hr he

end LeafLaunch

/-! ### One barrier call outside loops -/

/-- **The barrier calls of a module**: function, block and instruction index of each. -/
def Module.barrierSites (m : Module) : List (FnId × Label × Nat) :=
  (List.range m.funcs.size).flatMap fun i =>
    match m.funcs[i]? with
    | none => []
    | some fn => (List.range fn.blocks.size).flatMap fun j =>
      match fn.blocks[j]? with
      | none => []
      | some b => (List.range b.insts.length).filterMap fun p =>
        if (b.insts[p]?.map Inst.isBarrier) = some true then some (i, j, p) else none

theorem Module.mem_barrierSites {m : Module} {f f' : FnFrame} {st st' : List CallFrame}
    {c : Call} (h : barrierAt? m (.exec (.fn f) st) = some (f', st', c)) :
    (f.fn, f.blk, f.pc) ∈ m.barrierSites := by
  simp only [barrierAt?] at h
  revert h
  split
  · rename_i fn hf
    split
    · rename_i b hb
      split
      · rename_i c' hc
        intro h
        have hbar : c'.isBarrier = true := by
          by_cases hx : c'.isBarrier = true
          · exact hx
          · simp [hx] at h
        simp only [Module.barrierSites, List.mem_flatMap, List.mem_range]
        refine ⟨f.fn, (Array.getElem?_eq_some_iff.mp hf).1, ?_⟩
        simp only [hf, List.mem_flatMap, List.mem_range]
        refine ⟨f.blk, (Array.getElem?_eq_some_iff.mp hb).1, ?_⟩
        simp only [hb, List.mem_filterMap, List.mem_range]
        refine ⟨f.pc, (List.getElem?_eq_some_iff.mp hc).1, ?_⟩
        simp [hc, Inst.isBarrier, hbar]
      · intro h; cases h
    · intro h; cases h
  · intro h; cases h

/-- **A barrier call at the module's only barrier site, in a block no loop contains, has one key**:
the site's, whatever the iteration counts. -/
theorem barKey_of_site {m : Module} {fn blk pc : Nat}
    (hs : ∀ x ∈ m.barrierSites, x = (fn, blk, pc))
    (hloop : ((m.funcs[fn]?.map (·.loopsAround blk)).getD []) = []) (f : FnFrame) (g : BarBook)
    (c : Call) (h : barrierAt? m (.exec (.fn f) []) = some (f, [], c)) :
    barKey m g f [] = flatKey [[0, fn, blk, pc]] := by
  have he := hs _ (Module.mem_barrierSites h)
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  simp only [barKey, barInst, stackInst, frameInst, List.length_nil, Nat.zero_add, h1, h2, h3,
    hloop, List.flatMap_nil, List.append_nil]

/-- **A barrier call at the module's only barrier site, in a block one loop contains, has the key
of the loop's iteration count**: the site's, then the header `h` with the count `g.iter 1 h` of
the kernel's activation. The key of a thread's `n`-th arrival is then `flatKey [[0, fn, blk, pc,
h, n]]` when it reaches the call at iteration `n`: what `launch_phSteps`'s `hT` asks of a kernel
that reaches the call once per iteration. -/
theorem barKey_of_site_loop {m : Module} {fn blk pc h : Nat}
    (hs : ∀ x ∈ m.barrierSites, x = (fn, blk, pc))
    (hloop : ((m.funcs[fn]?.map (·.loopsAround blk)).getD []) = [h]) (f : FnFrame) (g : BarBook)
    (c : Call) (hb : barrierAt? m (.exec (.fn f) []) = some (f, [], c)) :
    barKey m g f [] = flatKey [[0, fn, blk, pc, h, g.iter 1 h]] := by
  have he := hs _ (Module.mem_barrierSites hb)
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  simp only [barKey, barInst, stackInst, frameInst, List.length_nil, Nat.zero_add, h1, h2, h3,
    hloop, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]

section NoBarLaunch
variable [LShared H] [HeapMem H]

section
variable [Who]

/-- **The launch's controls in a module without barrier calls**: no barrier creation, and the
launched threads on the machine. -/
def NGood : LCtl H → Prop
  | .creating _ _ _ => False
  | .thr _ _ (.mach _) => True
  | .thr _ _ _ => False
  | _ => True

end

/-- **The launch of a module that calls no barrier and no thread-library function never makes a
barrier request** (`GoodSteps` with no request admitted). -/
theorem launch_goodSteps_noBarrier (cfg : SemCfg) {m : Module} (k : FnId)
    (hb : m.usesBarrier = false) (hm : m.threaded = false) :
    GoodSteps (launchProg (H := H) cfg m k) NGood (fun _ => False) := by
  intro i c o s l nx s' hc hrun
  refine Yields.run ?_ hrun
  show Yields (lstep cfg m k i c) _
  rcases c with args | ⟨c, ct, tabs, j⟩ | ⟨n, j⟩ | ⟨p, g, c⟩ | ⟨c, ct, tabs⟩ | r
  · show Yields (haveI : Who := Who.ofTid i; hostStart m k args) _
    rw [hostStart_noBarrier hb]
    yields_steps
    all_goals trivial
  · show Yields (hostSpawn c ct tabs j) _
    unfold hostSpawn FVM.GpuKit.hostSpawn
    yields_steps
    all_goals first | trivial | exact ⟨trivial, fun _ => trivial⟩
  · refine Yields.pure' ?_
    unfold hostJoin FVM.GpuKit.hostJoin
    split
    · exact fun _ => trivial
    · trivial
  · rcases c with _ | s | _ | _ | _
    all_goals try exact False.elim hc
    rw [lstep_thr_noBarrier cfg hb]
    refine Yields.map (Q := fun n =>
      GoodNext (NGood (H := Regioned H)) (fun _ => False) (Next.mapCtl (LCtl.thr p g) n)) ?_
      fun _ h => h
    unfold tstepT
    simp only [threadCallAt?_eq_none hm]
    yields_steps
    all_goals try trivial
    all_goals unfold threadEnd
    all_goals yields_steps
    all_goals trivial
  · exact False.elim hc
  · exact Yields.pure' trivial

/-- **The smoke instance of the uniformity hypothesis**: the launch of a module that calls no
barrier (and no thread-library function) has uniform arrivals in every reachable configuration,
under any `κ`, since no thread ever waits at a barrier. -/
theorem launch_arrUniform_noBarrier (cfg : SemCfg) {m : Module} (k : FnId) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H)) (κ : Tid → Nat → BKey)
    (hb : m.usesBarrier = false) (hm : m.threaded = false)
    {l : List (Ev Event (LShared.Ev (Regioned H)))} {k' : Cfg _ _ _ _ _}
    (hr : Reach (launchProg cfg m k) po (launchInit args s) l k') : ArrUniform κ k' :=
  arrUniform_of_noBar (goodCfg_reach (fun _ h => h.elim) (launch_goodSteps_noBarrier cfg k hb hm)
    (GoodCfg.init (c₀ := LCtl.start args) trivial) hr)

end NoBarLaunch


/-! ### Barriers in loops: the launch's slots

A launch keeps the slots of `PhSteps` on its host's side, for every kernel that calls the barrier
(`host_phSteps`): the host holds none before its setup; each creation gives it every slot of the
new group barrier, one per thread of the group; each spawn hands thread `i` its group's slot
(`LaunchCfg.slotOf`), the host keeping those of the threads after it (`launchSlots`); the joins
hold none. So the group's property, every member arriving once per phase, holds of every launch,
and what is left to a kernel is a property of each launched thread's steps alone
(`launch_phSteps`, its `h₀` and `hT`): a launched thread starts in `T` with its group's slot, and
its steps from `T` keep the slot, its `n`-th arrival carrying `K b n`. Uniform arrivals follow
(`launch_arrUniform_phase`), and no divergence (`launch_no_diverge_phase`).

`hT` for a kernel: a launched thread's slot names the barrier of its bookkeeping (`BarBook.bars`),
and for a barrier call in a loop the key reads the iteration counts kept there (`BarBook.iter`,
`barKey`). The bookkeeping is in the thread's control (`LCtl.thr`), which only the launch's own
steps change (`countEdge`, `BarBook.pass`, `callBook`), so no machine step can touch it; the
reduction of `hT` to properties of the machine's steps is `IR/Concurrency/GpuFrame.lean`'s
(`gstep_phNext`, `launch_no_diverge_frame`). -/

/-- The slot launched thread `j` is given: its group's barrier, at count `0`; none when the launch
made no barrier. -/
def LaunchCfg.slotOf (c : LaunchCfg) (j : Nat) : Slots :=
  (c.bars[j / c.groupSize]?.map (·, 0)).toList

/-- **The slots of the launch's threads `i, i+1, …`** at configuration `c`, which the host holds
before spawning thread `i`. -/
def launchSlots (c : LaunchCfg) (i : Nat) : Slots :=
  (List.range' i (c.threads - i)).flatMap c.slotOf

/-- Before spawning thread `i`, the host holds its slot, then those of the threads after it. -/
theorem launchSlots_lt {c : LaunchCfg} {i : Nat} (h : i < c.threads) :
    launchSlots c i = c.slotOf i ++ launchSlots c (i + 1) := by
  have : c.threads - i = (c.threads - (i + 1)) + 1 := by omega
  simp only [launchSlots, this, List.range'_succ, List.flatMap_cons]

/-- After the last spawn, the host holds no slot. -/
theorem launchSlots_ge {c : LaunchCfg} {i : Nat} (h : c.threads ≤ i) : launchSlots c i = [] := by
  simp [launchSlots, Nat.sub_eq_zero_of_le h]

/-- `flatMap` of functions that agree on the list. -/
private theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- `flatMap` of one constant element over `range n`. -/
private theorem flatMap_range_const {α : Type} (x : α) :
    ∀ n, (List.range n).flatMap (fun _ => [x]) = List.replicate n x
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_const x n, List.replicate_succ']
    rfl

/-- **Each group's barrier, once per thread of the group**, in thread order: the slots of every
thread of a launch whose barriers are all made. -/
theorem flatMap_replicate_eq (gs : Nat) : ∀ bars : List Tid,
    bars.flatMap (fun b => List.replicate gs (b, 0)) =
      (List.range (bars.length * gs)).flatMap fun j => (bars[j / gs]?.map (·, 0)).toList
  | [] => by simp
  | b :: bs => by
    rcases Nat.eq_zero_or_pos gs with h0 | hpos
    · subst h0; simp
    rw [List.flatMap_cons, flatMap_replicate_eq gs bs, List.length_cons, Nat.succ_mul,
      Nat.add_comm, List.range_add, List.flatMap_append, List.flatMap_map]
    congr 1
    · have : ∀ j ∈ List.range gs, ((b :: bs)[j / gs]?.map (·, 0)).toList = [(b, 0)] := by
        intro j hj
        rw [Nat.div_eq_of_lt (List.mem_range.mp hj)]; rfl
      rw [flatMap_congr' this, flatMap_range_const]
    · apply flatMap_congr'
      intro j _
      rw [Nat.add_div_left _ hpos]
      rfl

/-- With every barrier made, the host holds the slots of every thread before its spawns. -/
theorem launchSlots_zero {c : LaunchCfg} (h : c.bars.length = c.groups) :
    launchSlots c 0 = c.bars.flatMap fun b => List.replicate c.groupSize (b, 0) := by
  rw [flatMap_replicate_eq, h, launchSlots, Nat.sub_zero, List.range'_eq_map_range]
  simp only [Nat.zero_add, List.map_id', LaunchCfg.threads]
  rfl

section PhaseLaunch
variable [LShared H] [HeapMem H]

section
variable [Who]

/-- **The slots each control of a launch of kernel `k` holds**, the launched threads' given by `T`
at their places, bookkeeping and machine states: the host none before its setup; while creating
the barriers, every slot of each, one per thread of its group; while spawning thread `i`, those of
threads `i, i+1, …` (`launchSlots`); none while joining; a thread that has dropped its slot,
none. -/
def LPh (k : FnId) (T : Slots → GpuCtx → BarBook → StG H → KSt → Prop) :
    Slots → StG H → LCtl H → Prop
  | v, _, .start _ => v = []
  | v, _, .creating c ct _ =>
    v = c.bars.flatMap (fun b => List.replicate c.groupSize (b, 0)) ∧ c.bars.length ≤ c.groups ∧
      ct.code = .fn k
  | v, _, .spawning c ct _ i => v = launchSlots c i ∧ ct.code = .fn k
  | v, _, .joining _ _ => v = []
  | v, s, .thr p g (.mach ms) => T v p g s ms
  | _, _, .thr _ _ _ => False
  | v, _, .fin _ => v = []

end

omit [HeapMem H] in
/-- The host's configuration has no barrier yet. -/
theorem readLaunchCfg_yields : Yields (readLaunchCfg (H := H)) (fun c => c.bars = []) := by
  unfold readLaunchCfg
  yields_steps
  all_goals rfl

omit [HeapMem H] in
/-- **The launch's host keeps the slots**: its setup, its creations (each barrier's slots to the
host), its spawns (each thread its group's slot, `h₀` its control), its joins. -/
theorem host_phSteps (k : FnId) {T : Slots → GpuCtx → BarBook → StG H → KSt → Prop}
    {K : Tid → Nat → BKey} (m : Module) {v : Slots} {s : StG H} {c : LCtl H}
    (h₀ : ∀ (c : LaunchCfg) (ct : CallTarget) (tabs : List Addrs) (i : Nat) (s : StG H),
      ct.code = .fn k → i < c.threads →
        T (c.slotOf i) (c.ctx i) (c.book i) (launchChild c tabs i s) (.call ct []))
    (hc : LPh k T v s c) (hhost : ∀ p g ms, c ≠ .thr p g ms) (cfg : SemCfg) (t : Tid) :
    Yields (lstep cfg m k t c) fun nx => ∀ s', PhNext (LPh k T) K v s' nx := by
  rcases c with args | ⟨c, ct, tabs, j⟩ | ⟨n, j⟩ | ⟨p, g, c'⟩ | ⟨c, ct, tabs⟩ | r
  · have hv : v = [] := hc
    subst hv
    show Yields (haveI : Who := Who.ofTid t; hostStart m k args) _
    unfold hostStart
    split
    · refine Yields.bind readLaunchCfg_yields fun c hcb => ?_
      refine Yields.ite' (fun _ => Yields.pure' fun _ => trivial) (fun _ => ?_)
      refine Yields.bind (launchSetup_yields m k c args) fun ⟨ct, tabs⟩ hp => ?_
      yields_steps
      all_goals intro s'
      all_goals first
        | exact ⟨by simp [hcb], by simp [hcb], hp⟩
        | exact ⟨by simp [launchSlots, LaunchCfg.slotOf, hcb], hp⟩
    · exact Yields.throw'
  · obtain ⟨hv, hct⟩ := hc
    show Yields (hostSpawn c ct tabs j) _
    unfold hostSpawn FVM.GpuKit.hostSpawn
    refine Yields.bind_any fun s => Yields.pure' fun s' => ?_
    split
    · rename_i hj
      exact ⟨launchSlots c (j + 1), c.slotOf j, by rw [hv, launchSlots_lt hj],
        h₀ c ct tabs j s hct hj, fun _ => ⟨rfl, hct⟩⟩
    · rename_i hj
      show v = []
      rw [hv, launchSlots_ge (by omega)]
  · refine Yields.pure' fun s' => ?_
    show PhNext (LPh k T) K v s' (hostJoin n j)
    unfold hostJoin FVM.GpuKit.hostJoin; split
    · exact fun _ => hc
    · trivial
  · exact absurd rfl (hhost p g c')
  · obtain ⟨hv, hle, hct⟩ := hc
    refine Yields.pure' fun s' => ?_
    show PhNext (LPh k T) K v s' (hostCreate c ct tabs)
    unfold hostCreate FVM.GpuKit.hostCreate; split
    · intro b
      have hgs : ({ c with bars := c.bars ++ [b] } : LaunchCfg).groupSize = c.groupSize := rfl
      have hg : ({ c with bars := c.bars ++ [b] } : LaunchCfg).groups = c.groups := rfl
      refine ⟨?_, ?_, hct⟩
      · rw [hgs, hv, List.flatMap_append, List.flatMap_singleton]
      · rw [hg, List.length_append, List.length_singleton]; omega
    · exact ⟨by rw [hv, launchSlots_zero (by omega)], hct⟩
  · exact Yields.pure' fun _ => trivial

/-- **The launch's steps keep the slots** (`PhSteps`) of a module that calls the barrier, when
each launched thread starts in `T` with its group's slot (`h₀`) and its steps from `T` keep the
slots (`hT`): the host's part is `host_phSteps`; a launched thread's step is the barrier-aware
`gstep`. -/
theorem launch_phSteps (cfg : SemCfg) {m : Module} (k : FnId) (hb : m.usesBarrier = true)
    {T : Slots → GpuCtx → BarBook → StG (Regioned H) → KSt → Prop} {K : Tid → Nat → BKey}
    (h₀ : ∀ (c : LaunchCfg) (ct : CallTarget) (tabs : List Addrs) (i : Nat)
      (s : StG (Regioned H)), ct.code = .fn k → i < c.threads →
        T (c.slotOf i) (c.ctx i) (c.book i) (launchChild c tabs i s) (.call ct []))
    (hT : ∀ t p g v s mem ms o l nx s', T v p g s ms →
      (gstep cfg m t p g (.mach ms)).run o ((launchProg (H := H) cfg m k).L.set mem s) =
        .ret l (.ok nx, s') → PhNext (LPh k T) K v s' nx) :
    PhSteps (launchProg (H := H) cfg m k) (LPh k T) K := by
  intro t v c s mem o l nx s' hc hrun
  by_cases hthr : ∃ p g ms, c = .thr p g ms
  · obtain ⟨p, g, ms, rfl⟩ := hthr
    rcases ms with _ | ms | _ | _ | _
    all_goals try exact False.elim hc
    have : (launchProg (H := H) cfg m k).step t (.thr p g (.mach ms)) =
        gstep cfg m t p g (.mach ms) := by
      simp [launchProg, lstep, hb]
    rw [this] at hrun
    exact hT t p g v s mem ms o l nx s' hc hrun
  · exact Yields.run (host_phSteps k m h₀ hc (fun p g ms e => hthr ⟨p, g, ms, e⟩) cfg t) hrun s'

/-- **A launch whose threads keep their slots has uniform arrivals under `K`** in every reachable
configuration (`arrUniform_of_phSteps` at the launch's start, the host holding no slot). -/
theorem launch_arrUniform_phase (cfg : SemCfg) {m : Module} (k : FnId) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H)) (hb : m.usesBarrier = true)
    {T : Slots → GpuCtx → BarBook → StG (Regioned H) → KSt → Prop} {K : Tid → Nat → BKey}
    (h₀ : ∀ (c : LaunchCfg) (ct : CallTarget) (tabs : List Addrs) (i : Nat)
      (s : StG (Regioned H)), ct.code = .fn k → i < c.threads →
        T (c.slotOf i) (c.ctx i) (c.book i) (launchChild c tabs i s) (.call ct []))
    (hT : ∀ t p g v s mem ms o l nx s', T v p g s ms →
      (gstep cfg m t p g (.mach ms)).run o ((launchProg (H := H) cfg m k).L.set mem s) =
        .ret l (.ok nx, s') → PhNext (LPh k T) K v s' nx)
    {l : List (Ev Event (LShared.Ev (Regioned H)))} {k' : Cfg _ _ _ _ _}
    (hr : Reach (launchProg cfg m k) po (launchInit args s) l k') : ArrUniform K k' :=
  arrUniform_of_phSteps (launch_phSteps cfg k hb h₀ hT)
    (show LPh k T [] s (.start args) from rfl) hr

/-- **A launch whose threads keep their slots never diverges** (`launch_no_diverge`, its uniformity
discharged by `launch_arrUniform_phase`). -/
theorem launch_no_diverge_phase (cfg : SemCfg) {m : Module} (k : FnId) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H)) (hb : m.usesBarrier = true)
    {T : Slots → GpuCtx → BarBook → StG (Regioned H) → KSt → Prop} {K : Tid → Nat → BKey}
    (h₀ : ∀ (c : LaunchCfg) (ct : CallTarget) (tabs : List Addrs) (i : Nat)
      (s : StG (Regioned H)), ct.code = .fn k → i < c.threads →
        T (c.slotOf i) (c.ctx i) (c.book i) (launchChild c tabs i s) (.call ct []))
    (hT : ∀ t p g v s mem ms o l nx s', T v p g s ms →
      (gstep cfg m t p g (.mach ms)).run o ((launchProg (H := H) cfg m k).L.set mem s) =
        .ret l (.ok nx, s') → PhNext (LPh k T) K v s' nx)
    {l l' : List (Ev Event (LShared.Ev (Regioned H)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg m k) po (launchInit args s) l k₁)
    (he : MoveFault (launchProg cfg m k) po k₁ i l' (.bar b .diverge) k₂) : False :=
  launch_no_diverge cfg m k po args s K
    (fun _ _ h => launch_arrUniform_phase cfg k po args s hb h₀ hT h) hr he

end PhaseLaunch

end LLVM2Lean.IR
