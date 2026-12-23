import LLVM2Lean.IR.Concurrency.AccMode
import LLVM2Lean.IR.Concurrency.Label
import LLVM2Lean.IR.Concurrency.ThreadLib
import LLVM2Lean.IR.Concurrency.Thread
import LLVM2Lean.IR.Concurrency.ThreadReg
import LLVM2Lean.IR.Concurrency.ThreadSingle
import LLVM2Lean.IR.Concurrency.ThreadExec
import LLVM2Lean.IR.Concurrency.Rmw
import LLVM2Lean.IR.Concurrency.LogHeap
import LLVM2Lean.IR.Concurrency.Launch
import LLVM2Lean.IR.Concurrency.GpuFrame
import LLVM2Lean.IR.Concurrency.GpuCalls
import LLVM2Lean.IR.Concurrency.Bind
import LLVM2Lean.IR.Concurrency.WithReg
import LLVM2Lean.IR.Concurrency.HeapKit
import LLVM2Lean.IR.Concurrency.MutexSpec
import LLVM2Lean.IR.Concurrency.LogicRace
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.IR.Concurrency.Bind.PlainRaces
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Views
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsAcc
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.AnsQuiet
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Bridge
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Auto
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Ctl
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlState
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlLink
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlRest
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlAddrs
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlAtexit
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Win
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsCtl
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsLib
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsAll
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.WinFollows
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ThrKeep
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlChild
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlStack
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlExitAddrs
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlKeep
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlInit
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlInitK
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlKeepAll
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlNoRoot
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Grp
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.NoRootKeep
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.MarkKeep
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mark
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.RegPtrs
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.RegStores
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.PtrKeep
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mix
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Xchg
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Linked

/-!
# The LLVM instance over the concurrency layer

(docs: threads and GPU launches, "The thread library")

The instance's side of FVM's concurrency library (`FVM.Libraries.Concurrency`) and of the bindings
above it:

* `Concurrency.AccMode`: the labels of LLVM's accesses, at LLVM's modes (`AccMode`: the ordering
  and `syncscope` of an atomic access, or plain; the models read them as another thread sees them,
  `AccMode.across`, and classify the orderings as C11's, `AtomicOrd.c11?`), locations (`AccLoc`: a
  byte range) and values (bytes); it reads no instruction.
* `Concurrency.Label`: the label of an executed access (`Inst.label?`, `Inst.labelAt?`).
* `Concurrency.ThreadLib`: the thread library, `pthread_create`/`join`/`exit`/`self` as pool
  requests, and the blocking primitives: mutexes, condition variables and the C++ guards of
  one-time initialisation, whose accesses are atomic instructions and whose waits block on a
  condition on the heap (`Wait.cond`) (docs: threads and GPU launches, "Mutexes, condition variables
  and one-time initialisation"); the control a thread holds around them (`TCtlG`).
* `Concurrency.Thread`: the LLVM machine as a pool program, one machine step per pool step, over
  any shared heap (`tprogG`, with the heap's memory events; `LShared`,
  `IR/Concurrency/Shared.lean`) and over the whole memory (`tprog`, `tprogG` at `Mem`: the heap
  shared through `heapL`, no memory event), and the end of the process when the main thread
  returns. A module that does not declare `pthread_create` runs one thread, the sequential step
  with the library on one thread (`sstep`, `tprog_seq`).
* `Concurrency.ThreadReg`: the thread step over the registry of live rooted activations
  (`tstepR`, `tprogR`, `runThreadsR`; docs: threads and GPU launches, "Activations across threads").
* `Concurrency.LogHeap`: the second heap, the whole memory with the log of its accesses
  (`LogMem`, a `LogHeap`), and the data races of a sequentially consistent run (`scRaces`, by the
  happens-before clock pass, `hbAccs`).
* `Concurrency.ThreadSingle`: the conservative extension, a module that never spawns runs in the
  pool as its one sequential thread (`runThreads_seq`), and one without thread-library
  declarations as the LLVM machine alone (`runThreads_single`).
* `Concurrency.ThreadExec`: the interpreter's executable pool runs (`runPoolN`, `runPoolRN`: the
  pool layer's `runExec`, sound for finished runs; an exit is the run's end under both post-UB
  rules, `runPoolN_exit_arb`). The schedules of a seed (`POrc.ofSeed`) are the pool's
  (`FVM/Libraries/Concurrency/Pool/Basic.lean`).
* `Concurrency.Rmw`: the guarded locality of the read-modify-write (`rmw_localG`), and the
  mutex's accesses as the heap's operations (`lockCas`, `unlockXchg`, `mutexLockH`,
  `mutexUnlockH`), for the program logic of a lock on LLVM's own steps.
* `Concurrency.Launch`: a GPU kernel's launch as a pool program (`launchProg`: the host reads the
  configuration from the environment, sets up the module and each group's shared memory, spawns
  one thread per GPU thread with its place, joins them; in a module without the thread library or
  the barrier, a 1×1 launch whose thread runs is the loop of the thread's machine step,
  `launch_one`).
* `Concurrency.GpuFrame`: no divergence at barriers for a launch from three obligations on its
  threads' machine steps (`launch_no_diverge_frame`); a thread's place and bookkeeping are in its
  control, so no frame is needed.
* `Concurrency.Bind`: LLVM's accesses as byte labels (`Bind.ByteLab`), the bindings' requests and
  guessing memory (`Bind.Req`), the guessing heap that runs `tprogG` over a binding's choices
  (`Bind.Guess`, every log it reaches is one the binding judges: `tprogG_greaches`), and the
  bindings to SC and RC11, lawful in order and on whole runs (`Bind.Lawful`: `llvmSC_lawful`,
  `llvmRC11_lawful`, from `Bind.Onto`, `Bind.Extend`, `Bind.OneThread`), whose race rule
  nothing applied to an LLVM module reads (a racing read gets the model's value there), and with
  LangRef's race rule (`Bind.Poison`: `llvmSCPoison`, `llvmRC11Poison`, lawful
  on whole runs; a racing read reads poison, a mixed-size pair of atomics racing too). Over
  the guessing, logging and poisoning heaps an `unordered` load or store in a module that spawns
  is `unsupported` (`CReq.unordered`, `Bind.Guess`'s `gOrdered`). `Bind.Whole`: an in-order report
  is a whole-run report for every module (`llvm_reports_whole_of_runModel`), the converse under a re-ordering closure
  (`llvm_reports_stop_whole_iff`). `Bind.RuleRun`: executable runs under the rule (`ruleRun`).
* `Concurrency.LogicRace`: race freedom from the pool logic over byte labels: a guarded proof
  whose atomic accesses to each byte have one extent (`ByteMode.OfExt`) has graphs with no data
  race and no apart race (`race_free_bytes`), and plain DRF-SC with races of either kind counted
  (`drf_sc_bytesA`, `drf_sc_bytes` its form with no atomic bytes of different extents at one
  cell); byte modes have apart pairs (`ByteMode.not_noApart`). The byte accesses of a step on the
  heap as LLVM labels them (`ILab.accesses`, `Inst.heapAccesses`; the mutex's `casAccs`, `xchgAccs`),
  for a client that logs them step by step (`Prog.withLog`): LLVM's mutex in the `N`-thread counter
  is race-free and DRF-SC over them (`LLVM2Lean/Tests/IR/Concurrency/MutexN.lean`).
* `Concurrency.Safety`: LLVM's safety judgement for threaded runs (`Module.SafeThreads`: the
  binding's `Binding.Safe`, `ReportsJ (Judge.ubAlways notWrite notAccess p po)` of `tprogG` over the
  guessing heap at every redrawable choice function, `Pick.Redraw`), with its unfolding and what it
  gives (`ReportsJ (Judge.keep notWrite)`, letter-first, the letter), and the chain from a program over a sequential memory that logs the byte accesses
  (`Module.safeThreads_of_chain`, its links hypotheses); `LLVM2Lean/Tests/IR/Concurrency/EndToEnd.lean`
  instantiates it on `create_join`'s parsed module.
* `Bind.ThreadWalk.*`: the walks over each thread's moves that the automata of `NoLocUnsup` and
  `NoXViol` read, and the proofs that those automata accept every run of the modules they cover.
  `Bind.ThreadWalk.Views`, `Bind.ThreadWalk.ViewsAcc`, `Bind.ThreadWalk.ViewsCtl`,
  `Bind.ThreadWalk.ViewsLib`, `Bind.ThreadWalk.ViewsAll`: what one move appends to the log, as the
  automata of `NoLocUnsup` and `NoXViol` read it (its signature, `MoveSig`), for every move of a
  well-formed thread of the fragment `Module.SumFrag` covers, by its kind: memory accesses, control,
  the thread library and the set-up.
* `Bind.ThreadWalk.Bridge`, `Bind.ThreadWalk.Auto`: a thread's labels in the graph and the automata
  over them; `Bind.ThreadWalk.Ctl`, `CtlState`, `CtlLink`, `CtlRest`, `CtlAddrs`, `CtlAtexit`,
  `CtlKeep`, `CtlKeepAll`, `CtlInit`, `CtlInitK`: where a thread's step leaves it, what it keeps of
  the thread's state (the address table, the window counters, a well-formed control, no exit
  handler), and the globals' blocks the set-up makes.
* `Bind.ThreadWalk.Win`, `Bind.ThreadWalk.WinFollows`: which function each thread is inside
  (`winAuto`), a child's start tied to its parent's reading by FVM's births (`RunJ.births`);
  `Bind.ThreadWalk.ThrKeep`, `CtlChild`, `CtlStack`, `CtlExitAddrs`, `CtlNoRoot`, `NoRootKeep`: a
  created thread's state, the frames below a control, exit processing, and no move of the fragment
  roots an activation or a window (`noRoot_keep`).
* `Bind.ThreadWalk.Grp`, `RegPtrs`, `RegStores`, `PtrKeep`, `AnsQuiet`, `Xchg`: a move's operations
  lie in the groups its thread's counter passes; registers hold only `alloca`'s pointers, so the
  stores through them hit no global's block, and every step keeps that; a thread-library answer with
  malformed arguments logs nothing; a non-faulting `xchg` logs exactly its update.
* `Bind.ThreadWalk.MarkKeep`, `Bind.ThreadWalk.Mark`: a module of the fragment that roots no
  parameter violates no parameter's clause across threads (`noXLink_of_rootsNoParam`);
  `Bind.ThreadWalk.Mix`: whole accesses and `¬LocMixed` (`mixAuto`), armed windows apart, and
  `NoLocUnsup` for a module with one thread per function (`noLocLink_of_oneThreadFns`) or whose
  children make no armed read (`noLocLink_of_armedChildren`).
* `Bind.ThreadWalk.Linked`: the three theorems for a linked program, from the start link's start
  function (`noXLink_linked`, `noLocLink_linked`, `noLocLink_armed_linked`), and the link decided
  from its parts (`Start.link_ok_of`).
-/
