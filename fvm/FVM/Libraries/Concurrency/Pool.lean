import FVM.Libraries.Concurrency.Pool.Events.Run
import FVM.Libraries.Concurrency.Pool.Events.Thread
import FVM.Libraries.Concurrency.Pool.Tid
import FVM.Libraries.Concurrency.Pool.Basic
import FVM.Libraries.Concurrency.Pool.Reach
import FVM.Libraries.Concurrency.Pool.Run
import FVM.Libraries.Concurrency.Pool.Run.Ids
import FVM.Libraries.Concurrency.Pool.Run.InPlace
import FVM.Libraries.Concurrency.Pool.Run.InPlace.LetterFirst
import FVM.Libraries.Concurrency.Pool.Single
import FVM.Libraries.Concurrency.Pool.Machine
import FVM.Libraries.Concurrency.Pool.Erase
import FVM.Libraries.Concurrency.Pool.Project
import FVM.Libraries.Concurrency.Pool.Fair
import FVM.Libraries.Concurrency.Pool.Terminates
import FVM.Libraries.Concurrency.Pool.FairMeasure
import FVM.Libraries.Concurrency.Pool.PostUB
import FVM.Libraries.Concurrency.Pool.LetterFirst
import FVM.Libraries.Concurrency.Pool.Readings
import FVM.Libraries.Concurrency.Pool.Automaton
import FVM.Libraries.Concurrency.Pool.Births
import FVM.Libraries.Concurrency.Pool.Shape
import FVM.Libraries.Concurrency.Pool.Shape.Barrier
import FVM.Libraries.Concurrency.Pool.Shape.Rendezvous
import FVM.Libraries.Concurrency.Pool.Reinterleave
import FVM.Libraries.Concurrency.Pool.Commute
import FVM.Libraries.Concurrency.Pool.Local
import FVM.Libraries.Concurrency.Pool.Blind
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Concurrency.Pool.Keyed
import FVM.Libraries.Concurrency.Pool.Facets
import FVM.Libraries.Concurrency.Pool.Facets.Local
import FVM.Libraries.Concurrency.Pool.Facets.Blind
import FVM.Libraries.Concurrency.Pool.Facets.Keyed
import FVM.Libraries.Concurrency.Pool.Barrier.Basic
import FVM.Libraries.Concurrency.Pool.Barrier.Rendezvous
import FVM.Libraries.Concurrency.Pool.Barrier.Rendezvous.Moves
import FVM.Libraries.Concurrency.Pool.Barrier.Commute
import FVM.Libraries.Concurrency.Pool.Barrier.Moves
import FVM.Libraries.Concurrency.Pool.Barrier.Cohort
import FVM.Libraries.Concurrency.Pool.Swap
import FVM.Libraries.Concurrency.Pool.Barrier.Indep
import FVM.Libraries.Concurrency.Pool.Barrier.Blind
import FVM.Libraries.Concurrency.Pool.Barrier.Uniform
import FVM.Libraries.Concurrency.Pool.Barrier.Uniform.Phase

/-!
# The pool

A pool of threads, generic in the language, over one shared memory of the memory layer: its run
is one computation of the trace base whose events are tagged with their thread, and a model of
runs judges it whole (docs: pool). Everything is in the namespace `FVM.Concurrency`.

The run vocabulary, which imports nothing:
* `Pool.Events.Run`: events `Event`, runs `Run` (finite or infinite) and models of runs `RunModel`;
  models whose verdict on a run is decided by its finite prefixes (`PastDetermined`,
  `pastDetermined_iff`, `IsSafety`), prefix-closed models, dependencies on earlier events;
* `Pool.Events.Thread`: a log's projection on a thread (`projThr`), re-interleavings that keep each
  thread's events (`SameThreads`), thread-local checks and dependencies relative to a thread
  (`DepsWf`, `DepsWf.of_sameThreads`), and models reachable through prefixes (`PrefixReachable`).

The pool:
* `Pool.Tid`: thread ids, a thread's place in the spawn tree, and their injective code in `Nat`;
* `Pool.Basic`: configurations, a thread's moves with `spawn`, `join` and barrier requests, the
  waits (`Wait`), a failed join's event and its reason (`JoinFail`), and the language's kinds of
  thread errors and of the pool's own faults, join and barrier faults (`Prog.kind`, `PoolKinds`);
* `Pool.Reach`: reachability (`Reach`), the moves with and without a fault and their cases
  (`MoveOk`, `MoveFault`, `StepCase`), and the scheduler-driven pool step (`poolStep`, `runN`);
* `Pool.Run`: the run (`run`) as one computation of the trace base, sound whether it halts or
  diverges (`run_sound`, `run_div_sound`), and its bounded iteration, complete for reachability
  (`reach_complete`); the executable run in
  the trace layer's fuelled loop (`runExec`), which is the run when it finishes within its fuel
  (`runExec_done`, `runExec_sound`); a thread's history (`Reach.hist`);
* `Pool.Run.Ids`: joined threads have finished (`Reach.join_done`), why a join failed read off the
  log, but for a pending join (`Reach.join_bad`), and the ids of spawned threads (`Reach.spawns`,
  `Reach.idsOk`);
* `Pool.Run.InPlace`: the executable run in place (`runExecIn`), which, compiled, holds the shared
  memory once while a thread's step runs when the language's summary of the memory (`π`) keeps no
  part of it (under `π := id`, each step copies it), which no theorem states and the tests check as
  Lean's interpreter runs a pool (`FVM.Tests.Concurrency.Pool.Run.InPlace`), its threads' entries
  hollow (`Cfg.hollow`), equal to the executable run with its configurations hollowed
  (`runExecIn_eq`, `runExecIn_done`): the same ends, sound (`runExecIn_sound`), and the same
  observations of an end that filling every entry with the state the pool gives the thread leaves
  unchanged (`Cfg.fill`, `runExecIn_fill`, `runExecIn_serves`), though an entry's own language
  state, a finished thread's included, holds the placeholder;
* `Pool.Run.InPlace.LetterFirst`: the letter-first run in the fuelled loop with an observer
  (`LetterFirst.runExec`), and in place (`LetterFirst.runExecIn`), equal to it with its states
  hollowed (`LetterFirst.runExecIn_eq`), so that a finished one is the letter-first run
  (`LetterFirst.runExec_done`, `LetterFirst.runExecIn_done`); compiled, the run in place updates
  the memory in place only when neither the summary `π` nor the observer's summary of a state keeps
  any part of the memory;
* `Pool.Single`: a pool of one thread runs as that thread (`run_single`);
* `Pool.Machine`: a frame semantics as a pool program (`ThreadSem`): a thread's step at a machine
  state runs one machine step, unless the language intercepts the state; in a plain thread
  semantics, a program that intercepts none and adds no memory event runs in a pool of one thread
  as its machine and as its big-step call (`run_machine`, `run_call`);
* `Pool.Erase`: the memory events of a step, and the run without them (`run_noExt`, `run_of_noExt`,
  `run_div_iff`);
* `Pool.Project`: a judged run of a program over a larger state and memory (a memory
  that keeps a log, say), whose steps project, is a judged run of the program over the projections,
  with the same faults and the same events but the memory events (`RunJ.proj`, `ReachJ.proj`);
* `Pool.Fair`: fairness as a predicate on schedules, which safety does not depend on when
  fairness is machine-closed (`safety_indep`), and, in every infinite run in which no step emits
  from some point on, a thread scheduled infinitely often that emits nothing from some point on
  (`IsRun.exists_threadStalled_emits`).
* `Pool.Terminates`: termination of the pool's run at a pool oracle and at every one
  (`PoolTerminatesAt`, `PoolTerminates`), a deadlock being a halt that the bad ends judge, and a
  join or barrier fault judged by the kind the language gives it (`Out.Bad`), a thread error too
  in the bad ends by kind (`Out.BadByKind`); every interleaving ending (`AllEnd`), by a measure
  (`allEnd_of_measure`) or by the executable check (`allEnd?`); refutation by an infinite run or a
  bad end; and fair termination (`PoolTerminatesFair`).
* `Pool.FairMeasure`: a run that does not terminate is an infinite run
  (`exists_isRun_of_not_terminatesAt`), and the fair measure rule (`fairEnd_of_helper`): a
  measure that no move raises and a helper, a thread that can move whose moves lower it or its
  distance, prove termination at every oracle whose infinite run is weakly fair to every thread.

What follows undefined behaviour:
* `Pool.PostUB`: the reaction to a fault as a parameter (`PostUB`: truncation `stop`, or arbitrary
  continuation `arb`), reachability with faults (`PostUB.Reach`), runs that end in a fault (`ArbRun`,
  `PostUB.FaultRun`), the report of undefined behaviour for a model of runs (`PostUB.Reports`), where the two
  reactions coincide (`rules_coincide`), and the soundness of arbitrary continuation (`arb_sound`);
* `Pool.LetterFirst`: runs with silenced threads, in which a thread whose fault is undefined
  behaviour is silenced and the others go on (`LetterFirst.step`, `LetterFirst.run`); one
  reachability and one judgement parametrised by the judge of a faulting move's events (`ReachJ`,
  `ReportsJ`, `ReportsJ.mono`, `reportsJ_sound`), with the judgements after a silenced fault as
  instances, named by their judge (`Judge.whole` for letter-first, `LetterFirst.Reports`;
  `Judge.keep`, `Judge.ubAlways`, `Judge.unexec`);
* `Pool.Readings`: the readings of what a faulting move keeps (`Reading`: its writes, and the
  accesses of a move UB whatever its oracle), each a uniform judge (`Judge.reading`); the exact
  verdict: UB where every reading reports (`ReportsEvery`), no claim where they differ
  (`ReadingsDiffer`); the judgement of `Judge.ubAlways` reports at least each reading's
  (`ReportsJ.ubAlways_of_reading`), and every reading reports exactly when it does when no faulting
  move logs an event the filters remove (`reportsEvery_of_fixed`);
* `Pool.Automaton`: automata with data over one thread's events (`ThreadAuto`), whose reading from
  a start is prefix-closed (`ThreadAuto.Accepts.of_prefix`), and facts about their readings that
  hold for any automaton (`ThreadAuto.Reads.inv`, `ThreadAuto.Reads.split`, `ThreadAuto.comap`);
  the run lemma: for a judge that judges a faulting move by events of its thread only
  (`Judge.OfThread`) and an invariant of each thread's own part of its entry that the moves follow
  (`ThreadAuto.Follows`) and that places every thread of the start at one of its starts, every
  thread's events in every log of a run with silenced threads are none or read from one of its
  starts (`RunJ.accepts`);
* `Pool.Births`: births, the tag a thread's start carries and the tags a parent's state gave
  (`ThreadAuto.Births`); the run lemma with births: for an invariant the moves follow with births
  (`ThreadAuto.Births.Follows`) and a start that places every thread at one of its starts, one
  reading per thread, every thread the run creates that has events having been given its start's tag
  by its parent, at the end of the parent's reading (`RunJ.births`);
* `Pool.Shape`: what the log before an event says about it, under truncation and arbitrary
  continuation alike (`LogShape`);
* `Pool.Shape.Barrier`: what it says about barriers: no barrier event without a barrier request
  under truncation (`Reach.noBar`), arrivals before leaves, a test that found its phase completed
  counting as one (`ArrivesFirst`), and no thread at a barrier's id (`Cfg.BarIdsOk`);
* `Pool.Shape.Rendezvous`: what it says about rendezvous: arrivals at a meeting before its leaves
  (`MeetsFirst`), no thread and no barrier at a rendezvous's id (`Cfg.ObjsOk`), and every arrival
  before every leave of its slot, a barrier's phase or a rendezvous's meeting (`SlotsFirst`).

Re-orderings and replay, which the library's other modules do not import:
* `Pool.Reinterleave`: re-interleavings that keep the common-thread order (`SameCommon`);
* `Pool.Commute`: systems of local moves, whose runs with at most one event per move are closed
  under common-thread re-orderings (`MoveSys.reorder`);
* `Pool.Swap`: the runs of a system whose independent moves commute, for any independence, are
  closed under swaps of independent moves (`SwapSys.reorder`); a system local in its indices is
  one (`BlockSys.toSwapSys`);
* `Pool.Local`: a move reads and changes only the threads and barriers it touches, configurations
  compared up to the memory (`Thr.Eqv`, `Cfg.Agrees`, `move_frame`, `move_local_of`);
* `Pool.Blind`: for a program blind to the shared memory, whose steps emit at most one event each,
  whose memory-event hook can emit any list of events from any memory, and whose errors of other
  kinds than `ub` emit nothing, from a start that keeps to the waits and whose runs have no join or
  barrier fault of a kind other than `ub` after a fault of kind `ub` (`Prog.Blind`, `Prog.OneEvent`,
  `Prog.ExtFree`, `Prog.QuietEnds`, `Cfg.WaitsOk`, `NoPoolEndAfterUB`), the runs with a fault of
  kind `ub` are closed under common-thread re-orderings (`reinterleaveClosed_sameCommon`);
* `Pool.Replay`: the moves of a run that ends at its first fault (`StopMoves`), closed under
  whole-move re-orderings for a blind program (`stopBlockClosed`); the controls a predicate admits
  (`Cfg.CtlOk`); a run without a fault of a program whose threads read their oracles at counters
  of their own (`Prog.TickLocal`) is a run at every pool oracle that agrees with its own below
  them (`ReachMoves.orcBelow`), and is replayed at the answers they read (`Reach.replay`);
* `Pool.Keyed`: for a program that reads the shared memory at the keys its events name, or whose
  choices can be drawn again at re-labelled oracles (`Prog.KeyBlind`, `Prog.KeyRelabelOn`), the
  runs that end at their fault are closed under re-orderings of the moves before the fault that
  keep each thread's and each key's order, the fault last (`keyClosed`, `relClosedOn`).
* `Pool.Facets`: a thread's own part and the right to join or detach it (`Facet`), re-orderings that
  keep each facet's order (`SameFacets`, `SameFacetBlocks`), coarser than the common-thread ones
  since a detach of a thread by another one commutes with that thread's own moves; systems of moves
  local in any indices (`MoveSysBy`); the whole-move closures with the re-ordering as a parameter
  (`BlockClosedBy`, `StopBlockClosedBy`);
* `Pool.Facets.Local`: a move reads and changes only the facets it touches (`Cfg.AgreesF`,
  `move_frameF`, `move_local_ofF`);
* `Pool.Facets.Blind`: the closures of `Pool.Blind` and `Pool.Replay` under facet re-orderings
  (`reinterleaveClosed_sameFacets`, `blockClosedF`, `stopBlockClosedF`);
* `Pool.Facets.Keyed`: those of `Pool.Keyed` (`keyClosedF`, `relClosedOnF`,
  `PostUB.Reports.of_relabelOnF`).

Barriers:
* `Pool.Barrier.Basic`: the barrier object (`Bar`), its requests (`BarReq`) and faults (`BarFail`);
  the pool answers the requests (`Cfg.barMove`, `Pool.Basic`);
* `Pool.Barrier.Rendezvous`: the rendezvous object (`Rdv`), at which threads meet in meetings
  named by their member lists and exchange payloads (`Rdv.meet`, `Rdv.quit`, `Rdv.result`);
* `Pool.Barrier.Rendezvous.Moves`: the pool keeps every rendezvous's numbering of its meetings
  sound (`Cfg.rdvMove_rdvsOk`), so an arrival never joins a completed meeting
  (`Cfg.rdvMove_meet_fresh`);
* `Pool.Barrier.Commute`: two operations at one barrier, by two threads or the second no drop, whose
  checks on the pending count and the completion pass in the other order (`BarOp.Fits`), commute
  within their phase, both orders leaving it open, exactly when neither, counted first, completes it
  (`BarOp.commute`, `BarOp.commute_iff`), up to the order of the phase's arrivals and members gone
  (`Bar.Perm`);
* `Pool.Barrier.Moves`: the pool's barrier moves commute alike (`Cfg.barMove_commute`), up to
  configurations equal up to order (`Cfg.PermBars`), from which every move answers alike
  (`Cfg.move_perm`); a leave commutes with the moves it does not wait for;
* `Pool.Barrier.Cohort` (provisional): a cohort of distinct threads that arrive at one barrier
  with one key, below the phase's count, enrolls in order (`Reach.enroll`); the last arrival closes
  the phase (`Bar.arrive_last`), and a leave before then waits (`Cfg.barMove_leave_early`);
* `Pool.Barrier.Indep`: two barrier events that commute (`PoolEv.BarIndep`), and the diamond of
  their moves (`Cfg.barMove_indep`);
* `Pool.Barrier.Blind`: the runs of a blind program as a system whose independent moves commute,
  with the barrier's independence (`blindSwapSys`), and the reduction to one thread after another
  between two barriers (`blind_reduce`);
* `Pool.Barrier.Uniform`: from a start whose recorded keys are their phase's (`KeysOk`), when in
  every reachable configuration the arrivals carry their phase's key (`ArrUniform`), no move faults
  with a divergence (`no_diverge`); conditions on each thread's steps give that uniformity
  (`no_diverge_of_good`);
* `Pool.Barrier.Uniform.Phase`: at barriers reached in loops, a count of each thread's arrivals
  that no move reads gives it (`no_diverge_of_phSteps`).

The pool imports the core up to the memory layer, and the drop kind of the library
`Concurrency.Graph` (`FVM.Libraries.Concurrency.Graph.DropKind`), as its row of `scripts/layers.py`
allows.
-/
