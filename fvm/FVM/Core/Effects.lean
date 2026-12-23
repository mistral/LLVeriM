import FVM.Core.Effects.Oracle
import FVM.Core.Effects.Monad
import FVM.Core.Effects.Erase
import FVM.Core.Effects.TimeTravel
import FVM.Core.Effects.Bounded
import FVM.Core.Effects.BudgetRel
import FVM.Core.Effects.Adequacy
import FVM.Core.Effects.TickRead
import FVM.Core.Effects.Rets
import FVM.Core.Effects.Replay
import FVM.Core.Effects.Contracts
import FVM.Core.Effects.Exec
import FVM.Core.Effects.Walk.Registry
import FVM.Core.Effects.Walk.Index
import FVM.Core.Effects.Walk
import FVM.Core.Effects.TickReadWalk
import FVM.Core.Effects.Fixes
import FVM.Core.Effects.EnvFrame
import FVM.Core.Effects.SafeRun
import FVM.Core.Effects.Terminates
import FVM.Core.Effects.TerminatesAfter
import FVM.Core.Effects.SafeAfter

/-!
# The effects layer

The semantic monad, whose reader holds two oracles, the bridges by which the theorems of the lower
layers hold at every oracle (docs: bases, "One theorem on four monads"), and what is new on it
(docs: effects layer).

* `Effects.Oracle`: the two oracles and choice by index; oracles that answer from lists, and the
  replay of the answers at the indices less than given counters (`Orc.ofList`, `Orc.record`,
  `Orc.replay`);
* `Effects.Monad`: the semantic monad `SemM ε σ E`, which is `ReaderT Orc (SemT ε σ E)`, and the
  type class instances found on it, all of the lower layers' but the result views;
  `SemM.run_eq_semB` reads a run at fixed oracles as a run of the trace layer's monad; properties
  closed under the monad's structure (`SemM.Closed`), with their rules for the loops;
* `Effects.Erase`: its erasure to `LogM`, the semantic monad over the log base, which commutes with
  the machine and the big step, and triples through the erasure;
* `Effects.Adequacy`: the bridges to fixed oracles for loops and the machine (`SemM.run_iter`;
  `SemM.machineStep F o`, which is `SemT.machineStep (F.at o)`, `SemM.machineStep_at`), by which
  the theorems of `Trace.Adequacy` hold at every oracle, and primitives that never diverge at every
  oracle (`FrameSem.PrimsNoDivAll`, `FrameSem.primsNoDivAll_iff`), with the rules of `SemM.NoDiv`;
* `Effects.Bounded`: the rules on `stuck` that `simp` and `vcgen` use on an unrolling over `SemM`
  (`SemM.run_stuck`, `SemM.stuck_spec`); the theorems of `Machine.Bounded` hold at each oracle
  through the bridges;
* `Effects.TimeTravel`: the two readings of a class of outcomes, as any behaviour and as exceptions,
  on `SemM`, with the behaviours under the first reading indexed by the environment oracle. The
  theorems on the any-behaviour reading apply those of `Machine.TimeTravel` at each environment
  oracle, to the family of runs at every internal oracle (`SemM.behAny_eq`); the others hold at
  each oracle through `SemM.reachesUB_iff`;
* `Effects.TickRead`: computations that read their oracles only at their counters (`TickReadAt`,
  `TickRead`), kept by `choose`, `bind`, `tryCatch` and, since the property is closed, the list
  loops;
* `Effects.Rets`: what a computation returns on every halting run (`Rets`);
* `Effects.Replay`: a run reads its choices in order (`SemM.run_mapM_choose`), and a run that reads
  its oracles at its counters is the same run at the answers it read (`TickReadAt.replay`,
  `TickReadAt.ofList`);
* `Effects.Contracts`: contracts on `SemM`: a contract as a call-site specification
  (`SemM.spec_of_contract`, `SemM.spec_of_contract_rel`), two contracts of one program
  (`SemM.total_forces_at`, `SemM.outcome_refutes_at`), and the graph rule from an entry with the
  divergence side condition discharged (`SemM.runBM_partial_entry`);
* `Effects.Exec`: the executable run of a frame semantics at fixed oracles (`Exec.runCall`, in the
  fuelled loop of `FVM.Core.Trace.Exec`); a finished run is the reference run (`Exec.runCall_done`);
* `Effects.BudgetRel`: FVM's budget theory, one computation under a budget and unbounded
  (`SemM.BudgetRel`), related rule by rule, with the peak's monotonicity (`SemM.PeakMono`) asked
  only after a charge (`BudgetRel.bind`); one machine step (`BudgetRel.machineStep_complete`,
  `BudgetRel.machineStep_sound`) and whole runs, both with primitives that never diverge: the
  bounded call is the unbounded one or overflows after a prefix of its events
  (`BudgetRel.callBig_cases`), and is the unbounded call when the unbounded run stays within the
  budget (`SemM.RunWithin`, `BudgetRel.callBig_complete`);
* `Effects.Walk.Registry`: the walker `semwalk` and its registry `@[semwalk]`, a discrimination tree
  of closure rules and leaves keyed by their statements, so the proofs of a family elaborate in
  parallel;
* `Effects.Walk.Index`: the walk with a computed index (`semwalk_idx`): an index the proof
  computes (a bound, a shape), synthesised by unification where unknown, checked where known;
* `Effects.Walk`: the closure kit: the product and the guard of closed properties
  (`SemM.Both`, `SemM.Guard`), no divergence (`SemM.NoDiv`) and no outcome of a kind
  (`SemM.NoThrowAt`, `SemM.ExNoThrow`) with their rules, and the runs of the state commands;
* `Effects.TickReadWalk`: `TickReadAt`'s rules registered for the walker, so that a language's
  `X_tickRead : TickRead (X ..)` closes a `TickReadAt (X ..) s` goal;
* `Effects.Fixes`: what a computation keeps of the state (`Fixes f x`, `FixesFrom`), with its
  walker rules;
* `Effects.EnvFrame`: environment frames, calls into code outside the program: the actions
  (`EnvAct`) and their total decoder onto an allowed set (`EnvAct.decode`), a language's hooks
  (`EnvModel`), and the step and the resume (`EnvModel.step`, `EnvModel.resume`);
* `Effects.SafeRun`: a safe run of the machine at every oracle (`SafeRun`: no bad outcome; no
  quiet divergence of an activation that owes progress in the region of that requirement, which is
  any silent divergence of it unless the language counts some steps without events as progress or
  narrows the region; no activation that owes a return and does not return), and the routes to it,
  with primitives that never diverge, from a total-correctness `wp` (`SafeRun.of_wp_total`) or a
  `wp` that rules out silent divergence (`SafeRun.of_wp`);
* `Effects.Terminates`: termination of the machine at every oracle (`Terminates`: every run halts,
  with no bad outcome), with primitives that never diverge exactly a total-correctness `wp` on the
  big step from a call (`terminates_iff_wp_total`), the absence of divergence and of a bad halt at
  every oracle, a safe run when its bad ends are bad for termination (`SafeRun.of_terminates`), and
  its refutation by one oracle's run;
* `Effects.TerminatesAfter`: termination of a program that runs a setup computation, then the
  machine from the call it returns (`TerminatesAfter`), at every oracle; from total-correctness
  triples of the setup and of the call (`TerminatesAfter.of_triple`), its reading on the setup's
  run (`terminatesAfter_iff`), its proof from `Terminates` of each call that the setup returns
  (`TerminatesAfter.of_terminates`), and its refutation and check at one oracle (`checkAfter`);
  the same from a given start stack (`TerminatesAfterFrom`, `checkAfterFrom`), of which these are
  the forms on the empty stack;
* `Effects.SafeAfter`: safety of a program that runs a setup computation, then the machine from
  the call it returns above a given start stack (`SafeAfter`): every configuration reached meets a
  property, at every oracle; its invariant rule (`SafeAfter.of_inv`), runs within a budget as a
  case of it (`SemM.runWithin_iff_always`), and its refutation and search at one oracle
  (`findReachAfter`).
-/
