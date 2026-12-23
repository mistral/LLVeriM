import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Terminates`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolterminates"
%%%

Termination of pool runs ({ref "pool-layer-termination-of-pool-runs"}[Termination of pool runs]).

- The judgement: {name}`FVM.Concurrency.PoolTerminatesAt`, {name}`FVM.Concurrency.PoolTerminates`,
  the usual bad ends {name}`FVM.Concurrency.Out.Bad` with {name}`FVM.Concurrency.Cfg.allDone`, and
  under the default kinds of the pool's faults {name}`FVM.Concurrency.Out.bad_default_iff`; the
  bad ends by kind {name}`FVM.Concurrency.Out.BadByKind`, {name}`FVM.Concurrency.Out.badByKind_iff`,
  {name}`FVM.Concurrency.Out.badByKind_iff_of_ne_trap`;
  {name}`FVM.Concurrency.poolTerminatesAt_iff_run`, {name}`FVM.Concurrency.PoolTerminatesAt.mono`,
  {name}`FVM.Concurrency.PoolTerminates.mono`.
- One oracle: {name}`FVM.Concurrency.poolTerminatesAt_of_run`,
  {name}`FVM.Concurrency.not_poolTerminatesAt_of_run`,
  {name}`FVM.Concurrency.not_poolTerminatesAt_of_div`,
  {name}`FVM.Concurrency.not_poolTerminatesAt_of_isRun`,
  {name}`FVM.Concurrency.not_poolTerminates_of_isRun`,
  {name}`FVM.Concurrency.poolTerminatesAt_of_runExec`,
  {name}`FVM.Concurrency.not_poolTerminates_of_runExec`, {name}`FVM.Concurrency.runEnd?`,
  {name}`FVM.Concurrency.runExec_of_runEnd?`, {name}`FVM.Concurrency.poolTerminatesAt_of_runEnd?`,
  {name}`FVM.Concurrency.not_poolTerminates_of_runEnd?`.
- Every interleaving ends: {name}`FVM.Concurrency.AllEnd`, {name}`FVM.Concurrency.AllEnd.sched`,
  {name}`FVM.Concurrency.AllEnd.terminates`, {name}`FVM.Concurrency.AllEnd.terminatesAt`,
  {name}`FVM.Concurrency.poolTerminates_of_allEnd`; the measure rule
  {name}`FVM.Concurrency.allEnd_of_measure`, {name}`FVM.Concurrency.allEnd_of_measure_nat`; the
  check {name}`FVM.Concurrency.allEnd?`, {name}`FVM.Concurrency.allEnd_of_check`,
  {name}`FVM.Concurrency.poolTerminates_of_check`.
- Fair termination: {name}`FVM.Concurrency.FairRuns`, {name}`FVM.Concurrency.PoolTerminatesFair`,
  {name}`FVM.Concurrency.PoolTerminates.fair`, {name}`FVM.Concurrency.IsRun.unique`,
  {name}`FVM.Concurrency.not_poolTerminatesFair_of_isRun`.

The step sequence starts at step index `0`, since the scheduler's answer at a pool step is read at
its index. {name}`FVM.Concurrency.poolTerminatesAt_iff_run` reads the run's halt off the trace
layer's {name}`FVM.iter_eq_ret_iff_halts`, which needs no hypothesis that a step never diverges:
a step that diverges makes the fixpoint diverge, and the event step read off it repeats its state
forever, so neither halts. Every interleaving ending reads the pool oracle only through the threads'
oracles, so it holds at every scheduler once it holds at one ({name}`FVM.Concurrency.AllEnd.sched`).
The check gives `false` when its fuel runs out, when a move diverges and when an end is bad; it
explores the interleavings as a tree. The run from a configuration at a pool oracle is a function of
them, so there is at most one infinite run ({name}`FVM.Concurrency.IsRun.unique`), and the fairness
of the oracles that fair termination admits is that run's.

Tests: `FVM.Tests.Concurrency.Pool.Terminates`, on the toy pool. Two threads that each store once
terminate at every pool oracle, by the check at each. The spin wait of the fairness tests does not
terminate at every pool oracle, refuted by the scheduler that always picks the spinning thread; it
terminates at a schedule that runs the main thread first, found by the executable run, and with the
blocking wait at every pool oracle. Two threads blocked on flags that nobody sets stop with both
unfinished, bad for {name}`FVM.Concurrency.Out.Bad`, and terminate for a predicate that counts only
faults. Termination at every pool oracle gives fair termination. The spin wait terminates at every
schedule weakly fair under the criterion that selects every thread, proved in the test file, and its
starving run is not weakly fair under that criterion; under the criterion that selects no thread,
the starving run refutes fair termination. A one-thread countdown terminates by the measure rule,
and so do two countdowns, with the sum of the threads' own measures as the measure. A thread whose
step diverges refutes termination even when no end counts as bad. A thread that finishes at its
oracle's answer `0` and fails at any other answer terminates at every scheduler with the zero thread
oracles, and not at a pool oracle whose thread oracles answer `1`. A main thread that just finishes
beside a thread that spins leaves a run that never ends and is weakly fair to every thread, so no
predicate on ends gives termination, not even the fair one; with a blocking wait, a main thread that
just finishes leaves the other thread blocked, a stop that {name}`FVM.Concurrency.Out.Bad` counts
bad. With the main thread's end raised as an error, the toy's stand-in for an exit, the run ends
there: at a scheduler that runs the main thread, at every schedule weakly fair to every thread, and
at every pool oracle when the other thread is blocked; the scheduler that always picks the spinning
thread still gives an infinite run, so the run does not terminate at every pool oracle. The usual
bad ends read the program's kinds of the pool's faults: under kinds that make a bad join a
{name FVM.Memory.ErrKind.trap}`trap`, a main thread that joins itself ends the run at that fault,
an end that is not bad, so the run terminates at every pool oracle; under the default kinds the same
end is bad, and every fault of the pool is. A main thread that detaches a thread waiting for good on
a flag that nobody sets, then joins it, ends the run at the join: with the blocking wait, under
kinds that make a bad join a trap, the run terminates at every pool oracle, and under the default
kinds it does not. The bad ends by kind judge the exit by the program's classifier: under one that
calls the exit {name FVM.Memory.ErrKind.trap}`trap`, a main thread that exits beside a blocked
thread ends a run that terminates at every pool oracle, and under the default classifier, which
calls it {name FVM.Memory.ErrKind.ub}`ub`, the same run does not; they read the kinds of the pool's
faults too, and are the usual bad ends at the predicate that picks the errors of a kind other than
{name FVM.Memory.ErrKind.trap}`trap`.

{docstring FVM.Concurrency.PoolTerminatesAt}

{docstring FVM.Concurrency.PoolTerminates}

{docstring FVM.Concurrency.Out.Bad}

{docstring FVM.Concurrency.Out.BadByKind}

{docstring FVM.Concurrency.AllEnd}

{docstring FVM.Concurrency.allEnd_of_measure}

{docstring FVM.Concurrency.allEnd?}

{docstring FVM.Concurrency.PoolTerminatesFair}
