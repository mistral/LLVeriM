import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Run`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolrun"
%%%

The run, its relation to reachability, and histories
({ref "pool-layer-scheduling-and-the-run"}[Scheduling and the run]).

- The run: {name}`FVM.Concurrency.run`; {name}`FVM.Concurrency.run_unfold`,
  {name}`FVM.Concurrency.run_sound`, {name}`FVM.Concurrency.run_div_sound`,
  {name}`FVM.Concurrency.reach_complete`, {name}`FVM.Concurrency.runN_congr`.
- The executable run: {name}`FVM.Concurrency.runExec`; {name}`FVM.Concurrency.runExec_done`,
  {name}`FVM.Concurrency.runExec_sound`.
- Histories: {name}`FVM.Concurrency.ownProj`, {name}`FVM.Concurrency.Cfg.hist`;
  {name}`FVM.Concurrency.Reach.hist`, {name}`FVM.Concurrency.Reach.tags_has`,
  {name}`FVM.Concurrency.Reach.has_mono`, {name}`FVM.Concurrency.move_tags`.

A run that diverges has, at every bound `n`, a bounded run ({name}`FVM.Concurrency.runN`) that is
still going, at a pool configuration reached with a run log that begins the run's stream, or that is
the divergence of a thread's step ({name}`FVM.Concurrency.run_div_sound`). `n` pool steps read only
the scheduler's first `n` answers ({name}`FVM.Concurrency.runN_congr`).

Along every interleaving, the thread history of a thread in the pool configuration reached is the
one it had at the start, followed by the thread's own events in the run log, in order
({name}`FVM.Concurrency.Reach.hist`; {name}`FVM.Concurrency.ownProj` keeps them from the thread's
projection, leaving out its memory and pool events). Events are tagged only with threads that exist
({name}`FVM.Concurrency.Reach.tags_has`), and threads are never removed
({name}`FVM.Concurrency.Reach.has_mono`).

{name}`FVM.Concurrency.runExec` runs at most a given number of pool steps in the trace layer's
executable driver, whose recursive call is a tail call, so that a long run does not grow the call
stack. It ends with a result, out of fuel at the pool configuration reached, or at a step that
diverged. When it ends with a result within its fuel, it is the pool's run, with the same events and
end ({name}`FVM.Concurrency.runExec_done`), so that end is reachable
({name}`FVM.Concurrency.runExec_sound`). It observes nothing, so its summary of each pool
configuration is empty and keeps no part of it: the step may update the configuration in place
({ref "trace-layer-an-executable-driver"}[An executable driver]). An interpreter that observes the
run gives the driver its own summary and observer.

An executable run picks its schedule by a seed ({name}`FVM.Concurrency.POrc.ofSeed`, in
`Pool.Basic`). Seed `0` picks the first thread that can move, in creation order, at every step. A
seed `N > 0` answers pseudo-randomly: at pool step `n`, the `n`-th output, counting from `0`, of the
generator splitmix64 seeded with `N` ({name}`FVM.Concurrency.seedSched`). Every thread then reads
the zero oracle.

Tests: `FVM.Tests.Concurrency.Pool.Run` computes the outcome and run log of the toy pool's
unbounded run, and the projections on its threads; applies
{name FVM.Concurrency.Reach.hist}`Reach.hist` and {name FVM.Concurrency.run_sound}`run_sound` to it;
runs it with {name FVM.Concurrency.runExec}`runExec`, which finishes within its fuel with the same
projections; and shows that `n` scheduler-driven steps read only the first `n` answers, and that
every interleaving is reached at some scheduler.

{docstring FVM.Concurrency.run}

{docstring FVM.Concurrency.run_sound}

{docstring FVM.Concurrency.run_div_sound}

{docstring FVM.Concurrency.runExec}

{docstring FVM.Concurrency.runExec_done}

{docstring FVM.Concurrency.reach_complete}

{docstring FVM.Concurrency.Reach.hist}
