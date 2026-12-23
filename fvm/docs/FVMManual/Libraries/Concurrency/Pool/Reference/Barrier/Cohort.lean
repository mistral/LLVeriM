import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Barrier.Cohort`" =>
%%%
tag := "pool-layer-fvmconcurrencybarriercohort"
%%%

Provisional: a module that no language uses yet. A cohort at a barrier, on the moves of
`FVM.Libraries.Concurrency.Pool.Basic` ({ref "pool-layer-barriers-in-the-pool"}[Barriers in the
pool]), the reachability of `FVM.Libraries.Concurrency.Pool.Reach` and the move of one arrival of
`FVM.Libraries.Concurrency.Pool.Barrier.Moves`.

- {name}`FVM.Concurrency.Bar.arrive_open`, {name}`FVM.Concurrency.Bar.arrive_last`;
  {name}`FVM.Concurrency.Cfg.barMove_leave_early`; {name}`FVM.Concurrency.Reach.enroll`.

The barrier's side holds at a barrier not freed, with no member gone, no count named and no
transaction pending, for an arrival that names no count, changes no pending count, has the key of
the phase's arrivals where the barrier is strict, and lacks no test it needs. Below the expected
number, such an arrival is answered by its record alone, whatever else it asks
({name}`FVM.Concurrency.Bar.arrive_open`); the one that reaches the expected number exactly, and
does not forbid closing its phase, closes it ({name}`FVM.Concurrency.Bar.arrive_last`). A member
gone late counts toward the expected number in both. A cohort of such arrivals below the count
enrolls by moves that do not fault, at any program and oracle, since the moves of threads that wait
at a barrier read neither ({name}`FVM.Concurrency.Reach.enroll`); its statement also keeps every
other barrier and the rendezvous. A wait for a phase that has not completed does not move unless
the barrier is strict and the pool stuck ({name}`FVM.Concurrency.Cfg.barMove_leave_early`).

Tests: `FVM.Tests.Concurrency.Pool.Barrier.Cohort` runs four threads that wait to arrive at a
strict barrier expecting four: three enroll, with the hypotheses of the enrolment met by
computation, and the barrier holds their arrivals in order at phase 0; a member's wait does not
move before the fourth arrival, and faults in a pool of the three members alone, which is stuck;
the fourth arrival closes the phase, and the member then leaves it.

{docstring FVM.Concurrency.Reach.enroll}

{docstring FVM.Concurrency.Bar.arrive_open}

{docstring FVM.Concurrency.Bar.arrive_last}

{docstring FVM.Concurrency.Cfg.barMove_leave_early}
