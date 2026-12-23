import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Barrier.Indep`" =>
%%%
tag := "pool-layer-fvmconcurrencybarrierindep"
%%%

Independent barrier events and their diamond
({ref "pool-layer-barrier-operations-that-commute"}[Barrier operations that commute]).

- {name}`FVM.Concurrency.PoolEv.opPhase?`, {name}`FVM.Concurrency.PoolEv.opNeed`,
  {name}`FVM.Concurrency.PoolEv.opDrop`,
  {name}`FVM.Concurrency.PoolEv.BarIndep`; {name}`FVM.Concurrency.Cfg.barMove_opPhase`,
  {name}`FVM.Concurrency.Cfg.barMove_leave_req`, {name}`FVM.Concurrency.Cfg.barMove_indep`.

Two barrier events are independent ({name}`FVM.Concurrency.PoolEv.BarIndep`) when they are two
arrivals of one phase that name the same count; an arrival naming no count and then a drop of one
phase; two drops of one phase; a leave of a phase and an arrival or a drop of a later one, either
way round; or two leaves. An arrival's event carries the count it names
({name}`FVM.Concurrency.PoolEv.arrive`), and a drop's event the phase it is logged at
({name}`FVM.Concurrency.Bar.dropPhase`), so the independence reads the events alone and the
re-orderings it allows are decided on a log. Two moves of two threads whose events are independent
answer in the other order with the same events, and end in configurations equal up to the order of
the barrier's arrivals and members gone ({name}`FVM.Concurrency.Cfg.barMove_indep`). Two drops
logged at one phase are by members that both arrived in it or neither did, so neither, counted
first, completes the phase ({name}`FVM.Concurrency.BarOp.drops_open`). An arrival naming a count
and a drop are not independent: while the phase has no count yet, the arrival may complete the
phase alone; nor are two arrivals naming different counts. A drop and then an arrival of its phase
are not independent either, whatever the arrival names: a count named in the phase, by the arrival
or an earlier one, is met by arrivals alone, so the arrival, counted first, may complete the phase
where the drop did not.

Tests: `FVM.Tests.Concurrency.Pool.Barrier.Indep` checks that two arrivals of one phase naming one
count are independent, whatever their kinds, though their moves touch a common barrier and so are
never apart, and so are two drops of one phase; that two arrivals naming different counts, an
arrival naming a count and a drop, a drop and then an arrival of its phase (with two orders that
log the drop at different phases), two arrivals of two phases, and an arrival and the leave of its
phase are not; and applies the diamond to two threads arriving at a barrier, and to two threads
dropping from it, before arriving in the phase and after.

{docstring FVM.Concurrency.PoolEv.BarIndep}

{docstring FVM.Concurrency.Cfg.barMove_indep}
