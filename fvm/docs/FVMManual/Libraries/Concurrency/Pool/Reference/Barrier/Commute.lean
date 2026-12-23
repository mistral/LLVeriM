import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Barrier.Commute`" =>
%%%
tag := "pool-layer-fvmconcurrencybarriercommute"
%%%

Barrier operations that commute, on the barrier object of
`FVM.Libraries.Concurrency.Pool.Barrier.Basic`
({ref "pool-layer-the-barrier-object"}[The barrier object],
{ref "pool-layer-barrier-operations-that-commute"}[Barrier operations that commute]).

- {name}`FVM.Concurrency.BarOp`, {name}`FVM.Concurrency.BarOp.apply`,
  {name}`FVM.Concurrency.BarOp.record`, {name}`FVM.Concurrency.BarOp.Allowed`,
  {name}`FVM.Concurrency.Bar.Perm`; {name}`FVM.Concurrency.BarOp.apply_ok_iff`,
  {name}`FVM.Concurrency.Bar.Perm.settle`, {name}`FVM.Concurrency.BarOp.apply_perm`,
  {name}`FVM.Concurrency.BarOp.apply_perm_error`,
  {name}`FVM.Concurrency.BarOp.full_record_of_arrive`, {name}`FVM.Concurrency.BarOp.commute`,
  {name}`FVM.Concurrency.BarOp.commute_iff`, {name}`FVM.Concurrency.BarOp.commute_eq`,
  {name}`FVM.Concurrency.Bar.arrive_commute`, {name}`FVM.Concurrency.BarOp.Fits`.

Two threads' operations on one barrier touch a common object, so the re-orderings that keep the
order of every thread and barrier never swap them. A phase counts its arrivals and members gone,
though, so two of its operations that complete nothing add to the count in either order
({name}`FVM.Concurrency.BarOp.commute`): when the first completes no phase, and the second, counted
first, would complete none either, and the checks that read the pending count and the completion
pass in the other order ({name}`FVM.Concurrency.BarOp.Fits`: a bound an operation names, an arrival
that must not complete its phase, an arrival that must not exceed what its phase still expects), the
barrier answers both in the other order, each records the phase it recorded before, and the barriers
they end in are equal up to the order of the phase's arrivals and of the members gone
({name}`FVM.Concurrency.Bar.Perm`). On such barriers the barrier answers every operation alike, and
faults for the same reason ({name}`FVM.Concurrency.BarOp.apply_perm`,
{name}`FVM.Concurrency.BarOp.apply_perm_error`). When the first operation is an arrival the phase
counts, two counts that leave the phase's count the same and two equal changes to the pending count
give the second condition ({name}`FVM.Concurrency.BarOp.full_record_of_arrive`), which is not
needed for it: an arrival that names a count and, counted first, completes no phase commutes with
one that names none.
A drop first does not give it: a drop by a member that arrived in the phase counts only from the
next phase, so it may complete nothing where the other operation, counted first, completes the
phase. When the checks of {name}`FVM.Concurrency.BarOp.Fits` pass in the other order, the two
conditions together are exact: two operations commute exactly when neither, counted first, completes
the phase, but for an arrival and then a drop of one thread, which never commute
({name}`FVM.Concurrency.BarOp.commute_iff`). When the second operation completes the phase, the two
end in the same barrier, unless both are drops, whose order the members gone keep
({name}`FVM.Concurrency.BarOp.commute_eq`); two arrivals end alike but for the order of the phase's
arrivals ({name}`FVM.Concurrency.Bar.arrive_commute`). The kind of an arrival plays no part: the
barrier does not read it. The pool's barrier moves commute alike
(`FVM.Libraries.Concurrency.Pool.Barrier.Moves`), and the runs of a
blind program are closed under such swaps (`FVM.Libraries.Concurrency.Pool.Barrier.Blind`).

Tests: `FVM.Tests.Concurrency.Pool.Barrier.Commute` applies the commutation to two arrivals of one
phase, of two threads and of one, and to an arrival naming a count with one naming none; checks
that the barriers they end in differ by the order of the arrivals only, and are equal when the
second completes the phase, unless both are drops; that an arrival and a drop commute at a barrier
without exit order and, at one with it, are never both answered in one phase; and that each
condition is needed: when the first operation completes its phase, the phases the two record
change when swapped; when the second, counted first, completes the phase, as an arrival naming a
smaller count does, it records this phase and the first the next; and one thread's arrival then
drop, swapped, is an arrival of a member gone.

{docstring FVM.Concurrency.BarOp}

{docstring FVM.Concurrency.BarOp.Allowed}

{docstring FVM.Concurrency.Bar.Perm}

{docstring FVM.Concurrency.BarOp.commute}
