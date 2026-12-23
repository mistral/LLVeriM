import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Barrier.Uniform.Phase`" =>
%%%
tag := "pool-layer-fvmconcurrencybarrieruniformphase"
%%%

One arrival key per phase, at barriers reached in loops
({ref "pool-layer-uniform-arrivals"}[Uniform arrivals]).

- One arrival key per phase: {name}`FVM.Concurrency.Slots`, {name}`FVM.Concurrency.PhStatus`,
  {name}`FVM.Concurrency.PhNext`, {name}`FVM.Concurrency.PhSteps`, {name}`FVM.Concurrency.PhInv`;
  {name}`FVM.Concurrency.arrUniform_of_phSteps`, {name}`FVM.Concurrency.no_diverge_of_phSteps`.
- The barrier's counting: {name}`FVM.Concurrency.BarAcct`; {name}`FVM.Concurrency.BarAcct.full_all`,
  {name}`FVM.Concurrency.BarAcct.full_gone`, {name}`FVM.Concurrency.BarAcct.record_arrive`,
  {name}`FVM.Concurrency.BarAcct.record_drop`, {name}`FVM.Concurrency.BarAcct.settle`,
  {name}`FVM.Concurrency.BarAcct.arrive`, {name}`FVM.Concurrency.BarAcct.leave`,
  {name}`FVM.Concurrency.BarAcct.drop`, {name}`FVM.Concurrency.BarAcct.create`.

A barrier's creator holds every slot of it and hands them to the threads it spawns; an arrival hands
the slot in to the barrier, the leave of the phase gives it back one count further, and a drop gives
it up for good. The barrier's side is its own counting against the slots
({name}`FVM.Concurrency.BarAcct`): a slot held is at the current phase, a slot handed in is at the
current phase or the one before, the barrier expects its slots and its members gone, and the
arrivals of the phase are as many as the slots handed in at it. The proof follows the barrier's own
update, which records an arrival or a drop, then closes the phase if it is full: recording an
arrival hands its slot in at the current phase ({name}`FVM.Concurrency.BarAcct.record_arrive`),
recording a drop gives the slot up for good ({name}`FVM.Concurrency.BarAcct.record_drop`), and
closing the phase keeps the counting ({name}`FVM.Concurrency.BarAcct.settle`), since a full phase
has every slot handed in at it ({name}`FVM.Concurrency.BarAcct.full_all`). So a phase completes only
when every slot is handed in at it. The theorem starts from one thread at a control in `G` that
holds no slot. A thread may end holding a slot: its barrier then never completes a phase again, a
deadlock, or at a strict barrier the stuck fault, not a key mismatch.

Tests: those of `Pool.Barrier.Uniform`, whose workers arrive in a loop.

{docstring FVM.Concurrency.PhSteps}

{docstring FVM.Concurrency.BarAcct}

{docstring FVM.Concurrency.BarAcct.full_all}

{docstring FVM.Concurrency.BarAcct.record_arrive}

{docstring FVM.Concurrency.no_diverge_of_phSteps}
