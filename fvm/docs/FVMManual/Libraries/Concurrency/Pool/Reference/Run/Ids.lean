import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Run.Ids`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolrunids"
%%%

Joins and ids along a run ({ref "pool-layer-thread-ids"}[Thread ids],
{ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]).

- Joins and detaches: {name}`FVM.Concurrency.JoinOk`, {name}`FVM.Concurrency.DetachOk`,
  {name}`FVM.Concurrency.JoinFail.Holds`;
  {name}`FVM.Concurrency.Reach.join_done`, {name}`FVM.Concurrency.Reach.has_iff`,
  {name}`FVM.Concurrency.Reach.joined_iff`, {name}`FVM.Concurrency.Reach.join_ok`,
  {name}`FVM.Concurrency.Reach.join_bad`; in one move, {name}`FVM.Concurrency.StepCase.joined_iff`,
  {name}`FVM.Concurrency.StepCase.join_ev`.
- Ids: {name}`FVM.Concurrency.spawnsOf`, {name}`FVM.Concurrency.TreeOk`,
  {name}`FVM.Concurrency.Cfg.IdsOk`; {name}`FVM.Concurrency.Reach.spawns`,
  {name}`FVM.Concurrency.Cfg.init_idsOk`, {name}`FVM.Concurrency.Cfg.IdsOk.fresh`,
  {name}`FVM.Concurrency.Reach.idsOk`.

Why a join is bad is read off the spawn and join events before it
({name}`FVM.Concurrency.Reach.join_bad`, {name}`FVM.Concurrency.JoinFail.Holds`): after them, the
join is not good ({name}`FVM.Concurrency.JoinOk`), but for a join that faults because another join
of its thread is pending, which reads the other threads' waits, and no event shows them. A join that
succeeds is good after the run log
before it ({name}`FVM.Concurrency.Reach.join_ok`), and so is a detach that succeeds
({name}`FVM.Concurrency.DetachOk`: its thread was created, and neither joined nor detached, which
the shape of a run log records), and a joined thread has finished
({name}`FVM.Concurrency.Reach.join_done`). The thread ids of a pool configuration form a spawn tree
({name}`FVM.Concurrency.Cfg.IdsOk`) when they are distinct and none is a child that its parent has
not created yet, or a descendant of one. The start has it, every run keeps it, and then no thread
has the id of a thread's next child ({name}`FVM.Concurrency.Cfg.IdsOk.fresh`).

Tests: `FVM.Tests.Concurrency.Pool.Run.Ids` checks, on the toy pool, that the main thread's
spawns are its first children along every interleaving, that the ids stay a spawn tree, that a join
that succeeds is good after the run log before it, and that a failed join's reason is read off the
run log before it.

{docstring FVM.Concurrency.Reach.spawns}

{docstring FVM.Concurrency.Cfg.IdsOk}

{docstring FVM.Concurrency.Reach.join_bad}
