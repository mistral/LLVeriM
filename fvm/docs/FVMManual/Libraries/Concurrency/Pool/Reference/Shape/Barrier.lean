import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Shape.Barrier`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolshapebarrier"
%%%

What a run log says about barriers, on the shape of `Pool.Shape`
({ref "pool-layer-the-shape-of-a-run-log"}[The shape of a run log]).

- Under truncation: {name}`FVM.Concurrency.Prog.NoBarReq`, {name}`FVM.Concurrency.Cfg.NoBarWait`;
  {name}`FVM.Concurrency.Reach.noBar`, {name}`FVM.Concurrency.PostUB.FaultRun.stop_noBar`; from the
  step function, {name}`FVM.Concurrency.Next.NoBarReq`,
  {name}`FVM.Concurrency.Prog.NoBarReq.of_rets`.
- Under truncation, the end of a run: {name}`FVM.Concurrency.PostUB.FaultRun.stop_not_bar`.
- Under arbitrary continuation: {name}`FVM.Concurrency.PostUB.Reach.arb_newBar`.
- Arrivals before leaves, under both: {name}`FVM.Concurrency.ArrivesFirst`,
  {name}`FVM.Concurrency.ArriveInv`; {name}`FVM.Concurrency.PostUB.Reach.arriveInv`,
  {name}`FVM.Concurrency.Reach.arrivesFirst`, {name}`FVM.Concurrency.PostUB.FaultRun.arrivesFirst`.
- Drops before leaves, from the phase they are logged at on: {name}`FVM.Concurrency.DropsFirst`;
  provisional: {name}`FVM.Concurrency.Reach.dropsFirst`.
- Barrier ids, under both: {name}`FVM.Concurrency.Cfg.BarIdsOk`;
  {name}`FVM.Concurrency.Cfg.init_barIdsOk`, {name}`FVM.Concurrency.PostUB.Reach.barIdsOk`,
  {name}`FVM.Concurrency.Cfg.BarIdsOk.get_none`,
  {name}`FVM.Concurrency.PostUB.Reach.get_none_of_bar`.

A program that never requests a barrier ({name}`FVM.Concurrency.Prog.NoBarReq`) has no barrier
event in a run that ends at its first fault, from a start where no thread waits at a barrier
({name}`FVM.Concurrency.PostUB.FaultRun.stop_noBar`). The absence of barrier events fails under
arbitrary continuation: a faulted thread that has not finished may create a barrier, which the pool
answers with a barrier event, when the hook emits nothing between two equal memories
({name}`FVM.Concurrency.PostUB.Reach.arb_newBar`). So for such a hook, a condition on programs that
forbids barrier events in their runs under arbitrary continuation holds of no program with a
reachable fault of error kind {name FVM.Memory.ErrKind.ub}`ub`.

For a program that never requests a barrier, from a start where no thread waits at one, a run that
ends at its first fault does not end in a barrier fault
({name}`FVM.Concurrency.PostUB.FaultRun.stop_not_bar`). Under arbitrary continuation, a thread of
its that has not faulted never waits at a barrier, and a barrier fault is the move of a thread
waiting at one, so none of them faults on a barrier (`Pool.Blind`,
{ref "pool-layer-blind-programs"}[Blind programs]).

Two more hold under truncation and arbitrary continuation alike, as the shape does. Every run, from
any start, logs each arrival at a phase of a barrier, and each drop during it, before every leave of
that phase ({name}`FVM.Concurrency.ArrivesFirst`, {name}`FVM.Concurrency.PostUB.Reach.arriveInv`): a
phase completes no earlier than the move that logs its last arrival or drop, a leave waits for that
completion, and a phase never reopens. A test that selects a completed phase, which it does only
once that phase has completed, counts as a leave of it; one that selects none, whatever its answer,
leaves no phase. A drop logged at a phase is also before every leave of a later phase, since a
synchronising drop may order the leaves of the first phase it counts in, which may be a later one
({name}`FVM.Concurrency.DropsFirst`). Every run logs a rendezvous's meetings in the same way, from a
start whose rendezvous number their meetings soundly
({name}`FVM.Concurrency.PostUB.Reach.meetInv`). And
along a run from the start, an id names a thread or a barrier, not both
({name}`FVM.Concurrency.PostUB.Reach.get_none_of_bar`): a spawn and a barrier's creation both take
the creator's next id, which no thread and no barrier has ({name}`FVM.Concurrency.Cfg.BarIdsOk`);
nor does a barrier share an id with a rendezvous ({name}`FVM.Concurrency.Cfg.ObjsOk`,
{name}`FVM.Concurrency.PostUB.Reach.objsOk`).

The condition {name}`FVM.Concurrency.Prog.NoBarReq` is on the step function alone, as the
conditions on detaches and spawns are ({ref "pool-layer-the-shape-of-a-run-log"}[The shape of a
run log]): it holds when no step returns a barrier request on a halting run
({name}`FVM.Concurrency.Prog.NoBarReq.of_rets`).

Tests: `FVM.Tests.Concurrency.Pool.Shape.Barrier`, on the program of the tests of `Pool.Shape`:
its step never returns a barrier request, so the program never requests one and its run that ends
in the failed join has no barrier event; a run log that leaves a barrier's phase before an arrival
at it is no run's. Under arbitrary continuation, the faulted main thread may create a barrier, so a
run with the fault has a barrier event although the program requests none; along every run from the
start, no thread has a barrier's id.

{docstring FVM.Concurrency.PostUB.Reach.arb_newBar}

{docstring FVM.Concurrency.ArrivesFirst}

{docstring FVM.Concurrency.Cfg.BarIdsOk}
