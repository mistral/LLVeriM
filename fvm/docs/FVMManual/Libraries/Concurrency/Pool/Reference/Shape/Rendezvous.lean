import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Shape.Rendezvous`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolshaperendezvous"
%%%

What a run log says about rendezvous, on the shape of `Pool.Shape`, beside what it says about
barriers ({ref "pool-layer-fvmconcurrencypoolshapebarrier"}[`Pool.Shape.Barrier`]).

- Arrivals before leaves, per meeting: {name}`FVM.Concurrency.MeetsFirst`,
  {name}`FVM.Concurrency.MeetInv`; {name}`FVM.Concurrency.PostUB.Reach.meetInv`,
  {name}`FVM.Concurrency.Reach.meetsFirst`.
- Barrier events name barriers: {name}`FVM.Concurrency.BarsNamed`,
  {name}`FVM.Concurrency.PostUB.Reach.barsNamed`.
- Object ids: {name}`FVM.Concurrency.Cfg.RdvIdsOk`, {name}`FVM.Concurrency.Cfg.ObjsOk`;
  {name}`FVM.Concurrency.Cfg.init_objsOk`, {name}`FVM.Concurrency.PostUB.Reach.objsOk`.
- Every arrival before every leave of its slot: {name}`FVM.Concurrency.SlotsFirst`,
  {name}`FVM.Concurrency.SlotsFirst.of_inv`, {name}`FVM.Concurrency.SlotsFirst.arrivesFirst`,
  {name}`FVM.Concurrency.SlotsFirst.meetsFirst`; {name}`FVM.Concurrency.PostUB.Reach.slotsFirst`,
  {name}`FVM.Concurrency.Reach.slotsFirst`, {name}`FVM.Concurrency.PostUB.FaultRun.slotsFirst`;
  decided entry by entry: {name}`FVM.Concurrency.slotsFirst_cons`.

Every run, under truncation or arbitrary continuation, logs each arrival at a meeting before every
leave of it, from a start whose rendezvous number their meetings soundly
({name}`FVM.Concurrency.Cfg.RdvsOk`): a leave waits for the meeting's result, and no arrival joins
a meeting that has one ({name}`FVM.Concurrency.Cfg.rdvMove_meet_fresh`). A rendezvous's id is its
creator's next child, as a barrier's and a spawned thread's are, so along a run from a start whose
pool configuration agrees with the empty run log and whose objects are sound
({name}`FVM.Concurrency.Cfg.ObjsOk`), no thread has it and no barrier shares it
({name}`FVM.Concurrency.PostUB.Reach.objsOk`).

These two facts, with the barrier's ({name}`FVM.Concurrency.ArrivesFirst`), give the order a graph
needs. A graph orders a meeting as a barrier's phase, the rendezvous in the barrier's place
({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]); its barrier
edges go forward along the run because every arrival at phase `n` of a barrier, or at meeting `n` of
a rendezvous, is logged before every leave of slot `(id, n)`, of either object, and every drop
logged at phase `n` of a barrier before every leave of its phases from `n` on
({name}`FVM.Concurrency.SlotsFirst`). Without the ids apart, a log could leave a barrier's phase
before an arrival at a meeting of a rendezvous with the same id and number, and still have its
barrier arrivals first and its meeting arrivals first, each read alone.

Tests: `FVM.Tests.Concurrency.Pool.Shape.Rendezvous` decides the slot order of three logs: one that
arrives at a barrier's phase and at a rendezvous's meeting before it leaves either has its slots
first; one that leaves a meeting before an arrival at it has not, nor has one that leaves a
barrier's phase before an arrival at a meeting of a rendezvous with the same id, although that log
has its barrier arrivals first and its meeting arrivals first. On the runs of the program of the
tests of `Pool.Shape`, from a start whose objects are sound, no run has either failing log, the run
that ends in the failed join has its slots first, and the objects stay sound along every run.

{docstring FVM.Concurrency.MeetsFirst}

{docstring FVM.Concurrency.Cfg.ObjsOk}

{docstring FVM.Concurrency.SlotsFirst}
