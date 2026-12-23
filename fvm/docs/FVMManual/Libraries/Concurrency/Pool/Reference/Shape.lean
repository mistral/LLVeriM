import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Shape`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolshape"
%%%

The shape of a run log, in the section of that name that ends this module's part.

- The shape: {name}`FVM.Concurrency.TagOk`, {name}`FVM.Concurrency.PeOk`,
  {name}`FVM.Concurrency.EvOk`, {name}`FVM.Concurrency.LogShape`, {name}`FVM.Concurrency.ShapeInv`;
  {name}`FVM.Concurrency.Cfg.init_shapeInv`, {name}`FVM.Concurrency.PostUB.Reach.shape`,
  {name}`FVM.Concurrency.PostUB.FaultRun.shape`, {name}`FVM.Concurrency.PostUB.FaultRun.shape_init`,
  {name}`FVM.Concurrency.LogShape.detachOk`.
- Under truncation: {name}`FVM.Concurrency.FailOnce`, {name}`FVM.Concurrency.NoBar`,
  {name}`FVM.Concurrency.badJoins`; {name}`FVM.Concurrency.Reach.badJoins`,
  {name}`FVM.Concurrency.move_badJoins`, {name}`FVM.Concurrency.PostUB.FaultRun.stop_badJoins`,
  {name}`FVM.Concurrency.PostUB.FaultRun.stop_failOnce`; {name}`FVM.Concurrency.FailLast`,
  {name}`FVM.Concurrency.move_failLast`, {name}`FVM.Concurrency.PostUB.FaultRun.stop_failLast`.
- No detach, and no spawn that orders nothing, under truncation:
  {name}`FVM.Concurrency.Prog.NoDetachReq`, {name}`FVM.Concurrency.Cfg.NoDetach`,
  {name}`FVM.Concurrency.NoDetach`; {name}`FVM.Concurrency.Reach.noDetach`,
  {name}`FVM.Concurrency.PostUB.FaultRun.stop_noDetach`; {name}`FVM.Concurrency.Prog.SyncSpawns`,
  {name}`FVM.Concurrency.SyncSpawns`; {name}`FVM.Concurrency.Reach.syncSpawns`,
  {name}`FVM.Concurrency.PostUB.FaultRun.stop_syncSpawns`.
- The conditions from the step function: {name}`FVM.Concurrency.Next.NoDetachReq`,
  {name}`FVM.Concurrency.Prog.NoDetachReq.of_rets`, {name}`FVM.Concurrency.Next.NoUnsyncSpawn`,
  {name}`FVM.Concurrency.Prog.SyncSpawns.of_rets`.

Tests: `FVM.Tests.Concurrency.Pool.Shape` runs a toy program whose main thread spawns a thread,
then joins a thread that does not exist. The run that ends in the failed join has the pool's shape,
its failed join reading off the run log that the thread was never created; it has one failed join,
at most one by {name FVM.Concurrency.PostUB.FaultRun.stop_badJoins}`PostUB.FaultRun.stop_badJoins`,
as its last entry, and no barrier event. A run log that spawns one thread twice has not the shape,
so no run has it, nor has one that detaches a thread twice or detaches a thread never created. The
toy's step may request a detach and spawn a thread that orders nothing, so the toy program meets
neither condition on programs; with each end of its step mapped so that a detach goes on instead and
every spawn orders, it meets both, read off what its step returns.

{docstring FVM.Concurrency.LogShape}

{docstring FVM.Concurrency.Prog.NoDetachReq.of_rets}

{docstring FVM.Concurrency.PostUB.Reach.shape}

# The shape of a run log
%%%
tag := "pool-layer-the-shape-of-a-run-log"
%%%

Every event of a pool run is what the run log before it allows ({name}`FVM.Concurrency.LogShape`,
{name}`FVM.Concurrency.EvOk`):

- an event of thread `i` comes after `i` was created, at the start or by a spawn event, and before
  any join of `i` ({name}`FVM.Concurrency.TagOk`);
- a spawn creates a thread that neither the start nor the run log before it has;
- a join is good after the run log before it ({name FVM.Concurrency.JoinOk}`JoinOk`), and a failed
  join fails for its reason ({name FVM.Concurrency.JoinFail.Holds}`JoinFail.Holds`);
- a detach is good after the run log before it ({name FVM.Concurrency.DetachOk}`DetachOk`): its
  thread was created, and neither joined nor detached.

This holds of every run under truncation and under arbitrary continuation alike, from a start whose
pool configuration agrees with the empty run log ({name}`FVM.Concurrency.PostUB.Reach.shape`,
{name}`FVM.Concurrency.PostUB.FaultRun.shape`), as the start of
{name FVM.Concurrency.Cfg.init}`Cfg.init` does ({name}`FVM.Concurrency.PostUB.FaultRun.shape_init`).
A faulted thread's arbitrary moves end their steps in any way, but the pool answers them, so a
faulted thread too spawns fresh threads and joins as the pool configuration allows. The proof is an
invariant of the pool configuration against the run log ({name}`FVM.Concurrency.ShapeInv`).

Two more properties of run logs hold under truncation. A run that ends at its first fault has at
most one failed join, its last move's ({name}`FVM.Concurrency.PostUB.FaultRun.stop_badJoins`): a run
without a fault has none ({name}`FVM.Concurrency.Reach.badJoins`), and a move emits at most one
({name}`FVM.Concurrency.move_badJoins`). The theorem
{name}`FVM.Concurrency.PostUB.FaultRun.stop_failOnce` states the consequence
{name}`FVM.Concurrency.FailOnce`: two failed joins that name one thread for one reason, both because
it did not exist yet, both because it was joined already or both because it was detached, are made
by one thread. That failed join is the run's last entry
({name}`FVM.Concurrency.PostUB.FaultRun.stop_failLast`): a move puts its own and memory events
before it ({name}`FVM.Concurrency.move_failLast`).

Two more hold of the runs of a program, under truncation, by a condition on the program. A program
that never requests a detach ({name}`FVM.Concurrency.Prog.NoDetachReq`) has no detach event in a
run from a start with no thread detached or blocked on a detach
({name}`FVM.Concurrency.Cfg.NoDetach`, {name}`FVM.Concurrency.PostUB.FaultRun.stop_noDetach`), and a
program whose spawns all order ({name}`FVM.Concurrency.Prog.SyncSpawns`) has no spawn of kind
{name FVM.Concurrency.DropKind.unsync}`unsync` in its runs
({name}`FVM.Concurrency.PostUB.FaultRun.stop_syncSpawns`).

Both conditions are on the step function alone, whatever the program's lens, memory events and
classifier, so a language proves them from what its step returns on its halting runs
({name}`FVM.Rets`): a step that never returns a detach request
({name}`FVM.Concurrency.Prog.NoDetachReq.of_rets`), or never a spawn of kind
{name FVM.Concurrency.DropKind.unsync}`unsync` ({name}`FVM.Concurrency.Prog.SyncSpawns.of_rets`).
It proves that premise piece by piece, one rule per construct of its step:
{name FVM.Rets.pure}`Rets.pure`, {name FVM.Rets.throw}`Rets.throw`,
{name FVM.Rets.bind}`Rets.bind` (or {name FVM.Rets.bind_of}`Rets.bind_of` when the rest needs what
came before) and {name FVM.Rets.map}`Rets.map`.
