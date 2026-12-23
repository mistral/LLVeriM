import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Barrier.Blind`" =>
%%%
tag := "pool-layer-fvmconcurrencybarrierblind"
%%%

The runs of a blind program under arbitrary continuation, re-ordered across barrier operations
({ref "pool-layer-blind-programs"}[Blind programs],
{ref "pool-layer-barrier-operations-that-commute"}[Barrier operations that commute]).

- {name}`FVM.Concurrency.PermEqv`, {name}`FVM.Concurrency.BarPair`,
  {name}`FVM.Concurrency.PoolEv.isBarStep`, {name}`FVM.Concurrency.blindSwapSys`;
  {name}`FVM.Concurrency.ArbStep.perm`, {name}`FVM.Concurrency.ArbMove.perm`,
  {name}`FVM.Concurrency.PermEqv.sim`,
  {name}`FVM.Concurrency.move_barStep`, {name}`FVM.Concurrency.ArbMove.barStep`,
  {name}`FVM.Concurrency.ArbMove.of_barMove`, {name}`FVM.Concurrency.blind_reduce`.

Every move of arbitrary continuation answers alike from configurations equal up to the order of
their barriers' arrivals and members gone
({name}`FVM.Concurrency.ArbMove.perm`), so pool states that agree on every thread with such a
configuration are alike ({name}`FVM.Concurrency.PermEqv`) and every move respects that. The pool's
runs are then a system whose independent moves commute ({name}`FVM.Concurrency.blindSwapSys`): two
moves are independent when they touch no common thread, or when they are two threads' barrier moves
whose events are independent ({name}`FVM.Concurrency.BarPair`). In a run, an interleaving of two
lists of moves, each move of the second independent of each of the first, may then be replaced by
the first list followed by the second, the run ending alike ({name}`FVM.Concurrency.blind_reduce`):
between two barriers, one thread may run after the other, their arrivals at a common barrier
included when they name one count. Not yet proved: the
reduction for a program that reads the shared memory, whose moves of two threads at no common
barrier need not commute.

Tests: `FVM.Tests.Concurrency.Pool.Barrier.Blind` runs, move by move, a blind program whose main
thread creates a barrier for two members, spawns a child and both arrive, and applies the
reduction to put the child's arrival before the main thread's.

{docstring FVM.Concurrency.PermEqv}

{docstring FVM.Concurrency.blindSwapSys}

{docstring FVM.Concurrency.blind_reduce}
