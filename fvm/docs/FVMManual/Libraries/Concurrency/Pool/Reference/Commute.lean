import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Commute`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolcommute"
%%%

Systems of local moves ({ref "pool-layer-systems-of-local-moves"}[Systems of local moves]).

- Moves of threads: {name}`FVM.Concurrency.Touches`, {name}`FVM.Concurrency.logOf`,
  {name}`FVM.Concurrency.MoveSys`, {name}`FVM.Concurrency.MoveSys.Runs`,
  {name}`FVM.Concurrency.MoveSys.Eqv`; {name}`FVM.Concurrency.MoveSys.commute`,
  {name}`FVM.Concurrency.MoveSys.commute_runs`, {name}`FVM.Concurrency.MoveSys.front`,
  {name}`FVM.Concurrency.MoveSys.reorder`.
- Moves in any indices: {name}`FVM.Concurrency.BlockSys`, {name}`FVM.Concurrency.BlockSys.Runs`;
  {name}`FVM.Concurrency.BlockSys.commute`, {name}`FVM.Concurrency.BlockSys.commute_back`,
  {name}`FVM.Concurrency.BlockSys.reorder`; {name}`FVM.Concurrency.SameBlocks`,
  {name}`FVM.Concurrency.MoveSys.toBlockSys`, {name}`FVM.Concurrency.MoveSys.reorderB`,
  {name}`FVM.Concurrency.SameBlocks.sameCommon`.
- The pool's runs: {name}`FVM.Concurrency.BlockClosed`, {name}`FVM.Concurrency.StopBlockClosed`;
  {name}`FVM.Concurrency.PostUB.Reports.of_blocks`, {name}`FVM.Concurrency.rules_coincide_blocks`.

In a run whose moves emit at most one event each, an event preceded only by events about none of its
threads is emitted first by a run made of its move and the moves of its threads before it that emit
nothing, followed by the other moves in their order ({name}`FVM.Concurrency.MoveSys.front`);
{name}`FVM.Concurrency.MoveSys.reorder` follows, with an end that agrees with the run's on every
thread. The pool's moves, with the threads as indices, are a system local in any indices
({name}`FVM.Concurrency.MoveSys.toBlockSys`, {name}`FVM.Concurrency.MoveSys.reorderB`). The run log
of a whole-move re-ordering ({name}`FVM.Concurrency.SameBlocks`) is a common-thread re-ordering
({name}`FVM.Concurrency.SameBlocks.sameCommon`).

When the pool's runs with a fault of error kind {name FVM.Memory.ErrKind.ub}`ub` are closed under
whole-move re-orderings ({name}`FVM.Concurrency.BlockClosed`), truncation and arbitrary continuation
agree on a model each of whose consistent run logs has a whole-move re-ordering all of whose
prefixes are consistent ({name}`FVM.Concurrency.rules_coincide_blocks`). A report under one model is
then a report under another that accepts a re-ordering of each consistent run log of the first
({name}`FVM.Concurrency.PostUB.Reports.of_blocks`). {name}`FVM.Concurrency.StopBlockClosed` is the
same closure for the runs that end at their first fault.

Tests: `FVM.Tests.Concurrency.Pool.Commute` gives every thread a counter, which a move emits
and increments: the moves are local, and the run in which the main thread moves, then its child, has
a re-ordering in which the child moves first. With moves of two events, a common-thread re-ordering
that splits a move is no run's run log, while the re-ordering of whole moves is a run.

{docstring FVM.Concurrency.MoveSys}

{docstring FVM.Concurrency.MoveSys.reorder}

{docstring FVM.Concurrency.BlockSys}

{docstring FVM.Concurrency.BlockSys.reorder}

{docstring FVM.Concurrency.BlockClosed}

{docstring FVM.Concurrency.rules_coincide_blocks}
