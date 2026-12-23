import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Swap`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolswap"
%%%

Runs re-ordered by swaps of independent moves, for any independence
({ref "pool-layer-systems-of-local-moves"}[Systems of local moves]).

- {name}`FVM.Concurrency.SwapSys`, {name}`FVM.Concurrency.SwapSys.Runs`,
  {name}`FVM.Concurrency.BlockSys.toSwapSys`; {name}`FVM.Concurrency.SwapSys.Runs.sim`,
  {name}`FVM.Concurrency.SwapSys.swap_one`, {name}`FVM.Concurrency.SwapSys.reorder`,
  {name}`FVM.Concurrency.BlockSys.Runs.toSwap`, {name}`FVM.Concurrency.BlockSys.Runs.ofSwap`.

A system whose independent moves commute ({name}`FVM.Concurrency.SwapSys`) has moves that respect a
relation saying when two states are alike, and an independence between moves: two independent
moves in a row are possible in the other order, and end alike. The moves need not touch disjoint
parts of the state, as two operations of one barrier phase, which add to one count, do not. Its
runs are closed under the re-orderings by adjacent swaps of independent moves
({name}`FVM.Concurrency.SwapSys.reorder`, on {name}`FVM.Concurrency.SwapEqBy`). A system local in
its indices is one, two moves being independent when they touch no common index
({name}`FVM.Concurrency.BlockSys.toSwapSys`), so its closure under the re-orderings that keep each
index's order follows. The barrier's independence is
`FVM.Libraries.Concurrency.Pool.Barrier.Indep`, and the pool's runs with it are such a system
(`FVM.Libraries.Concurrency.Pool.Barrier.Blind`).

Tests: `FVM.Tests.Concurrency.Pool.Swap` builds a counter that every move adds to, each two
moves independent though they read and write the one counter, and swaps two of its moves; and
derives the closure of a system local in its indices from the swaps.

{docstring FVM.Concurrency.SwapSys}

{docstring FVM.Concurrency.SwapSys.reorder}

{docstring FVM.Concurrency.BlockSys.toSwapSys}
