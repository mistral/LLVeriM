import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.Compress`" =>
%%%
tag := "machine-layer-fvmmachinecompress"
%%%

The frame loop compressed to the block loop, and the theorems that follow from a
{ref "machine-layer-path-compression-and-the-proof-pipeline"}[compression equation].

- {name}`FVM.compK` `N K` and {name}`FVM.comp_unfold`:
  `comp N step s = step s >>= compK N (comp N step)`.
- {name}`FVM.Stops` `N x`, with {name}`FVM.stops_pure_inr`, {name}`FVM.stops_pure_inl`,
  {name}`FVM.stops_bind` and {name}`FVM.stops_map`.
- Proving a compression equation: {name}`FVM.comp_eq_of_step`, one case per kind of step; or
  {name}`FVM.ContinuesBelow` `N rank n x` and {name}`FVM.Decreasing` `N rank step`, with
  {name}`FVM.comp_eq_of_decreasing`: under {name}`FVM.Decreasing`, `comp N step` is the unique
  solution of `B s = step s >>= compK N B`.
- With `h : ∀ call, comp Mid (bigStep F call) = block call`: {name}`FVM.iter_bigStep_eq_block` (the
  frame loop is the block loop), {name}`FVM.callBig_block`
  (`callBig F c = F.init c >>= iter (block (callBig F))`), {name}`FVM.runM_call_block`,
  {name}`FVM.runM_exec_block`, and {name}`FVM.callBig_induct_block`, fixpoint induction on
  {name}`FVM.callBig` at block granularity.

Tests: `FVM.Tests.Core.Machine.Compress` proves a compression equation, one case per kind of step,
and a contract by {name}`FVM.callBig_induct_block`.

{docstring FVM.compK}

{docstring FVM.Stops}

{docstring FVM.comp_eq_of_step}

{docstring FVM.ContinuesBelow}

{docstring FVM.Decreasing}
