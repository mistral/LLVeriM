import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.Contracts`" =>
%%%
tag := "machine-layer-fvmmachinecontracts"
%%%

The recursion rules of the logic layer at the big step of every frame semantics, through its
fixpoint induction and its unfolding ({ref "machine-layer-contracts-on-the-big-step"}[Contracts on
the big step]).

- {name}`FVM.callBig_rec_partial`: partial correctness, the callees' contracts as the induction
  hypothesis.
- {name}`FVM.callBig_rec_partial_ghost`: the same for contracts indexed by a ghost.
- {name}`FVM.callBig_rec_total`: total correctness, with a {name}`Nat` measure on calls whose
  decrease `vcgen` leaves at each call; {name}`FVM.callBig_rec_total_wf`, the same with a measure in
  a well-founded order whose well-foundedness is its first argument
  ({ref "logic-layer-well-founded-measures"}[Well-founded measures]).
- {name}`FVM.callBig_rec_total_ghost` and {name}`FVM.callBig_rec_total_ghost_wf`: total correctness
  for contracts indexed by a ghost, with a measure on the call and the ghost.
- {name}`FVM.callBig_rec_total_variant`: total correctness with a measure on calls that reads the
  state, a {name Std.WP.Variant}`Variant`.

Tests: `FVM.Tests.Core.Machine.Contracts`: a frame semantics whose call of `n` returns the sum of
the numbers up to `n`, its primitives specified by equations
({ref "logic-layer-specifications-read-off-an-equation"}[Specifications read off an equation]); its
contract proved by `vcgen` with each of the rules but the last, the ghost forms keeping the
caller's state, and by {name}`FVM.callBig_induct_le`
({ref "machine-layer-fvmmachineframe"}[`FVM.Core.Machine.Frame`]); then frame semantics with
counters in memory: a counting loop, a recursion bounded by a counter and a recursion on a choice
whose ghost changes at each call.

{docstring FVM.callBig_rec_partial}

{docstring FVM.callBig_rec_partial_ghost}

{docstring FVM.callBig_rec_total}

{docstring FVM.callBig_rec_total_wf}

{docstring FVM.callBig_rec_total_ghost_wf}

{docstring FVM.callBig_rec_total_variant}
