import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.Bounded`" =>
%%%
tag := "machine-layer-fvmmachinebounded"
%%%

What a check of `iterFuel step k` says about the loop `iter step`, on {name}`FVM.SemB` over any
base with a result view ({ref "machine-layer-bounded-checks"}[Bounded checks]).

- From the unrolling to the loop: {name}`FVM.SemB.run_iterFuel_le` and
  {name}`FVM.SemB.run_iter_of_iterFuel`.
- What a check finds: {name}`FVM.SemB.bounded_bug_real` for an outcome,
  {name}`FVM.SemB.bounded_sound` for a property of every run that ends within `k` steps.
- {name}`FVM.SemB.iter_eq_iterFuel_of_ret`: enough fuel everywhere gives the loop itself.
- {name}`FVM.SemB.iter_of_iterFuel_total`, the unwinding assertion, which also needs
  {name}`FVM.ResultView.Logic`.

Tests: `FVM.Tests.Core.Machine.Bounded` checks a loop over both bases: a bounded bug, a bounded
result, an unrolling equal to the loop, and the unwinding assertion, by computation and by `vcgen`.

{docstring FVM.SemB.run_iterFuel_le}

{docstring FVM.SemB.run_iter_of_iterFuel}

{docstring FVM.SemB.bounded_bug_real}

{docstring FVM.SemB.bounded_sound}

{docstring FVM.SemB.iter_eq_iterFuel_of_ret}

{docstring FVM.SemB.iter_of_iterFuel_total}
