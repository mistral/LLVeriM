import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.SmallStep`" =>
%%%
tag := "machine-layer-fvmmachinesmallstep"
%%%

The machine, one step at a time, with no fixpoint
({ref "machine-layer-small-steps"}[Small steps]).

- {name}`FVM.stepN` `F n s := iterN (mstep F) n s`, the iteration layer's `n` steps of a loop
  ({ref "iteration-layer-fvmiterationfuel"}[`FVM.Core.Iteration.Fuel`]), with
  {name}`FVM.stepN_zero`, {name}`FVM.stepN_succ`, {name}`FVM.stepN_one` and {name}`FVM.stepN_add`.
- {name}`FVM.runM_eq_stepN`, {name}`FVM.stepN_le_run`, {name}`FVM.runM_of_stepN_inr`,
  {name}`FVM.runM_of_stepN_inl`: the {name}`FVM.iterN` facts on the machine.
- {name}`FVM.callBig_of_stepN_inr` computes a big-step result by evaluating a fixpoint-free prefix.

Tests: `FVM.Tests.Core.Machine.SmallStep` checks the configurations of a recursive call step by step
against an expected list, and proves a big-step result from a finished prefix by
{name}`FVM.callBig_of_stepN_inr`, closed by `rfl`.

{docstring FVM.stepN}

{docstring FVM.stepN_zero}

{docstring FVM.stepN_succ}

{docstring FVM.stepN_one}

{docstring FVM.stepN_add}

{docstring FVM.runM_eq_stepN}

{docstring FVM.stepN_le_run}

{docstring FVM.runM_of_stepN_inr}

{docstring FVM.runM_of_stepN_inl}

{docstring FVM.callBig_of_stepN_inr}
