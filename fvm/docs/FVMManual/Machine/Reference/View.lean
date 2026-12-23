import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.View`" =>
%%%
tag := "machine-layer-fvmmachineview"
%%%

Result views of a base monad, and the logic that reads a weakest precondition through one
({ref "machine-layer-the-monad-semb-and-its-base"}[The monad `SemB` and its base]).

- {name}`FVM.ResultView` `B`: a type class with the positions {name FVM.ResultView.Pos}`Pos`, the
  view {name FVM.ResultView.view}`view`, exported into `FVM`, and five laws:
  {name FVM.ResultView.view_pure}`view_pure` and {name FVM.ResultView.view_bind}`view_bind`, the
  view follows {name Pure.pure}`pure` and bind; {name FVM.ResultView.view_le}`view_le`, a run more
  defined than an ended run ends the same way; {name FVM.ResultView.eq_of_le}`eq_of_le`, a run that
  ends from every position is below nothing but itself; and
  {name FVM.ResultView.adm_view}`adm_view`, if the supremum of a chain of runs ends, a run of the
  chain already does.
- {name}`FVM.ResultView.view_bot`, {name}`FVM.ResultView.view_stuck` and
  {name}`FVM.ResultView.view_map`.
- {name}`FVM.ResultView.view_iter_iff`:
  `view (iter step s) i = some p ↔ ∃ k, view (iterFuel step k s) i = some p`.
- Instances: {name}`FVM.instResultViewOption` (positions {name}`Unit`) and
  {name}`FVM.instResultViewStateT` (the lift through `StateT σ`, positions `σ × Pos B`). Together
  they cover the log base {name}`FVM.LogBase`, declared here, whose positions are `List Ev × Unit`
  ({ref "bases-the-log-base"}[The log base]). The trace base's instances are in
  {ref "bases-fvmtraceview"}[`FVM.Core.Trace.View`].
- {name}`FVM.ResultView.Logic` `B Pred EPred`: a type class with the fields
  {name FVM.ResultView.Logic.holds}`holds`, {name FVM.ResultView.Logic.le_iff}`le_iff`,
  {name FVM.ResultView.Logic.wp_some}`wp_some`, {name FVM.ResultView.Logic.wp_bind}`wp_bind`,
  {name FVM.ResultView.Logic.wp_bind_none}`wp_bind_none`, {name FVM.ResultView.Logic.total}`total`
  and {name FVM.ResultView.Logic.wp_total}`wp_total`; {name}`FVM.ResultView.Logic.wp_pure` is
  derived.
- Instances: {name}`FVM.instResultViewLogicOption` (`holds P _ := P`, `total := fun _ => False`)
  and {name}`FVM.instResultViewLogicStateT`.

Tests: `FVM.Tests.Core.Machine.View` runs both views, proves fuel adequacy at both bases, and
instantiates every law of both type classes.

{docstring FVM.ResultView}

{docstring FVM.LogBase}

{docstring FVM.ResultView.view_bot}

{docstring FVM.ResultView.view_stuck}

{docstring FVM.ResultView.view_iter_iff}

{docstring FVM.ResultView.Logic}
