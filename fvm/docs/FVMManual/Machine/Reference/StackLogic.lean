import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.StackLogic`" =>
%%%
tag := "machine-layer-fvmmachinestacklogic"
%%%

The weakest preconditions of {name}`FVM.SemB`, read through the view of its base.

- {name}`FVM.SemB.wp_eq_run`, by `rfl`, and {name}`FVM.SemB.triple_iff_holds`.
- {name}`FVM.SemB.holds_wp_of_view_some`, for a run that ends, and
  {name}`FVM.SemB.holds_wp_of_view_none`: the weakest precondition of a run without a result reads
  neither postcondition, only the base's exception postcondition.
- {name}`FVM.SemB.stuck_spec_total`, registered `@[spec low]`: with it, `vcgen` proves a total
  triple of an unrolling by showing that the out-of-fuel path is unreachable.

Tests: `FVM.Tests.Core.Machine.StackLogic` proves triples on both bases by reading them through the
view, and runs `vcgen` on {name FVM.Stuck.stuck}`stuck`, alone and behind a guard, under total
correctness.

{docstring FVM.SemB.wp_eq_run}

{docstring FVM.SemB.triple_iff_holds}

{docstring FVM.SemB.holds_wp_of_view_some}

{docstring FVM.SemB.stuck_spec_total}
