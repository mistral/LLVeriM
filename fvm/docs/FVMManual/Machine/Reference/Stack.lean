import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.Stack`" =>
%%%
tag := "machine-layer-fvmmachinestack"
%%%

The monad {name}`FVM.SemB` over a base, its run, and the bridges that remove a reader around it.

- {name}`FVM.SemB` `ε σ B`: an `abbrev` for `ExceptT ε (StateT σ B)`.
- {name}`FVM.SemB.run` `x s`, with the equations {name}`FVM.SemB.run_pure`,
  {name}`FVM.SemB.run_throw`, {name}`FVM.SemB.run_bind` (the continuation is skipped after a
  throw), {name}`FVM.SemB.run_map` and {name}`FVM.SemB.run_stuck`.
- {name}`FVM.route` and {name}`FVM.SemB.cstep` `step`: the step of a loop on pairs of a loop state
  and a state. {name}`FVM.SemB.run_iter`: fixing the state commutes with {name}`FVM.iter`,
  `(iter step s).run s₀ = iter (cstep step) (s, s₀)`.
- {name}`FVM.SemB.adm_run`, for fixpoint induction on the run from one state.
- Reader bridges: {name}`ReaderT.run_iterFuel`, and {name}`ReaderT.triple_run_iff`, a
  triple over `ReaderT ρ m` is a triple for every reader value.

Tests: `FVM.Tests.Core.Machine.Stack` runs {name}`FVM.SemB` over both bases, checks the run
equations and the step on pairs, and uses both reader bridges.

{docstring FVM.SemB}

{docstring FVM.SemB.run}

{docstring FVM.route}

{docstring FVM.SemB.cstep}

{docstring FVM.SemB.adm_run}

{docstring ReaderT.run_iterFuel}
