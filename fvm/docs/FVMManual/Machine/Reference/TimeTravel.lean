import VersoManual
import FVM.Core
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Machine.TimeTravel`" =>
%%%
tag := "machine-layer-fvmmachinetimetravel"
%%%

A class of outcomes read as an exception, against the same class read as any behaviour: first for
any type of behaviours, then on {name}`FVM.SemB` ({ref "machine-layer-time-travel"}[Time travel]).

- {name}`FVM.BehAny` `isUB obs`: the behaviours in the any-behaviour reading, over a type `O` of
  resolutions of the internal choices.
- {name}`FVM.behAny_iff_exc`, and {name}`FVM.not_behAny_of_reachesUB`: a program that reaches the
  class under one resolution meets no specification that rules out a behaviour.
- {name}`FVM.SemB.ReachesUB` `isUB x s i`, with {name}`FVM.SemB.reachesUB_throw`.
- {name}`FVM.SemB.behAny` `isUB x s i` and {name}`FVM.SemB.behAny_iff_exc`: the same on
  {name}`FVM.SemB`, for a family `x : O → SemB ε σ B α`, one run per resolution.
- {name}`FVM.SemB.forall_noUB_iff_wp`, with the outcome postcondition `EU'` given by its meaning
  `hEU'`.
- {name}`FVM.SemB.spec` `post EU Q i₀`, and {name}`FVM.SemB.behAny_iff_wp`: for a specification that
  rules out at least one behaviour, the behaviours in the any-behaviour reading meet it iff the
  program meets it under every resolution, with the class excluded from the outcome postcondition.
- {name}`FVM.SemB.ub_post_true_unsound`.

Tests: `FVM.Tests.Core.Machine.TimeTravel` resolves an internal choice that leads to an outcome of
the class, another outcome, or a result, over both bases, with an event recorded before the outcome,
and exercises every theorem.

{docstring FVM.BehAny}

{docstring FVM.behAny_iff_exc}

{docstring FVM.SemB.ReachesUB}

{docstring FVM.SemB.behAny}

{docstring FVM.SemB.behAny_iff_exc}

{docstring FVM.SemB.forall_noUB_iff_wp}

{docstring FVM.SemB.spec}

{docstring FVM.SemB.ub_post_true_unsound}
