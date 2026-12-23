import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.FairMeasure`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolfairmeasure"
%%%

The fair measure rule ({ref "pool-layer-termination-of-pool-runs"}[Termination of pool runs]).

- What a pool step does: {name}`FVM.Concurrency.poolStep_ret_cases`,
  {name}`FVM.Concurrency.poolStep_div_cases`.
- A run that does not terminate is an infinite run:
  {name}`FVM.Concurrency.exists_isRun_of_not_terminatesAt`.
- The rule, at ranks in any well-founded order: {name}`FVM.Concurrency.fairEnd_of_helper_wf`;
  at natural-number ranks: {name}`FVM.Concurrency.fairEnd_of_helper`.

The infinite run is built from the trace layer's divergence ({name}`FVM.TStep.Diverges`): a run that
does not terminate and halts with no bad end diverges ({name}`FVM.TStep.terminates_iff`), and with
no move that diverges, each of its steps is a pool step that goes on. The rule reads the run's
schedule only through weak fairness to the helper, which the helper earns by staying able to move;
the readiness of the other threads, and whether the helper is picked at a given step, are not read.

Tests: `FVM.Tests.Concurrency.Pool.FairMeasure`, on the toy pool. The spin wait of the termination
tests terminates at every schedule weakly fair to every thread, by the rule: the invariant is the
start or a configuration from which every interleaving ends within some number of moves, the
measure the least such number (`11` at the start, from which no number works), the helper the main
thread at the start and any thread that can move past it. At the scheduler that always picks the
spinning thread, the run from the start does not terminate, and it is an infinite run through the
invariant.

{docstring FVM.Concurrency.exists_isRun_of_not_terminatesAt}

{docstring FVM.Concurrency.fairEnd_of_helper_wf}

{docstring FVM.Concurrency.fairEnd_of_helper}
