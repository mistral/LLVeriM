import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Barrier.Uniform`" =>
%%%
tag := "pool-layer-fvmconcurrencybarrieruniform"
%%%

Uniform arrivals ({ref "pool-layer-uniform-arrivals"}[Uniform arrivals]).

- Uniform arrivals: {name}`FVM.Concurrency.KeysOk`, {name}`FVM.Concurrency.ArrUniform`;
  {name}`FVM.Concurrency.keysOk_step`, {name}`FVM.Concurrency.KeysOk.of_nil`,
  {name}`FVM.Concurrency.no_diverge`.
- One arrival key per barrier: {name}`FVM.Concurrency.GoodStatus`, {name}`FVM.Concurrency.GoodNext`,
  {name}`FVM.Concurrency.GoodBar`, {name}`FVM.Concurrency.GoodCfg`,
  {name}`FVM.Concurrency.GoodSteps`; {name}`FVM.Concurrency.goodCfg_reach`,
  {name}`FVM.Concurrency.arrUniform_of_good`, {name}`FVM.Concurrency.no_diverge_of_good`,
  {name}`FVM.Concurrency.arrUniform_of_noBar`.
- Closing a phase: {name}`FVM.Concurrency.Bar.settle_cases`,
  {name}`FVM.Concurrency.Bar.settle_expected`, {name}`FVM.Concurrency.Bar.settle_exited`,
  {name}`FVM.Concurrency.Bar.phase_le_settle`, {name}`FVM.Concurrency.Bar.settle_full`.

The arrivals of a pool configuration are uniform under `κ` ({name}`FVM.Concurrency.ArrUniform`) when
every thread about to arrive at barrier `b` carries the arrival key `κ b n` of `b`'s current phase
`n`; {name}`FVM.Concurrency.no_diverge` starts from a pool configuration whose recorded arrival keys
are those of their phase ({name}`FVM.Concurrency.KeysOk`, which a pool configuration with no barrier
has, {name}`FVM.Concurrency.KeysOk.of_nil`). One arrival key per barrier
({name}`FVM.Concurrency.GoodSteps`) asks for a predicate `G` on the controls a thread may resume at
and a predicate `B` on its barrier requests, such that:

- every step from a control in `G` ends in `G` and `B`;
- the pool's answers to the requests in `B` resume in `G` ({name}`FVM.Concurrency.GoodBar`);
- every arrival that `B` admits at a barrier `b` carries one arrival key `K b`;
- the start's statuses are in `G` and `B`, and its recorded arrival keys are those.

One arrival key per phase asks the same with the slots ({name}`FVM.Concurrency.PhSteps`, in
`Pool.Barrier.Uniform.Phase`). The three theorems read no memory: they are stated over the barrier
objects and the pool's answers to the barrier requests.

Tests: `FVM.Tests.Concurrency.Pool.Barrier.Uniform`, which tests `Pool.Barrier.Uniform.Phase`
too, has a main thread create a strict barrier for two members and spawn two workers, each of which
arrives in a loop, its `n`-th arrival with the arrival key `[n]`, then drops. No single arrival key
per barrier makes the arrivals uniform, the arrival key of each phase does, and no run faults with a
key mismatch; a run under two schedules uses the barrier at three phases, with no fault. With one
trip of the loop, the arrival key is the same at every arrival, one arrival key per barrier holds of
the steps alone, and {name FVM.Concurrency.no_diverge_of_good}`no_diverge_of_good` applies.

{docstring FVM.Concurrency.ArrUniform}

{docstring FVM.Concurrency.no_diverge}

{docstring FVM.Concurrency.GoodSteps}

{docstring FVM.Concurrency.no_diverge_of_good}
