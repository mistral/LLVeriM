import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Facets.Blind`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolfacetsblind"
%%%

The closures of blind programs under facet re-orderings
({ref "pool-layer-blind-programs"}[Blind programs]).

- The system: {name}`FVM.Concurrency.PAgreeF`, {name}`FVM.Concurrency.ArbMove.frameF`,
  {name}`FVM.Concurrency.ArbMove.locF`, {name}`FVM.Concurrency.arbSysF`.
- The closures: {name}`FVM.Concurrency.PostUB.Reach.reorderF`,
  {name}`FVM.Concurrency.reinterleaveClosed_sameFacets`,
  {name}`FVM.Concurrency.rules_coincide_blindF`, {name}`FVM.Concurrency.PostUB.Reach.reorderBF`,
  {name}`FVM.Concurrency.blockClosedF`, {name}`FVM.Concurrency.stopBlockClosedF`.

The system of facets has the moves of {name}`FVM.Concurrency.arbSys`, so the two have the same
runs, and states that agree on every facet agree on every thread. The closures take the hypotheses
of their thread forms: a blind program, a free hook, one event per step for the closure on run
logs, silent thread errors of other kinds and no join or barrier fault of another kind after
undefined behaviour ({name}`FVM.Concurrency.NoPoolEndAfterUB`) for the closures under arbitrary
continuation, and a start that keeps to the waits.

Tests: `FVM.Tests.Concurrency.Pool.Facets.Blind` runs a blind toy program whose main thread spawns a
thread, detaches it and fails. The run log with the detach swapped with the child's event is a run
of arbitrary continuation by {name}`FVM.Concurrency.reinterleaveClosed_sameFacets`, and the run of
another schedule; the whole-move and keyed closures apply to the program, which requests no barrier
and keeps the default error kinds of the pool's faults, and so meets
{name}`FVM.Concurrency.NoPoolEndAfterUB`.

{docstring FVM.Concurrency.reinterleaveClosed_sameFacets}

{docstring FVM.Concurrency.stopBlockClosedF}
