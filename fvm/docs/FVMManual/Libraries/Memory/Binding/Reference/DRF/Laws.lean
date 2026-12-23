import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Memory.Binding.DRF.Laws`" =>
%%%
tag := "bindings-memorybindingdrflaws"
%%%

DRF-SC on one graph from five laws of a race measure
({ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure]).

- {name}`FVM.Memory.Binding.DrfLaws` `po com hb so sync`, over any type of events, and
  {name}`FVM.Memory.Binding.DrfLaws.ofParts`, law 2 from race freedom, coherence agreement and `so`
  containing the communication edges between `sync` events.
- {name}`FVM.Memory.Binding.drfOrd` `hb so`: `hb`, or an `so` path with `hb` or nothing at both
  ends; {name}`FVM.Memory.Binding.DrfLaws.drfOrd_trans`,
  {name}`FVM.Memory.Binding.DrfLaws.drfOrd_irrefl`,
  {name}`FVM.Memory.Binding.DrfLaws.drfOrd_of_transGen`.
- {name}`FVM.Memory.Binding.DrfLaws.acyclic`: under the laws, `po ∪ com` is acyclic.
- {name}`FVM.Memory.Binding.DrfLaws.sc_cons`: on a graph, with values along reads-from, the
  sourceless rule, update atomicity and the causal axiom, the laws give SC-consistency.

Tests: `FVM.Tests.Memory.Binding.DRF.Laws` shows that RC11 meets the laws and derives its
graph-level DRF-SC theorem from them.

{docstring FVM.Memory.Binding.DrfLaws}

{docstring FVM.Memory.Binding.DrfLaws.acyclic}

{docstring FVM.Memory.Binding.DrfLaws.sc_cons}
