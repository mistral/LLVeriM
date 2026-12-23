import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Memory.Binding.DRF.Lift`" =>
%%%
tag := "bindings-memorybindingdrflift"
%%%

DRF-SC for any race measure, from one graph to a program
({ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure]).

- Race freedom under a measure: {name}`FVM.Concurrency.Graph.RaceFreeR`;
  {name}`FVM.Concurrency.Graph.com_conflict`, {name}`FVM.Concurrency.Graph.RaceFreeR.com` (a
  race-free graph orders its communication edges or makes their ends act together);
  {name}`FVM.Concurrency.Graph.raceFreeR_of_com_sub` and
  {name}`FVM.Concurrency.Graph.raceFreeR_of_together` (two measures under which nothing races).
- The hypotheses: {name}`FVM.Memory.Binding.GraphDrfSc` (H1), with
  {name}`FVM.Memory.Binding.graphDrfSc_of_laws`; {name}`FVM.Memory.Binding.GraphProg.ScRaceFreeR`;
  {name}`FVM.Memory.Binding.GraphProg.RaceWitness` (H2), with
  {name}`FVM.Memory.Binding.GraphProg.raceWitness_iff`.
- The lift: {name}`FVM.Memory.Binding.GraphProg.drf_sc_of_witness`.
- The prefix route: {name}`FVM.Memory.Binding.RaceWitnessAt`,
  {name}`FVM.Memory.Binding.PrefixWitness`,
  {name}`FVM.Memory.Binding.GraphProg.raceWitness_of_prefix`, and from the route's laws
  {name}`FVM.Memory.Binding.PrefixLaws.prefixWitness`.
- C11's measure: {name}`FVM.Memory.Binding.RaceRule.C11.raceFreeR_iff`,
  {name}`FVM.Memory.Binding.RaceRule.C11.graphDrfSc`,
  {name}`FVM.Memory.Binding.RaceRule.C11.prefixWitness`,
  {name}`FVM.Memory.Binding.RaceRule.C11.raceWitness`.

Tests: `FVM.Tests.Memory.Binding.DRF.Lift` derives {name}`FVM.Memory.Binding.drf_scA` through the
lift, and shows on RVWMO's store buffering and load buffering graphs that a measure containing
coherence, the rule under which nothing races and RVWMO's own order each make graph-level DRF-SC
false, and that a closed prefix of load buffering keeps its whole `po ∪ rf` cycle.

{docstring FVM.Memory.Binding.GraphDrfSc}

{docstring FVM.Memory.Binding.GraphProg.RaceWitness}

{docstring FVM.Memory.Binding.GraphProg.drf_sc_of_witness}

{docstring FVM.Memory.Binding.PrefixWitness}

{docstring FVM.Memory.Binding.GraphProg.raceWitness_of_prefix}
