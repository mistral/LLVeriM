import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Memory.Binding.DRF.Rvwmo`" =>
%%%
tag := "bindings-memorybindingdrfrvwmo"
%%%

DRF-SC on one graph for RVWMO, from the five laws
({ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure]).

- {name}`FVM.Memory.Binding.Rvwmo.sw`, `[RL] ; rfe ; [AQ]`, and
  {name}`FVM.Memory.Binding.Rvwmo.drfHb`, the measure `(po ∪ sw)⁺`;
  {name}`FVM.Memory.Binding.RaceRule.rvwmo`, the measure as a race rule, the sequentially consistent
  accesses acting together.
- {name}`FVM.Memory.Binding.Rvwmo.drfHb_cases`: a path of the measure is program order, or program
  order, a path of the main axiom's relation from a releasing write to an acquiring read, and
  program order; {name}`FVM.Memory.Binding.Rvwmo.drfHb_main`,
  {name}`FVM.Memory.Binding.Rvwmo.drfHb_irrefl`.
- {name}`FVM.Memory.Binding.Rvwmo.com_main_or_po`: a communication edge is an edge of the main
  axiom's relation, or reads-from in program order; on any graph,
  {name}`FVM.Concurrency.Graph.isMem_of_com`, its two ends are memory accesses.
- {name}`FVM.Memory.Binding.Rvwmo.drfLaws`, {name}`FVM.Memory.Binding.Rvwmo.sc_of_raceFree`,
  {name}`FVM.Memory.Binding.Rvwmo.graphDrfSc`.
- {name}`FVM.Memory.Binding.Rvwmo.drf_sc_of_witness`: the lift at RVWMO, for a program with a race
  witness; for one program, no more than {name}`FVM.Memory.Binding.Rvwmo.graphDrfSc`.

Tests: `FVM.Tests.Memory.Binding.DRF.Rvwmo`, with load buffering through a control dependency: its
SC graphs are race-free; with the dependency uncited in the modes, RVWMO accepts its racy
load-buffering graph, which is not SC, and the program has no race witness; cited, as RISC-V's
are, the program has one and is DRF-SC.

{docstring FVM.Memory.Binding.Rvwmo.drfHb}

{docstring FVM.Memory.Binding.RaceRule.rvwmo}

{docstring FVM.Memory.Binding.Rvwmo.drfLaws}

{docstring FVM.Memory.Binding.Rvwmo.sc_of_raceFree}

{docstring FVM.Memory.Binding.Rvwmo.graphDrfSc}

{docstring FVM.Memory.Binding.Rvwmo.drf_sc_of_witness}
