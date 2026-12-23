import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Memory.Binding.DRF.Stamped.Graph`" =>
%%%
tag := "bindings-memorybindingdrfstampedgraph"
%%%

A time-stamped execution on a graph under a race rule: its data races and racing reads are among
the graph's when the rule's order lies inside happens-before, and DRF-SC through the graph
({ref "bindings-time-stamped-executions"}[Time-stamped executions]).

- {name}`FVM.Memory.Binding.StampedExec.OnGraph`;
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.lab_of_acc`.
- Under the rule's order inside happens-before:
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.maySee`,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.raceR`,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.racyReadR`,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.drf_sc_except`,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.drf_sc`.
- Under happens-before inside the rule's order:
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.exists_maySee`,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.dataRace`,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.racy`; with both,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.racy_iff`.

Tests: `FVM.Tests.Memory.Binding.DRF.Stamped.Graph`, the growing memory on a graph, and a rule whose
order relates every two events, under which the graph has no race and the length is not
sequentially consistent.

{docstring FVM.Memory.Binding.StampedExec.OnGraph}

{docstring FVM.Memory.Binding.StampedExec.OnGraph.racy_iff}

{docstring FVM.Memory.Binding.StampedExec.OnGraph.drf_sc_except}
