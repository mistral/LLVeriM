import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Memory.Binding.DRF.Stamped.Accept`" =>
%%%
tag := "bindings-memorybindingdrfstampedaccept"
%%%

The run of a valid time-stamped execution is accepted under a rule over SC that gives racing reads
the language's value ({ref "bindings-time-stamped-executions"}[Time-stamped executions]).

- The rule: {name}`FVM.Memory.Binding.RaceRule.RfMono`,
  {name}`FVM.Memory.Binding.RaceRule.C11.rfMono`,
  {name}`FVM.Memory.Binding.RaceRule.raceVal_rfMono`.
- The run's sources: {name}`FVM.Concurrency.Graph.latestAt`, {name}`FVM.Concurrency.Graph.runSrc`;
  {name}`FVM.Concurrency.Graph.racyReadR_latestAt_anti`, {name}`FVM.Concurrency.Graph.runSrc_of`,
  {name}`FVM.Concurrency.Graph.runSrc_iff`, {name}`FVM.Concurrency.Graph.runSrc_le`,
  {name}`FVM.Concurrency.Graph.latestAt_wf`.
- The execution's side: {name}`FVM.Memory.Binding.StampedExec.Rank`,
  {name}`FVM.Memory.Binding.StampedExec.HbInside`, {name}`FVM.Memory.Binding.StampedExec.NotRacyAt`;
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.isLatest`,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.latestW_ev`,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.latestAt_src`,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.runSrc_notRacy`,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.runSrc_hb`,
  {name}`FVM.Memory.Binding.StampedExec.OnGraph.run_accepted`.

Tests: `FVM.Tests.Memory.Binding.DRF.Stamped.Accept`, the growing memory's run: accepted, its check
naming no source, its read of the byte taking the initial byte;
`FVM.Tests.Memory.Binding.DRF.Stamped.Cascade`, under a rule whose order reads the sources: the run
sources no read, strictly fewer than the execution's non-racing ones, is accepted, and races at a
location where the execution is sequentially consistent.

{docstring FVM.Memory.Binding.StampedExec.OnGraph.run_accepted}
