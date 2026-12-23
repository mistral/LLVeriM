import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Memory.Binding.DRF.Stamped.Interleave`" =>
%%%
tag := "bindings-memorybindingdrfstampedinterleave"
%%%

The graph of an interleaving in a rank is sequentially consistent
({ref "bindings-time-stamped-executions"}[Time-stamped executions]).

- The latest write: {name}`FVM.Concurrency.Graph.IsLatest`, {name}`FVM.Concurrency.Graph.latestW`,
  {name}`FVM.Concurrency.Graph.latestVal`; {name}`FVM.Concurrency.Graph.exists_isLatest`,
  {name}`FVM.Concurrency.Graph.IsLatest.unique`, {name}`FVM.Concurrency.Graph.latestW_some`,
  {name}`FVM.Concurrency.Graph.latestW_none`, {name}`FVM.Concurrency.Graph.latestW_eq`,
  {name}`FVM.Concurrency.Graph.IsLatest.of_same`.
- A rank gives SC: {name}`FVM.Concurrency.Graph.rankCo`, {name}`FVM.Concurrency.Graph.wf_of_rank`,
  {name}`FVM.Concurrency.Graph.scCons_of_rank`.
- The interleaving's graph: {name}`FVM.Concurrency.Graph.interleave`,
  {name}`FVM.Concurrency.Graph.interleave_lab`, {name}`FVM.Concurrency.Graph.interleave_same`,
  {name}`FVM.Concurrency.Graph.interleave_sc`.

Tests: `FVM.Tests.Memory.Binding.DRF.Stamped.Accept`, the growing memory's interleaving.

{docstring FVM.Concurrency.Graph.scCons_of_rank}

{docstring FVM.Concurrency.Graph.interleave_sc}
