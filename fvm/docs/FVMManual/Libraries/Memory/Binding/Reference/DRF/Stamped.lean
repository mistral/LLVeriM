import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Memory.Binding.DRF.Stamped`" =>
%%%
tag := "bindings-memorybindingdrfstamped"
%%%

Time-stamped executions, the latest write, and DRF-SC with exempt locations
({ref "bindings-time-stamped-executions"}[Time-stamped executions]).

- {name}`FVM.Memory.Binding.StampedExec` `E X`, and its conditions:
  {name}`FVM.Memory.Binding.StampedExec.HbCons`,
  {name}`FVM.Memory.Binding.StampedExec.ScLastVisible`,
  {name}`FVM.Memory.Binding.StampedExec.Valid`.
- Races: {name}`FVM.Memory.Binding.StampedExec.Acc`,
  {name}`FVM.Memory.Binding.StampedExec.DataRace`, {name}`FVM.Memory.Binding.StampedExec.MaySee`,
  {name}`FVM.Memory.Binding.StampedExec.Racy`;
  {name}`FVM.Memory.Binding.StampedExec.maySee_of_hbCons`,
  {name}`FVM.Memory.Binding.StampedExec.not_racy_of_raceFree`,
  {name}`FVM.Memory.Binding.StampedExec.racy_anti`.
- The latest write: {name}`FVM.Memory.Binding.StampedExec.Latest`,
  {name}`FVM.Memory.Binding.StampedExec.ScAt`, {name}`FVM.Memory.Binding.StampedExec.exists_top`,
  {name}`FVM.Memory.Binding.StampedExec.read_tot_latest`.
- DRF-SC: {name}`FVM.Memory.Binding.StampedExec.drf_sc_except`,
  {name}`FVM.Memory.Binding.StampedExec.drf_sc`.
- Growing locations: {name}`FVM.Memory.Binding.StampedExec.read_ge_of_chain`,
  {name}`FVM.Memory.Binding.StampedExec.rf_ge_of_chain`.

Tests: `FVM.Tests.Memory.Binding.DRF.Stamped`, the growing memory.

{docstring FVM.Memory.Binding.StampedExec}

{docstring FVM.Memory.Binding.StampedExec.read_tot_latest}

{docstring FVM.Memory.Binding.StampedExec.drf_sc_except}

{docstring FVM.Memory.Binding.StampedExec.read_ge_of_chain}
