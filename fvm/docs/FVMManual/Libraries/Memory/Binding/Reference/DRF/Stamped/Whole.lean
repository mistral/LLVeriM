import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Memory.Binding.DRF.Stamped.Whole`" =>
%%%
tag := "bindings-memorybindingdrfstampedwhole"
%%%

DRF-SC over a program's whole runs, for a model given by time stamps
({ref "bindings-time-stamped-executions"}[Time-stamped executions]).

- What a language supplies: {name}`FVM.Memory.Binding.StampedExec.Realizes`,
  {name}`FVM.Memory.Binding.StampedExec.RunBy`.
- Theorems: {name}`FVM.Memory.Binding.StampedExec.RunBy.accepted`,
  {name}`FVM.Memory.Binding.StampedExec.RunBy.drf_sc_except`,
  {name}`FVM.Memory.Binding.StampedExec.RunBy.drf_sc`.

Tests: `FVM.Tests.Memory.Binding.DRF.Stamped.Whole`, the toy language's racy program: it runs an
execution whose first read takes a write older than the latest; its run is accepted, under either
rule for sourceless reads; some accepted whole run races at that location, and some has a race
(`RunBy.drf_sc`).

{docstring FVM.Memory.Binding.StampedExec.RunBy}

{docstring FVM.Memory.Binding.StampedExec.RunBy.accepted}

{docstring FVM.Memory.Binding.StampedExec.RunBy.drf_sc_except}
