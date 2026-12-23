import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Integration`" =>
%%%
tag := "memory-layer-fvmmemoryintegration"
%%%

The rules of the program logic used together over any lawful memory model, behind any lens that
leaves the oracle's counters outside the memory: a program that decodes an allocation from an
oracle, allocates and uses the new memory block, keeping an assertion beside it on return and on
error, proved from the two requests' guarded locality, when the allocation fails only as out of
memory ({name FVM.Memory.ErrKind.exhausted}`exhausted`) and each failure of the use is an error that
the error assertion allows. It imports `FVM.Core.Memory.Prog`.

- Theorems: {name}`FVM.Memory.alloc_then_use_guarded`, {name}`FVM.Memory.alloc_then_use`.

Tests: no instance in FVM's tests; `FVM.Tests.Core.Memory.Integration` only names the theorems.

{docstring FVM.Memory.alloc_then_use_guarded}
