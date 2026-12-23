import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.ErrKind`" =>
%%%
tag := "memory-layer-fvmmemoryerrkind"
%%%

The error kinds ({ref "memory-layer-error-kinds"}[Error kinds]).

- {name}`FVM.Memory.ErrKind`, {name}`FVM.Memory.ErrKind.allowed`;
  {name}`FVM.Memory.ErrKind.ne_ub_of_allowed`, {name}`FVM.Memory.ErrKind.ne_unsupported_of_allowed`.
- The error kinds that a termination claim allows: {name}`FVM.Memory.ErrKind.allowedTerm`, exactly
  {name FVM.Memory.ErrKind.trap}`trap` ({name}`FVM.Memory.ErrKind.allowedTerm_iff`);
  {name}`FVM.Memory.ErrKind.allowed_of_allowedTerm`,
  {name}`FVM.Memory.ErrKind.ne_exhausted_of_allowedTerm`.

Tests: `FVM.Tests.Core.Memory.ErrKind` computes which error kinds
{name FVM.Memory.ErrKind.allowed}`allowed` accepts, {name FVM.Memory.ErrKind.trap}`trap` and
{name FVM.Memory.ErrKind.exhausted}`exhausted` and no other, and applies the two theorems to
{name FVM.Memory.ErrKind.trap}`trap`: an allowed error kind is neither
{name FVM.Memory.ErrKind.ub}`ub` nor {name FVM.Memory.ErrKind.unsupported}`unsupported`.
That it is not {name FVM.Memory.ErrKind.ub}`ub` is applied in `FVM.Tests.Core.Memory.ProgBare` and
`FVM.Tests.Core.Memory.Prog`. The test also computes which error kinds
{name FVM.Memory.ErrKind.allowedTerm}`allowedTerm` accepts, {name FVM.Memory.ErrKind.trap}`trap`
alone, states {name}`FVM.Memory.ErrKind.allowedTerm_iff` at every kind, and applies
{name}`FVM.Memory.ErrKind.allowed_of_allowedTerm` and
{name}`FVM.Memory.ErrKind.ne_exhausted_of_allowedTerm` to {name FVM.Memory.ErrKind.trap}`trap`.

{docstring FVM.Memory.ErrKind}

{docstring FVM.Memory.ErrKind.allowed}

{docstring FVM.Memory.ErrKind.allowedTerm}
