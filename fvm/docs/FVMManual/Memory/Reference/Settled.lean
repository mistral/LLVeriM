import VersoManual
import FVM.Core

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Core.Memory.Settled`" =>
%%%
tag := "memory-layer-fvmmemorysettled"
%%%

Reads of the global part that the rely settles
({ref "memory-layer-settled-reads-of-the-global-part"}[Settled reads of the global part]).

- {name}`FVM.Memory.Settled`, {name}`FVM.Memory.Steps`; {name}`FVM.Memory.settled_run`,
  {name}`FVM.Memory.settled_steps`, {name}`FVM.Memory.settled_const`,
  {name}`FVM.Memory.settled_map`, {name}`FVM.Memory.settled_bind`,
  {name}`FVM.Memory.settled_getD`.

A defined settled read keeps its value across any sequence of successful requests from an invariant
state, whichever code makes them. Constant reads, and fixed functions of settled reads, are settled.
With a default for the undefined case, a settled read keeps its value only where it is defined: the
default may change into a value.

Tests: `FVM.Tests.Core.Memory.Settled` shows, on the test instance, a settled read of a field that
the rely fixes, kept across any sequence of requests, and a read of a field that the rely lets grow,
which is not settled. Functions of the settled read, a partial one included, and a constant read are
settled. A settled read undefined before the first allocation, read with a default, keeps its value
from where it is defined, but is not settled from where it is undefined: it reads the default before
the first allocation and the defined value after it.

{docstring FVM.Memory.Settled}

{docstring FVM.Memory.settled_steps}

{docstring FVM.Memory.settled_getD}
