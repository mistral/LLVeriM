import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Erase`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolerase"
%%%

The memory-event hook and its erasure ({ref "pool-layer-memory-events-in-the-run"}[Memory events in
the run]).

- {name}`FVM.Concurrency.Prog.noExt`, {name}`FVM.Concurrency.PoolEv.isMem`,
  {name}`FVM.Concurrency.eraseMem`, {name}`FVM.Concurrency.eraseT`;
  {name}`FVM.Concurrency.move_noExt`, {name}`FVM.Concurrency.Reach.noExt`,
  {name}`FVM.Concurrency.Reach.of_noExt`, {name}`FVM.Concurrency.run_noExt`,
  {name}`FVM.Concurrency.run_of_noExt`, {name}`FVM.Concurrency.run_div_iff`.

A move of the program without memory events, {name}`FVM.Concurrency.Prog.noExt`, is the move with
them, its memory events dropped ({name}`FVM.Concurrency.move_noExt`), and so is reachability. A run
with the hook diverges exactly when the run without it does ({name}`FVM.Concurrency.run_div_iff`).
The streams of two diverging runs are not compared: dropping events from an infinite stream is not a
map of the trace base event by event.

Tests: `FVM.Tests.Concurrency.Pool.Erase` gives the toy pool a hook that emits the value of a
cell when a step changes it: the memory events come after the step's own events, tagged with its
thread, and erasing them gives the run without the hook.

{docstring FVM.Concurrency.move_noExt}

{docstring FVM.Concurrency.run_noExt}

{docstring FVM.Concurrency.run_of_noExt}
