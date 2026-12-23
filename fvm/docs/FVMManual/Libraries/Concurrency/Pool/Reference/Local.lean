import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Local`" =>
%%%
tag := "pool-layer-fvmconcurrencypoollocal"
%%%

What a move reads and changes, for every program
({ref "pool-layer-systems-of-local-moves"}[Systems of local moves]).

- Up to the memory: {name}`FVM.Concurrency.Prog.SEq`, {name}`FVM.Concurrency.Thr.Eqv`,
  {name}`FVM.Concurrency.Next.Eqv`, {name}`FVM.Concurrency.Prog.REqv`,
  {name}`FVM.Concurrency.Cfg.Agrees`.
- Frames: {name}`FVM.Concurrency.move_frame`, {name}`FVM.Concurrency.move_frame_bar`,
  {name}`FVM.Concurrency.move_mem`; {name}`FVM.Concurrency.Cfg.live_congr`,
  {name}`FVM.Concurrency.Cfg.stuck_congr`.
- Locality: {name}`FVM.Concurrency.Cfg.answer_local`, {name}`FVM.Concurrency.Cfg.barMove_local`,
  {name}`FVM.Concurrency.move_local_of`.

Two pool configurations agree on an id when their entries for it are equal but for the memory in
their language states ({name}`FVM.Concurrency.Thr.Eqv`), and so are their barriers and rendezvous of
that id ({name}`FVM.Concurrency.Cfg.Agrees`); the memory itself is never compared. A step reads only
its thread's entry, since a join blocks without looking at the joined thread; a wake-up from a join
reads the joined thread, which its event names, and, when it faults because another join of that
thread waits, every thread's wait, its event being about every thread; a spawn writes the child,
which its event names; a barrier or rendezvous move reads and writes its thread and the object its
event names; and the fault of a stuck pool reads every thread, and is about every one.
{name}`FVM.Concurrency.move_local_of` takes as a hypothesis that the moving thread's steps agree
from configurations that agree on it, so `Pool.Blind` and `Pool.Keyed` each discharge it for their
programs.

Tests: none of its own; the tests of `Pool.Blind` and `Pool.Keyed` go through it.

{docstring FVM.Concurrency.Thr.Eqv}

{docstring FVM.Concurrency.Cfg.Agrees}

{docstring FVM.Concurrency.move_local_of}
