import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Project`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolproject"
%%%

A pool run transported along a projection of the language state and the memory
({ref "pool-layer-memory-events-in-the-run"}[Memory events in the run]).

- {name}`FVM.Concurrency.Prog.Proj`, {name}`FVM.Concurrency.Prog.StepProj`,
  {name}`FVM.Concurrency.Next.Proj`, {name}`FVM.Concurrency.Thr.Proj`,
  {name}`FVM.Concurrency.Cfg.Proj`, {name}`FVM.Concurrency.Wait.comapMem`,
  {name}`FVM.Concurrency.Status.comapMem`, {name}`FVM.Concurrency.skel`;
  {name}`FVM.Concurrency.move_proj`, {name}`FVM.Concurrency.ReachJ.proj`,
  {name}`FVM.Concurrency.RunJ.proj`, {name}`FVM.Concurrency.Cfg.Proj.init`.

A move of the larger program, from a configuration that corresponds to one of the smaller program,
is a move of the smaller one when the step it takes projects, with the same events but the memory
events and a corresponding configuration after it ({name}`FVM.Concurrency.move_proj`): a running
step through the projection, a wake-up and a barrier's or rendezvous's move alike, since they read
no language state and a condition only through the projection. A judged run is then a judged run of
the smaller program; its faulting moves are judged with all their events, which agree with the
larger run's judged events on all but the memory events when the larger run's filters keep every
event that is not a memory event.

Tests: `FVM.Tests.Concurrency.Pool.Project`: two threads over two cells and a log of their writes,
and the same threads over the cells alone; every judged run of the first is one of the second, and
one write's events differ in their memory event only.

{docstring FVM.Concurrency.RunJ.proj}
