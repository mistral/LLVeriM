import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Births`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolbirths"
%%%

The tag each thread the run creates was given by its parent, along every run with silenced threads
({ref "pool-layer-each-threads-facts-along-every-judged-run"}[Each thread's facts along every judged
run]).

- Births: {name}`FVM.Concurrency.ThreadAuto.Births`,
  {name}`FVM.Concurrency.ThreadAuto.Births.reads_keep`, {name}`FVM.Concurrency.ThreadAuto.ReadsIn`.
- The run lemma with births: {name}`FVM.Concurrency.ThreadAuto.Births.Follows`,
  {name}`FVM.Concurrency.ThreadAuto.Births.Follows.toFollows`,
  {name}`FVM.Concurrency.ThreadAuto.Births.ReadsLog`;
  {name}`FVM.Concurrency.ThreadAuto.Births.ReadsLog.start`,
  {name}`FVM.Concurrency.ThreadAuto.Births.ReadsLog.step`,
  {name}`FVM.Concurrency.ThreadAuto.Births.ReadsLog.fault`,
  {name}`FVM.Concurrency.ReachJ.readsLog_births`, {name}`FVM.Concurrency.RunJ.births`.

In more detail:

- {name FVM.Concurrency.ThreadAuto.Births.Follows}`Births.Follows` asks the step clause of
  {name FVM.Concurrency.ThreadAuto.Follows}`ThreadAuto.Follows` and its creation clause at once, so
  the parent's state that gives the tag is the one its reading reaches after the move;
  {name FVM.Concurrency.ThreadAuto.Births.Follows.toFollows}`Births.Follows.toFollows` forgets the
  births, so {name FVM.Concurrency.RunJ.accepts}`RunJ.accepts` and
  {name FVM.Concurrency.RunJ.ends_at}`RunJ.ends_at` apply too.
- {name FVM.Concurrency.ThreadAuto.Births.ReadsLog}`Births.ReadsLog` is the induction's invariant:
  that of {name FVM.Concurrency.ThreadAuto.ReadsLog}`ThreadAuto.ReadsLog` with each thread's reading
  fixed by one function `W`, and every thread that exists but not at the start given the tag of its
  start `(W t).1` by an existing thread `i`, at `(W i).2`. A step keeps a given tag
  ({name FVM.Concurrency.ThreadAuto.Births.reads_keep}`Births.reads_keep`), so the parent's later
  moves leave it given.
- {name FVM.Concurrency.RunJ.births}`RunJ.births` asks `Nonempty Q`, the automaton's states: a
  thread with no event still has a reading in `W`. Its last clause names the threads with events,
  not every thread whose spawn event is in the log: a judge that meets
  {name FVM.Concurrency.Judge.OfThread}`Judge.OfThread` may judge a faulting move by a spawn event
  of the faulting thread, which created nothing.
- The parent's events hold the child's spawn event: a move that creates a thread emits it
  ({name FVM.Concurrency.StepCase.has_iff}`StepCase.has_iff`).

Tests: `FVM.Tests.Concurrency.Pool.Births` proves, on the toy language, the example of the
explanation: the main thread spawns a thread that emits once and one that emits twice, and in every
run log of the judge {name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways` at most one created
thread emits twice; it checks the run in which the first child emits `[0]` and the second `[0, 0]`.
