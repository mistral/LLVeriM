import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Run.InPlace.LetterFirst`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolruninplaceletterfirst"
%%%

The letter-first run in place ({ref "pool-layer-running-in-place"}[Running in place]).

- Hollow states: {name}`FVM.Concurrency.LetterFirst.FirstFault.hollow`,
  {name}`FVM.Concurrency.LetterFirst.State.hollow`, {name}`FVM.Concurrency.LetterFirst.End.hollow`;
  {name}`FVM.Concurrency.LetterFirst.State.ready_hollow`,
  {name}`FVM.Concurrency.LetterFirst.State.cutAt_hollow`,
  {name}`FVM.Concurrency.LetterFirst.afterMove_cfg`,
  {name}`FVM.Concurrency.LetterFirst.afterMove_hollow`.
- A step in place: {name}`FVM.Concurrency.LetterFirst.stepIn`,
  {name}`FVM.Concurrency.LetterFirst.stepHollow`; {name}`FVM.Concurrency.LetterFirst.stepIn_hollow`.
- The runs: {name}`FVM.Concurrency.LetterFirst.runExec`,
  {name}`FVM.Concurrency.LetterFirst.runExecIn`, {name}`FVM.Concurrency.LetterFirst.haltHollow`;
  {name}`FVM.Concurrency.LetterFirst.loop_hollow`, {name}`FVM.Concurrency.LetterFirst.runExecIn_eq`,
  {name}`FVM.Concurrency.LetterFirst.runExec_done`,
  {name}`FVM.Concurrency.LetterFirst.runExecIn_done`.

In more detail:

- The step in place reads whether the run is cut and which threads can move from the state before
  taking it apart; where the move leads is then built from the state's other fields and the
  move's configuration, which {name FVM.Concurrency.LetterFirst.afterMove}`LetterFirst.afterMove`
  never reads from the state ({name FVM.Concurrency.LetterFirst.afterMove_cfg}`afterMove_cfg`).
- The observer sees a summary of each state before its step, as in the trace layer's fuelled loop;
  {name FVM.Concurrency.LetterFirst.runExecIn_eq}`runExecIn_eq` asks that it read a state as its
  hollow form does, which a summary of the step index, the threads that can move or the number of
  events does. {name FVM.Concurrency.LetterFirst.runExecIn_done}`runExecIn_done` asks nothing of it.

Tests: `FVM.Tests.Concurrency.Pool.Run.InPlace.LetterFirst` applies the equation, and the theorems
on the two runs' finished ends, to a program with no memory events, checks on the toy language that
both runs end alike under several seeds, and
runs the workers of the pool's run in place: every store in place through the letter-first run in
place, with or without an observer, and none through the executable letter-first run; after a
first fault, every store but one in place.

{docstring FVM.Concurrency.LetterFirst.stepIn}

{docstring FVM.Concurrency.LetterFirst.runExec}

{docstring FVM.Concurrency.LetterFirst.runExecIn}

{docstring FVM.Concurrency.LetterFirst.runExecIn_eq}

{docstring FVM.Concurrency.LetterFirst.runExecIn_done}
