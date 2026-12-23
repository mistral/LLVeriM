import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Replay`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolreplay"
%%%

The moves of a run that ends at its first fault, oracles read at a thread's own counters, and
replaying a run ({ref "pool-layer-oracles-read-at-a-threads-own-counters"}[Oracles read at a
thread's own counters], {ref "pool-layer-replaying-a-run"}[Replaying a run]).

- Moves: {name}`FVM.Concurrency.ReachMoves`, {name}`FVM.Concurrency.StopMoves`,
  {name}`FVM.Concurrency.Reach.moves`, {name}`FVM.Concurrency.stopBlockClosed`.
- Oracles: {name}`FVM.Concurrency.Cfg.CtlOk`, {name}`FVM.Concurrency.Cfg.ticksOf`,
  {name}`FVM.Concurrency.Prog.TickLocal`, {name}`FVM.Concurrency.Prog.TickLocalOn`,
  {name}`FVM.Concurrency.POrc.splice`; {name}`FVM.Concurrency.move_window`,
  {name}`FVM.Concurrency.ReachMoves.orcBelow`, {name}`FVM.Concurrency.move_window_on`.
- Replay: {name}`FVM.Concurrency.POrc.record`, {name}`FVM.Concurrency.POrc.replay`,
  {name}`FVM.Concurrency.POrc.replayOnce`, {name}`FVM.Concurrency.POrc.replay_eq_once`;
  {name}`FVM.Concurrency.ReachMoves.replay`,
  {name}`FVM.Concurrency.Reach.replay`, {name}`FVM.Concurrency.Reach.replay_on`; at
  {name FVM.Concurrency.POrc.replay}`POrc.replay`: {name}`FVM.Concurrency.ReachMoves.at_replay`,
  {name}`FVM.Concurrency.Reach.at_replay`, {name}`FVM.Concurrency.Reach.at_replay_on`.

A program whose threads read their oracles at counters of their own makes the same move at every
pool oracle that agrees with its own between the moving thread's counters before and after it
({name}`FVM.Concurrency.move_window`), and a run without a fault is a run at every pool oracle that
agrees with its own at the indices less than the counters each thread ends with
({name}`FVM.Concurrency.ReachMoves.orcBelow`). A control may carry a computation that reads its
oracle anywhere, such as a start's setup; {name}`FVM.Concurrency.Prog.TickLocalOn` asks the
conditions of the controls that a predicate admits ({name}`FVM.Concurrency.Cfg.CtlOk`).

{name}`FVM.Concurrency.POrc.ofList` makes a pool oracle of recorded lists, with `0` past their ends,
and {name FVM.Concurrency.POrc.replay}`POrc.replay` the one of a configuration's recorded answers.
Compiled code builds the latter with the oracle of each of the configuration's threads made once
({name FVM.Concurrency.POrc.replayOnce}`POrc.replayOnce`, installed by the `@[csimp]` lemma
{name FVM.Concurrency.POrc.replay_eq_once}`POrc.replay_eq_once`).
Reachability lets any thread move, so it reads no answer of the scheduler; the scheduler-driven run
reads them by pool step. {name}`FVM.Concurrency.Reach.replay_on` replays a run from controls that a
predicate admits.

Tests: `FVM.Tests.Concurrency.Pool.Replay` has a program that reads its oracle at its own
counter and draws a choice from a part of the memory that no event names: the main thread spawns a
child and draws a bit. The answers each thread read are recorded, the main thread's one and the
child's none, and the run replays at them, whatever the scheduler's answers. A run in which both
threads move replays the same way, also by {name FVM.Concurrency.Reach.replay_on}`Reach.replay_on`,
with every control admitted, and at {name FVM.Concurrency.POrc.replay}`POrc.replay`, by the
replay theorems and by their forms stated at it. In compiled
code a definition that calls {name FVM.Concurrency.POrc.replay}`POrc.replay` calls
{name FVM.Concurrency.POrc.replayOnce}`POrc.replayOnce` (checked on the compiler's output), and in
the replay of the first run's answers two reads of the main thread's oracle give the same object,
where {name FVM.Concurrency.POrc.ofList}`POrc.ofList` of the same answers builds it at each read.
The same program with a setup instruction that reads its oracle at a
fixed index, whatever its counter, does not read its oracle at its own counter everywhere, but does
on the controls of its runs from the start, which its steps keep; a run of it replays by
{name FVM.Concurrency.Reach.replay_on}`Reach.replay_on`, where
{name FVM.Concurrency.Reach.replay}`Reach.replay` does not apply.

{docstring FVM.Concurrency.StopMoves}

{docstring FVM.Concurrency.Prog.TickLocal}

{docstring FVM.Concurrency.move_window}

{docstring FVM.Concurrency.POrc.record}

{docstring FVM.Concurrency.POrc.replay}

{docstring FVM.Concurrency.Reach.replay}
