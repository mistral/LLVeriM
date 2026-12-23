import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Run.InPlace`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolruninplace"
%%%

The executable run in place ({ref "pool-layer-running-in-place"}[Running in place]).

- Hollow entries: {name}`FVM.Concurrency.Thr.hollow`, {name}`FVM.Concurrency.Cfg.hollow`,
  {name}`FVM.Concurrency.MoveT.hollow`; {name}`FVM.Concurrency.Cfg.get_hollow`,
  {name}`FVM.Concurrency.Cfg.readyList_hollow`, {name}`FVM.Concurrency.Cfg.pick_hollow`,
  {name}`FVM.Concurrency.Cfg.barMove_hollow`, {name}`FVM.Concurrency.Cfg.resume_hollow`.
- A move in place: {name}`FVM.Concurrency.cutThr`, {name}`FVM.Concurrency.Thr.noSt`,
  {name}`FVM.Concurrency.Thr.withSt`, {name}`FVM.Concurrency.answerIn`,
  {name}`FVM.Concurrency.answerTIn`, {name}`FVM.Concurrency.moveIn`;
  {name}`FVM.Concurrency.answerTIn_eq`, {name}`FVM.Concurrency.moveIn_hollow`.
- The run in place: {name}`FVM.Concurrency.poolStepIn`, {name}`FVM.Concurrency.stepHollow`,
  {name}`FVM.Concurrency.runExecIn`, {name}`FVM.Concurrency.haltHollow`;
  {name}`FVM.Concurrency.poolStepIn_hollow`, {name}`FVM.Concurrency.runExecIn_eq`,
  {name}`FVM.Concurrency.runExecIn_done`.
- What it serves: {name}`FVM.Concurrency.runExecIn_done_iff`,
  {name}`FVM.Concurrency.runExecIn_outOfFuel_iff`, {name}`FVM.Concurrency.runExecIn_stuck_iff`,
  {name}`FVM.Concurrency.runExecIn_sound`; {name}`FVM.Concurrency.Cfg.stateOf_hollow`,
  {name}`FVM.Concurrency.Cfg.get_map_st_hollow`, {name}`FVM.Concurrency.Cfg.hist_hollow`;
  {name}`FVM.Concurrency.Cfg.hollow_hollow`; {name}`FVM.Concurrency.Cfg.fill`,
  {name}`FVM.Concurrency.haltFill`, {name}`FVM.Concurrency.Cfg.fill_eq_hollow`,
  {name}`FVM.Concurrency.Cfg.fill_hollow`, {name}`FVM.Concurrency.Cfg.fill_fill`,
  {name}`FVM.Concurrency.haltFill_hollow`, {name}`FVM.Concurrency.haltFill_haltFill`,
  {name}`FVM.Concurrency.runExecIn_fill`, {name}`FVM.Concurrency.runExecIn_serves`,
  {name}`FVM.Concurrency.runExecIn_hollow`.

In more detail:

- A move in place, {name FVM.Concurrency.moveIn}`moveIn`, returns the configuration back, on the
  left of a sum, when the thread has no move. {name FVM.Concurrency.poolStep}`poolStep` keeps the
  configuration across the move to return it in that case, which never occurs for a thread the
  scheduler picked, but which compiled code cannot rule out; the pool step in place,
  {name FVM.Concurrency.poolStepIn}`poolStepIn`, takes it from the move instead.
- {name FVM.Concurrency.cutThr}`cutThr` finds the same entry as
  {name FVM.Concurrency.Cfg.get}`Cfg.get`, the first with the id. The entry's other fields, all
  but its language state, go into an entry whose language state is `()`
  ({name FVM.Concurrency.Thr.noSt}`Thr.noSt`), so that the language state is held once while the
  step runs on it.
- A thread that is not running moves through {name FVM.Concurrency.move}`move`, from the
  configuration put back together: a blocked thread wakes up, if it can, and a finished thread has
  no move. A wake-up writes no language state, so from a hollow configuration it leaves the entries
  hollow.
- {name FVM.Concurrency.moveIn_hollow}`moveIn_hollow` and the theorems after it ask only that the
  program's memory events read the memory before a step through the summary; they ask nothing of
  the placeholder, which may be any memory.
- {name FVM.Concurrency.runExecIn_serves}`runExecIn_serves` asks of an observation that filling
  any end leaves it unchanged. The events, the outcome, the step at which the fuel ran out,
  the shared memory and the barriers pass by `rfl` once the end is split into its cases, and every
  field of a thread's entry but its language state passes since filling changes the language states
  alone; a thread's language state passes when it is
  read as the pool gives it ({name FVM.Concurrency.Cfg.stateOf}`Cfg.stateOf`). A reader that
  ignores the memory component, such as a thread's oracle counters
  ({name FVM.Concurrency.Prog.TickLocal}`Prog.TickLocal`), reads the same of a hollow entry
  ({name FVM.Concurrency.Cfg.get_map_st_hollow}`Cfg.get_map_st_hollow`), so a replay recorded off
  the end of a run in place ({name FVM.Concurrency.POrc.record}`POrc.record`) is the replay of the
  executable run. A reader of an entry's language state as the entry holds it is not served: its
  memory component holds the memory the thread's last step ended in through the executable run,
  and the placeholder through the run in place.
- {name FVM.Concurrency.runExecIn_hollow}`runExecIn_hollow` lets a language run its pool in
  fuelled chunks: the run in place hollows its start, and a hollow configuration hollowed again is
  the same ({name FVM.Concurrency.Cfg.hollow_hollow}`Cfg.hollow_hollow`), so a run in place resumed
  from its end out of fuel is the executable run resumed from its end, hollowed.

Tests: `FVM.Tests.Concurrency.Pool.Run.InPlace` runs, on the toy language of the pool's tests, a
writer beside a reader, a main thread that spawns and joins two threads, a main thread that
detaches the thread it spawned and then itself, and a thread blocked on a condition, under sixteen
seeds: the run in place has the events, the fault and the threads' results of the executable run.
Over the array memory of the memory layer's tests, whose store is installed in place, four worker
threads store 500 times each, reading the array's address before and after each store as Lean's
interpreter runs them: run in place, every store leaves the array where it was, under seed `0`,
which picks the first thread that can move, and under a seeded schedule; run by
{name FVM.Concurrency.runExec}`runExec`, none does. The same file proves what the run in place
serves: on the toy language, that a finished run is reachable; for a program whose oracle counters
lie outside the memory component, that a replay records the same answers off a hollow
configuration; and for the workers' program from any start, that the events, outcome and memory of
the run in place are those of the executable run, that it finishes or stops exactly when the
executable run does, that their ends filled are equal, that a thread's state as the pool gives it,
its history and its store count read the same off a hollow configuration, and that a run in place
resumed from its end out
of fuel is the executable run resumed from its end, hollowed. It checks, running three workers
under eight seeds, that their states filled are those of the executable run, while unfilled they
differ in their memory components only, and that a run in place out of fuel, resumed, ends with
the executable run's memory.

{docstring FVM.Concurrency.Cfg.hollow}

{docstring FVM.Concurrency.moveIn}

{docstring FVM.Concurrency.runExecIn}

{docstring FVM.Concurrency.runExecIn_eq}

{docstring FVM.Concurrency.runExecIn_done}

{docstring FVM.Concurrency.runExecIn_done_iff}

{docstring FVM.Concurrency.runExecIn_sound}

{docstring FVM.Concurrency.Cfg.fill}

{docstring FVM.Concurrency.runExecIn_fill}

{docstring FVM.Concurrency.runExecIn_serves}

{docstring FVM.Concurrency.runExecIn_hollow}
