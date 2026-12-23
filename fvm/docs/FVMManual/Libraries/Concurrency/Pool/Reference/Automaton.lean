import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Automaton`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolautomaton"
%%%

Each thread's events along every run with silenced threads, read by an automaton with data
({ref "pool-layer-each-threads-facts-along-every-judged-run"}[Each thread's facts along every judged
run]).

- Automata: {name}`FVM.Concurrency.ThreadAuto`, {name}`FVM.Concurrency.ThreadAuto.Reads`,
  {name}`FVM.Concurrency.ThreadAuto.Accepts`; {name}`FVM.Concurrency.ThreadAuto.Reads.append`,
  {name}`FVM.Concurrency.ThreadAuto.Reads.of_append`,
  {name}`FVM.Concurrency.ThreadAuto.reads_singleton`,
  {name}`FVM.Concurrency.ThreadAuto.Accepts.of_prefix`,
  {name}`FVM.Concurrency.ThreadAuto.Reads.inv`, {name}`FVM.Concurrency.ThreadAuto.Reads.of_inv`,
  {name}`FVM.Concurrency.ThreadAuto.Reads.split`;
  {name}`FVM.Concurrency.ThreadAuto.comap`, {name}`FVM.Concurrency.ThreadAuto.reads_comap`,
  {name}`FVM.Concurrency.ThreadAuto.accepts_comap`.
- A thread's events: {name}`FVM.Concurrency.filterMap_sel_of_tags`.
- Judges: {name}`FVM.Concurrency.Judge.OfThread`, {name}`FVM.Concurrency.Judge.Sub`,
  {name}`FVM.Concurrency.Judge.Sub.ofThread`; {name}`FVM.Concurrency.Judge.whole_sub`,
  {name}`FVM.Concurrency.Judge.keep_sub`, {name}`FVM.Concurrency.Judge.ubAlways_sub`,
  {name}`FVM.Concurrency.Judge.unexec_sub`, {name}`FVM.Concurrency.Judge.reading_sub`,
  {name}`FVM.Concurrency.Judge.fixed_sub`.
- Other threads across a move: {name}`FVM.Concurrency.Thr.own`, with a simp lemma for each field
  ({name}`FVM.Concurrency.Thr.own_status`, …), {name}`FVM.Concurrency.StepCase.other`,
  {name}`FVM.Concurrency.MoveFault.cfg`.
- The run lemma: {name}`FVM.Concurrency.ThreadAuto.Follows`,
  {name}`FVM.Concurrency.ThreadAuto.ReadsLog`; {name}`FVM.Concurrency.ThreadAuto.ReadsLog.fault`,
  {name}`FVM.Concurrency.ReachJ.readsLog`, {name}`FVM.Concurrency.RunJ.reads`,
  {name}`FVM.Concurrency.RunJ.accepts`, {name}`FVM.Concurrency.RunJ.ends_at`.

In more detail:

- {name FVM.Concurrency.ThreadAuto.Accepts}`Accepts` asks for a start of the thread, so a thread
  with no event and no start accepts nothing: {name FVM.Concurrency.RunJ.accepts}`RunJ.accepts`
  says that a thread's events are none or accepted, and a language whose automaton starts nowhere
  for a thread learns that the thread has no event.
- {name FVM.Concurrency.ThreadAuto.comap}`ThreadAuto.comap` reads an event that the map sends to
  no label as a step that stays, so a thread's events are read exactly when their labels are
  ({name FVM.Concurrency.ThreadAuto.reads_comap}`reads_comap`).
- {name FVM.Concurrency.Judge.OfThread}`Judge.OfThread` is what the proofs use of a judge: each
  event of a judged faulting move is the faulting thread's. A judge that adds an event of that
  thread, which no judge of this library does, meets it without meeting
  {name FVM.Concurrency.Judge.Sub}`Judge.Sub`.
- {name FVM.Concurrency.ThreadAuto.ReadsLog}`ThreadAuto.ReadsLog` is the induction's invariant: a
  thread that does not exist has no event and is not silenced; one that exists has its events read
  from a start, to a state at which the invariant holds of its own part unless it was silenced, and
  at which `Ends` holds of its fault if it was.
- {name FVM.Concurrency.MoveFault.cfg}`MoveFault.cfg`: a faulting move leaves the configuration as
  it was, or saves its thread's step with the thread's status kept, so it creates no thread.

Tests: `FVM.Tests.Concurrency.Pool.Automaton` proves, on the toy language, the spin loop's shape of
the explanation (every thread's events in every run log of the judge
{name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways` are a prefix of `[0, v, v]`) and where its
faults happen (a silenced thread emitted at most `[0]`), and checks two runs: the spinning thread
scheduled alone emits `[0]`, and both threads run to their end emit `[0, 5, 5]`. It applies the
facts about any automaton to one over labels that counts even numbers, read through
{name FVM.Concurrency.ThreadAuto.comap}`ThreadAuto.comap`.
`FVM.Tests.Concurrency.Pool.Automaton.Silenced` runs a thread that emits `0` and then faults, a
store outside the memory, while the main thread spawns a child, blocks on its join and emits its
result: it checks the letter-first run, in which the faulting thread is silenced and the main
thread goes on, and proves from the run lemma the shape of each thread's events and where each
fault happens, with an invariant that places the thread blocked on its join.
