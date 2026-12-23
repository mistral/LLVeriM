import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.LetterFirst`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolsilent"
%%%

Runs with silenced threads, letter-first, and the judgements that filter the events of a faulting
move ({ref "pool-layer-runs-with-silenced-threads"}[Runs with silenced threads],
{ref "pool-layer-letter-first"}[Letter-first], {ref "pool-layer-the-events-of-a-faulting-move"}[The
events of a faulting move]).

- The scheduled run: {name}`FVM.Concurrency.LetterFirst.FirstFault`,
  {name}`FVM.Concurrency.LetterFirst.State`, {name}`FVM.Concurrency.LetterFirst.State.ready`,
  {name}`FVM.Concurrency.LetterFirst.End`, {name}`FVM.Concurrency.LetterFirst.End.out`,
  {name}`FVM.Concurrency.LetterFirst.step`, {name}`FVM.Concurrency.LetterFirst.run`;
  {name}`FVM.Concurrency.LetterFirst.run_sound`, {name}`FVM.Concurrency.LetterFirst.End.Inv.arbRun`,
  {name}`FVM.Concurrency.LetterFirst.End.Inv.sound`.
- One judgement for all: {name}`FVM.Concurrency.Judge`, {name}`FVM.Concurrency.ReachJ`,
  {name}`FVM.Concurrency.RunJ`, {name}`FVM.Concurrency.FaultRunJ`,
  {name}`FVM.Concurrency.ReportsJ`; {name}`FVM.Concurrency.ReachJ.kind_ub`,
  {name}`FVM.Concurrency.ReachJ.reach`, {name}`FVM.Concurrency.ReachJ.mono`,
  {name}`FVM.Concurrency.ReportsJ.mono`, {name}`FVM.Concurrency.reportsJ_sound`.
- Letter-first: {name}`FVM.Concurrency.Judge.whole`, {name}`FVM.Concurrency.LetterFirst.Reach`,
  {name}`FVM.Concurrency.LetterFirst.Run`, {name}`FVM.Concurrency.LetterFirst.FaultRun`,
  {name}`FVM.Concurrency.LetterFirst.Reports`; {name}`FVM.Concurrency.LetterFirst.Reach.arb`,
  {name}`FVM.Concurrency.PostUB.Reports.stop_letterFirst`,
  {name}`FVM.Concurrency.LetterFirst.Reports.arb`,
  {name}`FVM.Concurrency.rules_coincide_letterFirst`,
  {name}`FVM.Concurrency.rules_coincide_letterFirst'`;
  {name}`FVM.Concurrency.LetterFirst.reports_sound`,
  {name}`FVM.Concurrency.LetterFirst.End.Inv.reports`,
  {name}`FVM.Concurrency.LetterFirst.End.Inv.no_ub`.
- Filtered events: {name}`FVM.Concurrency.UBAlways`, {name}`FVM.Concurrency.Judge.keep`,
  {name}`FVM.Concurrency.Judge.ubAlways`, {name}`FVM.Concurrency.Judge.unexec`;
  {name}`FVM.Concurrency.LetterFirst.Reports.toKeep`, {name}`FVM.Concurrency.reportsJ_keep_iff_of`,
  {name}`FVM.Concurrency.ReportsJ.ubAlways_of_keep`,
  {name}`FVM.Concurrency.reportsJ_ubAlways_iff_of`,
  {name}`FVM.Concurrency.ReportsJ.ubAlways_of_unexec`,
  {name}`FVM.Concurrency.ReportsJ.keep_of_unexec`,
  {name}`FVM.Concurrency.reportsJ_unexec_iff_of_fixed`,
  {name}`FVM.Concurrency.reportsJ_unexec_iff_letterFirst`.

The scheduler-driven run with silenced threads ({name}`FVM.Concurrency.LetterFirst.run`) takes one
run with silenced threads. A thread whose move faults with undefined behaviour is silenced, and the
scheduler's answer picks among the threads that can move and are not silenced
({name}`FVM.Concurrency.LetterFirst.State.ready`); a fault of another error kind ends the run. The
run also ends when no thread that is not silenced can move, or, under an optional bound, once it has
taken that many steps after its first fault: a thread waiting for one that is silenced may spin for
good. Its first fault ({name}`FVM.Concurrency.LetterFirst.FirstFault`) is where the truncating run
ends, and {name}`FVM.Concurrency.LetterFirst.End.out` reports that end. A finished run of it ends
as its invariant says ({name}`FVM.Concurrency.LetterFirst.run_sound`), so it is a run of arbitrary
continuation ({name}`FVM.Concurrency.LetterFirst.End.Inv.arbRun`). Like the pool's run, it is a
sample, one schedule and one oracle for each thread: a model that accepts its run log has a
consistent run with silenced threads, and one that rejects it says nothing of the others. It reports
undefined behaviour only when letter-first does
({name}`FVM.Concurrency.LetterFirst.End.Inv.reports`).

Each judgement is named by its judge, a value of {name}`FVM.Concurrency.Judge`, and stated with the
generic {name}`FVM.Concurrency.ReachJ`, {name}`FVM.Concurrency.RunJ`,
{name}`FVM.Concurrency.FaultRunJ` and {name}`FVM.Concurrency.ReportsJ`; only letter-first, the
headline judgement, has names of its own, in the namespace `LetterFirst`. With no thread silenced,
reachability with silenced threads is reachability ({name}`FVM.Concurrency.ReachJ.reach`). If a
judgement with silenced threads reports no undefined behaviour, every consistent run with silenced
threads silences none and is a run of the program ({name}`FVM.Concurrency.reportsJ_sound`; for
letter-first, {name}`FVM.Concurrency.LetterFirst.reports_sound`).

The four judges, given a faulting move's events `l'`, admit:

- {name}`FVM.Concurrency.Judge.whole`: `l'` itself; its judgement is letter-first;
- {name}`FVM.Concurrency.Judge.keep` `keep`: `l'`, or `l'` filtered by `keep`;
- {name}`FVM.Concurrency.Judge.ubAlways` `keep drop p po`: as `Judge.keep keep`, and also `l'`
  filtered by `drop` when the move faults with undefined behaviour under every oracle of its thread
  ({name}`FVM.Concurrency.UBAlways`);
- {name}`FVM.Concurrency.Judge.unexec` `keep drop p po`: for a fault of error kind
  {name FVM.Memory.ErrKind.ub}`ub`, `l'` filtered by `drop` when the move faults so under every
  oracle of its thread, by `keep` otherwise; for a fault of another error kind, `l'` itself.

Letter-first is meant as arbitrary continuation with no arbitrary move, a re-encoding rather than a
comparison with the language's definition. One direction is proved: a run with silenced threads is
a run of arbitrary continuation in which each silenced thread continues with no move
({name}`FVM.Concurrency.LetterFirst.Reach.arb`). The other is the intended reading, and no theorem
states it: a run of arbitrary continuation in which no thread moves after its fault would be a run
with silenced threads, so what arbitrary continuation reports beyond letter-first would need an
arbitrary move in every run that witnesses it. The count is of moves, not events: an arbitrary move
may emit nothing and still change the pool configuration, as when a thread that finishes lets its
joiner through.

The judgement of {name FVM.Concurrency.Judge.keep}`Judge.keep` `keep` reports all that
letter-first reports ({name}`FVM.Concurrency.LetterFirst.Reports.toKeep`) and, with a `keep` that
keeps every event, nothing more ({name}`FVM.Concurrency.reportsJ_keep_iff_of`). That of
{name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways` `keep drop` reports at least what that of
{name FVM.Concurrency.Judge.keep}`Judge.keep` `keep` reports
({name}`FVM.Concurrency.ReportsJ.ubAlways_of_keep`), and what that of
{name FVM.Concurrency.Judge.unexec}`Judge.unexec` `keep drop` reports
({name}`FVM.Concurrency.ReportsJ.ubAlways_of_unexec`). That of
{name FVM.Concurrency.Judge.unexec}`Judge.unexec` is letter-first for a program whose faulting
moves emit no event that the filters remove ({name}`FVM.Concurrency.reportsJ_unexec_iff_of_fixed`).

Tests: `FVM.Tests.Concurrency.Pool.LetterFirst` has the toy's main thread store out of bounds
while its child emits a register and stores. Under the schedule that picks the first thread that can
move, the truncating run ends at the main thread's fault before the child moves; the run with
silenced threads silences the main thread and runs the child to its end, and reports the main
thread's fault, the truncating run's end. With errors of error kind
{name FVM.Memory.ErrKind.trap}`trap`, a fault ends that run as it ends the truncating run.

{docstring FVM.Concurrency.LetterFirst.run}

{docstring FVM.Concurrency.Judge}

{docstring FVM.Concurrency.ReachJ}

{docstring FVM.Concurrency.ReportsJ}

{docstring FVM.Concurrency.ReportsJ.mono}

{docstring FVM.Concurrency.reportsJ_sound}

{docstring FVM.Concurrency.LetterFirst.Reports}

{docstring FVM.Concurrency.LetterFirst.reports_sound}

{docstring FVM.Concurrency.UBAlways}

{docstring FVM.Concurrency.Judge.keep}

{docstring FVM.Concurrency.Judge.ubAlways}

{docstring FVM.Concurrency.Judge.unexec}
