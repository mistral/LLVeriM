import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.PostUB`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolpostub"
%%%

Truncation, arbitrary continuation and what they report
({ref "pool-layer-truncation-and-arbitrary-continuation"}[Truncation and arbitrary continuation]).

- The rules: {name}`FVM.Concurrency.PostUB`, {name}`FVM.Concurrency.ArbStep`,
  {name}`FVM.Concurrency.Fault.kind`, {name}`FVM.Concurrency.PostUB.Reach`,
  {name}`FVM.Concurrency.ArbRun`, {name}`FVM.Concurrency.PostUB.FaultRun`,
  {name}`FVM.Concurrency.PostUB.Reports`; {name}`FVM.Concurrency.Fault.kind_eq_ub_iff`,
  {name}`FVM.Concurrency.Fault.kind_join`, {name}`FVM.Concurrency.Fault.kind_bar`,
  {name}`FVM.Concurrency.BarFail.defaultKind_eq_ub_iff`,
  {name}`FVM.Concurrency.PostUB.Reach.stop_iff`, {name}`FVM.Concurrency.PostUB.Reach.kind_ub`,
  {name}`FVM.Concurrency.PostUB.FaultRun.arb_end`, {name}`FVM.Concurrency.PostUB.Reach.head_has`.
- Comparisons: {name}`FVM.Concurrency.stop_arb`, {name}`FVM.Concurrency.PostUB.Reports.stop_arb`,
  {name}`FVM.Concurrency.arb_to_stop`, {name}`FVM.Concurrency.PostUB.Reports.first_ub`,
  {name}`FVM.Concurrency.rules_coincide`; {name}`FVM.Concurrency.ReinterleaveClosed`,
  {name}`FVM.Concurrency.ReinterleaveClosed.eq`, {name}`FVM.Concurrency.rules_coincide'`;
  {name}`FVM.Concurrency.NoPoolEndAfterUB`, {name}`FVM.Concurrency.NoUnsupportedBarAfterUB`,
  {name}`FVM.Concurrency.noPoolEndAfterUB_default_iff`,
  {name}`FVM.Concurrency.NoPoolEndAfterUB.of_kinds_ub`.
- Replacements: {name}`FVM.Concurrency.Prog.Repl`, {name}`FVM.Concurrency.Prog.replWith`;
  {name}`FVM.Concurrency.Prog.replWith_repl`, {name}`FVM.Concurrency.Reach.repl`,
  {name}`FVM.Concurrency.arb_sound`.

{name}`FVM.Concurrency.PostUB.Reach` `u` is reachability under rule `u`, with the faults taken so
far. Every fault it takes is of error kind {name FVM.Memory.ErrKind.ub}`ub`
({name}`FVM.Concurrency.PostUB.Reach.kind_ub`), and under truncation it is reachability
({name}`FVM.Concurrency.PostUB.Reach.stop_iff`). A _run with a fault_
({name}`FVM.Concurrency.PostUB.FaultRun`) is, under truncation, a run that ends in the fault, the
faulting move's events included. Under arbitrary continuation, it is a run that has the fault
({name}`FVM.Concurrency.ArbRun`): a run of `PostUB.Reach .arb`, or one ended by the faulting move of
a thread that had not faulted before. A fault of an error kind other than
{name FVM.Memory.ErrKind.ub}`ub` is never taken, so it can only end a run
({name}`FVM.Concurrency.PostUB.FaultRun.arb_end`), also after another thread's undefined behaviour.

Truncation reports no more than arbitrary continuation ({name}`FVM.Concurrency.stop_arb`,
{name}`FVM.Concurrency.PostUB.Reports.stop_arb`). A run of arbitrary continuation with a fault
starts with a run that ends in its first fault ({name}`FVM.Concurrency.arb_to_stop`), which is of
error kind {name FVM.Memory.ErrKind.ub}`ub` when the run has a fault of that error kind
({name}`FVM.Concurrency.PostUB.Reports.first_ub`). The closure that
{name}`FVM.Concurrency.rules_coincide'` asks is {name}`FVM.Concurrency.ReinterleaveClosed`.
Re-interleavings do not give it as soon as a run with a fault has an event of a spawned thread: a
re-interleaving may put that event before the spawn. A re-ordering may also move the event of a join
or a barrier fault of another error kind, which ends its run, before events of other threads, though
no run logs an event after the fault that ends it. The closures for blind programs ask that no
thread that has not faulted take such a fault after undefined behaviour
({name}`FVM.Concurrency.NoPoolEndAfterUB`). Under the default error kinds of the pool's faults it
says that no such thread breaches a barrier's exit order
({name}`FVM.Concurrency.NoUnsupportedBarAfterUB`,
{name}`FVM.Concurrency.noPoolEndAfterUB_default_iff`); when every join and barrier fault is
of error kind {name FVM.Memory.ErrKind.ub}`ub`, it always holds
({name}`FVM.Concurrency.NoPoolEndAfterUB.of_kinds_ub`).

A replacement ({name}`FVM.Concurrency.Prog.Repl`) agrees with the program's steps, except where a
step ends in an error of error kind {name FVM.Memory.ErrKind.ub}`ub`: there it emits the same
events, reaches the same language state, and ends the step in any way instead.
{name}`FVM.Concurrency.Prog.replWith` builds one from any choice of those ends. An error of another
error kind is not replaced: an exit or a trap stays as it is. {name}`FVM.Concurrency.arb_sound` asks
that the hook emit nothing between two equal memories, as the default hook does: its proof replays
a replaced step as the program's faulting move, then an arbitrary move that keeps the language
state and ends the step as the replacement does, and that second move's memory events must be none
for the run logs to match. The theorem speaks of finite run logs only: a run that never ends enters
only through those of its prefixes that the model accepts.

Tests: `FVM.Tests.Concurrency.Pool.PostUB` has a toy thread store out of bounds. Its run that
ends in the fault is a run of arbitrary continuation; both rules report it under a model closed
under prefixes; and {name FVM.Concurrency.arb_sound}`arb_sound` applies to the replacement that
skips the store. With the store's error of error kind {name FVM.Memory.ErrKind.trap}`trap`, a run
ends in it with no report, for every model. A program whose main thread spawns a child, stores,
joins and exits has a run with undefined behaviour of the child but no report under a model in which
the child sees the store. A run with a fault of a thread that spawns a child is not closed under
re-interleaving (`not_closed`): the re-interleaving that puts the child's event first is no run. A
thread error has the error kind the error classifier gives it, and a join or a barrier fault the one
the program's kinds of the pool's faults give it, whatever the error classifier
({name}`FVM.Concurrency.Fault.kind`). Under the defaults a join fault is of error kind
{name FVM.Memory.ErrKind.ub}`ub`, and so is every barrier fault but a breach of a barrier's exit
order, of error kind {name FVM.Memory.ErrKind.unsupported}`unsupported`, which arbitrary
continuation never takes. Under kinds that make every barrier fault
{name FVM.Memory.ErrKind.ub}`ub`, that breach is too, and the closures' condition holds; under kinds
that make a pool stuck at a strict barrier {name FVM.Memory.ErrKind.unsupported}`unsupported`, the
other barrier faults keep their default kinds; under kinds that make a bad join a
{name FVM.Memory.ErrKind.trap}`trap`, the same run ends in the same join fault, which arbitrary
continuation never continues (`progJ_taken`).

{docstring FVM.Concurrency.PostUB}

{docstring FVM.Concurrency.ArbStep}

{docstring FVM.Concurrency.Fault.kind}

{docstring FVM.Concurrency.PostUB.Reach}

{docstring FVM.Concurrency.ArbRun}

{docstring FVM.Concurrency.PostUB.FaultRun}

{docstring FVM.Concurrency.PostUB.Reports}

{docstring FVM.Concurrency.rules_coincide}

{docstring FVM.Concurrency.ReinterleaveClosed}

{docstring FVM.Concurrency.rules_coincide'}

{docstring FVM.Concurrency.NoPoolEndAfterUB}

{docstring FVM.Concurrency.NoUnsupportedBarAfterUB}

{docstring FVM.Concurrency.Prog.Repl}

{docstring FVM.Concurrency.arb_sound}
