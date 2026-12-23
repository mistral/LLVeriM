import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Barrier.Basic`" =>
%%%
tag := "pool-layer-fvmconcurrencybarrierbasic"
%%%

The barrier object ({ref "pool-layer-the-barrier-object"}[The barrier object]); the pool answers its
requests in `FVM.Libraries.Concurrency.Pool.Basic` ({ref "pool-layer-barriers-in-the-pool"}[Barriers
in the pool]).

- {name}`FVM.Concurrency.BKey`, {name}`FVM.Concurrency.ArrOpt`, {name}`FVM.Concurrency.BarArr`,
  {name}`FVM.Concurrency.ArrOpt.arr`, {name}`FVM.Concurrency.BarReq`,
  {name}`FVM.Concurrency.BarReq.mapCtl`, {name}`FVM.Concurrency.BarFail`,
  {name}`FVM.Concurrency.BarFail.global`, {name}`FVM.Concurrency.Gather`,
  {name}`FVM.Concurrency.RdvReq`, {name}`FVM.Concurrency.RdvEv`, {name}`FVM.Concurrency.Bar`,
  {name}`FVM.Concurrency.Bar.mk'`, {name}`FVM.Concurrency.Bar.count`,
  {name}`FVM.Concurrency.Bar.counted`, {name}`FVM.Concurrency.Bar.full`,
  {name}`FVM.Concurrency.Bar.named`, {name}`FVM.Concurrency.Bar.settle`,
  {name}`FVM.Concurrency.Bar.runStart`, {name}`FVM.Concurrency.Bar.dropsFrom`,
  {name}`FVM.Concurrency.Bar.record`, {name}`FVM.Concurrency.Bar.needClash`,
  {name}`FVM.Concurrency.Bar.arrive`, {name}`FVM.Concurrency.Bar.recordDrop`,
  {name}`FVM.Concurrency.Bar.dropPhase`, {name}`FVM.Concurrency.Bar.drop`,
  {name}`FVM.Concurrency.Bar.dropsFrom_of_named_nil`;
  {name}`FVM.Concurrency.Bar.arrive_ok'`, {name}`FVM.Concurrency.Bar.drop_ok'`,
  {name}`FVM.Concurrency.Bar.drop_ok`, {name}`FVM.Concurrency.Bar.arrive_phase`,
  {name}`FVM.Concurrency.Bar.drop_phase`, {name}`FVM.Concurrency.Bar.settle_arrived_of_full`,
  {name}`FVM.Concurrency.Bar.arrive_late`, {name}`FVM.Concurrency.Bar.drop_late_of_exitOrd`,
  {name}`FVM.Concurrency.Bar.full_iff`, {name}`FVM.Concurrency.Bar.full_of_tx_ne`,
  {name}`FVM.Concurrency.Bar.arrive_of_not`, {name}`FVM.Concurrency.BarArr.txOut`,
  {name}`FVM.Concurrency.Bar.untested`, {name}`FVM.Concurrency.Bar.excess`,
  {name}`FVM.Concurrency.Bar.observe`,
  {name}`FVM.Concurrency.Bar.observe_eq`, {name}`FVM.Concurrency.Bar.settle_tested`,
  {name}`FVM.Concurrency.Bar.arrive_of_plain`.

A phase completes in a move after which the arrivals and the members gone reach its count, the
expected number unless an arrival of the phase named another, which the arrivals alone reach, and
its pending count is zero ({name}`FVM.Concurrency.Bar.full`, {name}`FVM.Concurrency.Bar.settle`),
and the phase number only grows
({name}`FVM.Concurrency.Bar.arrive_phase`, {name}`FVM.Concurrency.Bar.drop_phase`). A drop of either
kind counts the member toward the expected number from its phase on
({name}`FVM.Concurrency.Bar.drop` does not take the kind, which changes no state of the barrier),
but for a member that has arrived in the phase: its arrivals count there, and its drop adds no count
there and counts from the next phase on ({name}`FVM.Concurrency.Bar.recordDrop`,
{name}`FVM.Concurrency.Bar.late`); a language whose drop counts again in such a phase makes one more
arrival that does not wait before the drop. The pool logs a drop at phase `n`, the first phase it
may count in ({name}`FVM.Concurrency.Bar.dropPhase`). With exit order no drop is late: it comes
while the phase has no arrival, and is logged at the barrier's phase
({name}`FVM.Concurrency.Bar.drop_late_of_exitOrd`). A phase whose count an arrival named counts no
member gone; the barrier keeps such completed phases ({name}`FVM.Concurrency.Bar.named`, added by
{name}`FVM.Concurrency.Bar.settle`), and a leave of a completed phase follows the synchronising
drops that {name}`FVM.Concurrency.Bar.dropsFrom` gives: none for a named phase, and otherwise those
logged from {name}`FVM.Concurrency.Bar.runStart`, the first phase of the run of named phases just
before it, on ({ref "pool-layer-the-barrier-object"}[The barrier object]). A barrier whose arrivals
name no count keeps none ({name}`FVM.Concurrency.Bar.CountFree`, kept by every operation but an
arrival that names a count: {name}`FVM.Concurrency.Bar.arrive_countFree`,
{name}`FVM.Concurrency.Bar.drop_countFree`), and every leave of `m` follows the drops logged at `m`
({name}`FVM.Concurrency.Bar.dropsFrom_of_countFree`). The lemmas of the named phases,
{name}`FVM.Concurrency.Bar.runStart` and {name}`FVM.Concurrency.Bar.dropsFrom`, and
{name}`FVM.Concurrency.Bar.CountFree` with its lemmas, are provisional: no language uses them yet.
The move that completes a phase closes
it, so a complete phase has no arrival ({name}`FVM.Concurrency.Bar.settle_arrived_of_full`); the
phase after may be complete already, when every member it expects has gone, and stays open until the
barrier's next arrival or drop. An arrival or a drop by a member that has
gone is a fault whatever the barrier. The barrier does not know its members: a thread that is not
one may arrive, and count toward the phase, or drop, and count as a member gone. A language whose
barriers have a fixed membership keeps the other threads from those requests, or raises its own
fault first. An arrival's options ({name}`FVM.Concurrency.ArrOpt`) are read by the pool (whether
the thread waits) and by the models (its kind); the barrier reads the key, the count it names, its
change to the pending count, whether it is an arrival and the checks it asks, as one arrival
({name}`FVM.Concurrency.BarArr`, {name}`FVM.Concurrency.ArrOpt.arr`). A phase also waits for its
pending count to reach zero ({name}`FVM.Concurrency.Bar.full_iff`). An expectation raises it and a
completion lowers it, with an arrival or alone, from any thread. An operation that is no arrival
faults only when the barrier was freed, its thread has gone or it leaves the count outside a bound
it names ({name}`FVM.Concurrency.Bar.arrive_of_not`). Four options of an operation, all off
by default, ask checks that read the barrier's state: an arrival that must not complete its phase
({name}`FVM.Concurrency.BarFail.complete`), a bound on the pending count after the operation's
change ({name}`FVM.Concurrency.BarArr.txOut`, {name}`FVM.Concurrency.BarFail.txRange`), an
arrival that needs a test to have observed the completion of the phase before its own
({name}`FVM.Concurrency.Bar.untested`, {name}`FVM.Concurrency.BarFail.untested`), and an arrival
that must not exceed what its phase still expects, which faults when the phase's arrivals are all
in before it ({name}`FVM.Concurrency.Bar.excess`, {name}`FVM.Concurrency.BarFail.excess`). The flag
that records such a test ({name}`FVM.Concurrency.Bar.tested`) is set by a true test of the phase
before the current one ({name}`FVM.Concurrency.Bar.observe`), not by a wait's leave of that phase,
and cleared when a phase completes ({name}`FVM.Concurrency.Bar.settle_tested`): a language whose
definition counts a wait as the observation too asks the check only where its thread did not wait
for the phase before; an arrival that asks none of them is answered as before
({name}`FVM.Concurrency.Bar.arrive_of_plain`). A test asks whether a phase has completed without
waiting ({name}`FVM.Concurrency.BarReq.test`): it selects the phase by its number or the last
phase completed by its parity ({name}`FVM.Concurrency.BarSel`). Its answer
({name}`FVM.Concurrency.Bar.answer`) is whether that phase has completed, a parity test answering
by the parity of the current phase past phase 0, and at phase 0 by the language's reading of the
barrier's start, which the test carries with no default; the completed phase it selects, if any
({name}`FVM.Concurrency.Bar.testDone`), is the one a true answer leaves, and a test of the odd
parity at phase 0 read as after a completed phase is true and selects none
({name}`FVM.Concurrency.Bar.answer_iff`). A free ends a barrier's life
({name}`FVM.Concurrency.BarReq.free`): the barrier stays, marked freed
({name}`FVM.Concurrency.Bar.freed`), and every later request on it but a wait for a phase faults
`absent`. Not modelled: an arrival that counts for more than one member, a phase that waits for a
set of members, and values passed through a phase; a language answers
{name FVM.Memory.ErrKind.unsupported}`unsupported` for them.

Tests: `FVM.Tests.Concurrency.Pool.Barrier.Basic` checks the object: a phase completes when its
arrivals and the members gone reach the count, and never reopens; a strict barrier faults on an
arrival key that differs, and, with exit order, on a member gone while another arrives; a member
that arrives without waiting and then goes counts in that phase by its arrivals only, and as gone
from the next one; a count an arrival names is met by arrivals alone, members gone counting toward
the expected number only; a phase whose members are all gone, or a barrier that expects none, is
complete with no arrival; a drop by a member that has not arrived is logged at the barrier's phase,
also when an arrival then names a count; with exit order a drop is logged at the barrier's phase;
the barrier keeps the completed phases whose count an arrival named
({name}`FVM.Concurrency.Bar.named`), and a synchronising drop and a named count meet without a
fault, in either order; a leave follows the drops that {name}`FVM.Concurrency.Bar.dropsFrom` gives,
from the first phase of the run of named phases before it, and none for a named phase; and a barrier
whose arrivals name no count keeps no named phase ({name}`FVM.Concurrency.Bar.CountFree`). On the
toy pool, with every interleaving explored: a barrier that is not strict, for two members and two
phases, releases its members at each phase; a read after the barrier sees a value that another
member wrote before it; a strict barrier with exit order whose members disagree on the arrival key
is undefined behaviour in every interleaving; a member's drop of kind
{name FVM.Concurrency.DropKind.sync}`sync` releases a barrier that is not strict, and the drop's
event carries the phase it is logged at and the kind; a strict barrier whose members agree and drop
at their end, with drops of kind {name FVM.Concurrency.DropKind.unsync}`unsync`, runs to its end; a
strict barrier without exit order, whose member drops after the phase's arrivals, runs to its end,
also when that member has detached itself and drops at its end; a thread that arrives without
waiting publishes a write to a member that waits; an arrival of kind
{name FVM.Concurrency.DropKind.unsync}`unsync` completes its phase, and its event carries its kind;
two arrivals that name a count complete a phase with fewer than the expected number of members, and
two counts that differ fault; a pool stuck at a strict barrier is undefined behaviour, and at a
barrier that is not strict a stop; and a barrier's id is its creator's next child. When a member of
a strict barrier with exit order drops while the other arrives, every interleaving breaks exit
order, a fault of error kind {name FVM.Memory.ErrKind.unsupported}`unsupported` under the default
kinds; so does the strict barrier above whose member drops after the phase's arrivals, once it is
given exit order. The kinds are the program's: under kinds that make every barrier fault
{name FVM.Memory.ErrKind.ub}`ub`, that breach is undefined behaviour in every interleaving, and
under kinds that make a pool stuck at a strict barrier
{name FVM.Memory.ErrKind.unsupported}`unsupported`, the deadlock is, in every interleaving, while
the key mismatch stays {name FVM.Memory.ErrKind.ub}`ub`. The closure under common-thread
re-orderings covers barriers, on a blind program that creates a barrier, spawns a thread, and has
both arrive: under the default kinds, for a start whose runs have no breach of exit order after
undefined behaviour ({name}`FVM.Concurrency.NoUnsupportedBarAfterUB`, a hypothesis there); under
kinds that make every barrier fault {name FVM.Memory.ErrKind.ub}`ub`, with no such hypothesis
({name}`FVM.Concurrency.NoPoolEndAfterUB.of_kinds_ub`).
`FVM.Tests.Concurrency.Pool.Barrier.LateDrop` checks that the drop of a member that arrived without
waiting is logged at the next phase, and `FVM.Tests.Memory.Races.Hb` that the check of races along
the run then finds the race of a write the member makes after its arrival with a read after the
phase, as it does without the drop. `FVM.Tests.Concurrency.Pool.Barrier.DropCount` checks a
synchronising drop and a count an arrival names: the barrier alone and one run under two schedules;
every interleaving of a program of three members, the drop logged at phase `0` or `1`, with the
fields of the leaves (`none` for a phase whose count was named, `some 0` for one that counts the
member gone); and the first phase the drop counts in, whose leaves follow it, though the phase it is
logged at has none. `FVM.Tests.Memory.Races.HbEveryRun` checks the races of those interleavings, two
in every run with a count named or a drop that orders nothing, and none with no count named.
`FVM.Tests.Concurrency.Pool.Barrier.TxCount` checks the
pending count: an arrival that raises it leaves its phase open while it is above zero; completions
by a thread that is not a member complete the phase, before or after the expectation; and an
operation that is no arrival reads no key and no count. In the pool, a thread that is not a member
writes a cell, then makes a completion; the member, released at the phase, reads the write in every
interleaving, and without the expectation some interleaving does not.
`FVM.Tests.Concurrency.Pool.Barrier.Faults` checks the four faults that read the barrier's state:
each is raised exactly when its condition holds, the flag is set by a true test of the phase before
and cleared at a completion, and on the toy pool an arrival that needs a test faults without one and
runs to its end after a polling test, and one that must not exceed what its phase still expects
faults where an expectation keeps the phase open. `FVM.Tests.Concurrency.Pool.Barrier.Test` checks
a test of a phase: on the object, a test by number finds its phase completed once the barrier is
past it, and a test by parity answers by the parity of the current phase, at phase 0 as the
language reads the barrier's start; on the toy pool, a thread that arrives without waiting and then
tests the phase reads the value another member wrote before its arrival whenever a test answered
true, a false answer leaves the thread running, and a test of a barrier that does not exist faults
`absent`. `FVM.Tests.Concurrency.Pool.Barrier.Free` checks
the free: a run with no request after it ends with no fault; a later arrival, test, drop or free of
the freed barrier, and a free of a barrier that does not exist, fault `absent`, with the event
`badBar b .absent`; and a phase completed before the free may still be left, while one not
completed never completes.

{docstring FVM.Concurrency.BKey}

{docstring FVM.Concurrency.ArrOpt}

{docstring FVM.Concurrency.BarArr}

{docstring FVM.Concurrency.BarReq}

{docstring FVM.Concurrency.BarFail}

{docstring FVM.Concurrency.Bar}

{docstring FVM.Concurrency.Bar.arrive}

{docstring FVM.Concurrency.Bar.drop}

{docstring FVM.Concurrency.Bar.runStart}

{docstring FVM.Concurrency.Bar.dropsFrom}

{docstring FVM.Concurrency.Bar.dropsFrom_of_named_nil}

{docstring FVM.Concurrency.Bar.CountFree}

{docstring FVM.Concurrency.Bar.arrive_countFree}

{docstring FVM.Concurrency.Bar.drop_countFree}

{docstring FVM.Concurrency.Bar.dropsFrom_of_countFree}

{docstring FVM.Concurrency.Bar.dropPhase}

{docstring FVM.Concurrency.Cfg.barMove}
