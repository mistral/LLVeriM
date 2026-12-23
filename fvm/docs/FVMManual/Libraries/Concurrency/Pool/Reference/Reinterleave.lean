import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Reinterleave`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolreinterleave"
%%%

Common-thread re-orderings ({ref "pool-layer-common-thread-re-orderings"}[Common-thread
re-orderings]).

- {name}`FVM.Concurrency.PoolEv.names`, {name}`FVM.Concurrency.PoolEv.global`,
  {name}`FVM.Concurrency.about`, {name}`FVM.Concurrency.aboutProj`,
  {name}`FVM.Concurrency.SameCommon`; {name}`FVM.Concurrency.SameCommon.sameThreads`,
  {name}`FVM.Concurrency.SameCommon.names`.
- Swaps: {name}`FVM.Concurrency.dep`, {name}`FVM.Concurrency.SwapEq`;
  {name}`FVM.Concurrency.SameCommon.cons_split`, {name}`FVM.Concurrency.SameCommon.of_threads`,
  {name}`FVM.Concurrency.SameCommon.swapEq`.
- Any items: {name}`FVM.Concurrency.SameProj`, {name}`FVM.Concurrency.Apart`;
  {name}`FVM.Concurrency.SameProj.swap_apart`, {name}`FVM.Concurrency.SameProj.cons_split`.
- Any independence: {name}`FVM.Concurrency.SwapEqBy`, {name}`FVM.Concurrency.Merge`;
  {name}`FVM.Concurrency.SameProj.swapEqBy`, {name}`FVM.Concurrency.Merge.swapEqBy`.

A barrier or a rendezvous is named like a thread, by an id in the spawn tree: the events about a
barrier are its creation, the arrivals at it, the leaves, the drops and its faults, those about a
rendezvous are its creation, the arrivals at it, the leaves, the quits and its faults; the fault of
a pool stuck at a strict barrier or rendezvous, and a failed join of reason `pending`, are about
every thread and object ({name}`FVM.Concurrency.PoolEv.global`). So a common-thread re-ordering
keeps a join of a thread after that thread's events and after the joins of it before, a failed join
of a thread not yet spawned before the spawn, and every arrival in a barrier's phase before every
leave of it ({name}`FVM.Concurrency.SameCommon.sameThreads`: it keeps each thread's events). The
first event of a re-ordering is preceded, in the original, only by events independent of it
({name}`FVM.Concurrency.SameCommon.cons_split`), from which the swaps follow
({name}`FVM.Concurrency.SwapEq`). {name}`FVM.Concurrency.SameCommon.of_threads` checks the relation
on concrete run logs, at the threads that they mention. The same relation over items of any type,
about indices of any type ({name}`FVM.Concurrency.SameProj`), has the same first step
({name}`FVM.Concurrency.SameProj.cons_split`); its instances re-order whole moves. Swaps of items
independent by any relation, not only by footprints, are {name}`FVM.Concurrency.SwapEqBy`: the
re-orderings that keep each index's order are among them, with two items about no common index as
the independence ({name}`FVM.Concurrency.SameProj.swapEqBy`), and so is the re-ordering of an
interleaving of two lists, each item of the second independent of each of the first, into the first
followed by the second ({name}`FVM.Concurrency.Merge.swapEqBy`), the step of a reduction to one
thread after another between two barriers.

Tests: `FVM.Tests.Concurrency.Pool.Reinterleave` checks the relation on small run logs: moving
a child's event before its spawn, or a join of a thread before that thread's last event, breaks it,
while swapping the events of two independent threads keeps it; a common-thread re-ordering keeps
each thread's events; and a failed barrier operation is about its thread and its barrier only, while
the fault of a stuck pool is about every thread and barrier. It also builds swaps from an
interleaving of odd and even numbers, and from a re-ordering of items about indices that keeps each
index's order.

{docstring FVM.Concurrency.about}

{docstring FVM.Concurrency.SameCommon}

{docstring FVM.Concurrency.SameCommon.swapEq}

{docstring FVM.Concurrency.SameProj}
