import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Barrier.Rendezvous`" =>
%%%
tag := "pool-layer-fvmconcurrencybarrierrendezvous"
%%%

The rendezvous object ({ref "pool-layer-the-rendezvous-object"}[The rendezvous object]).

- The object: {name}`FVM.Concurrency.RArr`, {name}`FVM.Concurrency.Rdv`,
  {name}`FVM.Concurrency.Rdv.mk'`; a meeting: {name}`FVM.Concurrency.Rdv.arrivals`,
  {name}`FVM.Concurrency.Rdv.find`, {name}`FVM.Concurrency.Rdv.seat`,
  {name}`FVM.Concurrency.Rdv.complete`, {name}`FVM.Concurrency.Rdv.gather`,
  {name}`FVM.Concurrency.Rdv.close`, {name}`FVM.Concurrency.Rdv.opens`,
  {name}`FVM.Concurrency.Rdv.closeAll`, {name}`FVM.Concurrency.Rdv.overlaps`,
  {name}`FVM.Concurrency.Rdv.overlapsLive`, {name}`FVM.Concurrency.Rdv.overlaps_of_overlapsLive`,
  {name}`FVM.Concurrency.Rdv.clash`; the operations: {name}`FVM.Concurrency.Rdv.meet`,
  {name}`FVM.Concurrency.Rdv.quit`, {name}`FVM.Concurrency.Rdv.result`.
- The answers: {name}`FVM.Concurrency.Rdv.meet_ok`, {name}`FVM.Concurrency.Rdv.meet_notMember`,
  {name}`FVM.Concurrency.Rdv.quit_ok`; results only grow: {name}`FVM.Concurrency.Rdv.close_done`,
  {name}`FVM.Concurrency.Rdv.closeAll_done`, {name}`FVM.Concurrency.Rdv.meet_done`,
  {name}`FVM.Concurrency.Rdv.quit_done`, {name}`FVM.Concurrency.Rdv.result_of_append`.
- What a meeting gives its members: {name}`FVM.Concurrency.Rdv.gather_all`,
  {name}`FVM.Concurrency.Rdv.result_close`, {name}`FVM.Concurrency.Rdv.result_all`.
- Arrivals first: {name}`FVM.Concurrency.Rdv.Ok`, {name}`FVM.Concurrency.Rdv.ok_mk'`,
  {name}`FVM.Concurrency.Rdv.Ok.close`, {name}`FVM.Concurrency.Rdv.Ok.closeAll`,
  {name}`FVM.Concurrency.Rdv.Ok.meet`, {name}`FVM.Concurrency.Rdv.Ok.quit`,
  {name}`FVM.Concurrency.Rdv.seat_cases`, {name}`FVM.Concurrency.Rdv.mem_of_result`,
  {name}`FVM.Concurrency.Rdv.meet_fresh`.

The pending arrivals are kept with the number of their meeting, oldest first, and an arrival joins
the open meeting of its key and member list, if one is open, or opens a new one numbered by the
counter {name FVM.Concurrency.Rdv.next}`next` ({name}`FVM.Concurrency.Rdv.seat`). The numbering is
sound ({name}`FVM.Concurrency.Rdv.Ok`) when every pending arrival and every completed meeting has a
number less than that counter and no pending arrival is at a completed meeting; a new rendezvous's
is, and every arrival and quit keeps it. An arrival at a sound rendezvous never gets the number of a
completed meeting ({name}`FVM.Concurrency.Rdv.meet_fresh`). The object does not model a thread
arriving twice at one meeting (the pool keeps a thread waiting until its meeting completes, so it
cannot), the destruction of a rendezvous, or payloads of another type than lists of naturals.

Tests: `FVM.Tests.Concurrency.Pool.Barrier.Rendezvous` drives the object by lists of operations: an
exchange between two threads and between four; two pairs with disjoint member lists, interleaved; a
member that quits before the others arrive, and one that quits while they wait; at a rendezvous that
is not strict, two member lists that share a thread both waiting, and at a strict one the second
arrival faulting, but not when the lists share only a thread that has quit; an arrival outside its
own member list; with exit order, an arrival naming a thread that has quit and a quit while an
arrival pends at a meeting that lists the quitting thread, but not a quit of a thread that no
meeting lists; a thread that has quit arriving or quitting again; another key with the same member
list, which faults at a strict rendezvous and waits at another; a member list that meets again
getting a new number; and one set of threads in two orders making two meetings, and a thread listed
twice gathered twice.

{docstring FVM.Concurrency.Rdv}

{docstring FVM.Concurrency.Rdv.meet}

{docstring FVM.Concurrency.Rdv.quit}

{docstring FVM.Concurrency.Rdv.result_all}

{docstring FVM.Concurrency.Rdv.meet_fresh}
