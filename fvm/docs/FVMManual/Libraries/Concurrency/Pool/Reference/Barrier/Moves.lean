import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Barrier.Moves`" =>
%%%
tag := "pool-layer-fvmconcurrencybarriermoves"
%%%

The pool's barrier moves that commute, on the moves of `FVM.Libraries.Concurrency.Pool.Basic`
({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]) and the operations of
`FVM.Libraries.Concurrency.Pool.Barrier.Commute`.

- {name}`FVM.Concurrency.BarReq.op?`, {name}`FVM.Concurrency.Cfg.PermBars`,
  {name}`FVM.Concurrency.MoveT.PermBars`; {name}`FVM.Concurrency.Cfg.barMove_op`,
  {name}`FVM.Concurrency.Cfg.barMove_perm`, {name}`FVM.Concurrency.Cfg.barMove_commute`,
  {name}`FVM.Concurrency.Cfg.barMove_leave`, {name}`FVM.Concurrency.Cfg.barMove_leave_commute`,
  {name}`FVM.Concurrency.Cfg.barMove_commute_leave`,
  {name}`FVM.Concurrency.Cfg.barMove_leaves_commute`; {name}`FVM.Concurrency.Cfg.PermBars.withBars`,
  {name}`FVM.Concurrency.Cfg.answer_withBars`, {name}`FVM.Concurrency.Cfg.move_perm`; provisional:
  {name}`FVM.Concurrency.Cfg.barMove_arrive`, {name}`FVM.Concurrency.Cfg.barMove_arrive_open`.

Configurations equal up to order ({name}`FVM.Concurrency.Cfg.PermBars`) have the same memory and
threads, and at each id barrier objects equal up to the order of the phase's arrivals and of the
members gone. A barrier move answers alike from both, with the same events, a fault for the same
reason, and configurations equal up to order after it ({name}`FVM.Concurrency.Cfg.barMove_perm`).
Two arrivals or drops of two threads at one barrier commute when the first completes no phase and
the second, counted first, would complete none either
({name}`FVM.Concurrency.Cfg.barMove_commute`). A
leave changes only its thread, and commutes with another thread's arrival or drop that it does not
wait for, and with another thread's leave, ending in the same configuration. Every move, not only a
barrier's, answers alike from configurations equal up to order
({name}`FVM.Concurrency.Cfg.move_perm`): a step's answer and the other wake-ups read no barrier.
The pool's runs under these swaps are in `FVM.Libraries.Concurrency.Pool.Barrier.Blind`.

Provisional: an arrival that its barrier accepts is answered by its arrive event at the phase it
came in, with the barrier's answer in place ({name}`FVM.Concurrency.Cfg.barMove_arrive`). When
that answer keeps the phase, it is the arrival recorded, no phase closed, and a thread that waits
then waits for that phase, every other thread and the memory as they were
({name}`FVM.Concurrency.Cfg.barMove_arrive_open`).

Tests: `FVM.Tests.Concurrency.Pool.Barrier.Moves` runs two threads' barrier moves in both orders:
two arrivals of one phase commute, with the commutation's hypotheses met by computation; a drop and
an arrival that names a count the phase does not have yet do not, since swapped the arrival
completes the phase alone; a leave commutes with an arrival at the next phase, and the arrival that
completes a phase comes before every leave of it; configurations whose barrier's arrivals came
in another order answer an arrival alike; and at a strict barrier expecting three, an arrival with
the phase's key is recorded at an open phase, with its hypotheses met by computation, one with
another key faults, and the third arrival completes the phase.

{docstring FVM.Concurrency.Cfg.PermBars}

{docstring FVM.Concurrency.Cfg.barMove_perm}

{docstring FVM.Concurrency.Cfg.barMove_commute}

{docstring FVM.Concurrency.Cfg.barMove_leave_commute}

{docstring FVM.Concurrency.Cfg.barMove_commute_leave}

{docstring FVM.Concurrency.Cfg.barMove_arrive_open}
