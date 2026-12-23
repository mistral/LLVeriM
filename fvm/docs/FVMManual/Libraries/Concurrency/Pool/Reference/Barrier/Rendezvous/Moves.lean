import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Barrier.Rendezvous.Moves`" =>
%%%
tag := "pool-layer-fvmconcurrencybarrierrendezvousmoves"
%%%

The pool's rendezvous moves keep every numbering sound
({ref "pool-layer-rendezvous-in-the-pool"}[Rendezvous in the pool]).

- {name}`FVM.Concurrency.Cfg.RdvsOk`, {name}`FVM.Concurrency.Cfg.rdv?_mem`,
  {name}`FVM.Concurrency.Cfg.RdvsOk.setRdv`, {name}`FVM.Concurrency.Cfg.RdvsOk.createRdv`,
  {name}`FVM.Concurrency.Cfg.rdvMove_rdvsOk`, {name}`FVM.Concurrency.Cfg.rdvMove_meet_fresh`.

The requests and events are in `Pool.Barrier.Basic` ({name}`FVM.Concurrency.RdvReq`,
{name}`FVM.Concurrency.RdvEv`, {name}`FVM.Concurrency.Gather`), the moves in `Pool.Basic`
({name}`FVM.Concurrency.Cfg.rdv?`, {name}`FVM.Concurrency.Cfg.setRdv`,
{name}`FVM.Concurrency.Cfg.createRdv`, {name}`FVM.Concurrency.Cfg.rdvMove`).

Tests: `FVM.Tests.Concurrency.Pool.Barrier.Rendezvous.Moves` runs a toy language whose threads
create a rendezvous, spawn, join, meet and quit, each keeping the sum of what its meeting gathered:
two threads, and four, each end with the sum of all payloads; two pairs with disjoint member lists
each sum their own; a member that quits before or while the other waits releases it, and with exit
order the same program faults, while a quit of a thread that the meeting does not list is none; an
arrival outside its own member list faults; two member lists that share a thread leave a stop at a
rendezvous that is not strict, and a fault at a strict one, unless the thread they share has quit
before every arrival; and a rendezvous event is a barrier or rendezvous event
({name}`FVM.Concurrency.PoolEv.isBarOrRdv`). The four-thread programs with no quit run under a few
schedulers, the others in every interleaving.

{docstring FVM.Concurrency.Cfg.rdvMove}

{docstring FVM.Concurrency.Cfg.rdvMove_meet_fresh}
