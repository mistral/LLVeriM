import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Blind`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolblind"
%%%

Blind programs and the closure under common-thread re-orderings
({ref "pool-layer-blind-programs"}[Blind programs]).

- Conditions: {name}`FVM.Concurrency.Prog.Blind`, {name}`FVM.Concurrency.Prog.ExtFree`,
  {name}`FVM.Concurrency.Prog.OneEvent`, {name}`FVM.Concurrency.Prog.EmitsOk`,
  {name}`FVM.Concurrency.Prog.QuietEnds`, {name}`FVM.Concurrency.Cfg.WaitsOk`;
  {name}`FVM.Concurrency.Cfg.init_waitsOk`; {name}`FVM.Concurrency.NoPoolEndAfterUB` (in
  `Pool.PostUB`), {name}`FVM.Concurrency.PostUB.Reach.noBarWait`,
  {name}`FVM.Concurrency.NoPoolEndAfterUB.of_noBarReq`; {name}`FVM.Concurrency.Fault.kind_ub`.
- The system: {name}`FVM.Concurrency.move_local`, {name}`FVM.Concurrency.ArbMove`,
  {name}`FVM.Concurrency.PAgree`, {name}`FVM.Concurrency.arbSys`.
- Closures: {name}`FVM.Concurrency.PostUB.Reach.reorder`,
  {name}`FVM.Concurrency.reinterleaveClosed_sameCommon`,
  {name}`FVM.Concurrency.rules_coincide_blind`, {name}`FVM.Concurrency.blockClosed`.

The proof of {name}`FVM.Concurrency.reinterleaveClosed_sameCommon` reads the pool as a system of
local moves ({name}`FVM.Concurrency.arbSys`), whose states are pool configurations with the faults
taken so far and whose moves are those of arbitrary continuation ({name}`FVM.Concurrency.ArbMove`).
Two states agree on an id as two pool configurations do in `Pool.Local`
({name}`FVM.Concurrency.Cfg.Agrees`), and have taken the same faults
({name}`FVM.Concurrency.PAgree`); a blind program's moves are local
({name}`FVM.Concurrency.move_local`). Along a run from the start, an id names a thread or a barrier,
not both ({name}`FVM.Concurrency.PostUB.Reach.get_none_of_bar`). A run with a fault of error kind
{name FVM.Memory.ErrKind.ub}`ub` is a run of this system, replayed with one event per move,
re-ordered by {name FVM.Concurrency.MoveSys.reorder}`MoveSys.reorder`, and read back; an exit that
ends the run is replayed last. The start condition is {name}`FVM.Concurrency.Cfg.WaitsOk`, which
{name}`FVM.Concurrency.Cfg.init` meets ({name}`FVM.Concurrency.Cfg.init_waitsOk`). A join or a
barrier fault of an error kind other than {name FVM.Memory.ErrKind.ub}`ub` (under the default
kinds, only a breach of a barrier's exit order,
of error kind {name FVM.Memory.ErrKind.unsupported}`unsupported`) also ends its run, but with its
event, which a re-ordering may move before another thread's, though no run logs an event after the
fault that ends it: the closure asks that no thread that has not faulted take such a fault after
undefined behaviour ({name}`FVM.Concurrency.NoPoolEndAfterUB`). A program whose join faults are of
error kind {name FVM.Memory.ErrKind.ub}`ub` and that never requests a barrier meets it from a start
where no thread waits at one ({name}`FVM.Concurrency.NoPoolEndAfterUB.of_noBarReq`): under arbitrary
continuation, a thread that has not faulted never waits at a barrier
({name}`FVM.Concurrency.PostUB.Reach.noBarWait`), since a faulted thread's arbitrary moves change no
other thread's status, and a thread they spawn runs the program.

Whole-move re-orderings need no bound on the events of a step. From a pool configuration that keeps
to the waits, the runs that end at their first fault, of error kind
{name FVM.Memory.ErrKind.ub}`ub`, are closed under them, into runs of arbitrary continuation, for
every blind program with a free hook ({name}`FVM.Concurrency.stopBlockClosed`, in `Pool.Replay`);
the runs with a fault of error kind {name FVM.Memory.ErrKind.ub}`ub` are, when the program's thread
errors of other kinds emit no event too and no join or barrier fault of another kind follows
undefined behaviour ({name}`FVM.Concurrency.blockClosed`).

Tests: `FVM.Tests.Concurrency.Pool.Blind` has a language without memory, whose instructions
emit a number, spawn, join or fail: it is blind, emits at most one event per step, and its hook is
free. The main thread spawns a child that emits, emits, then joins a thread that does not exist: a
bad join. The run that lets the child emit first ends in that fault, and its re-ordering that puts
the child's event after the fault is a run of arbitrary continuation with a fault of error kind
{name FVM.Memory.ErrKind.ub}`ub`. The language requests no barrier and keeps the default error
kinds of the pool's faults, so it meets {name}`FVM.Concurrency.NoPoolEndAfterUB`. A program with two
events per step has its moves re-ordered whole.

{docstring FVM.Concurrency.Prog.Blind}

{docstring FVM.Concurrency.Prog.ExtFree}

{docstring FVM.Concurrency.Prog.OneEvent}

{docstring FVM.Concurrency.Prog.QuietEnds}

{docstring FVM.Concurrency.Cfg.WaitsOk}

{docstring FVM.Concurrency.NoPoolEndAfterUB.of_noBarReq}

{docstring FVM.Concurrency.reinterleaveClosed_sameCommon}

{docstring FVM.Concurrency.blockClosed}
