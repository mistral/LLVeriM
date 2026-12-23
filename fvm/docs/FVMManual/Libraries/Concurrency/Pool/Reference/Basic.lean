import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "`FVM.Libraries.Concurrency.Pool.Basic`" =>
%%%
tag := "pool-layer-fvmconcurrencypoolbasic"
%%%

Pool programs, pool configurations and moves
({ref "pool-layer-programs-and-pool-configurations"}[Programs and pool configurations] to
{ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]).

- Vocabulary: {name}`FVM.Concurrency.Wait`, {name}`FVM.Concurrency.Status`,
  {name}`FVM.Concurrency.Next`, {name}`FVM.Concurrency.JoinFail`, {name}`FVM.Concurrency.PoolEv`,
  {name}`FVM.Concurrency.Ev`, {name}`FVM.Concurrency.Fault`, {name}`FVM.Concurrency.Fault.evs`;
  {name}`FVM.Concurrency.Next.mapCtl`, {name}`FVM.Concurrency.Wait.mapCtl`,
  {name}`FVM.Concurrency.Status.mapCtl`.
- Pool configurations: {name}`FVM.Concurrency.Thr`, {name}`FVM.Concurrency.Thr.next`,
  {name}`FVM.Concurrency.Cfg`, {name}`FVM.Concurrency.Cfg.init`, {name}`FVM.Concurrency.Cfg.get`,
  {name}`FVM.Concurrency.Cfg.stateOf`, {name}`FVM.Concurrency.Cfg.bar?`;
  {name}`FVM.Concurrency.Cfg.get_upd`, {name}`FVM.Concurrency.Cfg.bar?_setBar`.
- Programs and oracles: {name}`FVM.Concurrency.Prog`, {name}`FVM.Concurrency.Prog.defaultKind`,
  {name}`FVM.Concurrency.PoolKinds`, {name}`FVM.Concurrency.PoolKinds.default`,
  {name}`FVM.Concurrency.JoinFail.defaultKind`, {name}`FVM.Concurrency.BarFail.defaultKind`,
  {name}`FVM.Concurrency.POrc`,
  {name}`FVM.Concurrency.POrc.ofList`, {name}`FVM.Concurrency.POrc.ofListArray`,
  {name}`FVM.Concurrency.POrc.ofList_eq_ofListArray`, {name}`FVM.Concurrency.POrc.ofListOnce`,
  {name}`FVM.Concurrency.POrc.ofList_eq_ofListOnce`, {name}`FVM.Concurrency.POrc.setThr`;
  {name}`FVM.Concurrency.seedGolden`, {name}`FVM.Concurrency.seedMix`,
  {name}`FVM.Concurrency.seedSched`, {name}`FVM.Concurrency.schedOf`,
  {name}`FVM.Concurrency.POrc.ofSeed`.
- Moves: {name}`FVM.Concurrency.Cfg.answer`, {name}`FVM.Concurrency.Cfg.answerT`,
  {name}`FVM.Concurrency.Cfg.resume`, {name}`FVM.Concurrency.Cfg.barMove`,
  {name}`FVM.Concurrency.ArrOpt.after`, {name}`FVM.Concurrency.Cfg.detachT`,
  {name}`FVM.Concurrency.move`, {name}`FVM.Concurrency.MoveT`; {name}`FVM.Concurrency.Cfg.wakes`,
  {name}`FVM.Concurrency.Cfg.joinWakes`, {name}`FVM.Concurrency.Cfg.live`,
  {name}`FVM.Concurrency.Cfg.stuck`,
  {name}`FVM.Concurrency.Cfg.ready`, {name}`FVM.Concurrency.Cfg.readyList`,
  {name}`FVM.Concurrency.Cfg.pick`; {name}`FVM.Concurrency.move_isSome`,
  {name}`FVM.Concurrency.Cfg.barMove_isSome`, {name}`FVM.Concurrency.Cfg.readyList_eq_once`.

A pool program ({name}`FVM.Concurrency.Prog`) has five fields:

:::table +header
*
  * field
  * what it is
*
  * {name FVM.Concurrency.Prog.L}`L`
  * the lens through which a thread's language state holds the shared memory
*
  * {name FVM.Concurrency.Prog.step}`step`
  * one atomic step of thread `i` from a control `c`, `step i c : SemM ε σ E (Next σ μ C R)`, whose
    end says how the thread goes on
*
  * {name FVM.Concurrency.Prog.ext}`ext`
  * the hook that reads memory events, such as accesses, off the memory around a step; none by
    default
*
  * {name FVM.Concurrency.Prog.kind}`kind`
  * the error classifier, which gives each error its error kind; {name FVM.Memory.ErrKind.ub}`ub`,
    undefined behaviour, by default ({name}`FVM.Concurrency.Prog.defaultKind`)
*
  * {name FVM.Concurrency.Prog.poolKinds}`poolKinds`
  * the error kinds of the pool's own faults ({name}`FVM.Concurrency.PoolKinds`, by default
    {name}`FVM.Concurrency.PoolKinds.default`): a join fault's by its reason,
    {name FVM.Memory.ErrKind.ub}`ub` by default ({name}`FVM.Concurrency.JoinFail.defaultKind`), and
    a barrier fault's by its reason,
    {name FVM.Memory.ErrKind.ub}`ub` by default but for a breach of exit order,
    {name FVM.Memory.ErrKind.unsupported}`unsupported` ({name}`FVM.Concurrency.BarFail.defaultKind`)
:::

{name FVM.Concurrency.Cfg.readyList}`Cfg.readyList` evaluates the stuck test once per thread that
waits at a strict barrier; the compiled pool computes it as
{name}`FVM.Concurrency.Cfg.readyListOnce`, which evaluates it at most once, and
{name FVM.Concurrency.Cfg.readyList_eq_once}`Cfg.readyList_eq_once`, tagged `@[csimp]`, has the
compiler use it. The definitions and theorems read
{name FVM.Concurrency.Cfg.readyList}`Cfg.readyList`. In the same way, compiled code reads the
scheduler's list of {name FVM.Concurrency.POrc.ofList}`POrc.ofList` through an array
({name}`FVM.Concurrency.POrc.ofListArray`, installed by
{name FVM.Concurrency.POrc.ofList_eq_ofListArray}`POrc.ofList_eq_ofListArray`), so that a run of
`n` pool steps at recorded answers reads its scheduler in time linear in `n`. A pool oracle of
recorded answers whose threads are known is built with
{name FVM.Concurrency.POrc.ofListOnce}`POrc.ofListOnce`, equal to
{name FVM.Concurrency.POrc.ofList}`POrc.ofList` whatever the threads listed
({name FVM.Concurrency.POrc.ofList_eq_ofListOnce}`POrc.ofList_eq_ofListOnce`): each listed thread's
oracle is built once, where {name FVM.Concurrency.POrc.ofList}`POrc.ofList` builds it at each step
of the thread ({ref "pool-layer-replaying-a-run"}[Replaying a run]).

The stuck test ({name}`FVM.Concurrency.Cfg.stuck`) never reads the memory, so it counts a thread
waiting on a predicate as live. The cost: a deadlock that mixes such a thread with one at a strict
barrier or rendezvous is a stop, not undefined behaviour. The gain: each move stays local to the
threads and objects it is about, as the common-thread re-orderings of blind programs, which do not
track the memory, need.

A step may make any number of settled reads of the memory's global part
({ref "memory-layer-settled-reads-of-the-global-part"}[Settled reads of the global part]) and stay
atomic in effect: no successful request changes their answer once defined, so they hide no
interleaving ({ref "pool-layer-atomic-steps"}[Atomic steps]).

A thread's entry ({name}`FVM.Concurrency.Thr`) records whether a thread has joined or detached it,
and how many threads, barriers and rendezvous it has created; a barrier's id is its creator's next
child ({name}`FVM.Concurrency.Thr.next`), which, along a run from the start, no thread has
({name}`FVM.Concurrency.PostUB.Reach.get_none_of_bar`). A thread is found by its id
({name}`FVM.Concurrency.Cfg.get`), not by its place in the list.

A fault keeps the state that the faulting move left: after a step that ends in an error, or blocks
on a join of its own thread, the step's memory, language state and events, the thread's status
unchanged; after a wake-up or a barrier operation that fails, the pool configuration as it was. A
join of another thread blocks whether that thread exists or not, and its wake-up decides
({name}`FVM.Concurrency.Cfg.wakes`): at once for a thread that does not exist or is detached, as
soon as another thread waits to join it too while it has not finished, at the thread's end
otherwise ({name}`FVM.Concurrency.Cfg.joinWakes`, {name}`FVM.Concurrency.Cfg.joinPending`). A step
that diverges makes the pool diverge ({name}`FVM.Concurrency.Cfg.answerT`), with the thread's own
events only: the memory
events are read off the memory after the step, and a step that diverges has no after.

A program whose controls embed another's, such as a thread run inside a larger program, passes the
inner step's ends on with their controls mapped ({name}`FVM.Concurrency.Next.mapCtl`). The pool
reads a mapped end as the end itself, its controls mapped
({name}`FVM.Concurrency.Next.status_mapCtl`, {name}`FVM.Concurrency.Next.fault_mapCtl`).

Tests: `FVM.Tests.Concurrency.Pool.Basic` runs the toy pool: a writer of data then a flag
beside a reader of the flag then the data, under every schedule of a bounded length and every
interleaving, with no outcome but those of the memory that every access reads and writes at once; a
spawn and a join, with the joined result and the events; a spawn that orders nothing, with the
outcomes of an ordinary one and its event's kind; the faults of bad joins, each with its event; a
detach, its event and its mark on the detached thread, and the faults of a join of a detached
thread, finished or never finishing, also when the detach comes while the join waits, of a second
detach and of a detach of a thread joined or not created, each with its event;
a thread blocked on a predicate, not ready while it is false, resumed when it holds,
and a deadlock when nothing makes it true; the ids of the threads that two threads spawn, the same
whichever spawns first; and the schedule from a seed: seed `0` picks the first thread that can move,
another seed answers with splitmix64's outputs, checked against the generator's for one seed, and a
seeded run of the writer and the reader ends with one of their outcomes. In compiled code, a
definition that calls {name FVM.Concurrency.POrc.ofList}`POrc.ofList` calls
{name FVM.Concurrency.POrc.ofListArray}`POrc.ofListArray` (checked on the compiler's output), and a
`#guard` sums 100000 answers of a recorded scheduler, which the list would answer by walking about
5·10⁹ entries. {name FVM.Concurrency.POrc.ofListOnce}`POrc.ofListOnce` answers as
{name FVM.Concurrency.POrc.ofList}`POrc.ofList`, and two reads of a listed thread's oracle give the
same object (an address read in `unsafe` code that `#eval` runs), where a thread not listed, or
{name FVM.Concurrency.POrc.ofList}`POrc.ofList`, builds it again at each read; a `#guard` sums
100000 answers of one listed thread, each read through the pool oracle, where building the oracle
at each read would copy about 10¹⁰ entries into arrays.

{docstring FVM.Concurrency.Prog}

{docstring FVM.Concurrency.PoolKinds}

{docstring FVM.Concurrency.BarFail.defaultKind}

{docstring FVM.Concurrency.Next}

{docstring FVM.Concurrency.Wait}

{docstring FVM.Concurrency.PoolEv}

{docstring FVM.Concurrency.Fault}

{docstring FVM.Concurrency.Thr}

{docstring FVM.Concurrency.Cfg}

{docstring FVM.Concurrency.POrc}

{docstring FVM.Concurrency.POrc.ofListOnce}

{docstring FVM.Concurrency.move}

{docstring FVM.Concurrency.Cfg.joinWakes}

{docstring FVM.Concurrency.Cfg.stuck}
