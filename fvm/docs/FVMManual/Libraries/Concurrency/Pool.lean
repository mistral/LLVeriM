import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Pool
import FVMManual.Libraries.Concurrency.Pool.Reference.Events.Run
import FVMManual.Libraries.Concurrency.Pool.Reference.Events.Thread
import FVMManual.Libraries.Concurrency.Pool.Reference.Tid
import FVMManual.Libraries.Concurrency.Pool.Reference.Basic
import FVMManual.Libraries.Concurrency.Pool.Reference.Reach
import FVMManual.Libraries.Concurrency.Pool.Reference.Run
import FVMManual.Libraries.Concurrency.Pool.Reference.Run.Ids
import FVMManual.Libraries.Concurrency.Pool.Reference.Run.InPlace
import FVMManual.Libraries.Concurrency.Pool.Reference.Run.InPlace.LetterFirst
import FVMManual.Libraries.Concurrency.Pool.Reference.Single
import FVMManual.Libraries.Concurrency.Pool.Reference.Machine
import FVMManual.Libraries.Concurrency.Pool.Reference.Erase
import FVMManual.Libraries.Concurrency.Pool.Reference.Project
import FVMManual.Libraries.Concurrency.Pool.Reference.Fair
import FVMManual.Libraries.Concurrency.Pool.Reference.Terminates
import FVMManual.Libraries.Concurrency.Pool.Reference.FairMeasure
import FVMManual.Libraries.Concurrency.Pool.Reference.PostUB
import FVMManual.Libraries.Concurrency.Pool.Reference.LetterFirst
import FVMManual.Libraries.Concurrency.Pool.Reference.Readings
import FVMManual.Libraries.Concurrency.Pool.Reference.Automaton
import FVMManual.Libraries.Concurrency.Pool.Reference.Births
import FVMManual.Libraries.Concurrency.Pool.Reference.Shape
import FVMManual.Libraries.Concurrency.Pool.Reference.Shape.Barrier
import FVMManual.Libraries.Concurrency.Pool.Reference.Shape.Rendezvous
import FVMManual.Libraries.Concurrency.Pool.Reference.Reinterleave
import FVMManual.Libraries.Concurrency.Pool.Reference.Commute
import FVMManual.Libraries.Concurrency.Pool.Reference.Swap
import FVMManual.Libraries.Concurrency.Pool.Reference.Local
import FVMManual.Libraries.Concurrency.Pool.Reference.Blind
import FVMManual.Libraries.Concurrency.Pool.Reference.Replay
import FVMManual.Libraries.Concurrency.Pool.Reference.Keyed
import FVMManual.Libraries.Concurrency.Pool.Reference.Facets
import FVMManual.Libraries.Concurrency.Pool.Reference.Facets.Local
import FVMManual.Libraries.Concurrency.Pool.Reference.Facets.Blind
import FVMManual.Libraries.Concurrency.Pool.Reference.Facets.Keyed
import FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Basic
import FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Commute
import FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Moves
import FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Cohort
import FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Indep
import FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Blind
import FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Uniform
import FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Uniform.Phase
import FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Rendezvous
import FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Rendezvous.Moves

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The pool" =>
%%%
tag := "pool-layer"
%%%

The library `Concurrency.Pool` gives a meaning to threads that share one memory: it runs them in a
pool. It builds on the core's layers up to the memory layer, which give the meaning of one thread: a
loop of steps ({ref "base-layer-a-loop-is-a-step-function"}[A loop is a step function]), each
drawing its choices from the thread's oracle
({ref "effects-layer-reading-an-oracle-by-index"}[Reading an oracle by index]) and reaching the
memory through a lens ({ref "memory-layer-a-lens-onto-the-memory"}[A lens onto the memory]). The
previous chapter, {ref "graphs-and-models"}[Graphs and models], judges execution graphs but runs
nothing. This library takes one type from it, the drop kind, which says whether an event that may
synchronise, such as a spawn or a barrier arrival, does
({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]), so that graphs and runs share
it.

Several threads raise two problems. Their interleaved run needs a meaning that a model of runs, any
predicate on runs, can accept or reject as a whole, after the run: a weak memory model judges a read
by writes that may come later. And a rule must say what follows when one thread has
undefined behaviour while the others go on, since what the others do next can decide whether the
model accepts the run.

The chapter has six parts:

- *The pool*: a loop whose every step lets a scheduler pick a thread, which takes one atomic step.
- *Runs and their models*: any predicate on runs is a model of runs.
- *After undefined behaviour*: three judgements of what follows a fault, three more of the
  middle one's form that may filter the faulting move's events, a verdict for a language whose
  definition leaves open what a faulting operation still did, and each thread's facts along every
  run these judgements examine.
- *Re-orderings and replay*: the programs whose runs stay runs when re-ordered.
- *Barriers*: a pool object at which threads wait for each other.
- *Rendezvous*: a pool object at which threads meet in small groups and pass values to each other.

{ref "pool-layer-how-the-parts-fit"}[How the parts fit] gathers the results that relate the parts.

A language hands its threads over as a _pool program_ ({ref "ideas-what-a-language-supplies"}[What a
language supplies]), and the library adds no type class. Two Concurrency libraries build on this
one: the {ref "pool-logic"}[pool logic] proves what holds in every interleaving from proofs about
each thread's steps, and {ref "pool-graph"}[The graph of a pool run] makes every graph model a model
of runs. Five libraries outside the Concurrency libraries build on it too:
{ref "races"}[Races along a run], {ref "bindings"}[Bindings],
{ref "sync-objects"}[Synchronisation objects], {ref "gpu-kit"}[GPU kernel launches], and
{ref "os"}[Operating system], which takes only its thread ids.

*The running example.* Thread `root` spawns a thread `c`, then writes `1` to a cell `x`, while `c`
reads `x`. It recurs through the first four parts.

```lean -show
namespace PoolLayer
```

```lean
open FVM FVM.Memory FVM.Concurrency

variable {σ μ ε E C R M : Type}
```

# The pool
%%%
tag := "pool-layer-the-pool"
%%%

This part builds the machine and its runs.

## Programs and pool configurations
%%%
tag := "pool-layer-programs-and-pool-configurations"
%%%

A language gives the pool a pool program ({name}`FVM.Concurrency.Prog`). Its type parameters are
`σ`, a thread's language state; `μ`, the shared memory; `ε`, the errors; `E`, a thread's own events;
`C`, the controls at which a thread's steps start; `R`, the results; and `M`, the memory events. Its
fields ({ref "pool-layer-fvmconcurrencypoolbasic"}[reference]) are:

-  the step, `step i c : SemM ε σ E (Next σ μ C R)`, one atomic step of thread `i` from the control
  `c` ({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]);
-  the lens through which a thread's language state holds the shared memory;
-  with a default, the hook that reads memory events off the memory
  ({ref "pool-layer-memory-events-in-the-run"}[Memory events in the run]);
-  with a default, the _error classifier_, which gives each error its error kind
  ({ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]);
-  with defaults, the error kinds of the pool's own faults, a bad join and a failed barrier
  operation (same section).

A _pool configuration_ ({name}`FVM.Concurrency.Cfg`) holds the shared memory once, the barriers and
the rendezvous objects, and one entry per thread: its id, its language state, its _status_ (running
at a control, finished with a result, or blocked on a wait), its _thread history_, the list of its
own events so far, two marks that say whether a thread has joined it or detached it
({ref "pool-layer-waits"}[Waits]), and the number of threads, barriers and rendezvous it has created
({ref "pool-layer-thread-ids"}[Thread ids]).

A step runs from the thread's language state with the shared memory put into it through the lens,
and the memory after the step becomes the shared memory. So the memory is shared, and the rest of
the language state, such as the registers, stays the thread's own; a copy of the memory per thread
would let two threads see two memories. In the example, the pool starts with `root` alone, and the
memory with `x` at `0`.

## Moves and pool requests
%%%
tag := "pool-layer-moves-and-pool-requests"
%%%

A step ends as {name}`FVM.Concurrency.Next` says: it goes on at a control, finishes with a result,
spawns a thread, or blocks on a wait ({ref "pool-layer-waits"}[Waits]). Spawns and waits are _pool
requests_, answered by the pool and not by the memory's handler. So a step reads only its own
thread's entry and the shared memory: to join a thread, it blocks, and the pool reads the other
thread's entry when it wakes the joiner.

An event that _synchronises_ orders its thread's earlier events before what some other threads do
next: a spawn, before its child's events; an arrival or a drop, before what the threads that leave
the round of waiting it counts in do after leaving. That order is the one the models of runs read,
such as a graph's program order, not the run log's order
({ref "pool-layer-events-and-runs"}[Events and runs]). A spawn may synchronise, and so may three
events of the pool objects of later parts: an arrival at a barrier, where threads wait for one
another, a drop from it, by which a member leaves it for good
({ref "pool-layer-barriers"}[Barriers]), and an arrival at a rendezvous, where a few threads meet
({ref "pool-layer-rendezvous"}[Rendezvous]). Each carries a _drop kind_
({name}`FVM.Concurrency.DropKind`) that says whether it does: of kind
{name FVM.Concurrency.DropKind.sync}`sync` it synchronises, and of kind
{name FVM.Concurrency.DropKind.unsync}`unsync` it orders nothing. A quit, by which a thread leaves a
rendezvous for good, carries one too, but orders nothing whatever its kind
({ref "pool-layer-rendezvous-in-the-pool"}[Rendezvous in the pool] says why).

The kind changes no pool configuration, so the pool runs both kinds alike; the models of runs read
it off the event. The type is shared with the graphs of the previous chapter, whose spawn, arrival
and drop labels carry it too ({ref "graphs-and-models-program-order-across-threads"}[Program order
across threads]).

A spawn's kind is {name FVM.Concurrency.DropKind.sync}`sync` unless the step names another: the
spawn orders the parent's earlier events before the child's, as creating a thread does. An
_unordered spawn_, of kind {name FVM.Concurrency.DropKind.unsync}`unsync`, starts a thread that runs
beside its parent, such as a memory copy carried out in the background: it orders the child's events
after none of the parent's, though a join of the child still orders them before the joiner's later
ones. In the run log, the child's events come after its spawn whatever the kind, since the child
exists only from its spawn on.

A _move_ of a thread ({name}`FVM.Concurrency.move`) is the pool's next action on it: a running
thread takes a step at its own oracle, and the pool applies the step's end; a blocked thread wakes
up once its wait is resolved. Besides the shared memory, a move reads only its thread's entry and
those of the threads, barriers and rendezvous its events name. Two faults are decided by reading
every thread, and their events name them all ({name}`FVM.Concurrency.PoolEv.global`): that of a pool
in which no thread can move by the other rules while a thread waits at a strict barrier or
rendezvous ({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]), and that of a join of a
thread that has not finished while another join of it waits ({ref "pool-layer-waits"}[Waits]). The
re-orderings of a later part rely on this
({ref "pool-layer-re-orderings-and-replay"}[Re-orderings and replay]).

_Reachability_ ({name}`FVM.Concurrency.Reach`) relates the start to each pool configuration that
some sequence of moves without a fault, by any threads, leads to: every interleaving at once. A run
that ends in a fault is a reachable configuration followed by one faulting move;
{ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour] says what may follow it.

A move emits _pool events_, each tagged with its thread, into the run's run log
({ref "pool-layer-events-and-runs"}[Events and runs]): the thread's own events, emitted by its step;
memory events, read off the memory by the hook; and the pool's own: spawns, joins and detaches, the
last two failed or not, and the events of barriers and rendezvous, failed or not.

A step's events come in a fixed order: its own events, its memory events, then its spawn event or,
when the step joins its own thread, its failed join. That order is a convention, not program order:
the hook reads the memory events after the step, so a model of runs must not read program order
between a step's own events and its memory events.

## Memory events in the run
%%%
tag := "pool-layer-memory-events-in-the-run"
%%%

A memory model judges a run by its accesses, yet a request to the memory's handler emits no event,
since the memory layer leaves the language's event type free
({ref "memory-layer-a-lens-onto-the-memory"}[A lens onto the memory]). The pool reads _memory
events_ off the memory instead, through the hook {name FVM.Concurrency.Prog.ext}`ext`: `ext m m'`
lists the memory events of a step, from the memory `m` before it and `m'` after it. A memory whose
state keeps the list of the requests it has answered can supply the hook: what that list gained
during the step. The default hook emits nothing.

The example's memory keeps that list and leaves the values of reads open, as a memory for a weak
model does ({ref "pool-layer-models-of-runs"}[Models of runs]): a read draws its value from its
thread's oracle and names the write it takes it from. So `root`'s write emits the memory event
`write x 1`, and `c`'s read emits `read x`, with its value and source.

The hook only observes: it changes no pool configuration. So a program with the hook halts exactly
when the same program without it does, at the same end, and its run log with the memory events
dropped, its _erasure_, is the other's run log ({name}`FVM.Concurrency.run_noExt`,
{name}`FVM.Concurrency.run_of_noExt`).

*Runs over a memory that keeps a log.* A memory that keeps the list of its accesses beside the
values is another memory, and the program over it another program, with its own language state and
steps, not the same program with a hook. Its runs are related to the runs of the program over the
values alone by a _projection_: of the language state and the memory, agreeing with the lenses
({name}`FVM.Concurrency.Prog.Proj`). Take a run of the larger program whose filters keep every
event that is not a memory event, and each of whose steps ends, from the projected state, as the
smaller program's step does, with the same events and a corresponding end
({name}`FVM.Concurrency.Prog.StepProj`). Then the run is one of the smaller program from the
projected start ({name}`FVM.Concurrency.RunJ.proj`, {name}`FVM.Concurrency.ReachJ.proj`): the same
moves of the same threads at the same oracle, its faulting moves judged with all their events,
with the same faults and the same events but the memory events. A thread blocked on a condition
waits on the smaller program's condition read through the projection
({name}`FVM.Concurrency.Cfg.Proj`), since the smaller program's condition cannot be computed from
the larger one's.

## Waits
%%%
tag := "pool-layer-waits"
%%%

A blocked thread waits ({name}`FVM.Concurrency.Wait`) on one of four:

- a join of a thread, until its outcome is decided (the cases follow);
- a predicate on the shared memory, until it holds;
- a barrier request: any operation on a barrier or a rendezvous, its creation included, or a wait
  for one of a barrier's phases or a rendezvous's meetings
  ({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool],
  {ref "pool-layer-rendezvous-in-the-pool"}[Rendezvous in the pool]);
- a detach of a thread, ready at once: the detaching thread's next move answers it.

A predicate is a condition that the pool evaluates, not a request, and it emits no event. Once it
holds, the thread's next step does again the access that blocked it, such as the read-modify-write
that takes a lock; so the access is a request, which the hook can log. Blocking, rather than
retrying the access in a loop, keeps a waiting thread out of the schedule, and its retries out of
the run log, while the predicate is false.

A _detach_ gives up the right to join a thread: its end is then nobody's to join, and its result
goes to no one. It reads and changes the detached thread's entry, so the pool answers it, as it
answers a join, and not the step that asks for it: the detaching thread's next move marks the named
thread detached and emits `detach t` ({name}`FVM.Concurrency.Cfg.detachT`). The detached thread
runs and finishes as any other, and the detach orders no event of it before or after another
thread's.

Any thread may join any other thread, and detach any thread, itself included: no entry records who
may. What the pool enforces, through the two marks of each entry, is that a thread is joined or
detached once at most, since its result goes to one joiner at most. A detach of a thread that does
not exist, or that was joined or detached already, is a fault. A join of a thread `t` wakes up, and
is judged, as soon as its outcome is decided:

- `t` has finished, and was neither joined nor detached: the joiner resumes at its control applied
  to `t`'s result;
- `t` has finished and was joined already: a fault;
- `t` is detached, finished or not: a fault, at once, since waiting for the end of a thread that
  nobody may join would lose the fault in a run where `t` never finishes;
- no thread has the id `t`: a fault, at once;
- `t` is the joiner itself: a fault in the step that asks for the join;
- `t` has not finished, and another thread waits to join it too: a fault, as the next paragraphs
  say.

A join may name a thread not spawned yet, since an id is a place in the spawn tree
({ref "pool-layer-thread-ids"}[Thread ids]). Such a join blocks like any other, and its wake-up, the
joiner's next move, faults if it comes before the spawn, which the scheduler may choose; so a
program whose join can come before the spawn it names has a run that ends in that fault. That is the
intent: a join of a thread that does not exist is undefined, or an error, in the languages the pool
serves.

Two joins of one thread at once are a fault too, as they are undefined in the languages the pool
serves ({name}`FVM.Concurrency.JoinFail.pending`). The pool cannot judge them in the second join's
step, since a step reads only its own thread: the second join only blocks. Say threads `a` and `b`
both ask to join a thread `t` that exists and is neither joined nor detached, and wait. Each join
can then move, and the first of the two to move decides the outcome:

:::table +header
*
  * when the first join moves
  * that join
  * the other join
*
  * `t` has not finished
  * faults, reason {name FVM.Concurrency.JoinFail.pending}`pending`
  * none: the run ends with the fault
*
  * `t` has finished
  * resumes with `t`'s result
  * faults once it moves, reason {name FVM.Concurrency.JoinFail.joined}`joined`
:::

The scheduler chooses which join moves first and when, so such a program has a run that faults,
whether or not `t` ever finishes, and a run does not stop while both joins wait. Another thread's
fault may still come first. Whether another join waits is read off the other threads' waits, which
no event shows, so the event of a join that faults for this reason names every thread
({name}`FVM.Concurrency.JoinFail.global`), while a join that succeeds reads only the joining and the
joined thread.

## Atomic steps
%%%
tag := "pool-layer-atomic-steps"
%%%

A step is atomic: no other thread runs during it. The pool interleaves whole steps and leaves their
size to the language. A step that makes several shared accesses hides the interleavings between
them, such as the states in which another thread sees a block copy half done. So the language
chooses its steps so that interleaving them is correct, keeping to at most one shared access per
step, or documents the interleavings that its larger steps lose; the pool does not check this.

## Thread ids
%%%
tag := "pool-layer-thread-ids"
%%%

A thread's id is its place in the _spawn tree_. The start's thread is
{name FVM.Concurrency.Tid.root}`root`, and the `k`-th creation of thread `t`, threads, barriers and
rendezvous counted together from `0`, is `t.child k` ({name}`FVM.Concurrency.Tid.child`). An id
lists the indices from the thread up to the root:

```lean
example : (Tid.root.child 2).child 0 = [0, 2] := rfl
```

Notice that the thread's own index comes first: `[0, 2]` is the first creation of the root's third.
In the example, `c` is `root`'s first creation, of id `[0]`.

Ids in creation order would depend on the interleaving: two threads that each spawn a child would
number the children in whichever order the spawns ran. A thread would then read another thread's
oracle, and its events would name other threads. A tree id depends only on the parent's id and its
earlier creations, so every interleaving that keeps each thread's events names the same threads and
objects ({name}`FVM.Concurrency.Reach.spawns`). Each id has an oracle of its own, the same along
every interleaving.

## Errors and their kinds
%%%
tag := "pool-layer-errors-and-their-kinds"
%%%

A _fault_ ({name}`FVM.Concurrency.Fault`) ends a move: a step ends in an error, a thread joins or
detaches one it may not ({ref "pool-layer-waits"}[Waits]), or a barrier or rendezvous operation
fails. A bad join or detach emits an event that says why it is bad.

Every fault has an error kind ({ref "ideas-undefined-behaviour"}[Undefined behaviour, from one
thread to a pool] follows the error kinds through the layers and the pool). The error classifier
gives each thread error one of the memory layer's error kinds
({ref "memory-layer-error-kinds"}[Error kinds]), such as {name FVM.Memory.ErrKind.ub}`ub`, undefined
behaviour, {name FVM.Memory.ErrKind.trap}`trap`, a defined end such as an exit, or
{name FVM.Memory.ErrKind.unsupported}`unsupported`, a case the semantics makes no claim about. A
bad join and a bad detach are both a _join fault_ ({name}`FVM.Concurrency.Fault.join`): it records
why the named thread could not be joined or detached, not which of the two asked, since a detach
gives up the same right that a join uses. So the two share their error kinds, as the languages the
pool serves treat them alike. A fault ends the move whatever its kind, and the pool's detach resumes
with no result, so a detach that fails with an error code the thread goes on from is not one the
pool models.

A join fault and a barrier fault are the pool's own faults: the pool decides them, not a step, so
the error classifier never sees them. A language gives their error kinds apart, by the fault's
reason ({name}`FVM.Concurrency.PoolKinds`, read by {name}`FVM.Concurrency.Fault.kind`): its
definition may make a bad join a defined error, or say what a thread's end does to the threads
waiting at a barrier ({ref "pool-layer-barriers"}[Barriers]).

FVM's default kinds call every join fault {name FVM.Memory.ErrKind.ub}`ub`. A bad join is undefined
behaviour in the languages the pool serves, or an error some of them define, so calling it undefined
reports it in either case. Every barrier fault is {name FVM.Memory.ErrKind.ub}`ub` by default too,
except a breach of a barrier's _exit order_, which asks that its members' drops come after all their
arrivals: that one is {name FVM.Memory.ErrKind.unsupported}`unsupported`
({ref "pool-layer-the-barrier-object"}[The barrier object] says why). A fault at a rendezvous is a
barrier fault too, its kind given by its reason as for a barrier
({ref "pool-layer-the-rendezvous-object"}[The rendezvous object]).

Undefined behaviour, in this chapter, is a fault of error kind {name FVM.Memory.ErrKind.ub}`ub` and
no other: counting an exit would report every program that exits. The default classifier calls every
error {name FVM.Memory.ErrKind.ub}`ub`, so a program that classifies nothing loses no report of a
thread error. No move reads the error kind: the judgements of
{ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour] read it, and so do the
termination claims, for which, under the default kinds, every join and barrier fault, a breach of
exit order included, is a bad end ({ref "pool-layer-termination-of-pool-runs"}[Termination of pool
runs]).

## Scheduling and the run
%%%
tag := "pool-layer-scheduling-and-the-run"
%%%

Reachability lets any thread move, as proofs need; an interpreter runs one schedule, which makes the
pool a loop. The pool oracle ({name}`FVM.Concurrency.POrc`) holds an oracle for each thread id and
the scheduler's answer for each pool step. At pool step `n`, `k.pick (po.sched n)` picks a thread
that can move: the answer, modulo their number, indexes them in creation order. Any answer is
allowed, so that order, which may differ between interleavings, restricts no run.

The build checks the equation of one pool step, {name}`FVM.Concurrency.poolStep`, for a program `p`,
a pool oracle `po`, a step index `n` and a pool configuration `k`:

```lean
example (p : Prog σ μ ε E C R M) (po : POrc) (n : Nat) (k : Cfg σ μ E C R) :
    poolStep p po (n, k) =
      match k.pick (po.sched n) with
      | none => .ret [] (.inr (.ok (), k))
      | some i =>
        match move p po k i with
        | none => .ret [] (.inr (.ok (), k))
        | some x => onMove n i <$> x :=
  rfl
```

Notice how the loop body reads, `.ret []` emitting no event and `.inr` leaving the loop. With no
thread able to move, the pool stops with the end `.ok ()`: every thread has finished, or a deadlock.
Otherwise the move's events are the step's, and the loop goes on, or leaves when no thread can move
after the move, or leaves with the thread's id and its fault, the other threads where they are. The
inner `none` never occurs, since a thread that can move has a move. A pool whose unfinished threads
all wait for good may still have a move, into the fault of a stuck pool
({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]).

The run ({name}`FVM.Concurrency.run`) is the loop of pool steps from step `0`. The build checks its
definition, and its unfolding into a pool step followed by the loop continuation, which goes round
on `.inl` and leaves on `.inr`:

```lean
example (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) :
    run p po k = iter (poolStep p po) (0, k) := rfl

example (p : Prog σ μ ε E C R M) (po : POrc) (n : Nat) (k : Cfg σ μ E C R) :
    iter (poolStep p po) (n, k) = (poolStep p po (n, k) >>= kont (iter (poolStep p po))) :=
  run_unfold p po n k
```

Notice that the run is a loop over the _trace base_, whose runs carry the events they emit
({ref "bases-the-trace-base-t"}[The trace base]): every law of the loop operator applies to it, and
a run that never halts keeps the stream of every event it emitted.

In the example, the scheduler's answers `0`, `1`, `0` give this run:

:::table +header
*
  * pool step
  * thread
  * its step
  * the run log gains
*
  * `0`
  * `root`
  * spawns `c`
  * `root`: spawn `c`
*
  * `1`
  * `c`
  * reads `0` from the initial value, and finishes
  * `c`: read `x` = `0`, from the initial value
*
  * `2`
  * `root`
  * writes `1` to `x`, and finishes
  * `root`: write `x` `1`
:::

At step `1`, the answer `1` picks `c`, the second of the two threads that can move.

The run and reachability agree, in both directions ({ref "pool-layer-how-the-parts-fit"}[How the
parts fit]).

## Running in place
%%%
tag := "pool-layer-running-in-place"
%%%

The pool's executable run, {name}`FVM.Concurrency.runExec`, copies the shared memory at the first
write of every step. Compiled code updates a value in place,
on the value itself, only when it holds the only reference to it, and otherwise copies it first
({ref "building-a-language-running-fast"}[Running fast]). A memory held in one array is then copied
whole at every step that writes it, so a run of `n` writes into a memory that grows with them takes
time quadratic in `n`, where in place it takes linear time.

*Who holds the memory.* While a thread's step runs, three parts of the executable run still refer
to the memory:

- the pool step keeps the pool configuration across the move, to stop with it if the picked thread
  has no move;
- the move runs the step while the configuration still holds the memory and the thread's language
  state, and reads the memory from before the step once the step has run, since the hook `ext`
  computes the step's memory events from the memory before and after it
  ({ref "pool-layer-memory-events-in-the-run"}[Memory events in the run]);
- each thread's entry keeps the language state that its last step ended in, memory component
  included, so after a step the memory sits in the configuration's own field and in the moving
  thread's entry.

The first two are the run's order of work and can change. The third is part of the configuration
itself. After a step, the run's configuration holds the memory in its own field and in the moving
thread's entry, and any configuration equal to it holds the same values. So a run whose
configurations equal the executable run's still holds the memory in that entry when another
thread's step writes it, and that write copies it.

*Hollow entries.* So the run in place, {name}`FVM.Concurrency.runExecIn`, keeps configurations
that differ from the run's in one way: every thread's entry is _hollow_
({name}`FVM.Concurrency.Cfg.hollow`), its language state's memory component replaced by a
placeholder, a fixed memory that the language passes, such as its empty memory. The pool never
reads that component, since a thread's step runs on its language state with the shared memory put
in its place ({name FVM.Concurrency.Cfg.stateOf}`Cfg.stateOf`); a hollow configuration therefore
offers the scheduler the same threads ({name}`FVM.Concurrency.Cfg.readyList_hollow`), each with the
same step. A move in place takes the configuration apart at the moving thread's entry, runs the
step on the memory and the thread's language state so taken out, and builds the new configuration
from the parts, the new entry and a spawned child's hollow; a thread that does not step moves as
{name FVM.Concurrency.move}`move` does. The pool step in place takes the configuration back from
the move in place when the picked thread has no move, instead of keeping it across the move.

*A summary for the memory events.* The hook `ext` still needs something of the memory from before
the step. The run in place takes two functions from the language instead: a summary `π` of the
memory, computed before the step and keeping no part of it, and `after`, which gives the step's
memory events from the summary and the memory after the step. Together they must be the hook:
`p.ext m m' = after (π m) m'`. A program with no memory events takes a constant summary; one whose
events are the accesses that a step appends to a log in the memory takes the log's length. A
summary that keeps any part of the memory, such as the memory itself, `π := id`, holds it across
the step, which then copies it at its first write, as the executable run's does. The
summary is a value apart from the hook because a hook written in stages, `fun m => fun m' => …`, is
one function of two arguments to Lean's compiler: the run could not apply it to the memory before
the step and then let go of that memory.

With that agreement, the run in place is the executable run, its configurations hollowed
({name}`FVM.Concurrency.runExecIn_eq`): the same events and the same end. A run in place that
finishes within its fuel, the number of pool steps it may take, is therefore the pool's run, its end
configuration hollowed ({name}`FVM.Concurrency.runExecIn_done`): every theorem about the run holds
of its events and its outcome, and of the configuration that its end hollows. That it updates in
place is no theorem, since compiled code is not part of the logic; the tests check it as Lean's
interpreter runs threads that store into an array memory, every store in place in the run in place,
and none in the executable run.

*What it serves.* What a language observes of a run is the same through the run in place, but for
the memory components of the entries' language states, which the pool never reads. The run in
place ends as the executable run does, with the same events and outcome, or out of fuel at the same
step, and a finished run in place is reachable, at the configuration its end hollows
({name}`FVM.Concurrency.runExecIn_sound`). Filling the entries of a configuration, each with the
state the pool gives its thread, the shared memory in its memory component
({name}`FVM.Concurrency.Cfg.fill`), makes the ends of the two runs equal. So an observation of a
run's end is the same of both runs when filling any end leaves it unchanged: when it reads the
threads' states as the pool gives them, or reads no memory component of theirs
({name}`FVM.Concurrency.runExecIn_serves`). Such are:

- the events and anything built from them, such as a graph of the run, and the outcome;
- the shared memory, and each thread's history and status;
- the oracle counters from which a replay records the answers a thread read, which a replay asks
  to lie outside the memory component ({name}`FVM.Concurrency.Cfg.get_map_st_hollow`).

Only a reader of the memory component of an entry's language state, as the entry holds it, sees
the placeholder; in the executable run, that component holds a memory of the past, the one the
thread's last step ended in, which the pool never reads. So a language reads a thread's state at a
run's end through {name FVM.Concurrency.Cfg.stateOf}`Cfg.stateOf`.

*The other runs.* The letter-first run ({ref "pool-layer-letter-first"}[Letter-first]) copies the
same way when compiled: its step keeps its state, which holds the configuration, across the move,
to build the next state from it. Its executable run,
{name}`FVM.Concurrency.LetterFirst.runExec`, steps it in the trace layer's fuelled loop
({ref "trace-layer-an-executable-driver"}[An executable driver]), whose observer folds a summary of
each state taken before its step. An interpreter runs
{name}`FVM.Concurrency.LetterFirst.runExecIn` instead, which keeps its states hollow. With the
same agreement on the memory events, and for an observer that reads a state as its hollow form
does, it is the executable letter-first run with its states hollowed
({name}`FVM.Concurrency.LetterFirst.runExecIn_eq`). It updates the memory in place only when
neither the summary `π` nor the observer's summary keeps any part of the memory, as for the run
loop ({ref "building-a-language-running-fast"}[Running fast]): under `π := id`, or an observer that
returns the memory, each step copies it. Its first fault keeps the configuration that the fault's
move left, which shares the memory and every thread's entry with the state's own: the first step
after it that writes the memory copies it once, and each thread's first step after it can copy its
language state likewise, when it updates that state in place; the tests count only the memory's
copies. The pool's run as a fixpoint,
{name FVM.Concurrency.run}`run`, and its bounded iteration, {name FVM.Concurrency.runN}`runN`,
also copy, but they are the logic's runs, which the tests evaluate on small pools. A search over
every interleaving, such as the tests' `explore`, keeps each configuration for the moves it tries
next from it, so its moves copy by design.

## A pool of one thread
%%%
tag := "pool-layer-a-pool-of-one-thread"
%%%

A sequential loop is a pool of one thread ({name}`FVM.Concurrency.Prog.ofSeq`): its step makes no
pool request, `.inl c` going on and `.inr r` finishing. The pool runs as the loop, at the thread's
oracle, event for event, each event tagged with the root's id, to the same end: the same result or
error in the same language state, or the same divergence ({name}`FVM.Concurrency.run_single`). So
the results of the core's layers carry over.

## A frame semantics as a pool program
%%%
tag := "pool-layer-a-frame-semantics-as-a-pool-program"
%%%

A language whose activations are a frame semantics
({ref "machine-layer-frames-and-primitives"}[Frames and primitives]) runs each thread on the machine
of the machine layer ({ref "machine-layer-the-machine"}[The machine]), whose step runs at most one
primitive, so that threads interleave between primitives. A _thread semantics_
({name}`FVM.Concurrency.ThreadSem`) makes that machine a pool program: a thread's step at a machine
state runs one machine step, unless the language intercepts the state. A machine step never ends in
a pool request, so the language intercepts the states that call the functions the pool implements,
such as a spawn or a join, and its own step there makes the request.
{name}`FVM.Concurrency.ThreadSem.ofFrame` builds a thread semantics from the frame semantics, the
interception and the step there; a language may also add controls of its own, and bookkeeping before
each step and around each machine step.

A _plain thread semantics_ adds no bookkeeping before a step or around a machine step, and finishes
the thread when its machine returns, as {name FVM.Concurrency.ThreadSem.ofFrame}`ofFrame`'s does. In
it, a program that intercepts no state, and whose pool adds no memory event, runs in a pool of one
thread as its machine, event for event, to the same end. Started from a call on the empty stack, it
runs as the big-step call ({name}`FVM.Concurrency.ThreadSem.run_call`), which the machine layer
proves equal to the machine ({ref "machine-layer-why-the-machine-equals-the-big-step"}[Why the
machine equals the big step]).

## Fairness
%%%
tag := "pool-layer-fairness"
%%%

Fairness is a parameter of the theorems that need it, not part of the pool, which runs at any
scheduler, an interpreter's unfair ones included. A thread is _enabled_ at a step when it can move
then. A _fairness criterion_ selects, at each step, the threads to treat fairly, so that weaker
promises, such as fairness to the threads scheduled at least once, share one definition:

- weak fairness ({name}`FVM.Concurrency.WeakFair`) schedules infinitely often a thread that is
  enabled and selected at every step from some step on;
- strong fairness ({name}`FVM.Concurrency.StrongFair`) schedules infinitely often a thread that is
  enabled and selected infinitely often.

Fairness is _machine-closed_ when every finite prefix of an _admissible_ schedule, one that a given
predicate on schedules allows, extends to an admissible fair one. Then a property that a finite
prefix decides, such as a fault, holds at some admissible schedule exactly when it holds at some
fair one ({name}`FVM.Concurrency.safety_indep`): safety does not depend on fairness.

A run that never ends is read against a _progress predicate_ on pool steps, by default "the step
emits an event". A thread is _stalled_ when it is scheduled infinitely often and, from some step on,
none of its steps makes progress. Every infinite run over finitely many threads that makes no
progress from some step on has a stalled thread
({name}`FVM.Concurrency.IsRun.exists_threadStalled`), so endless pool steps without progress are
blamed on a thread.

## Termination of pool runs
%%%
tag := "pool-layer-termination-of-pool-runs"
%%%

A language claims that a program ends: its run halts, and not with an outcome the language counts
as bad. The effects layer states that claim for the machine, so for a program with one thread
({ref "effects-layer-proving-termination"}[Proving termination]). A program with threads runs on
the pool, whose run also depends on the scheduler. The pool step takes a step index and a
configuration, and either goes on to the next ones or ends the run. The trace layer reads such a
step function as an _event step_, a step that always returns ({name}`FVM.toTStep`): a pool step
that never returns, because a thread's step diverges inside it, is read as a step that emits
nothing and stays where it is. The trace layer's termination of a step sequence
({ref "trace-layer-terminating-step-sequences"}[Terminating step sequences]) then applies
unchanged. The run _terminates at a pool oracle_ ({name}`FVM.Concurrency.PoolTerminatesAt`) when
that step sequence halts from step `0`, with an end that a predicate `bad` does not pick:

```lean
example (p : Prog σ μ ε E C R M) (po : POrc) (bad : Out σ μ ε E C R → Prop)
    (k : Cfg σ μ E C R) :
    PoolTerminatesAt p po bad k = (toTStep (poolStep p po)).Terminates bad (0, k) :=
  rfl
```

The claim a language makes is termination at every pool oracle
({name}`FVM.Concurrency.PoolTerminates`): at every scheduler, and whichever way each thread's own
choices go, just as the effects layer's claim for the machine holds at every oracle.

*Which ends are bad.* A run ends in one of two ways: no thread can move, and the pool stops; or a
move faults, by a thread's own error or by a join or barrier operation that fails
({ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]). A deadlock is therefore a
stop, a halt and not a divergence, and `bad` decides whether it is acceptable. The usual choice,
{name}`FVM.Concurrency.Out.Bad`, built from a predicate on the language's errors and from the
program's error kinds of the pool's own faults, counts as bad:
- a fault by a thread error that this predicate picks;
- a join or barrier fault whose error kind a termination claim does not allow, every kind but
  {name FVM.Memory.ErrKind.trap}`trap` ({name}`FVM.Memory.ErrKind.allowedTerm`);
- a stop at which some thread has not finished, whether in a deadlock or blocked after the others
  have finished.

The language's kinds decide the pool's faults, as its predicate decides its thread errors. Under
FVM's default kinds, every join and barrier fault is bad
({name}`FVM.Concurrency.Out.bad_default_iff`); a language whose definition makes a bad join or a
barrier fault a defined end gives that fault the kind {name FVM.Memory.ErrKind.trap}`trap`, and a
run that ends there terminates.

*Judging thread errors by their kinds.* The usual bad ends judge the pool's faults by their kinds
but a thread error by a predicate apart, so a termination claim and a claim of no undefined
behaviour may classify one error differently. The _bad ends by kind_
({name}`FVM.Concurrency.Out.BadByKind`) judge every fault by its kind, read from the program alone:
a fault is bad when its error kind, under the program's error classifier for a thread error and
its kinds of the pool's own faults for a join or barrier fault, is one that a termination claim
does not allow; a stop is judged as above. A termination claim then reads each error's kind where a
claim of no undefined behaviour reads it ({ref "pool-layer-errors-and-their-kinds"}[Errors and
their kinds]): an exit that the classifier calls {name FVM.Memory.ErrKind.trap}`trap` ends a run
that terminates, and an error it calls {name FVM.Memory.ErrKind.ub}`ub` a run that does not. They
are the usual bad ends at the predicate that picks the errors whose kind is not
{name FVM.Memory.ErrKind.trap}`trap` ({name}`FVM.Concurrency.Out.badByKind_iff`); under the default
classifier, which calls every error {name FVM.Memory.ErrKind.ub}`ub`, every thread error is bad
({name}`FVM.Concurrency.Out.badByKind_iff_of_ne_trap`). The usual form stays for a claim that
judges thread errors by a predicate of its own.

The run does not end with the main thread: when that thread finishes, the others go on moving, and
the run stops only when no thread can move or a move faults. A language whose process ends when its
main thread ends makes that end a fault: the main thread's last step raises an error of the
language's own, an exit, which the predicate on its errors does not pick, or which its classifier
calls {name FVM.Memory.ErrKind.trap}`trap` for the bad ends by kind. That move ends the run,
whatever the other threads are doing, with an end that is not bad. Beside a thread that never stops
moving, termination at every pool oracle still fails, since a scheduler can pick that thread forever
and never let the main thread exit; the fair claim (*Fair termination*, further on) can still hold
under the criterion that selects every thread, and the tests prove it for a main thread that exits
at once beside a thread that spins forever.

*Spin waits and blocking waits.* Take a program of two threads: the main thread sets a flag, and
a second thread re-reads it at every step until it is set. The scheduler that always picks the
second thread never lets the main thread run; this infinite run refutes termination at every pool
oracle. The same program with a blocking wait (a condition wait, {ref "pool-layer-waits"}[Waits])
terminates at every pool oracle: a thread blocked on a condition that is false cannot move, so
once its load has read zero, no scheduler picks it again until the main thread has set the flag. A
language that wants its spin waits to count as ending runs them as blocking waits, or makes the
fair claim below, which the fair measure rule proves.

*Proving it: every interleaving ends.* Termination at every scheduler follows from a property
defined inductively, which reads no scheduler at all: _every interleaving ends_
({name}`FVM.Concurrency.AllEnd`). It holds of a configuration when a stop there is not bad, and
every thread that can move there moves without diverging, into a fault that is not bad or into a
configuration of which it holds. Being inductive, it rules out an interleaving that goes on
forever. It reads the pool oracle only through the threads' own oracles, so it gives termination
at every scheduler for those oracles, and holding for every choice of them, termination at every
pool oracle. Two ways prove it. The measure rule ({name}`FVM.Concurrency.allEnd_of_measure`) takes
an invariant kept by every move from it that ends without a fault, a measure on the whole
configuration that each such move decreases in a well-founded order, such as the sum of the
threads' own measures, and the premises that no move diverges and that no fault or stop is bad.
The check ({name}`FVM.Concurrency.allEnd?`) explores every move of every thread that can move,
to a depth bound, and fails when it reaches the bound; when it passes, every interleaving ends.

*Refuting it.* One pool oracle suffices: an infinite run of pool steps
({name}`FVM.Concurrency.not_poolTerminates_of_isRun`), a run that ends badly, which running the pool
for a bounded number of steps finds, or a first pool step that diverges
({name}`FVM.Concurrency.not_poolTerminatesAt_of_div`).

*Fair termination.* The fair claim ({name}`FVM.Concurrency.PoolTerminatesFair`) asks for
termination only at the pool oracles whose infinite run of pool steps, if there is one, is weakly
fair under a criterion ({ref "pool-layer-fairness"}[Fairness]). Weak fairness is the weaker
requirement on schedules, so the claim covers every strongly fair schedule too. Termination at
every pool oracle gives the fair claim, and a weakly fair infinite run refutes it. A thread step
that diverges still refutes it: the pool steps stop inside that step, so the oracle has no infinite
run of pool steps to be unfair, and no scheduler can interrupt an atomic step.

*Proving it: the fair measure rule.* A program that does not terminate at every pool oracle, such
as the spin wait, needs a rule that reads fairness: the fair measure rule
({name}`FVM.Concurrency.fairEnd_of_helper_wf`). It takes an invariant and a rank of the whole
configuration in a well-founded order that no move from the invariant raises, the measure rule's
premises on stops, faults and divergences, and, in every configuration of the invariant where a
thread can move, a _helper_: a thread that can move, whose own moves lower the rank, or keep it and
lower a distance of the helper's own, keeping it a helper, while a move of another thread that keeps
the rank keeps it a helper without raising its distance. Then the run terminates at every pool
oracle whose infinite run, if it has one, is weakly fair to every thread. On an infinite run the
rank, which never rises, settles; from then on the helper stays able to move, so a weakly fair
schedule runs it again and again, each time lowering its distance, which nothing raises: no
infinite run is weakly fair. A fall of the rank binds nothing: the next configuration may have
another helper. The rule takes the form of Manna and Pnueli's rule for response under justice
({ref "credits"}[Credits]): ranks in any well-founded order, the helper free to change whenever the
rank falls; their rule gives each helpful assertion its own rank, where this one
chooses the helper in each configuration under one rank, and the distance, which counts the
helper's moves within one rank, can be zero. Its instance at natural-number ranks, a measure that
no move raises, is {name}`FVM.Concurrency.fairEnd_of_helper`. The rule's first step is classical: a run that does not terminate is an infinite run of pool steps
({name}`FVM.Concurrency.exists_isRun_of_not_terminatesAt`). For the spin wait, the helper is the
main thread, whose store lowers the measure, while the spinning thread's move keeps the
configuration as it is. Among threads that spin on a barrier's phase, a pool logic proof gets the
existence of a helper from its levels ({ref "pool-logic-barriers-and-rendezvous-together"}[Barriers
and rendezvous together]); the helpers, the rank and the distance stay the proof's.

*Limits.*
- The fair measure rule reads weak fairness to every thread, and asks the helper to stay able to
  move until it has moved: a thread that can move only now and then, as one that waits for a lock
  that the other threads take and release, is no helper, and a program that needs it scheduled is
  proved by hand. The spin wait of *Spin waits and blocking waits* terminates at every schedule
  weakly fair under the criterion that selects every thread, since such a schedule runs the main
  thread; the tests prove it by the rule, and by hand. Under a criterion that leaves the starved
  thread out, such as the one that selects no thread, its fair termination is refuted. The rule
  is stated for that criterion only. Under the pool's other criteria
  ({ref "pool-layer-fairness"}[Fairness]: the threads already scheduled, the enabled thread of
  least id, the threads whose id is at most that of a thread that has run), which weaker schedulers
  promise, a proof also needs the helper selected by the criterion from some step on, a premise on
  the run that no rule of the library states. Under the first, a thread that spins until a thread
  never scheduled moves is the case left out.
- The pool logic gives no rule for termination. Its invariant
  ({ref "pool-logic-the-pool-invariant"}[The pool invariant]) can serve as the measure rule's
  invariant; its theorems that no join or barrier fault is reached discharge the fault premise for
  those faults, and its safety theorems bound the thread errors.
- The pool has no exit of its own: a process that ends with its main thread ends the run by a thread
  error, so its normal end is a fault in the run's outcome.
- The check proves termination at every pool oracle by evaluation when evaluation never needs an
  oracle's answer, as when the threads' steps read no oracle: it then evaluates with the pool oracle
  left a variable. When a step branches on its oracle's answers, evaluation needs the threads'
  oracles fixed and covers every scheduler at those oracles only; termination at every pool oracle
  then takes the measure rule or a proof by hand.
- The check explores the interleavings as a tree, with no memory of configurations already seen,
  so its cost grows with the number of interleavings.
- The converse, that termination at every scheduler gives every interleaving ending, is not
  proved.

# Runs and their models
%%%
tag := "pool-layer-runs-and-their-models"
%%%

Runs and their models are stated for events of any type: a model of runs needs no pool.

## Events and runs
%%%
tag := "pool-layer-events-and-runs"
%%%

A _run_ ({name}`FVM.Concurrency.Run`) is finite, with the list of its events, or infinite. A _run
log_ is the list of a finite run's events, or of an infinite run's first `n`; the pool keeps it,
outside every thread's state, so no program can overwrite it.

The write that a read takes its value from, and a write's place among the writes to its location
(the reads-from and the coherence order of {ref "graphs-and-models-events-and-graphs"}[Events and
graphs]), ride on the events, not on the log order. Read off the log order, they would exclude
outcomes that some memory models allow, such as the cycle of two threads' writes with which
{ref "graphs-and-models"}[Graphs and models] opens: no log order follows it.

## Models of runs
%%%
tag := "pool-layer-models-of-runs"
%%%

A _model of runs_ ({name}`FVM.Concurrency.RunModel`) is any predicate on runs, finite or infinite. A
run that it accepts is _consistent_.

The models checked event by event are the _past-determined_ ones
({name}`FVM.Concurrency.PastDetermined`): they accept a run exactly when a check accepts each event
against the events before it. They are exactly the _safety properties_ of runs, which accept the
empty run, have their accepted run logs closed under prefixes, and accept an infinite run exactly
when they accept all its prefixes:

```lean
example {E : Type} (Mdl : RunModel E) : PastDetermined Mdl ↔ IsSafety Mdl :=
  pastDetermined_iff
```

In the example, take the model that accepts a run when each read takes its value from the initial
value or from a write in the run. It accepts the run of
{ref "pool-layer-scheduling-and-the-run"}[Scheduling and the run], and also one in which `c` reads
`1` from `root`'s write logged after the read. Notice that the model is not closed under prefixes:
the prefix that ends at that read lacks the write it names.

A model is any predicate because some must see the whole run. Two threads each read a location, then
write the location that the other read, each read taking its value from the other's write: every run
log in program order puts one read before its source write, so a model that accepts them looks past
that read, at the whole run. These are the crossed reads of
{ref "graphs-and-models"}[Graphs and models], which some weak models allow and which recur in
{ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour].

*Where a memory model plugs in.* A memory whose handler answers each read with its cell's content
needs no model of runs: its runs interleave the steps' accesses, as under sequential consistency.
For a weaker model, the memory leaves a read's value and source to the thread's oracle, and a model
of runs keeps the runs whose choices it allows. {ref "pool-graph"}[The graph of a pool run] makes
each graph model of the previous chapter such a model of runs, and the library
{ref "graph-models"}[Weak memory models] gives weak ones.

## Threads in a run log
%%%
tag := "pool-layer-threads-in-a-run-log"
%%%

In a run of several threads, a function `tid` gives each event's thread. The _projection_ of a run
log on a thread ({name}`FVM.Concurrency.projThr`) is that thread's events in log order, and a run
log with the same projections is a _re-interleaving_ ({name}`FVM.Concurrency.SameThreads`). A
re-interleaving moves events, so an event is named by its thread and its index in that thread's
projection, not by its index in the run log.

A _thread-local check_ ({name}`FVM.Concurrency.ThreadCausal`) sees only the past of its event's
thread, so every re-interleaving keeps it, the re-orderings of
{ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings] among them. The library
gives two, which check that the events of a thread name earlier events of that thread, by their
index there, in either of two ways:

-  _dependencies_: the events an event depends on, each an earlier event of its thread;
-  _issue and resolve_: an operation that completes after its request, such as a bulk copy, is
  logged as an issue and a later resolve of its thread, which names an issue not yet resolved; a
  language may instead run such an operation as a thread of its own, through an unordered spawn
  ({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]).

# After undefined behaviour
%%%
tag := "pool-layer-after-undefined-behaviour"
%%%

A model of whole runs needs a rule for what follows a thread's undefined behaviour, since an event
logged after the fault can decide whether the model accepts an event before it.
{ref "ideas-undefined-behaviour"}[Undefined behaviour, from one thread to a pool] places this rule
among the core's readings of undefined behaviour.

A _judgement_ after undefined behaviour says which runs with a fault the model is asked about, and
which events their run logs hold for the faulting move. It _reports_ undefined behaviour for a
model, at given oracles of the threads, when one of these runs, along some interleaving, has a fault
of error kind {name FVM.Memory.ErrKind.ub}`ub` and is consistent. For a fault of thread `a`, the
library has three, ordered by what they report. Three more, of the middle one's form, may filter the
faulting move's events ({ref "pool-layer-runs-with-silenced-threads"}[Runs with silenced threads]),
and so may report what even arbitrary continuation, the most of the three, does not. The three are:

:::table +header
*
  * judgement
  * after `a`'s faulting move
  * executed by
  * reports
*
  * _truncation_
  * the run stops: its log holds nothing more
  * the pool's run
  * the least
*
  * _letter-first_
  * `a` is _silenced_ and the others run the program: the log holds their events
  * the letter-first run
  * between the two
*
  * _arbitrary continuation_
  * `a` goes on in any way and the others run the program: the log holds their events and any
    events of `a`
  * no execution
  * the most
:::

Arbitrary continuation is the meaning, by which undefined behaviour licenses anything; the other two
approximate it. _Letter-first_ is named for the letter of the language's definition, read literally:
the undefined behaviour is the faulting thread's alone, and the others run as the program says. All
three log the faulting move's own events. Truncation and letter-first report only what arbitrary
continuation reports, but may miss some on a model of whole runs, as the crossed reads below show;
{ref "pool-layer-how-the-parts-fit"}[How the parts fit] says when they agree.
{name}`FVM.Concurrency.LetterFirst.run` executes letter-first along one schedule, as the pool's run
executes truncation.

The example shows the three at work. Extend `c`'s program: after its read, `c` makes an operation
whose behaviour is undefined. In the run in which `c` reads `1`, naming `root`'s write, and faults
before `root` writes, the example's model of {ref "pool-layer-models-of-runs"}[Models of runs]
gives:

:::table +header
*
  * judgement
  * after `c`'s fault, the run log holds
  * the model
*
  * truncation
  * nothing
  * rejects: `c`'s read names a missing write
*
  * letter-first
  * `root`: write `x` `1`
  * accepts: undefined behaviour is reported
*
  * arbitrary continuation
  * `root`: write `x` `1`, and any events of `c`
  * accepts it when `c` emits nothing more
:::

They differ on the crossed reads. Thread `u` reads `x`, then writes `1` to `y` if it read `1`;
thread `v` reads `y`, and has undefined behaviour if it read `1`; `x` and `y` start at `0`. At
oracles that draw these values, arbitrary continuation has this run, which the example's model
accepts, so it reports undefined behaviour:

- `v` reads `y` = `1`, naming `u`'s write, and faults;
- `v`, continuing arbitrarily, writes `1` to `x`;
- `u` reads `x` = `1`, naming `v`'s write, and writes `1` to `y`.

Truncation cuts each run at `v`'s fault, and letter-first silences `v` there: in neither does a
thread write `1` to `x`. So no consistent run has `u` read `1`, and none has `v` read `1`: neither
reports anything.

## Truncation and arbitrary continuation
%%%
tag := "pool-layer-truncation-and-arbitrary-continuation"
%%%

The _post-UB rule_ ({name}`FVM.Concurrency.PostUB`), a parameter of reachability under a rule
({name}`FVM.Concurrency.PostUB.Reach`), is {name FVM.Concurrency.PostUB.stop}`.stop` for truncation
or {name FVM.Concurrency.PostUB.arb}`.arb` for arbitrary continuation. Under
{name FVM.Concurrency.PostUB.stop}`.stop`, reachability is that of {ref "pool-layer-the-pool"}[The
pool], which the pool step and the run compute: every theorem about them is about truncation.

Under {name FVM.Concurrency.PostUB.arb}`.arb`, a fault of error kind
{name FVM.Memory.ErrKind.ub}`ub` is taken with its events, and each later move of the faulting
thread ends a step in any way, with any events and language state, or is one that the pool makes for
it, such as a wake-up: it may change any part of the shared memory, and spawn, join or use a
barrier. A fault of another error kind ends the run, as an exit ends every thread: only undefined
behaviour licenses continuing arbitrarily.

Truncation reports ({name}`FVM.Concurrency.PostUB.Reports`) no more, for every model, since a run
that ends in a fault is a run of arbitrary continuation. The two report the same on a model closed
under prefixes, such as every past-determined one:

```lean
example {Mdl : RunModel (Ev E M)} (hM : PrefixClosed fun L => Mdl (.fin L))
    (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) :
    PostUB.Reports (ε := ε) .stop Mdl p po k₀ ↔ PostUB.Reports (ε := ε) .arb Mdl p po k₀ :=
  rules_coincide hM p po k₀
```

Nothing is asked of the program: a consistent run of arbitrary continuation with undefined behaviour
starts with a run that ends at its first fault, which the model accepts.

A model of whole runs need not be closed under prefixes. It may instead be _prefix-reachable_ by a
relation between run logs: each consistent run log is related to one all of whose prefixes are
consistent. The rules then agree when the runs with undefined behaviour are closed under the
relation ({name}`FVM.Concurrency.rules_coincide'`;
{ref "pool-layer-re-orderings-and-replay"}[Re-orderings and replay]).

In the example, moving `root`'s write before `c`'s read gives a log whose every prefix the model
accepts. The crossed reads have none: every log that keeps each thread's order puts a read before
its source write. Every re-ordering of this library keeps each thread's order, so none makes that
model prefix-reachable, and truncation does miss their undefined behaviour.

Arbitrary continuation also justifies replacing undefined behaviour by anything, as a compiler may.
A _replacement_ keeps each step that ends in undefined behaviour up to its error, with the same
events and language state, and then ends it in any way. If arbitrary continuation reports no
undefined behaviour for a model, a replacement adds no consistent finite run to the program's, nor
any undefined behaviour, provided the hook emits nothing on an unchanged memory
({name}`FVM.Concurrency.arb_sound`).

## Runs with silenced threads
%%%
tag := "pool-layer-runs-with-silenced-threads"
%%%

Letter-first, the middle judgement of {ref "pool-layer-after-undefined-behaviour"}[After undefined
behaviour], needs a reachability of its own. A thread whose move ends in a fault of error kind
{name FVM.Memory.ErrKind.ub}`ub` is silenced: it takes no further move, and the other threads go
on; a fault of another error kind ends the run, as an exit does. {name}`FVM.Concurrency.ReachJ` `J`
is reachability with silenced threads. Its parameter, the _judge_ `J`, _admits_, for each faulting
move, the lists of events that the run log may hold in place of the move's events. Its judgement
reports undefined behaviour when such a run with a fault of error kind
{name FVM.Memory.ErrKind.ub}`ub` is consistent.

Letter-first and three more judgements are of this form, each named by its judge, a value of
{name}`FVM.Concurrency.Judge`. Letter-first's admits the events whole. The others filter them by
two predicates on events that the language gives, `keep` and `drop`, whose duties
{ref "pool-layer-the-events-of-a-faulting-move"}[The events of a faulting move] describes.
{name}`FVM.Concurrency.Judge.keep`, which takes `keep` alone, admits the events whole or filtered by
`keep`; {name}`FVM.Concurrency.Judge.ubAlways` admits these lists and, for a move that is undefined
behaviour under every oracle of its thread, the events filtered by `drop`; the judge of that section
admits the events of a fault of error kind {name FVM.Memory.ErrKind.ub}`ub` only filtered. So one
lemma compares them all: a judge that admits more lists, for every faulting move, reports at least
as much ({name}`FVM.Concurrency.ReportsJ.mono`).

## Letter-first
%%%
tag := "pool-layer-letter-first"
%%%

Letter-first ({name}`FVM.Concurrency.LetterFirst.Reports`) is the judgement of the judge
{name}`FVM.Concurrency.Judge.whole`, which admits, for each faulting move, its events whole: the
move counts as it ran, and only its thread stops. It lies between the two rules, as the table of
{ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour] says:

```lean
example (Mdl : RunModel (Ev E M)) (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) :
    (PostUB.Reports (ε := ε) .stop Mdl p po k₀ → LetterFirst.Reports Mdl p po k₀) ∧
      (LetterFirst.Reports (ε := ε) Mdl p po k₀ → PostUB.Reports .arb Mdl p po k₀) :=
  ⟨PostUB.Reports.stop_letterFirst, LetterFirst.Reports.arb⟩
```

Notice the two reasons: a run that ends in a fault is a run with that thread silenced, and a
silenced thread is one that continues with no move. The second reason is a theorem of its own: a run
that letter-first judges is a run of arbitrary continuation in which every silenced thread continues
with no move ({name}`FVM.Concurrency.LetterFirst.Reach.arb`). The converse, that letter-first judges
every run of arbitrary continuation with no arbitrary move, is the intended reading; no theorem
proves it. On a model closed under prefixes, the three agree.

## The events of a faulting move
%%%
tag := "pool-layer-the-events-of-a-faulting-move"
%%%

A faulting move's events can make a model reject a run that the language's definition has. Thread
`a`'s step makes one operation that writes `1` to `x` and then fails its bound check; the definition
says that the failing operation does not execute, so `x` keeps `0`. Thread `b` then reads `0` from
`x`. Under a model in which each read takes the latest write before it in the run log, the logged
write makes the model reject `b`'s read, and so a run that the definition has, with its undefined
behaviour. Arbitrary continuation reads the faulting move as logged: where the definition says that
the failing operation did not execute, the log overstates the move. The judge of this section
silences the faulting thread, as letter-first does, and judges its move by the events that the
language's filters keep.

The judge {name}`FVM.Concurrency.Judge.unexec` admits, for each faulting move of error kind
{name FVM.Memory.ErrKind.ub}`ub`, its events passed through one of two _filters_, predicates that
keep the events they accept. The language defines both filters, and the judge picks one for each
move. Both should remove the failing operation's writes; the names say what each should do with its
reads, and no theorem checks either duty:

-  `drop`, for a move that is undefined behaviour under every oracle of its thread, whatever its
  reads draw: no read needs to stay, and `drop` may remove every access;
-  `keep`, for every other faulting move: `keep` should keep the reads its fault may depend on.

These judgements may report undefined behaviour that arbitrary continuation, which keeps every event
of the faulting move, does not. The language's filters must meet the _approximation rule_ instead,
one half for each direction:

-  *Never less.* A judgement reports no less undefined behaviour than the definition, so that a
  proof of its absence holds of the definition. So a filter removes only events of the operation
  that does not execute: removing a write that executed, which another thread reads, can make a
  model reject a run that the definition has.
- *Nothing invented.* A filter keeps every event that the fault may depend on: without the read
  whose value makes the fault, the judged run is not the definition's, and a report on it could be
  undefined behaviour that the definition lacks.

## Readings and the exact verdict
%%%
tag := "pool-layer-readings-and-the-exact-verdict"
%%%

A language's definition may leave open what an operation whose behaviour is undefined still did: it
may not say whether the writes that the operation made before its check failed stay in the run, nor
whether an operation that is undefined behaviour whatever its oracle executed at all, its reads
included. Letter-first and the judge {name FVM.Concurrency.Judge.unexec}`Judge.unexec` answer both
questions, in opposite ways: the first keeps the writes and the reads, the second drops both. Under
such a definition neither need agree with it, and each may report undefined behaviour that the other
misses, as the example below shows.

A _reading_ ({name}`FVM.Concurrency.Reading`) is one answer to both questions: whether a faulting
move's writes stay, and whether the accesses of a move that is undefined behaviour under every
oracle of its thread stay. Its judge, {name}`FVM.Concurrency.Judge.reading`, is
{name FVM.Concurrency.Judge.unexec}`Judge.unexec` with two filters that the reading picks, each
either none, which leaves the events whole, or one of the language's two: the filter `keep`, which
should remove a faulting operation's writes, and the filter `drop`, which may remove all its
accesses ({ref "pool-layer-the-events-of-a-faulting-move"}[The events of a faulting move]). For a
fault of undefined behaviour, the four readings judge a move's events as follows; a fault of
another error kind keeps its events whole under every reading.

:::table +header
*
  * writes stay
  * accesses stay
  * a move undefined behaviour under every oracle
  * another faulting move
  * the reading's judge is
*
  * yes
  * yes
  * whole
  * whole
  * letter-first's
*
  * no
  * yes
  * filtered by `keep`
  * filtered by `keep`
  * of its own
*
  * yes
  * no
  * filtered by `drop`
  * whole
  * of its own
*
  * no
  * no
  * filtered by `drop`
  * filtered by `keep`
  * {name FVM.Concurrency.Judge.unexec}`Judge.unexec`'s
:::

A move that is undefined behaviour under every oracle cannot keep its writes and drop its other
accesses: a reading that drops its accesses filters it by `drop`, whatever it says of the writes.

A reading gives the same two answers for every faulting move of every run. That is the assumption
of what follows: a definition that does not state its answer still has one, the same for every
faulting operation. A definition that lets each failing operation go either way also has the runs
that mix readings, and for it the judge that chooses per move, below, is the one to use.

The _exact verdict_ on a program takes every reading into account, each at oracles of its own, since
the readings answer what the definition leaves open, not which values the threads' choices take.
Exactly one of three holds:

- _undefined behaviour_: every reading reports it ({name}`FVM.Concurrency.ReportsEvery`);
- _no claim_: some reading reports it and another does not, so the readings _differ_
  ({name}`FVM.Concurrency.ReadingsDiffer`) and the definition leaves the behaviour open;
- _no undefined behaviour_: no reading reports it.

Letter-first's reading is one of the four, so a verdict of undefined behaviour is one that
letter-first reports, at some oracle ({name}`FVM.Concurrency.ReportsEvery.letterFirst`), and so one
that arbitrary continuation reports too. The converse is not claimed: a verdict of no undefined
behaviour says nothing of arbitrary continuation, which is not a judgement of this form.

The tests (`FVM.Tests.Concurrency.Pool.Readings`) show why the verdict needs three values. Their
program has one thread, whose step writes and then has undefined behaviour whatever its oracle, and
both filters remove memory events, so every reading but letter-first's drops the write. Two models
isolate the write: one rejects every run log with a memory event, as a model rejects a write that
makes another thread's read race; the other accepts only run logs with one. Under the first,
letter-first reports nothing and {name FVM.Concurrency.Judge.unexec}`Judge.unexec` reports the
undefined behaviour; under the second, the other way round. So neither judge reports at least what
the other reports, and under both models the verdict is no claim.

A proof that a program has no undefined behaviour need not go through the readings one by one. The
_judge that chooses per move_, {name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways`, admits, for
each faulting move apart and whatever its error kind, its events whole, filtered by `keep`, or, for
a move that is undefined behaviour under every oracle, filtered by `drop`. Each reading's choices
are among these, so it reports at least what each reading reports
({name}`FVM.Concurrency.ReportsJ.ubAlways_of_reading`). It admits that much because it admits all
that the other judges of this chapter admit, letter-first's and every reading's included, so that
one proof about it gives each of their claims of no undefined behaviour. A proof that it reports
nothing, at any oracle, proves that no reading reports anything: the exact verdict is no undefined
behaviour ({name}`FVM.Concurrency.not_reportsEvery_of_not_ubAlways`). The first part of the safety
judgement of {ref "bindings"}[Bindings], on undefined behaviour, is the judgement of this judge,
with the binding's filters.

At an oracle, it reports what no reading reports there only through runs of two kinds, by an
argument from the judges' definitions rather than a theorem. One mixes readings, judging its
faulting moves as no single reading would. The other ends in a fault of another error kind whose
events it filters, which every reading keeps whole: such a fault's filtered events can let the
model accept the run, and with it another thread's undefined behaviour.

The readings agree when no move of the program that faults, from any configuration and at any
oracle, logs an event that the filters remove ({name}`FVM.Concurrency.FaultsFixed`). Every reading
is then letter-first, and so is the judgement of
{name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways`, so the readings never differ
({name}`FVM.Concurrency.reportsEvery_of_fixed`).

One run can settle the verdict, with no condition on the program's faulting moves elsewhere. Take a
run with no fault before its last move, which faults with undefined behaviour and logs nothing that
the filters remove. The readings differ only on faulting moves, and on this one every filter leaves
the events whole, so every reading judges the run alike: when the model accepts its log, the exact
verdict is undefined behaviour. So when the pool's run ends at such a fault, with a log the model
accepts, it has found undefined behaviour under every reading
({name}`FVM.Concurrency.reportsEvery_of_runN_step`).

## Each thread's facts along every judged run
%%%
tag := "pool-layer-each-threads-facts-along-every-judged-run"
%%%

A proof that a concurrent program has no undefined behaviour often has two phases. The first
states what each thread does with every value its reads may return: which accesses it makes, in
which order, and what it writes given what it read, with no other thread in the statement. The
second reasons about the whole run with those facts, in a graph model. The first phase speaks of
every run log that a judgement with silenced threads examines ({name}`FVM.Concurrency.RunJ`), so it
must hold of logs that stop anywhere: inside a loop that need not end, such as a spin loop waiting
for another thread, and after a silenced thread's faulting move, judged by the events its judge
admits.

Such a fact is an _automaton with data_ ({name}`FVM.Concurrency.ThreadAuto`) that reads one
thread's events: a step relation that reads one event, and for each thread id the states its
reading may start in. A state holds data, such as the values the thread has read, so a read's value
stays free while a later write can be required to depend on it. The automaton _accepts_ a list of
events when some sequence of steps from a start reads it, and acceptance is closed under prefixes
({name}`FVM.Concurrency.ThreadAuto.Accepts.of_prefix`). A thread's events are the log's events
tagged with that thread, untagged and in log order: its projection
({ref "pool-layer-threads-in-a-run-log"}[Threads in a run log]). A few facts about readings hold
for every automaton, and a language uses them to prove its own: a property that every step keeps
holds at the end of a reading ({name}`FVM.Concurrency.ThreadAuto.Reads.inv`); a word whose every
event steps from each state with a property to another is read
({name}`FVM.Concurrency.ThreadAuto.Reads.of_inv`); and a reading splits at each of its events
({name}`FVM.Concurrency.ThreadAuto.Reads.split`). A language whose facts are about labels, which
only some of its events carry, writes its automaton over the labels and reads a thread's events
through the partial map to labels, an event without one read in place
({name}`FVM.Concurrency.ThreadAuto.comap`, {name}`FVM.Concurrency.ThreadAuto.reads_comap`).

The proof goes one move at a time. The language gives an invariant `Inv i th q`, which places
thread `i`'s entry `th` at an automaton state `q`, and a predicate `Ends i f q`, which places a
fault `f` there. It proves that the moves follow them ({name}`FVM.Concurrency.ThreadAuto.Follows`):

- a move without a fault, from an entry at `q`, emits events that the automaton reads from `q` to
  some `q'`, and leaves the thread at an entry at `q'`;
- a thread that the move creates starts at an entry placed at one of its starts;
- a faulting move's events, as the judge admits them, are read from `q` to a state at which `Ends`
  holds of the fault.

The invariant reads the thread's own part of its entry ({name}`FVM.Concurrency.Thr.own`): its
language state, status, history and count of creations. Another thread's move never changes that
part; it only marks a thread it joins or detaches. So a move leaves every other thread's reading and
invariant as they were, and the language proves nothing about interleavings. The invariant is given
no shared memory, which every other thread's move may change: a value read is data of the
automaton. The count of creations names the threads that a thread creates
({ref "pool-layer-thread-ids"}[Thread ids]). The judge must judge a faulting move by events of the
faulting thread only ({name}`FVM.Concurrency.Judge.OfThread`), so that a judged move extends its
own thread's events and no other's. A judge that keeps only some of the move's events does
({name}`FVM.Concurrency.Judge.Sub`, {name}`FVM.Concurrency.Judge.Sub.ofThread`), since a move's
events are all its thread's, and every judge of this chapter keeps only some:
letter-first's {name FVM.Concurrency.Judge.whole}`Judge.whole`,
{name FVM.Concurrency.Judge.keep}`Judge.keep`,
{name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways`,
{name FVM.Concurrency.Judge.unexec}`Judge.unexec`, each reading's
{name FVM.Concurrency.Judge.reading}`Judge.reading` and
{name FVM.Concurrency.Judge.fixed}`Judge.fixed`.

The run must start where the invariant holds: each thread of the start configuration has an entry
that the invariant places at one of the thread's starts.

Then every thread's events in every run log with silenced threads are either none or accepted from
one of its starts ({name}`FVM.Concurrency.RunJ.accepts`). Each fault in the run comes after its
thread's events are read to a state at which `Ends` holds of it
({name}`FVM.Concurrency.RunJ.ends_at`). The second result places the faults: a language shows that
a fault happens only at a state whose data the second phase excludes, such as a branch on a value
that the second phase proves defined. The proof is an induction on the run, in which each move's
events extend its own thread's events and no other's. As it goes one move at a time, it covers a
log that stops anywhere, inside a loop that need not end too.

*Example: a spin loop.* Two threads of a toy language. The first stores `5` at cell `1`, then a flag
at cell `0`. The second emits `0`, spins until the flag is set, one load per move and no event,
then loads cell `1` into a register and emits it twice. The automaton's state `(n, v)` counts the
emissions read and keeps the value of the second: it reads `0` first, then binds any value, and
requires the third emission to repeat it. The invariant places each instruction of the two codes at
a state. The run lemma gives that, at every pool oracle, every thread's events in every judged run
log are a prefix of `[0, v, v]` for some `v`: a log that stops while the second thread spins holds
`[0]` for it. Only the stores, the spin and the load can fault, so a thread silenced by a fault has
emitted at most `[0]`. No run from this start faults, as every cell the two codes touch exists; the
library's tests also prove the run lemma's conclusions on a start in which a thread emits `0`, then
stores outside the memory and is silenced, while another thread spawns a child, blocks on its join
and emits the child's result. Notice that `v` stays free: nothing about one thread says what its
load reads, which is the second phase's question.

*Births.* The run lemma reads each thread on its own: a thread that a move creates starts at some
state the invariant places it at, whatever its parent's automaton read. So a fact that counts
threads, such as "the code a thread starts at runs on at most one thread", has no form in one
thread's events, and the thread ids do not give it: an id names the parent and the count of its
creations, not the code the child runs. _Births_ ({name}`FVM.Concurrency.ThreadAuto.Births`) tie a
child's start to its parent: a state may have given a thread a tag, which every later step keeps,
and a start carries a tag. The moves follow the invariant with births
({name}`FVM.Concurrency.ThreadAuto.Births.Follows`) when, in addition, each thread a move creates
starts at a state whose tag the parent's state after the move gives it. Then a run log has one
reading per thread, from one of its starts ({name}`FVM.Concurrency.RunJ.births`). Every thread's
events are read along it, and each fault is placed at its end. Every thread the run creates that
has events was given its start's tag by another thread, whose events hold the child's spawn, at the
end of that thread's reading: a move that creates a thread emits its spawn event, so an automaton
that reads it can record there the tag it gives. A language whose automaton gives each tag at most
once, on one thread only, learns that two threads created by the run, with events, started at the
same tag are one. The proof is the run lemma's induction, with the readings held in one function,
so that the parent's reading and the child's start are the ones the conclusion names.

*Example: one child per tag.* The main thread of the toy language spawns a thread that emits once,
then one that emits twice. The automaton's state holds the thread's tag (the emissions its code
makes, `0` for the main thread), the emissions read, and the children it tagged: a thread of tag `0`
tags its first child `1` and its second `2`, and only a thread of tag `0` spawns. Read one thread at
a time, every child could start at tag `2`. With births, at most one created thread emits twice, in
every judged run log at every pool oracle: its tag is `2`, the thread that gave it the tag has tag
`0`, so it is the main thread, which gives tag `2` once.

# Re-orderings and replay
%%%
tag := "pool-layer-re-orderings-and-replay"
%%%

The rules agree on a model prefix-reachable by a re-ordering when re-ordering a run with undefined
behaviour gives a run again. The example shows the idea: its reads draw their values from the
oracle, so no step depends on the memory, and the log with `root`'s write moved before `c`'s read is
a run again. The part is a leaf of this library: no other part of it builds on it, and on models
closed under prefixes the rules agree without it. Of the libraries built on the pool, Bindings alone
uses it, for its bridge from whole runs to runs in order
({ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]).

## Common-thread re-orderings
%%%
tag := "pool-layer-common-thread-re-orderings"
%%%

A re-interleaving may put a child's event before its spawn, which no run emits. An event is _about_
a thread or an object ({name}`FVM.Concurrency.about`) when that thread emitted it or when it names
it, as a spawn, a join, a detach, a barrier or a rendezvous event does; the fault of a pool stuck at
a strict barrier or rendezvous, and a failed join of reason `pending`, are about every thread and
object ({name}`FVM.Concurrency.PoolEv.global`, {ref "pool-layer-barriers-in-the-pool"}[Barriers in
the pool]). The _common-thread order_ of a run log is the log order of every two events about a
common thread or object, and a _common-thread re-ordering_ ({name}`FVM.Concurrency.SameCommon`) is
a re-interleaving that keeps it. This order is the pool's, not the models' order of
{ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]: a move reads or changes what
its events name, so a common-thread re-ordering keeps an unordered spawn before its child's events,
and a detach in its place among the detached thread's, though neither synchronises. A graph's causal
order is another order: it keeps the first, and of the second only the detach's place before a
failed join or detach that found the thread detached ({ref "graphs-and-models-the-causal-order"}[The
causal order]).

In the run log `root: spawn c · root: e · c: f`, the event `c: f` may move before `root: e`, which
is about no common thread, but not before `root: spawn c`, which is about `c`. In general, two run
logs related so differ by swaps of adjacent events about no common thread
({name}`FVM.Concurrency.SameCommon.swapEq`).

A common-thread re-ordering keeps one order the pool does not need: that of a detach and the
detached thread's own events. A detach of `c` by another thread reads only whether `c` exists and
its two flags, whether it was joined and whether it was detached, and it sets the second. The moves
of `c` read and write every other field of its entry and copy the two flags unchanged, so a detach
of `c` and a move of `c` commute. The pool's state therefore splits each thread into two _facets_
({name}`FVM.Concurrency.Facet`): its own entry, with the barrier or rendezvous object of its id and
the faults it took, and the claim to join or detach it, its existence and its two flags. An event is
about the facets it reads or changes: a spawn, a join and a failed join or detach of `c` by another
thread are about both facets of `c`, a detach of `c` by another thread about its claim only, and the
events of `c` about its own entry, but for a detach of itself, failed or not, which is about its
claim too; and an event about every thread and object is about every facet.

A _facet re-ordering_ ({name}`FVM.Concurrency.SameFacets`) keeps, for every facet, the events about
it in order. Every common-thread re-ordering is one, and on a run log in which no thread detaches
another the two are the same. In the run log `root: spawn c · root: detach c · c: f`, the event
`c: f` may move before the detach in a facet re-ordering, though not in a common-thread one, but not
before the spawn, which is about both facets of `c`. A graph model need not order a detach with the
detached thread's events, so it may accept a run log whose re-ordering in the graph's order keeps
each facet's order but not the common-thread order.

## Systems of local moves
%%%
tag := "pool-layer-systems-of-local-moves"
%%%

The closure is proved once, for any _system of local moves_ ({name}`FVM.Concurrency.MoveSys`):
states, moves of a thread that emit events, and when two states agree on a thread. A move _touches_
its thread and the threads its events are about, and is local when it leaves the other threads as
they were and depends only on those it touches. Two local moves that touch no common thread commute,
up to agreeing states. So a run whose moves emit at most one event each has, for every common-thread
re-ordering of its run log, a run with that run log ({name}`FVM.Concurrency.MoveSys.reorder`); the
bound is needed, since a re-ordering may split a move's events.

Re-ordering whole moves needs no bound. When moves touch named parts of the state, such as threads
or parts of the memory, a _whole-move re-ordering_ keeps, for each part, the order of the moves
touching it, and the runs of a system local in its parts are closed under it
({name}`FVM.Concurrency.BlockSys`). Blind programs, next, give a system of local moves, and keyed
programs one local in threads and the parts of memory they name.

Nothing in the argument needs the parts to be threads. A system whose events are each about some
indices of any kind, a thread's own events about its home index, is local in the same way
({name}`FVM.Concurrency.MoveSysBy`), and its runs are closed under the re-orderings that keep each
index's order. With facets for indices, a move touches its thread's own entry and the facets its
events are about, and the closures below hold under facet re-orderings, which give the common-thread
ones.

## Blind programs
%%%
tag := "pool-layer-blind-programs"
%%%

A pool whose memory answers reads is not closed under common-thread re-orderings: a thread that
emits a value another thread stored cannot emit it before the store. A _blind program_
({name}`FVM.Concurrency.Prog.Blind`) does not read the shared memory: from any two memories, a step
emits the same events and memory events and ends alike up to the memory, and it blocks only on
constant predicates. It may write the memory, and a program whose memory state is trivial is blind.

Four more conditions close the runs, each for a reason; three are on the program:

- each step emits at most one event, as the re-ordering of a system of local moves needs;
-  the hook can emit any list of memory events from any memory, as one that reads a list the memory
  appends to can, so that the proof can split an arbitrary move into moves of one event each;
- a thread's error of another error kind emits no event, so that it stays last in every
  re-ordering.

The pool's own faults of another error kind do emit an event: a join or a barrier fault that the
language does not make undefined behaviour, under the defaults only a breach of a barrier's exit
order. A re-ordering may move that event, which ends its run, before another thread's event, and
give a log that no run has. So the last condition is on the runs: once undefined behaviour has
occurred, no thread that has not faulted takes such a fault
({name}`FVM.Concurrency.NoPoolEndAfterUB`). Under the default kinds it says that no such thread
breaches a barrier's exit order ({name}`FVM.Concurrency.NoUnsupportedBarAfterUB`).

The condition always holds for a language that makes every join and barrier fault undefined
behaviour, since arbitrary continuation then takes that fault as any other
({name}`FVM.Concurrency.NoPoolEndAfterUB.of_kinds_ub`). It also holds for a program whose join
faults are undefined behaviour and that never requests a barrier or a rendezvous operation, from a
start where no thread waits at one ({name}`FVM.Concurrency.NoPoolEndAfterUB.of_noBarReq`): a
barrier fault is the move of a thread waiting at a barrier, and only a faulted thread's arbitrary
moves then block on one, since they change no other thread's status and a thread they
spawn runs the program. For other programs, the condition is a hypothesis to prove.

Then, from a start whose predicate waits are constant and where no thread waits to join itself, the
runs with undefined behaviour are closed under common-thread re-orderings, and the rules agree on
every model prefix-reachable by them ({name}`FVM.Concurrency.rules_coincide_blind`). The same runs
are closed under facet re-orderings ({name}`FVM.Concurrency.reinterleaveClosed_sameFacets`), and
their moves, re-ordered whole keeping each facet's order, are runs with a fault again, with no bound
on the events of a step ({name}`FVM.Concurrency.blockClosedF`,
{name}`FVM.Concurrency.stopBlockClosedF`).

## Keyed re-orderings
%%%
tag := "pool-layer-keyed-re-orderings"
%%%

A program that reads the memory has runs that re-order if each part read keeps its order too. A
_keyed program_ ({name}`FVM.Concurrency.Prog.KeyBlind`) reads the memory at _keys_, each naming a
part, such as the record of an allocated memory block, with its bounds and liveness:

- a step without an error reads and changes only the parts at the keys its events name;
- a failing step may read any part, since a failed check, such as a bound check, emits no event
  naming what it checked;
- a step blocks only on constant predicates.

Take a run that ends at its fault, from a start as for blind programs. Re-order the moves before the
fault, keeping each thread's order and each key's, and replay the fault last, since it may depend on
parts at keys it does not name: the result is again a run that ends at that fault
({name}`FVM.Concurrency.keyClosed`).

The closure moves a report between models: if a second model accepts such a re-ordering of each log
that the first accepts, a report by truncation under the first is one under the second
({name}`FVM.Concurrency.PostUB.Reports.of_keyBlocks`), as from a model of whole runs to one that
reads a run in order. It gives no agreement with arbitrary continuation, whose moves may change
parts at keys their events do not name. Keeping each facet's order instead of each thread's is
enough ({name}`FVM.Concurrency.keyClosedF`), and so it is with re-labelled oracles, next.

## Re-labelled oracles
%%%
tag := "pool-layer-re-labelled-oracles"
%%%

A step may draw a choice from beyond the keys its events name, such as a read's value from the run's
latest write: after a re-ordering, the same oracle may draw another value. The re-ordered run is
still a run at _re-labelled oracles_, each move at an oracle of its own, from a start whose waits
are as for blind programs and whose controls a predicate admits, when the steps from the admitted
controls end at such controls and meet three conditions ({name}`FVM.Concurrency.Prog.KeyRelabelOn`,
in full in the {ref "pool-layer-fvmconcurrencypoolkeyed"}[reference]):

- they change and block on the memory as a keyed program's do;
- each outcome of a step without an error can be drawn again, at some oracle, from any memory that
  agrees at the keys its events name;
- each error can be drawn again, at some oracle, from any memory that agrees at every key.

The conditions need not hold at the controls that the predicate leaves out, which the runs never
reach, such as those of a wait on a predicate that varies. When the language shows that the moves'
oracles combine into one pool oracle ({name}`FVM.Concurrency.Prog.Assembles`), as for threads that
read their oracles at counters of their own
({ref "pool-layer-oracles-read-at-a-threads-own-counters"}[Oracles read at a thread's own
counters]), a report by truncation moves between models as for keyed programs, at that pool oracle.

## Oracles read at a thread's own counters
%%%
tag := "pool-layer-oracles-read-at-a-threads-own-counters"
%%%

A thread that reads its oracle at counters in its own language state, outside the memory, which no
step moves back, reads each index of its oracle in at most one step of a run
({name}`FVM.Concurrency.Prog.TickLocal`). The oracles of the moves of a re-ordered run then splice
into one pool oracle: at the indices less than a thread's counters, the oracle its earlier moves
read, and from them on, the one its next move reads ({name}`FVM.Concurrency.POrc.splice`). Such a
program assembles, which is the obligation that re-labelled oracles leave to the language.

## Replaying a run
%%%
tag := "pool-layer-replaying-a-run"
%%%

The same condition makes a run repeatable. {name}`FVM.Concurrency.POrc.record` keeps, for each
thread, the answers its oracle gave at the indices less than the counters it ends with. For a
program whose threads read their oracles at counters of their own, a run without a fault is a run at
the pool oracle of these answers, with any answers for the scheduler
({name}`FVM.Concurrency.Reach.replay`): reachability lets any thread move, so it reads no answer
of the scheduler, and the run driven by the scheduler reads them by pool step. A differential test
can so record the answers each thread read, and run the pool again at them, with the answers the
run's scheduler gave as a list, since other answers can pick other threads. Compiled code reads
that list through an array ({name}`FVM.Concurrency.POrc.ofList_eq_ofListArray`), as it reads the
lists of {name FVM.Orc.ofList}`Orc.ofList` ({ref "effects-layer-replaying-a-run"}[Replaying a run]).

A run hands each step of a thread that thread's oracle ({name}`FVM.Concurrency.move`), so a
replay's speed depends on how the pool oracle gives it.
{name FVM.Concurrency.POrc.ofList}`POrc.ofList` takes the recorded answers as a function of the
thread id, and compiled code builds a thread's oracle from them each time a run takes it: it
computes the thread's recorded lists, which for a replay means reading the recorded run's oracle
again at each index less than the thread's counters, and turns them into arrays. Each step then pays
time linear in its thread's recorded answers, and more when that oracle is costly to read, so that a
thread whose steps read a few answers each replays in time quadratic in its answers. A `@[csimp]`
lemma cannot build those oracles in advance: its replacement takes the arguments of
{name FVM.Concurrency.POrc.ofList}`POrc.ofList`, which do not include the ids of the threads whose
oracles a run takes.

{name}`FVM.Concurrency.POrc.ofListOnce` takes the ids as a list besides: it builds the listed
threads' oracles once, when the pool oracle is built, and finds one by a lookup among the ids each
time a run takes it. A listed thread's oracle is the one
{name FVM.Concurrency.POrc.ofList}`POrc.ofList` builds from its lists, and a thread not listed gets
its oracle built each time, as through {name FVM.Concurrency.POrc.ofList}`POrc.ofList`: the two
are equal whatever the list, and a list that misses a thread costs only time. The replay of a
configuration's recorded answers, {name}`FVM.Concurrency.POrc.replay`, is
{name FVM.Concurrency.POrc.ofList}`POrc.ofList` of them, at which
{name FVM.Concurrency.Reach.replay}`Reach.replay` replays a run that ends at the configuration.
The configuration lists its threads, which are all the run's threads, so compiled code builds the
replay as {name FVM.Concurrency.POrc.ofListOnce}`POrc.ofListOnce` at their ids
({name}`FVM.Concurrency.POrc.replayOnce`, installed by the `@[csimp]` lemma
{name}`FVM.Concurrency.POrc.replay_eq_once`). The replay theorems are stated at
{name FVM.Concurrency.POrc.ofList}`POrc.ofList` of the recorded answers, and again at
{name FVM.Concurrency.POrc.replay}`POrc.replay`, the form that code running a replay calls
({name}`FVM.Concurrency.Reach.at_replay`). A pool oracle that a language builds with
{name FVM.Concurrency.POrc.ofListOnce}`POrc.ofListOnce` is rewritten to
{name FVM.Concurrency.POrc.ofList}`POrc.ofList`, where the theorems apply, by
{name}`FVM.Concurrency.POrc.ofList_eq_ofListOnce`.

# Barriers
%%%
tag := "pool-layer-barriers"
%%%

A barrier is a pool object, not built from the memory and predicate waits, for two reasons. Only the
pool, which sees every thread's status, can tell a deadlock at a _strict_ barrier, one whose
arrivals in a phase must reach one dynamic instance of it; such a deadlock is undefined behaviour,
unless a thread waits on a predicate ({ref "pool-layer-barriers-in-the-pool"}[Barriers in the
pool]). And a barrier operation is an event about the barrier, which the re-orderings keep in
order.

## The barrier object
%%%
tag := "pool-layer-the-barrier-object"
%%%

A _barrier_ ({name}`FVM.Concurrency.Bar`) counts its members in _phases_, its successive rounds of
waiting: at each phase, each member arrives, unless it has _dropped_ out for good and is _gone_. It
is created with the number of members it expects, but keeps no list of them: it counts each arrival
or drop toward the phase, whoever makes it, even a thread that is not a member, so a language whose
barriers have a fixed membership keeps the other threads from asking. A phase completes, never to
reopen, in a move after which its arrivals and the members gone reach the number expected, or its
arrivals reach a count an arrival names, and its pending count is zero (both further on). The
barrier records arrivals and drops, refuses those that break its rules, and moves on to the next
phase; the waiting is the pool's, which keeps a thread waiting for its phase and lets it leave
once the phase completes ({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]).

One object serves the barriers of every language, so an arrival says how it takes part
({name}`FVM.Concurrency.ArrOpt`). Its defaults, a synchronising arrival that waits for its phase,
names no count and leaves the pending count, give a barrier's usual arrival:

- its kind ({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]): of kind
  {name FVM.Concurrency.DropKind.unsync}`unsync`, it only counts toward the phase, for a language
  whose arrivals may leave the ordering to fences;
- whether its thread waits for the phase, or goes on at once, as a thread that signals a phase it
  does not wait for does. The pool reads this, not the barrier, which records both alike. A thread
  may arrive more than once in a phase only through arrivals that do not wait, and each such
  arrival counts, since the barrier does not check that a thread arrives once per phase;
- a count for its phase, as a barrier instruction that names its own count of threads does;
- the change it makes to the phase's pending count, and whether it is an arrival at all, as the
  section says after its examples of faults.

A named count holds for its phase only, and the arrivals alone meet it: the barrier cannot tell
whether a member gone is among the threads the count stands for. The phase's first arrival that
names one sets it, and the phase completes in that move if its arrivals, that one included, reach
it and its pending count is zero. A later arrival of the phase that names no count takes it, and one
that names another is a fault ({name}`FVM.Concurrency.BarFail.count`). At the next phase, the number
expected holds again. The number a phase waits for, named or expected, is its _count_.

A member gone counts toward the number expected at every phase from the first one it may count in:
the phase it drops in, or the next one if it has already arrived in that phase
({name}`FVM.Concurrency.Bar.late`), which it can only have done without waiting. So a drop adds no
count to a phase its member has arrived in: counting both the arrival and the drop would complete
the phase one member early. A language whose drop must count there too makes one more arrival, one
that does not wait, before the drop. The pool logs a drop at the first phase it may count in
({name}`FVM.Concurrency.Bar.dropPhase`). The barrier records the arrivals of its current phase
and its members gone ({ref "pool-layer-fvmconcurrencybarrierbasic"}[reference]).

A drop carries a kind as an arrival does, as the language's definition says, and both kinds count
alike; the kind changes no state of the barrier. Of kind
{name FVM.Concurrency.DropKind.unsync}`unsync`, a drop only stops the phase waiting for the member.
Of kind {name FVM.Concurrency.DropKind.sync}`sync`, a _synchronising drop_ is an arrival at the
first phase it counts in: it orders its thread's earlier events before what the threads waiting for
that phase do once they leave it, and adds no order at a later phase. A drop after its member's
arrival in the same phase orders less than
its place in the run suggests. Take a member `m` of a barrier at phase `n`:

1. `m` arrives without waiting, and counts in phase `n`;
2. `m` works on;
3. `m` drops: having arrived in phase `n`, it counts from phase `n + 1` on, and the pool logs the
   drop there.

Phase `n` completes on its arrivals, as it would without the drop. Its leaves are ordered after what
`m` did before step 1, when that arrival synchronises, and the barrier orders the work of step 2
before none of them: a synchronising drop orders it before the leaves of phase `n + 1`, when that
phase's count was not named (further on), and never before those of phase `n`.

*A phase whose count an arrival named.* Such a phase completes on its arrivals and its pending
count, not on the members gone, so no drop precedes its leaves. A synchronising drop logged at it
counts first at the next phase whose count was not named, and orders that phase's leaves. A leave
says which drops it follows: it carries `d`, `none` when its phase's count was named, and `some k`
otherwise, where phases `k` to `m - 1`, those before the leave's phase `m`, all had named counts and
phase `k - 1`, if any, did not ({name}`FVM.Concurrency.PoolEv.leave`, and the graph's label
`leave b n d`).

The barrier keeps the completed phases whose count was named ({name}`FVM.Concurrency.Bar.named`,
added by {name}`FVM.Concurrency.Bar.settle`) and works `d` out
({name}`FVM.Concurrency.Bar.dropsFrom`, {name}`FVM.Concurrency.Bar.runStart`). A synchronising
drop logged at phase `n` precedes a leave of phase `m` that carries `some k` exactly when
`k ≤ n ≤ m`, an edge that reads only its two labels
({ref "graphs-and-models-program-order-across-threads"}[Program order across threads]). A barrier
whose arrivals name no count keeps no named phase: a new barrier names none, and every operation but
an arrival that names a count keeps it so ({name}`FVM.Concurrency.Bar.CountFree`). There every leave
of `m` carries `some m`, and a drop precedes exactly the leaves of the phase it is logged at
({name}`FVM.Concurrency.Bar.dropsFrom_of_countFree`). The lemmas of the named phases, and
{name}`FVM.Concurrency.Bar.CountFree`, are provisional: no language uses them yet.

An example: a barrier expects three members. `T1` and `T2` arrive naming the count 2, and `T0`
writes `x` and makes a synchronising drop. Phase 0 completes on the two arrivals, and its leaves
carry `none`, so the drop orders nothing there: the reads of `x` that `T1` and `T2` make after
phase 0 race with the write. If `T1` and `T2` then arrive at phase 1 naming no count, phase 1 counts
`T0` gone, its leaves carry `some 0`, and the drop precedes them: their reads of `x` after phase 1
do not race with the write.

Two flags, fixed when the barrier is created, say what it asks of its members. A strict barrier
asks that the arrivals of a phase carry one _arrival key_ ({name}`FVM.Concurrency.BKey`), unrelated
to the keys of {ref "pool-layer-keyed-re-orderings"}[Keyed re-orderings]: the language's name for
the dynamic instance of the barrier that a thread reached, where and when in the program, such as
the barrier's site, the call stack and the loop iteration counts. A barrier that is not strict
ignores the keys.

A barrier with _exit order_ asks that its members' drops, such as those a language makes at its
threads' ends, come after all their arrivals: no member arrives once another has dropped, nor drops
while the phase has arrivals ({name}`FVM.Concurrency.BarFail.exit`). Its members must all reach
each phase while none is gone. Without exit order, since a member gone counts as arrived, a group
may wait only for its members that are not gone, as a GPU kernel's thread group may (GPU kernel
launches, {ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]). A thread that finishes does not
drop by itself: a language whose groups wait so asks for the drop as each thread's last request. A
language whose barriers are strict usually wants exit order too, since a member gone can no longer
reach the dynamic instance the others wait at; it sets both flags at each creation, with no default
({name}`FVM.Concurrency.BarReq.new`).

A breach of these rules is a fault ({name}`FVM.Concurrency.BarFail`), raised by the first move that
shows it. So is a further arrival or drop by a member gone, whatever the flags. Two arrivals of one
phase with different keys are a _key mismatch_ ({name}`FVM.Concurrency.BarFail.diverge`), caught so
even in a phase that never completes: members that reach a barrier in the two branches of a
conditional have not reached the same barrier.

The error kind of such a fault is the language's, by its reason
({name}`FVM.Concurrency.Prog.poolKinds`). By default each is undefined behaviour but a breach of
exit order, of error kind {name FVM.Memory.ErrKind.unsupported}`unsupported`
({name}`FVM.Concurrency.BarFail.defaultKind`):
the semantics makes no claim about the run from there. A group asks for exit order when its members
must all reach each phase while none has ended, and that is where a language's definition may leave
unclear what a member's end does to the members waiting, or say it in two clauses that disagree.
Calling the breach undefined behaviour would then claim more than the definition says; a language
whose definition is clear there gives the kind it says. Whether a member's end, a pool stuck at a
strict barrier or rendezvous, or a key mismatch is a fault at all, it chooses by the flags it sets
at each creation.

The build checks the examples that follow, where `Bar.mk' b n s eo` is a barrier of id `b` for `n`
members, strict when `s`, with exit order when `eo`; `o.arrive i a`
records thread `i`'s arrival `a`, with its key and the count it names (by default none), and
`o.drop i` its drop, or fails; in `a`, `tx` is its change to the pending count and
`arrives := false` makes it an operation that is no arrival; and `·.phase` is the number of the
current phase, `1` once phase `0` has completed. First, two arrivals with different keys:

```lean
example :
    (((Bar.mk' [0] 2 false false).arrive [1] { key := [7] }).bind
      (·.arrive [2] { key := [8] })).map (·.phase) = .ok 1 :=
  rfl

example :
    ((Bar.mk' [0] 2 true true).arrive [1] { key := [7] }).bind (·.arrive [2] { key := [8] }) =
      .error .diverge :=
  rfl
```

Notice that the strict barrier fails at the second arrival, before any phase completes, while the
other completes phase `0` and stands at phase `1`. At a barrier for three, a first arrival that
names a count of two lets two arrivals complete the phase, a member gone does not stand for one of
them, and a second count that differs is a fault:

```lean
example :
    (((Bar.mk' [0] 3 false false).arrive [1] { key := [7], need := some 2 }).bind
      (·.arrive [2] { key := [7] })).map (·.phase) =
      .ok 1 :=
  rfl

example :
    (((Bar.mk' [0] 3 false false).drop [3]).bind
      (·.arrive [1] { key := [7], need := some 2 })).map (·.phase) =
      .ok 0 :=
  rfl

example :
    ((Bar.mk' [0] 3 false false).arrive [1] { key := [7], need := some 2 }).bind
      (·.arrive [2] { key := [7], need := some 3 }) =
      .error .count :=
  rfl
```

The two flags are independent. At a strict barrier, a member that drops after the other arrived
completes the phase without exit order, and faults with it:

```lean
example :
    (((Bar.mk' [0] 2 true false).arrive [1] { key := [7] }).bind (·.drop [2])).map (·.phase) =
      .ok 1 :=
  rfl

example : ((Bar.mk' [0] 2 true true).arrive [1] { key := [7] }).bind (·.drop [2]) = .error .exit :=
  rfl
```

Notice that, without exit order, the drop completes the phase as the second arrival would. The
barrier records an arrival alike whether its thread waits or not, so the next example is a member
that arrives without waiting and then drops: it counts once in its phase, and at a barrier for
three, its arrival and drop and the second member's arrival leave the phase waiting for the third:

```lean
example :
    ((((Bar.mk' [0] 3 false false).arrive [1] { key := [7] }).bind (·.drop [1])).bind
      (·.arrive [2] { key := [7] })).map (·.phase) = .ok 0 :=
  rfl
```

A phase may also wait for _transactions_: work that is not a member's arrival, such as a copy that
an agent other than the members carries out on their behalf, counted in whatever unit the language
counts it, operations or bytes. The barrier keeps a _pending count_ for the phase
({name}`FVM.Concurrency.Bar.tx`). The phase completes when its arrivals are all in
({name}`FVM.Concurrency.Bar.counted`) and its pending count is zero
({name}`FVM.Concurrency.Bar.full`). An operation carries a change to the count: a positive one, an
_expectation_, raises it, and the phase now waits for that much more; a negative one, a
_completion_, lowers it. An arrival may carry either. An operation that is no arrival changes the
pending count, and closes the phase when that completes it, and nothing else the barrier keeps
({name}`FVM.Concurrency.Bar.arrive_of_not`): it carries no key and names no count that the
barrier reads, and faults only when the barrier was freed
({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]), its thread has gone, or the count
after its change leaves a bound it names (further on). Any thread may make one, a member or not.
Its kind still applies: a synchronising one orders its thread's earlier events before what the
threads waiting for the phase do once it completes.

Completions may come before the expectations they match. The count then goes below zero, and the
phase waits until the expectations bring it back.

The count belongs to the phase: a completion counts in the phase that is open when it comes. A
language whose transactions must count in a given phase orders their completions after that
phase's start. Each operation is applied whole, in its move, so an arrival that raises the count has
its expectation in before it can complete the phase. By default the barrier sets no bound on the
count and raises no fault for a completion that no expectation matches; an operation may name a
bound (further on).

At a barrier for one member, the member's arrival raises the count by eight. Two completions of
four, by a thread that is not a member, then complete the phase:

```lean
example :
    (((Bar.mk' [0] 1 false false).arrive [1] { key := [], tx := 8 }).bind
      (·.arrive [9] { key := [], tx := -4, arrives := false })).map (fun o => (o.phase, o.tx)) =
      .ok (0, 4) :=
  rfl

example :
    ((((Bar.mk' [0] 1 false false).arrive [1] { key := [], tx := 8 }).bind
      (·.arrive [9] { key := [], tx := -4, arrives := false })).bind
      (·.arrive [9] { key := [], tx := -4, arrives := false })).map (·.phase) =
      .ok 1 :=
  rfl
```

Notice that the first completion leaves four pending, so the phase stays open with its only member
arrived. A completion that comes first takes the count below zero, and a member's arrival that
raises nothing then leaves the phase open:

```lean
example :
    (((Bar.mk' [0] 1 false false).arrive [9] { key := [], tx := -8, arrives := false }).bind
      (·.arrive [1] { key := [] })).map (fun o => (o.phase, o.tx)) =
      .ok (0, -8) :=
  rfl
```

Four faults read the barrier's state, each asked by an option of the operation and off by
default, and each undefined behaviour by default ({name}`FVM.Concurrency.BarFail.defaultKind`). An
arrival that _must not complete_ its phase ({name}`FVM.Concurrency.ArrOpt.noComplete`) faults when
it would complete it ({name}`FVM.Concurrency.BarFail.complete`). An operation, an arrival or one on
the pending count alone, may name a _bound_ on the count
({name}`FVM.Concurrency.ArrOpt.txBound`): it faults when the count after its change lies outside
`[-bound, bound]` ({name}`FVM.Concurrency.BarFail.txRange`).

The barrier also keeps whether a test has observed the completion of the phase before the current
one ({name}`FVM.Concurrency.Bar.tested`): a true test of that phase sets the flag, and a phase's
completion clears it. A wait's leave of that phase does not set it, though its thread saw the
phase complete. An arrival that _needs a test_ ({name}`FVM.Concurrency.ArrOpt.needTested`), at a
phase after the first whose predecessor no test observed, faults
({name}`FVM.Concurrency.BarFail.untested`). So an arrival that needs a test after its thread
waited for the phase faults unless a test observed that phase, where a barrier that counts a wait
as the observation does not; a language whose definition counts a wait so asks the check only
where its thread did not wait for the phase. An arrival can come when its phase expects no more
arrivals: a phase whose arrivals are all in stays open while its pending count is not zero, and a
phase complete from its start, every member gone or none expected, stays open until the barrier's
next arrival or drop. Such an arrival counts by default. One that _must not exceed_
({name}`FVM.Concurrency.ArrOpt.noExcess`) faults there
({name}`FVM.Concurrency.Bar.excess`, {name}`FVM.Concurrency.BarFail.excess`). Each check comes in
the move that would break it, with the barrier's other checks.

## Barriers in the pool
%%%
tag := "pool-layer-barriers-in-the-pool"
%%%

A thread requests a barrier operation by blocking on it ({name}`FVM.Concurrency.BarReq`), so its
step reads no barrier. Its next move is the pool's answer ({name}`FVM.Concurrency.Cfg.barMove`),
which may change the barrier and emits one event:

:::table +header
*
  * request
  * the pool's answer
  * event
*
  * create, naming a number of members
  * a barrier that expects that many members, whose id is the creator's next child, strict or not,
    with exit order or not
  * `newBar b`
*
  * arrive at `b`
  * the arrival is recorded, and the thread waits for its phase `n`, or goes on if the arrival
    does not wait
  * `arrive b n kd a`, with the arrival's kind and the arrival as the barrier read it
    ({name}`FVM.Concurrency.BarArr`): its key, the count it names, its change to the pending count,
    whether it is an arrival, and the checks it asks
*
  * wait for phase `n`
  * the thread leaves once the phase has completed
  * `leave b n d`, with the drops the leave follows ({ref "pool-layer-the-barrier-object"}[The
    barrier object])
*
  * drop, of kind `kd`
  * the thread is gone, counted from its phase `n` on toward the expected number
  * `drop b n kd`
*
  * test the phase a selection names
  * the thread goes on at once, with the answer: whether that phase has completed
  * `test b n m d`
*
  * free the barrier
  * the barrier stays, marked freed; the thread goes on
  * `free b`
:::

An arrival that waits keeps the thread waiting for its phase, and the pool answers that wait with
the leave once the phase completes; one that does not wait lets the thread run on, with no leave. A
thread may also wait for a phase by a request that does not arrive
({name}`FVM.Concurrency.BarReq.phase`), such as a phase it arrived at earlier without waiting, so as
to work between its arrival and its wait. A failed operation emits `badBar b why` and changes
nothing.

A test ({name}`FVM.Concurrency.BarReq.test`) asks whether a phase has completed and never waits.
It selects the phase by its number, or by parity: the last phase completed, when its number is odd
or even as asked ({name}`FVM.Concurrency.BarSel`). The answer
({name}`FVM.Concurrency.Bar.answer`) is whether that phase has completed, and past phase 0 a
parity test answers by parity alone: true exactly when the parity of the barrier's current phase
differs from the one asked. At phase 0, before any phase has completed, a test of the odd parity
answers as the language reads the barrier's start, a choice the test carries with no default
(`prior`): true when the barrier starts as if a phase of the odd parity had completed, as a program
needs whose waits alternate by parity and whose first wait of the odd parity must pass at once,
such as a pipeline whose producer starts with the opposite parity; false when it starts with no
phase completed, as a program needs whose first test of the odd parity waits for phase 1. A test
of the even parity at phase 0 is false either way. The answer changes nothing at the barrier but
its `tested` flag, which a true test of the phase before the current one sets
({name}`FVM.Concurrency.Bar.observe`).

A true answer that found a phase completed is a leave of that phase: a thread that tests a phase
until the answer is true has left it, as a thread that waits for it has. A false answer orders
nothing, and neither does a true answer at phase 0, which found no phase completed. Either way the
event `test b n m d` names the barrier, at its phase `n`, `m`, the completed phase the test selects
or none ({name}`FVM.Concurrency.Bar.testDone`), and `d`, what a leave of `m` carries
({name}`FVM.Concurrency.PoolEv.test`), since the answer reads the barrier: a re-ordering keeps a
test in its place among the barrier's events. A test of a barrier that does not exist faults
(`badBar b .absent`). A true answer is labelled in a run's graph as the leave of `m`.

A free ({name}`FVM.Concurrency.BarReq.free`) ends a barrier's life. The barrier is not removed: it
keeps its place and its id, marked freed ({name}`FVM.Concurrency.Bar.freed`), so that ids stay
unique, and every later arrival, drop, test or free of it faults as one of a barrier that does not
exist (`badBar b .absent`). A wait for a phase is not checked: a phase that completed before the
free may still be left, and one that had not completed never completes, since no arrival is
recorded any more. A free has no label in a run's graph.

The pool is _stuck_ ({name}`FVM.Concurrency.Cfg.stuck`) when no thread can move by the other rules,
a thread that waits on a predicate counting as able to move whatever the memory. A stuck pool with a
thread waiting for a phase of a strict barrier is undefined behaviour, since a member waiting there
for good means that another never reaches the dynamic instance it waits at, which strictness
forbids: the waiting thread then has a move, which faults. Every other deadlock is a stop, the end
`.ok ()` of the run: one with no thread at a strict barrier or at a meeting of a strict rendezvous,
and one in which a thread waits on a predicate that stays false, even while another waits at a
strict barrier or at a meeting of a strict rendezvous.

The stuck test reads the threads' statuses, the barriers and the rendezvous, not the memory, so that
the faulting move depends only on threads and objects, as the re-orderings of programs blind to the
memory need ({ref "pool-layer-blind-programs"}[Blind programs]). The cost is the second sort of
stop: any thread waiting on a predicate, member or not, hides a deadlock at a strict barrier or
rendezvous. As the move reads every thread, its event, `badBar b .stuck`, names every thread and
object, so a re-ordering keeps it after every event before it
({ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings]).

A phase's arrivals can be followed through the pool one move at a time. An arrival that waits,
and that its barrier accepts without closing the phase, is recorded, and its thread waits for that
phase while every other thread and the memory stay as they were
({name}`FVM.Concurrency.Cfg.barMove_arrive_open`). That is the case of an arrival that names no
count, changes no pending count, carries the key of the phase's arrivals where the barrier is
strict and lacks no test it needs, while the phase's arrivals, its own included, stay short of its
count, at a barrier not freed, with no member gone, no count named and no transaction pending
({name}`FVM.Concurrency.Bar.arrive_open`). A _cohort_ is a list of distinct threads that wait to
arrive at one barrier with one key and one set of options, each with its own control to resume
at. A cohort of such arrivals that wait enrolls in its order while the phase stays short of its
count: its moves, none of which faults, reach the configuration whose barrier holds the cohort's
arrivals after the earlier ones, in order, at the same phase, with each member waiting for that
phase ({name}`FVM.Concurrency.Reach.enroll`). An arrival of that kind that brings the phase's
arrivals to the expected number, and may complete its phase, closes the phase, which goes up by
one with no arrival ({name}`FVM.Concurrency.Bar.arrive_last`). Until then a member's wait does not
move ({name}`FVM.Concurrency.Cfg.barMove_leave_early`), unless the barrier is strict and the pool
stuck, when it faults. These lemmas are provisional: no language uses them yet.

## Barrier operations that commute
%%%
tag := "pool-layer-barrier-operations-that-commute"
%%%

Between two barriers, one thread's moves may run after another's. In a run of a blind program under
arbitrary continuation, from a start as in {ref "pool-layer-blind-programs"}[Blind programs], two
threads' moves interleaved between two barriers may be replaced by one thread's followed by the
other's, the run ending alike, when each move of the thread put second is independent of each move
of the other, in the sense this section defines ({name}`FVM.Concurrency.blind_reduce`). Their
arrivals at a common barrier are when they name one count, change the pending count alike and ask
alike the checks that read it and the completion; a move about another thread or object they share,
such as a join of one by the other, is not. The common-thread re-orderings cannot do this, since
they keep the order of the operations on one barrier
({ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings]). Yet a phase only
counts. When neither of two operations on one phase by two threads, counted first, completes the
phase, and the checks that read the pending count and the completion
({name}`FVM.Concurrency.BarOp.Fits`) pass in the other order, the barrier answers
them in either order, and the barriers the two orders end in differ only in the order of the
phase's arrivals and members gone; the second operation may complete the phase
({ref "pool-layer-fvmconcurrencybarriercommute"}[reference]).

An _independence_ is a relation that says which two moves, made in a row, may be swapped; its
_diamond_ is the property that justifies it: two independent moves in a row can be made in the other
order, and end alike. The runs of a system whose independence has the diamond, and whose moves
respect the likeness of states, are closed under swaps of adjacent independent moves, each swap
ending alike ({ref "pool-layer-fvmconcurrencypoolswap"}[reference]). For the runs of a blind
program, two moves are independent when they are about no common thread or object, or when they are
two threads' moves at one barrier whose events are independent
({name}`FVM.Concurrency.PoolEv.BarIndep`):

- two arrivals of one phase that name the same count, or both none, change the pending count
  alike, name one bound on it, and must not complete their phase alike and must not exceed what it
  still expects alike;
- an arrival that names no count, leaves the pending count, and may complete its phase and exceed
  what it still expects, then a drop of its phase;
- two drops logged at one phase;
- a leave of a phase and an arrival or a drop of a later one, either way round, or two leaves.

Each such pair has the diamond, the configurations at the end being equal up to the order of the
barrier's arrivals and members gone ({name}`FVM.Concurrency.Cfg.barMove_indep`). Of two drops logged
at one phase in a row, both members had arrived in the barrier's phase or neither had, so neither,
counted first, completes it ({name}`FVM.Concurrency.BarOp.drops_open`). A drop then an arrival of
its phase is not independent: a count named in the phase is met by arrivals alone, so the arrival,
counted first, may complete the phase where the drop did not. Pending counts add up in either order,
but the list asks two arrivals to change them alike and to ask alike the checks that read the
count and the completion; an operation that is no arrival is independent of leaves only.

## Uniform arrivals
%%%
tag := "pool-layer-uniform-arrivals"
%%%

Three theorems rule out a key mismatch in every move along every interleaving without a fault, each
under a condition and from a start that meets it:

- _uniform arrivals_ ({name}`FVM.Concurrency.no_diverge`): an invariant of the whole pool, that a
  thread about to arrive carries the key that a given function assigns to the barrier's current
  phase;
- _one key per barrier_ ({name}`FVM.Concurrency.no_diverge_of_good`): a property of each thread's
  steps, for threads that reach each barrier at one dynamic instance;
- _one key per phase_ ({name}`FVM.Concurrency.no_diverge_of_phSteps`): the same, for a barrier
  reached in a loop, whose key changes from phase to phase.

In a loop, a thread's `n`-th arrival carries the key of phase `n`. It falls in phase `n` only
because every member arrives once per phase, a fact about the members together, not about one
thread's steps. The third theorem derives it from each thread's steps through _slots_, counters of
arrivals that the threads hold and no move reads
({ref "pool-layer-fvmconcurrencybarrieruniformphase"}[reference]). A barrier's creator holds one
slot per member it expects and hands them to its children as it spawns them; an arrival hands its
slot in to the barrier, the leave of its phase gives it back one count further, and a drop gives it
up for good. The theorem allows drops, but asks that every arrival wait for its phase and name no
count, so that a phase completes only once every slot not given up has been handed in at it. It does
not cover a barrier reached in a loop by arrivals that do not wait or that name a count: once a
phase's count is below the number of members, a thread's `n`-th arrival need not fall in phase `n`.

None of the three covers a program whose threads meet at a rendezvous
({ref "pool-layer-rendezvous"}[Rendezvous]), before or between their barrier arrivals: the
uniformity asks that no thread be about to meet at one, whatever the program's barriers.

# Rendezvous
%%%
tag := "pool-layer-rendezvous"
%%%

Some languages let a few threads of a larger group meet and pass values to each other, as the
collective operations of {ref "gpu-kit"}[GPU kernel launches] do: each brings a value, and each
leaves with the values of all. A barrier serves such groups badly, for two reasons. Groups that meet
at once at one barrier share its phases: their arrivals count toward the same phases, whichever
group they come from, unless the barrier is strict and the groups' keys differ, which is a fault.
And a barrier per group needs an id per group, its creator's next child
({ref "pool-layer-thread-ids"}[Thread ids]), passed to every member of a group the program forms. A
_rendezvous_ is the pool's second object, and one creation serves every group: the threads that may
meet there learn its one id, and it holds several meetings at once, each formed by the threads that
take part in it, which list one another, so a group formed in the program needs no id of its own.

## The rendezvous object
%%%
tag := "pool-layer-the-rendezvous-object"
%%%

*Meetings, formed by their members.* A thread arrives at a rendezvous ({name}`FVM.Concurrency.Rdv`)
with three things: an arrival key, as at a barrier; a _member list_, the threads it meets, itself
among them; and a _payload_, the value it brings. The arrivals still waiting, the _pending_ ones,
with one key and one member list form a _meeting_. So a rendezvous reads the key even when it is not
strict, unlike a barrier: two arrivals with one list and two keys are at two meetings.

The rendezvous takes the language's encodings as given. A payload is a list of naturals, in which
the language encodes its values as it encodes an arrival key, so that no payload type enters the
pool's types. Member lists are compared by equality, neither sorted nor cleaned of repeats: a
language whose sets of threads have several encodings gives each set one list, such as its threads
in ascending order. A thread listed twice is one member named twice: its one arrival counts for
both, and the gather holds its payload twice.

*Completion and the gather.* A meeting _completes_ in the move that makes each of its members
either arrived at it or gone from the rendezvous for good, by a quit (Quitting, further on). Its
_gather_ is then what it collected: each member that arrived, in member order, with its payload.
Each member that arrived leaves with the gather and computes from it what it needs, by a function
of its language. The rendezvous passes values and computes nothing, so that one object serves the
collective operations whose result is a function of the members' payloads, a sum, a broadcast or
an exchange, the language's function choosing which.

*Numbered meetings.* A meeting gets a number when its first arrival opens it, so `(r, n)` names one
meeting of rendezvous `r` along the whole run, though one member list may meet many times: a member
waits for its meeting by that number, and the events of its arrival and its leave name it. The
numbering is _sound_ ({name}`FVM.Concurrency.Rdv.Ok`) when every number given, to an open meeting or
a completed one, is below the number the next meeting gets, and no pending arrival is at a completed
meeting. A new rendezvous's numbering is sound, and an arrival or a quit keeps it so. While it is,
no arrival joins a completed meeting ({name}`FVM.Concurrency.Rdv.meet_fresh`): a new meeting's
number is above every number given, and a completed meeting's arrivals have left the pending ones.

So every arrival at a meeting comes before every leave of it, which lets a model of runs order the
one before the other ({ref "pool-layer-rendezvous-in-the-pool"}[Rendezvous in the pool]). A
completed meeting never reopens and keeps its gather, so a member waiting for it stays able to
leave.

The build checks the examples of this section, where `Rdv.mk' r s eo` is a rendezvous of id `r`,
with its two flags, strictness `s` and exit order `eo`, which come further on; `o.meet i k ms v`
records thread `i`'s arrival with key `k`, member list `ms` and payload `v`, and answers the
rendezvous and the number of the meeting the arrival joined, or fails; `o.quit i` records thread
`i`'s quit, or fails; and `o.result n` is the gather of meeting `n` once it has completed. Four
threads meet, each bringing a number; though they arrive out of order, the meeting gathers the four
payloads in member order, from which each member can compute the sum:

```lean
def four : List Tid := [[1], [2], [3], [4]]

example :
    (do
      let (o, _) ← (Rdv.mk' [0] true true).meet [3] [] four [30]
      let (o, _) ← o.meet [1] [] four [10]
      let (o, _) ← o.meet [4] [] four [40]
      let (o, n) ← o.meet [2] [] four [20]
      return o.result n) =
      (.ok (some [([1], [10]), ([2], [20]), ([3], [30]), ([4], [40])]) : Except BarFail _) :=
  rfl
```

Notice that the gather pairs each payload with its member, in member order and not in arrival
order, so a member reads a partner's value by the partner's id.

*Quitting.* A thread leaves a rendezvous for good by _quitting_ it
({name}`FVM.Concurrency.Rdv.quit`), as a member drops out of a barrier: from then on it counts as
arrived at every meeting it is a member of, and is absent from what they gather. Its quit completes
each open meeting at which it was the last member missing, so that the others do not wait for a
thread that has ended. A thread that finishes does not quit by itself: a language whose meetings
wait only for the members that have not ended asks for the quit at each thread's end. At a
rendezvous without exit order, a member that quits while the other waits completes the meeting,
which gathers the payload of the member that arrived alone:

```lean
example :
    (do
      let (o, n) ← (Rdv.mk' [0] false false).meet [1] [] [[1], [2]] [10]
      let o ← o.quit [2]
      return o.result n) =
      (.ok (some [([1], [10])]) : Except BarFail _) :=
  rfl
```

Notice that the member that quit is absent from the gather.

*Strict rendezvous.* A rendezvous has the two flags of a barrier, fixed at its creation
({ref "pool-layer-the-barrier-object"}[The barrier object]). A _strict_ rendezvous asks that two
pending arrivals whose member lists share a thread that has not quit have the same list and the
same key. Two meetings that share such a thread cannot both complete while it waits at one of them,
so a language whose members must reach one meeting together makes such a _clash_ a fault rather
than a wait. A thread that has quit counts as arrived at both meetings, so lists that share only
threads that have quit do not clash. At a rendezvous that is not strict, the second meeting
waits.

Two pairs meet at once at a strict rendezvous, each pair gathering its own payloads, since their
lists share no thread; an arrival whose member list overlaps a pending one's and differs from it
faults:

```lean
example :
    (do
      let (o, _) ← (Rdv.mk' [0] true true).meet [1] [] [[1], [2]] [10]
      let (o, _) ← o.meet [3] [] [[3], [4]] [30]
      let (o, m) ← o.meet [4] [] [[3], [4]] [40]
      let (o, n) ← o.meet [2] [] [[1], [2]] [20]
      return (o.result n, o.result m)) =
      (.ok (some [([1], [10]), ([2], [20])], some [([3], [30]), ([4], [40])]) :
        Except BarFail _) :=
  rfl

example :
    (do
      let (o, _) ← (Rdv.mk' [0] true true).meet [1] [] [[1], [2]] [10]
      o.meet [2] [] [[2], [3]] [20]) =
      (.error .diverge : Except BarFail (Rdv × Nat)) :=
  rfl
```

*Exit order.* With _exit order_, no arrival's member list names a thread that has quit, and no
thread quits while an arrival pends at a meeting that lists it, for groups whose members must all
reach each meeting while none has ended. The order is kept per meeting: a thread that no pending
meeting lists may quit, and the meetings whose lists do not name it go on. A language whose
rendezvous are strict usually wants exit order too; it sets both flags at each creation, with no
default ({name}`FVM.Concurrency.RdvReq.new`).

*Faults.* The rendezvous's faults have the reasons of {name}`FVM.Concurrency.BarFail`, one of which,
`notMember`, only a rendezvous raises, and a language gives each reason one error kind, for barriers
and rendezvous alike ({ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]):

- {name FVM.Concurrency.BarFail.gone}`gone`: a thread that has quit arrives or quits again;
- {name FVM.Concurrency.BarFail.notMember}`notMember`: a thread arrives with a member list it is
  not in. The rendezvous keeps no list of its threads, so a thread of another group may still
  arrive with a list it is in; a language whose rendezvous serves a fixed group keeps that from
  happening;
- {name FVM.Concurrency.BarFail.exit}`exit`: with exit order, an arrival or a quit that breaches
  it;
- {name FVM.Concurrency.BarFail.diverge}`diverge`: at a strict rendezvous, a clash.

By default each is undefined behaviour but a breach of exit order, of error kind
{name FVM.Memory.ErrKind.unsupported}`unsupported`, for the reason given for barriers
({ref "pool-layer-the-barrier-object"}[The barrier object]). The pool adds two faults of its own,
at an id that names no rendezvous and in a stuck pool
({ref "pool-layer-rendezvous-in-the-pool"}[Rendezvous in the pool]).

## Rendezvous in the pool
%%%
tag := "pool-layer-rendezvous-in-the-pool"
%%%

A thread requests a rendezvous operation by blocking on it, as on a barrier operation
({name}`FVM.Concurrency.RdvReq`), through one case of the barrier requests
({name FVM.Concurrency.BarReq.rdv}`BarReq.rdv`), so that one case of a wait serves both objects.
The thread's next move is the pool's answer
({name}`FVM.Concurrency.Cfg.rdvMove`), which may change the rendezvous and emits one event:

:::table +header
*
  * request
  * the pool's answer
  * event
*
  * create, strict or not, with exit order or not
  * a rendezvous whose id is the creator's next child
  * `rdv r .new`
*
  * meet at `r`, of kind `kd`, with a key, a member list and a payload
  * the arrival is recorded, and the thread waits for its meeting `n` with the payload it brought
  * `rdv r (.meet n kd)`
*
  * wait for meeting `n`
  * once the meeting has completed, the thread leaves, resuming at its control applied to the
    meeting's gather
  * `rdv r (.gathered n)`
*
  * quit, of kind `kd`
  * the thread has quit, and resumes
  * `rdv r (.quit kd)`
:::

A failed operation emits `badBar r why` and changes nothing; so does an arrival or a quit at an id
that names no rendezvous ({name FVM.Concurrency.BarFail.absent}`absent`). A wait for a meeting,
which a language may also ask for itself, as for a barrier's phase, moves only once its meeting has
completed or into the fault of a stuck pool at a strict rendezvous, both read off the rendezvous. So
at an id that names none, it does not move, and a deadlock there is a stop, as at a barrier that
does not exist.

A thread waiting for a meeting that has completed can always move. A stuck pool
({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]) with a thread waiting for a meeting
of a strict rendezvous faults ({name FVM.Concurrency.BarFail.stuck}`stuck`), as one with a thread at
a strict barrier does: the member that the meeting still waits for will never arrive, which a
language whose members must reach each meeting together forbids. At a rendezvous that is not
strict, such a deadlock is a stop.

A rendezvous move keeps every rendezvous's numbering sound
({name}`FVM.Concurrency.Cfg.rdvMove_rdvsOk`), and no other move changes a rendezvous; in a
configuration whose numberings are sound ({name}`FVM.Concurrency.Cfg.RdvsOk`), the event of an
arrival names a meeting that has not completed ({name}`FVM.Concurrency.Cfg.rdvMove_meet_fresh`). So
a model of runs can treat a meeting as a barrier's phase. The clock pass of
{ref "races-how-the-pass-works"}[Races along a run] does, by default: each synchronising arrival at
a meeting happens before each leave of it. A pool run's graph labels a meeting as a phase
too ({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]).

A quit orders nothing in either, whatever its kind: unlike a drop, logged at one phase, it has no
one meeting to be ordered before. It counts at every meeting that lists its thread: with exit order
at none, since none may be open at the quit or opened after it; without, at the open ones and at
those opened later, which have no number yet when the quit is logged. So its event names no meeting,
and an order left out reports more races and, in the graph of a pool run, admits graphs that no run
has ({ref "pool-graph-what-the-layer-leaves-open"}[What the library leaves open]). It carries a kind
as a drop does, so that a thread's end can give its drops and its quits one kind, as a GPU kernel
launch's does ({ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]), and nothing reads it.

A rendezvous event names its rendezvous, so the re-orderings that keep the order of every thread and
object keep the operations on one rendezvous in order
({ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings]); the stuck fault's event
names every thread and object, as at a barrier.

```lean -show
end PoolLayer
```

# How the parts fit
%%%
tag := "pool-layer-how-the-parts-fit"
%%%

The run computes what reachability defines, so a proof about every interleaving speaks of the run
that an interpreter executes; and the judgements after undefined behaviour are ordered, and agree
where the model or the program allows:

:::table +header
*
  * fact
  * when
  * by
*
  * a run that halts ends where some interleaving ends, with the same run log
  * always
  * {name}`FVM.Concurrency.run_sound`
*
  * every configuration that reachability reaches is reached by the run's first steps, still going
or stopped there
  * at some scheduler, the threads' oracles kept
  * {name}`FVM.Concurrency.reach_complete`
*
  * truncation reports only what letter-first reports, and letter-first only what arbitrary
continuation reports
  * every model
  * {name}`FVM.Concurrency.PostUB.Reports.stop_letterFirst`,
{name}`FVM.Concurrency.LetterFirst.Reports.arb`
*
  * a judge that admits more reports at least as much: the two that admit a faulting move's events
    whole or filtered report at least what letter-first reports, and what the judge of
    {ref "pool-layer-the-events-of-a-faulting-move"}[The events of a faulting move] reports with
    the same filters (for {name}`FVM.Concurrency.Judge.keep`, with `keep` as both)
  * every model
  * {name}`FVM.Concurrency.ReportsJ.mono`
*
  * the judgement of {name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways` reports at least what
    each reading reports
  * every model
  * {name}`FVM.Concurrency.ReportsJ.ubAlways_of_reading`
*
  * every reading reports exactly what letter-first reports, and the readings do not differ
  * no faulting move logs an event that the filters remove
  * {name}`FVM.Concurrency.reportsJ_reading_iff_of_fixed`,
    {name}`FVM.Concurrency.reportsEvery_of_fixed`
*
  * truncation, letter-first and arbitrary continuation report the same
  * a model closed under prefixes
  * {name}`FVM.Concurrency.rules_coincide`, {name}`FVM.Concurrency.rules_coincide_letterFirst`
*
  * truncation and arbitrary continuation report the same
  * a model prefix-reachable by a relation under which the runs with undefined behaviour are closed;
for a blind program as in {ref "pool-layer-blind-programs"}[Blind programs], by facet re-orderings,
so by common-thread ones
  * {name}`FVM.Concurrency.rules_coincide'`, {name}`FVM.Concurrency.rules_coincide_blindF`,
{name}`FVM.Concurrency.rules_coincide_blind`
:::

So a proof that a program has no undefined behaviour is stated against arbitrary continuation, while
the executable runs, the pool's run and the letter-first run, sample truncation and letter-first one
schedule at a time: what they find, the meaning has too
({name}`FVM.Concurrency.LetterFirst.run_sound`,
{name}`FVM.Concurrency.LetterFirst.End.Inv.reports`).

# What the library leaves open
%%%
tag := "pool-layer-what-the-pool-layer-leaves-open"
%%%

The library does not state or prove the following.

- _Minimality of arbitrary continuation:_ that whatever a thread does under arbitrary continuation,
  some replacement does: a continuation may choose differently at one control and state, which no
  step function does.
-  _Letter-first as arbitrary continuation with no arbitrary move:_ only one direction is proved
  ({ref "pool-layer-letter-first"}[Letter-first]); that every run of arbitrary continuation with no
  arbitrary move is one that letter-first judges is the intended reading.
-  _A map from a pool run to a log of requests:_ the library also has an event type for logs of the
  memory's requests, each with its result, {name}`FVM.Concurrency.Event`
  ({ref "pool-layer-fvmconcurrencyeventsrun"}[reference]); no map from the pool's run logs to such
  logs is defined, and the judgements read the pool's own.
- _A memory that lists its requests against the plain memory, beyond judged runs that end:_ the
  projection ({ref "pool-layer-memory-events-in-the-run"}[Memory events in the run]) relates the
  judged runs of the two programs that end, or stop at a fault, when every step of the
  larger program projects; runs that diverge, and steps that do not project, are not related.
- _The streams of diverging runs under erasure:_ only their divergence is compared.
- _Whether a language's filters meet the approximation rule_
  ({ref "pool-layer-the-events-of-a-faulting-move"}[The events of a faulting move]).
- _How much more the judge that chooses per move reports than any reading at the same oracle:_
  by the argument of {ref "pool-layer-readings-and-the-exact-verdict"}[Readings and the exact
  verdict], only runs that mix the readings, or that filter the events of an ending fault of
  another error kind, give it more; neither that nor a bound is proved.
- _Each thread's facts from the step function alone:_ the moves' obligations
  ({ref "pool-layer-each-threads-facts-along-every-judged-run"}[Each thread's facts along every
  judged run]) are stated on moves, which a language reads through their cases
  ({name}`FVM.Concurrency.StepCase`); no form stated on the step function and the waits alone is
  given.
- _Swaps of independent barrier moves beyond blind programs:_ the runs of a blind program under
  arbitrary continuation are closed under them ({name}`FVM.Concurrency.blind_reduce`); for a
  program that reads the shared memory, and for the re-orderings along facets that the bindings use
  (configurations agreeing on facets, {name}`FVM.Concurrency.Cfg.AgreesF`), that closure is not
  proved.
- _A wait as the observation of its phase:_ only a true test sets the flag that an arrival needing
  a test reads ({name}`FVM.Concurrency.Bar.tested`), not a wait's leave of that phase, so such an
  arrival after its thread waited for the phase, with no test of it, faults where a barrier that
  counts a wait as the observation does not ({ref "pool-layer-the-barrier-object"}[The barrier
  object]).

The pool judges two joins of one thread at once later than a language's definition may: at a
wake-up of either join, not at the second join's step ({ref "pool-layer-waits"}[Waits]). The log
before the fault shows no reason for it ({name}`FVM.Concurrency.JoinFail.Holds`: the thread created
and not detached, not the other join), and a graph of the run gives the fault no label.

# Reference
%%%
tag := "pool-layer-reference"
%%%

Modules `FVM.Libraries.Concurrency.Pool.*`, with the run vocabulary under
`FVM.Libraries.Concurrency.Pool.Events` and the barrier object, uniform arrivals and the rendezvous
object under `FVM.Libraries.Concurrency.Pool.Barrier`, gathered by the library's root
`FVM.Libraries.Concurrency.Pool`, one section each. Every section lists its main declarations,
states the side facts that the explanation leaves out, then shows the docstrings of the most
important ones.

The library's imports: `Pool.Events.Run` and `Pool.Tid` import no other module of FVM,
`Pool.Events.Thread` imports only `Pool.Events.Run`, and `Pool.Barrier.Basic` only `Pool.Tid` and
the module of the library `Concurrency.Graph` that defines the kind,
`FVM.Libraries.Concurrency.Graph.DropKind`; `Pool.Barrier.Rendezvous` imports only
`Pool.Barrier.Basic`. `Pool.Basic` imports `Pool.Tid` and `Pool.Barrier.Rendezvous`, the memory
layer's lens and unknown code (`FVM.Core.Memory.ProgUnknown`), and
the trace layer's maps of events (`FVM.Core.Trace.Map`). `Pool.Run` also imports the trace layer's
executable driver (`FVM.Core.Trace.Exec`), `Pool.Single` the effects layer's adequacy, the laws of
the iteration layer and the maps of events, `Pool.Machine` the machine layer's frame semantics
(`FVM.Core.Machine.Frame`), and `Pool.LetterFirst` the trace layer's adequacy, `Pool.Terminates`
the trace layer's terminating step sequences (`FVM.Core.Trace.StepTermination`), and `Pool.Shape`
the effects layer's facts about what a computation returns (`FVM.Core.Effects.Rets`); every other
module imports only modules of the library. The re-orderings (`Pool.Reinterleave`, `Pool.Commute`,
`Pool.Swap`, `Pool.Local`, `Pool.Blind`, `Pool.Replay`, `Pool.Keyed`, `Pool.Facets` with its three
modules, and `Pool.Barrier.Blind`)
are a leaf of the library: of its other modules, only its root imports one, so the run's shape and
the letter-first run do without them. Of the libraries that build on this one, only Bindings
imports them, `Pool.Facets` and its modules included.

The tests are `FVM.Tests.Concurrency.Pool.*`, one module per module of the library, except five:
`Pool.Reach` and `Pool.Local` have none of their own, `Pool.Barrier.Uniform.Phase` is tested
with `Pool.Barrier.Uniform`, and `Pool.Facets.Local` and `Pool.Facets.Keyed` with
`Pool.Facets.Blind`. Eight more test modules: `FVM.Tests.Concurrency.Pool.Barrier.DropKind` tests
the drop kind of `Concurrency.Graph`, `FVM.Tests.Concurrency.Pool.Barrier.LateDrop` a member that
drops in a phase it has arrived at, `FVM.Tests.Concurrency.Pool.Barrier.DropCount` a synchronising
drop and a count an arrival names (the barrier alone, one run, and every interleaving with the
leaves' fields, in parts), `FVM.Tests.Concurrency.Pool.Barrier.Test` a test of a phase (the
object's answers and the pool's moves), `FVM.Tests.Concurrency.Pool.Barrier.TxCount` the pending
count, `FVM.Tests.Concurrency.Pool.Barrier.Faults` the four faults that read the barrier's state,
`FVM.Tests.Concurrency.Pool.Barrier.Free` the free of a barrier, and
`FVM.Tests.Concurrency.Pool.JoinPending` two joins of one thread at once.
Most of them run on the toy language `FVM.Tests.Concurrency.Pool.Toy`: a thread's control is a list
of instructions, a program counter and registers, over the memory layer's test instance, one state
that every access reads and writes at once. Its instructions store, load, emit a register, spin or
block until a cell is not zero, spawn a thread by an ordinary or an unordered spawn, join, and
detach a thread or the thread itself; `explore` enumerates every interleaving up to a number of
moves. It counts the interleavings that bound cuts rather than dropping them, and a check over every
interleaving fails when one was cut, so a check that passes has seen every interleaving to its end.

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Events.Run}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Events.Thread}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Tid}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Basic}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Reach}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Run}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Run.Ids}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Run.InPlace}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Run.InPlace.LetterFirst}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Single}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Machine}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Erase}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Project}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Fair}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Terminates}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.FairMeasure}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.PostUB}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.LetterFirst}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Readings}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Automaton}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Births}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Shape}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Shape.Barrier}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Shape.Rendezvous}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Reinterleave}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Commute}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Swap}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Local}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Blind}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Replay}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Keyed}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Facets}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Facets.Local}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Facets.Blind}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Facets.Keyed}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Basic}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Commute}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Moves}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Cohort}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Indep}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Blind}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Uniform}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Uniform.Phase}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Rendezvous}

{include 2 FVMManual.Libraries.Concurrency.Pool.Reference.Barrier.Rendezvous.Moves}

## Using the pool
%%%
tag := "pool-layer-using-the-pool-layer"
%%%

:::table +header
*
  * you have
  * you get
  * how
*
  * a step function of one thread over {name FVM.SemM}`SemM`, its language state holding the
    shared memory behind a lens
  * a pool of threads, its moves and its reachability under every interleaving
  * a {name FVM.Concurrency.Prog}`Prog`, ending its steps with spawns and waits
    ({name}`FVM.Concurrency.Next`), then {name}`FVM.Concurrency.Reach`
*
  * a scheduler's answers, or a seed
  * the pool's run, whose ends are reachable and which reaches every interleaving
  * {name}`FVM.Concurrency.run`, {name}`FVM.Concurrency.POrc.ofSeed`;
    {name}`FVM.Concurrency.run_sound`, {name}`FVM.Concurrency.run_div_sound`,
    {name}`FVM.Concurrency.reach_complete`
*
  * a pool program and fuel, for an interpreter
  * a run that does not grow the call stack, equal to the pool's run when it finishes
  * {name}`FVM.Concurrency.runExec`, {name}`FVM.Concurrency.runExec_done`,
    {name}`FVM.Concurrency.runExec_sound`
*
  * a pool program whose memory compiled code updates in place, a placeholder memory, and a summary
    of the memory through which the hook reads it and that keeps no part of the memory
  * a run that, compiled, holds the memory once while each step runs when the summary keeps no part
    of it (tested under Lean's interpreter, not proved), equal to the executable run with its
    threads' entries hollow
  * {name}`FVM.Concurrency.runExecIn`, {name}`FVM.Concurrency.runExecIn_eq`,
    {name}`FVM.Concurrency.runExecIn_done`
*
  * a sequential loop
  * the pool of one thread, which runs as the loop
  * {name}`FVM.Concurrency.Prog.ofSeq`, {name}`FVM.Concurrency.run_single`
*
  * a frame semantics, and the machine states whose calls the pool implements
  * a pool program whose threads run the machine; when it is plain, intercepts nothing and adds no
    memory event, its pool of one thread runs as the machine and as the big step
  * {name}`FVM.Concurrency.ThreadSem`, {name}`FVM.Concurrency.ThreadSem.prog`;
    {name}`FVM.Concurrency.ThreadSem.run_machine`, {name}`FVM.Concurrency.ThreadSem.run_call`
*
  * a memory that keeps the list of its requests
  * memory events in the run, and the run without them
  * the hook {name FVM.Concurrency.Prog.ext}`ext`; {name}`FVM.Concurrency.run_noExt`,
    {name}`FVM.Concurrency.run_of_noExt`
*
  * an error classifier, the error kinds of the pool's own faults where they are not the defaults
    ({name}`FVM.Concurrency.PoolKinds`), and a model of runs
  * what each rule reports, and when they agree
  * {name}`FVM.Concurrency.PostUB.Reports`, {name}`FVM.Concurrency.LetterFirst.Reports`;
    {name}`FVM.Concurrency.rules_coincide`, {name}`FVM.Concurrency.rules_coincide_letterFirst`; for
    a blind program, {name}`FVM.Concurrency.rules_coincide_blind`, or keeping each facet's order,
    {name}`FVM.Concurrency.rules_coincide_blindF`
*
  * a replacement of the steps that end in undefined behaviour
  * its consistent runs are the program's, when arbitrary continuation reports nothing
  * {name}`FVM.Concurrency.Prog.Repl`, {name}`FVM.Concurrency.arb_sound`
*
  * filters on the events of a faulting move, from the language's definition
  * a judge with the faulting operations not executed
  * {name}`FVM.Concurrency.Judge.unexec`, {name}`FVM.Concurrency.ReportsJ.ubAlways_of_unexec`
*
  * the same filters, and a definition that leaves open which events of a faulting operation stay
  * the exact verdict over the readings; its claim of no undefined behaviour from a proof about the
    judge that chooses per move; its verdict of undefined behaviour from one run of the pool
  * {name}`FVM.Concurrency.ReportsEvery`, {name}`FVM.Concurrency.ReadingsDiffer`,
    {name}`FVM.Concurrency.not_reportsEvery_of_not_ubAlways`,
    {name}`FVM.Concurrency.reportsEvery_of_runN_step`
*
  * an automaton with data over one thread's events, and an invariant of each thread's own part of
    its entry that the moves follow
  * every thread's events in every run log with silenced threads, read by the automaton, and the
    state at which each fault happens; with births, the tag each created thread's parent gave it
  * {name}`FVM.Concurrency.ThreadAuto.Follows`, {name}`FVM.Concurrency.RunJ.accepts`,
    {name}`FVM.Concurrency.RunJ.ends_at`,
    {name}`FVM.Concurrency.ThreadAuto.Births.Follows`, {name}`FVM.Concurrency.RunJ.births`
*
  * a program that reads the memory at the keys its events name, or one that draws its choices again
    and whose threads read their oracles at counters of their own
  * reports carried from one model to another by re-ordering: at the same pool oracle for the
    first, at some re-labelled pool oracle for the second
  * {name}`FVM.Concurrency.PostUB.Reports.of_keyBlocks`,
    {name}`FVM.Concurrency.PostUB.Reports.of_relabel_ticksOn`; keeping each facet's order,
    {name}`FVM.Concurrency.PostUB.Reports.of_keyBlocksF`,
    {name}`FVM.Concurrency.PostUB.Reports.of_relabelOnF`
*
  * threads that read their oracles at counters of their own
  * a run replayed at the answers its threads read
  * {name}`FVM.Concurrency.Prog.TickLocal`, {name}`FVM.Concurrency.POrc.record`,
    {name}`FVM.Concurrency.POrc.replay`, {name}`FVM.Concurrency.Reach.replay`
*
  * a fairness criterion and a progress predicate
  * fair schedules, and a stalled thread in a stalled pool
  * {name}`FVM.Concurrency.WeakFair`, {name}`FVM.Concurrency.StrongFair`;
    {name}`FVM.Concurrency.IsRun.exists_threadStalled`
*
  * a measure on configurations that every move without a fault decreases, or a program whose
    interleavings end within a bound and whose threads' steps read no oracle
  * termination at every pool oracle, a deadlock counted as a bad end
  * {name}`FVM.Concurrency.allEnd_of_measure` with {name}`FVM.Concurrency.poolTerminates_of_allEnd`,
    or {name}`FVM.Concurrency.poolTerminates_of_check`; {name}`FVM.Concurrency.Out.Bad`, or
    {name}`FVM.Concurrency.Out.BadByKind` for a language that judges its thread errors by their
    kinds
*
  * barriers, no rendezvous, and arrival keys from the dynamic instances of the barriers
  * no key mismatch, under any interleaving
  * {name}`FVM.Concurrency.GoodSteps` and {name}`FVM.Concurrency.no_diverge_of_good`, or
    {name}`FVM.Concurrency.PhSteps` and {name}`FVM.Concurrency.no_diverge_of_phSteps`
*
  * threads that meet in groups named by their members and pass values
  * meetings that gather the payload of each member that arrived, in member order, numbered so
    that no arrival joins a completed one
  * {name}`FVM.Concurrency.RdvReq`, answered by {name}`FVM.Concurrency.Cfg.rdvMove`;
    {name}`FVM.Concurrency.Rdv.result_all`, {name}`FVM.Concurrency.Cfg.rdvMove_meet_fresh`
:::
