import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.PoolLogic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The pool logic" =>
%%%
tag := "pool-logic"
%%%

The {ref "pool-layer"}[pool] runs a program's threads over one shared memory, one atomic step at
a time, and defines every interleaving of their steps: far too many for a proof to walk one by one.
The pool logic, the library `Concurrency.PoolLogic`, proves what holds in all of them from proofs
about single steps of single threads. It builds on the pool and, in the core, on the memory layer,
whose program logic it extends to threads: each such proof is a local triple of the memory layer, a
triple about the part of the memory that a step owns, which holds beside any assertion on the rest
({ref "memory-layer-the-local-triple"}[The local triple]).

From these proofs and a start that satisfies the logic's invariant, the logic derives facts about
every configuration that any interleaving reaches, and from those, facts about runs:

- what a finished thread returns;
- that no thread joins itself, a thread that does not exist, or a thread already joined or
  detached, that no detach fails, and that no barrier or rendezvous operation fails
  ({ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]);
- that every error a thread reaches is one that its specification allows;
- with specifications that allow no undefined behaviour, that no run is reported to have any,
  whatever the pool's judgement of what follows it
  ({ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour]).

The central idea is an invariant of the whole pool. Each thread has a status
({ref "pool-layer-programs-and-pool-configurations"}[Programs and pool configurations]): it runs at
a point of its code, has finished with a result, or is blocked. The invariant is stated on the
memory's view: the memory read as resources, every existing cell and record owned in full
({ref "memory-layer-the-view-and-its-parts"}[The view and its parts]). It says that a part of the
view splits into a resource that no thread owns, each thread's assertion for its status, and, with
barriers or rendezvous, the resources that they hold on their way from one thread to another.

A step of one thread needs only its own assertion and the unowned resource. Its local triple keeps
what the rest owns, so the other threads keep their resources; a fact that they state on memory
that no one owns needs more ({ref "pool-logic-guarantees-and-stability"}[Guarantees and
stability]). Every move keeps the invariant, so every reachable configuration satisfies it, and the
results are read off it.

*The running example.* A lock shows what the logic is for. Later sections return to it: its
specification, its shared resource, its invariant and results, its join, and the tools that prove
it. Two threads share a lock word `lk` and a data cell `dc`, the first two cells of a memory whose
cells all start at `0`. Main spawns a worker `A`; then each of the two threads:

1. takes the lock, in one atomic step that reads `lk` and, if it is `0`, writes `1`; if it is `1`,
   the thread blocks until the word is no longer `1`, then tries again;
2. stores into `dc`, main `10` and `A` `20`;
3. releases the lock by writing `0` into `lk`.

`A` then finishes with `1`, and main joins `A` and finishes with `A`'s result. In every
interleaving, the two threads should never be between steps 1 and 3 at once; main, if it finishes,
should finish with `1`; and no error reached should be undefined behaviour. The test module
`FVM.Tests.Concurrency.PoolLogic.Mutex` proves these with the logic. It also proves how the pool's
interpreter, which follows one schedule, may end
({ref "pool-logic-adequacy-and-safety"}[Adequacy and safety]); the interpreter is defined apart
from the interleavings, so this needs an argument of its own.

The chapter has three parts:

- *From steps to runs:* the specification, the invariant, and what follows from it
  ({ref "pool-logic-from-steps-to-runs"}[From steps to runs]).
- *Ghost state:* what the logic keeps beside a configuration, such as who may join
  whom, or which thread may arrive at a barrier or meet at a rendezvous, and what it hands in
  there
  ({ref "pool-logic-ghost-state"}[Ghost state]).
- *Proving a program:* tools to write a specification and prove its steps
  ({ref "pool-logic-proving-a-program"}[Proving a program]).

# From steps to runs
%%%
tag := "pool-logic-from-steps-to-runs"
%%%

This part follows the argument from what a client states of each thread to a fact about every
interleaving.

## The pool specification
%%%
tag := "pool-logic-the-pool-specification"
%%%

A thread's step is atomic: no other thread runs during it, so a proof can treat it alone. A step
runs from the thread's control, the point it has reached in its code, and ends in one of four ways
({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]):

- it goes on at a new control;
- it finishes with a result;
- it spawns a thread;
- it blocks on a wait: a join of a thread, a condition on the shared memory, a barrier request, or
  a detach of a thread ({ref "pool-layer-waits"}[Waits]). A wait says at which control the thread
  resumes, its _resumption_. A _barrier request_ is an operation on a barrier or on a rendezvous:
  the pool carries a rendezvous request as one case of the barrier requests
  ({name FVM.Concurrency.BarReq.rdv}`BarReq.rdv`), and this chapter says "a request to a barrier"
  for the others.

A step may also end in an error, a thread error, which ends the pool's move with a fault
({ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]).

A _pool specification_ ({name}`FVM.Concurrency.PSpec`) gives each thread an assertion for each
status it can have, and asks each step for a local triple between them. Thread `i`, of
specification index `x` and ghost view `v` (both explained next), has four assertions:

- `Inv i x v c` while it runs at control `c`: the precondition of its next step;
- `Post i x r` once it has finished with result `r`: what a thread that joins it receives;
- `Wt i x v w` while it is blocked on the wait `w`, at some kinds of wait (a list further on in
  this section says which);
- `QE i x v c`, the error assertion of its step from `c`: what holds if that step ends in a thread
  error. Like every error assertion of the memory layer, it also receives the error itself.

The _specification index_ `x`, a value of a type that the specification chooses, such as the
threads' roles, says which code runs at the thread. The thread's id cannot say it: an id records
the thread's place in the spawn tree, its parent and how many threads, barriers and rendezvous the
parent created before it, and a parent may spawn different code at that place on different paths
through its code. A postcondition per id would have to admit the end of every such code. So a
thread's index is chosen at its spawn, and the first thread's at the start.

The _ghost view_ `v` is what the thread's assertions see of ghost state that the logic keeps beside
the configuration: by default, the permissions to join other threads that the thread holds
({ref "pool-logic-ghost-state"}[Ghost state]). The postcondition takes no ghost view: a joiner
receives it whatever the finished thread held.

Each step's triple goes from `Inv i x v c` to the assertion that the step's end calls for: `Inv` at
the new control, `Post` at the result, `QE` after a thread error, the thread's assertion at the
wait it blocks on, or, after a spawn, the parent's and the child's, described after the list of
waits. The shared resource of the next section sits around both sides of every triple.

A thread's assertion while it waits is the following, at each kind of wait:

- at a join, `Wt` at the join, with the right to join that thread;
- on a condition, `Wt` at the condition;
- at a detach, the logic's own assertion, not `Wt`: the right to join the thread it detaches, and
  its `Inv` at the resumption, at its view without that right;
- at a barrier request, the assertion that the ghost component gives in place of `Wt`:
  {name}`False` at the default component (the join permissions); at the barriers' component, one
  of the component's own at a creation, an arrival or a drop, and `Wt` again while the thread waits
  for a phase to complete
  ({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule]); at the components
  with rendezvous, the meeting rule's at a rendezvous request, and `Wt` while the thread waits for
  a meeting ({ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]).

Every assertion keeps the thread's index `x`. The thread's ghost view `v` changes only at a spawn,
for the parent and the child, and at a join, a detach or a barrier move, for the moving thread
({ref "pool-logic-ghost-components"}[Ghost components]).

A spawn calls for two assertions side by side: the parent's `Inv` at its resumption and the child's
`Inv` at its first control. The pool, not the step, gives the child its id, so the postcondition
asks that for every new id there be an index for the child, and ghost data passed to it (by
default, some of the parent's join permissions), that make both hold. So the step's proof makes
that choice, not the program. A spawn of the default kind orders the parent's earlier events
before the child's, so the child's accesses to what the parent passes come after the parent's.

An unordered spawn ({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]) starts
a thread that runs beside its parent, such as a copy of memory carried out in the background, and
orders none of the parent's earlier events before the child's. It calls for the same two
assertions, with one difference: the parent's holds of the whole resource that the step's
postcondition owns, and the child's of the empty resource. So the child receives ghost data, such
as join permissions or a barrier's slots, and pure facts, which own nothing, but no memory.

The reason is race freedom in the graph of a run, the run's events with the orders between them
that a graph model judges ({ref "pool-graph"}[The graph of a pool run]): no two accesses of
different threads to one cell, one of them a write and not both atomic, are unordered by its
happens-before. A cell passed at an unordered spawn would reach the child with no order to the
parent's last access to it.

The library Bindings derives race freedom from a proof in this logic whose steps access only what
their thread owns, or the shared resource atomically, under the guard discipline
({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]). By it, every
passing of a cell between threads is ordered: at a spawn that orders, at a join, or through the
shared resource at the cell's guard location, a location written only by updates, which the giver
updates releasing and the taker acquiring. The library takes the proof at the join permissions,
at which no thread makes a barrier request, and at the barriers' and rendezvous' component at its
defaults ({ref "pool-logic-what-the-pool-logic-leaves-open"}[What the library leaves open]). At a
barrier or a rendezvous, only an arrival that synchronises hands in memory, and it
orders its thread's earlier events before the leaves of its phase or meeting
({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule]). So the child of an
unordered spawn gets memory later by means that order it: from the shared resource at a guard
location, at a barrier or a rendezvous, or from a thread it joins.

Four moves of the pool are not steps of a thread:

- *a join* of a finished thread: the joiner's `Wt` on the join, beside the joined thread's `Post`,
  must give the joiner's `Inv` at its resumption;
- *a wake-up* on a condition that holds, which changes no memory: `Wt` on the condition must give
  `Inv` at the resumption;
- *a detach* of a thread, which gives up the right to join it. The pool answers it at the
  detacher's next move, which faults if that thread does not exist or was joined or detached
  already. The answer consumes the right that the detacher's assertion holds and hands it nothing,
  so the specification owes no obligation for it
  ({ref "pool-logic-join-permissions"}[Join permissions]);
- *a barrier move,* the pool's answer to a barrier request
  ({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]). It answers one thread at a
  time, so resources that pass between threads at a barrier must be held between their moves. The
  ghost state holds them; the ghost component's laws answer for these moves, with an obligation
  that the component sets, not one fixed here
  ({ref "pool-logic-ghost-components"}[Ghost components]).

In the lock, the indices are `main` and `wa`, the worker's, given to `A` at its spawn. Main's
controls are `m0` to `m5`, and `A`'s `a0` to `a3`. Main's controls after the spawn carry `A`'s id,
and `m5 r` carries the result `r` that the join returned. Writing `l ↦ v` for the cell `l` owned in
full with the value `v`, and `dc ↦ _` for `dc` owned in full with any value, each control's `Inv`,
the assertion before its step, is:

:::table +header
*
  * control
  * its step
  * owned memory
  * ghost view
*
  * `m0`
  * spawn `A`, of index `wa`
  * nothing
  * any
*
  * `m1`
  * take the lock
  * nothing
  * may join `A`, of index `wa`
*
  * `m2`
  * store `10` into `dc`
  * `dc ↦ _`
  * may join `A`, of index `wa`
*
  * `m3`
  * release the lock
  * `dc ↦ 10`
  * may join `A`, of index `wa`
*
  * `m4`
  * join `A`
  * nothing
  * may join `A`, of index `wa`
*
  * `m5 r`
  * finish with `r`
  * nothing, and `r = 1`
  * any
*
  * `a0`
  * take the lock
  * nothing
  * any
*
  * `a1`
  * store `20` into `dc`
  * `dc ↦ _`
  * any
*
  * `a2`
  * release the lock
  * `dc ↦ 20`
  * any
*
  * `a3`
  * finish with `1`
  * nothing
  * any
:::

What to notice:

- *The lock word.* `lk` is in no row: it always belongs to the shared resource of the next
  section, and `dc` is owned by a thread only between taking and releasing the lock.
- *Other controls.* `Inv` is given at every control, also at those that a thread of that index never
  reaches, such as `a0` for `main`. There it is {name}`False`, and a triple from {name}`False` holds
  at once. Likewise, `Wt` is {name}`False` at a join by `A`, a wait that no thread makes, and at a
  detach or a barrier request, where the logic gives the thread another assertion; on a condition
  it is `Inv` at the resumption, so {name}`False` where that `Inv` is.
- *Postconditions.* Each says that the result is `1`.
- *Waiting on the lock.* A thread that finds the lock held blocks until the word is no longer `1`,
  and its resumption is the control that takes the lock, `m1` or `a0`: the retry. Its `Wt` there is
  its `Inv` at the retry, so the wake-up obligation holds as it stands.
- *Waiting on the join.* Main's `Wt` on the join owns nothing, says that it may join `A`, of index
  `wa`, and resumes at `m5 r` with `A`'s result `r`. With `A`'s `Post`, `r` is `1`, which is main's
  `Inv` at `m5 r`: the join obligation.
- *Errors.* Every step's error assertion is the memory layer's error assertion by kind
  ({ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]). It allows an error only if
  the program's classifier gives it a kind other than undefined behaviour or unsupported
  ({ref "pool-logic-adequacy-and-safety"}[Adequacy and safety]).

## The shared resource
%%%
tag := "pool-logic-the-shared-resource"
%%%

In the lock, `A` owns nothing before taking the lock and owns `dc` after it, though no thread gave
it the cell. A spawn and a join pass assertions between threads, but taking a lock is neither. The
logic needs a place where a resource can be between owners.

That place is the _shared resource_ `S m`, a resource that no thread owns, stated at the memory
`m`. Every step's triple has it on both sides ({name}`FVM.Concurrency.withS`): the precondition is
`S ∗ Inv`, with `S` at the memory before the step, and the postcondition is `S` at the memory after
it, beside the assertion of the step's end. A step may take resources out of the shared resource
and put others in, as long as it leaves a shared resource that holds of the new memory.

The lock's shared resource is the disjunction of two forms:

- `lk ↦ 0 ∗ dc ↦ _`: the lock is free, and the shared resource owns the data cell too;
- `lk ↦ 1`: the lock is held, and the data cell is with the thread that holds it.

At the start, the view holds the free form beside main's first assertion, which owns nothing. The
step of `A` that takes the lock has one triple, whose proof splits on the two forms:

- before: `S ∗ emp`, the shared resource in either form beside `A`'s `Inv` at `a0`;
- after, if the lock was free: `(lk ↦ 1) ∗ (dc ↦ _)`, the held form beside `A`'s `Inv` at `a1`;
- after, if it was held: `(lk ↦ 1) ∗ emp`, the held form beside `A`'s `Wt`, its `Inv` at `a0`.

Taking the free lock writes `1` and moves `dc` from the shared resource to `A`; taking the held lock
blocks and changes nothing. Releasing writes `0` and moves `dc` back. A step may write `lk` because
the shared resource is in the step's precondition.

One shared resource around every step suffices because a step is atomic: no other thread runs
while a step has the shared resource taken apart. So a lock needs no construct of the logic: it is
ordinary code whose take and release steps move a resource out of the shared resource and back.

## Guarantees and stability
%%%
tag := "pool-logic-guarantees-and-stability"
%%%

An assertion may also state a fact about memory that no thread owns, since a local triple's
assertion reads the state. Such a fact is more fragile than an owned resource. Another thread's
local triple keeps the resources owned beside it, but its step may change the rest of the memory
and make the fact false. A fact that every thread relies on can sit in the shared resource, which
takes the memory as an argument for this reason: every step re-establishes the shared resource, so
the fact holds whichever thread steps.

A fact that is one thread's own cannot sit there, because the shared resource is one assertion for
all threads. The small memory has such facts ({ref "memory-layer-memory-models"}[Memory models]).
Its global part, the part of its state that is never owned, is the number of memory blocks
({ref "memory-layer-what-the-laws-cannot-see"}[What the laws cannot see]). Its rely, the relation
within which a model lets its global part move, lets that number only grow.

A thread that read the number `n` may keep "there are at least `n` memory blocks" in its assertion.
Another thread read another number, so the fact is not everyone's and cannot be the shared
resource. Yet it must survive the other threads' steps, which may create memory blocks.

So each thread `i` has a _guarantee_ `G i`, a relation between the memory before one of its steps
and the memory after it. The specification asks two things of it:

- every step of thread `i` that ends without a thread error, from a well-formed memory and a state
  that owns its `Inv` beside the shared resource, relates the memories before and after it by
  `G i`;
- every assertion of every other thread `j`, at every status, is _stable_ under `G i`: if it holds
  of some resources, it still holds of them after the memory changes by `G i` to a well-formed
  memory. This is asked only while those resources are still part of the new memory's view, which
  the stepping thread's local triple ensures for the resources beside it.

Guarantees are per thread so that each thread promises only what its own steps do: a thread whose
steps change little promises a small relation, and each thread's assertions need survive only the
other threads' guarantees, not its own steps.

For the small memory, every thread's guarantee can be the rely, when each step is unknown code, a
step built only from requests, settled reads and blind steps that end on every run
({ref "memory-layer-unknown-code"}[Unknown code]). Each request of a lawful model moves the global
part within the rely, a law of the model, and the other pieces leave the memory as it was, so the
whole step moves it within the rely ({name}`FVM.Concurrency.guar_of_viaRun`). "There are at
least `n` memory blocks" is stable under it, since the number only grows. A blocked thread needs
this as much as a running one, since the others create memory blocks while it waits.

Most specifications need no real guarantee: theirs is `True`, as in the lock
({ref "pool-logic-specifications-on-the-owned-memory"}[Specifications on the owned memory]).

## The pool invariant
%%%
tag := "pool-logic-the-pool-invariant"
%%%

The step triples become a fact about runs through an invariant of the configuration. The _pool
invariant_ ({name}`FVM.Concurrency.PInv`) of a configuration, at a ghost state, says:

- the memory is well formed;
- only finished threads have been joined;
- the ghost state agrees with the configuration, as the ghost component defines it
  ({ref "pool-logic-ghost-components"}[Ghost components]);
- a part of the memory's view splits, separately, into the shared resource, each thread's
  assertion at its status, and the resources that the ghost state holds;
- the thread ids form a spawn tree, so the id of a spawned child is new.

A thread's assertion is the one its status selects: `Inv` at its control, `Post` at its result,
and at its wait the assertion that the wait calls for, `Wt` or the one that the logic or the ghost
component fixes ({ref "pool-logic-the-pool-specification"}[The pool specification]). A joined
thread contributes nothing, since its postcondition went to its joiner. Only a part of the view is
split: the rest, the context, is memory that no assertion owns
({ref "memory-layer-the-view-and-its-parts"}[The view and its parts]), so a specification need not
account for every cell.

In the lock, while main is about to store into `dc` and `A` has not yet tried the lock, the part
splits into `lk ↦ 1` (the shared resource, lock held), `dc ↦ _` (main's `Inv` at `m2`) and nothing
(`A`'s `Inv` at `a0`).

Two theorems carry the invariant along the moves. At the start, a pool of one thread on a
well-formed memory satisfies it when that thread's first assertion, at the start's ghost view (by
default, no join permission), holds beside the shared resource
({name}`FVM.Concurrency.PInv.init`). After that, one move of the pool keeps it
({name}`FVM.Concurrency.PInv.step`). A move here is one without a fault, as in the pool's
reachability; which faults can follow is the next section's subject. There are five kinds of
move:

- *A thread's step.* The invariant gives the stepping thread `S ∗ Inv`, with the other threads'
  assertions beside it. The local triple keeps those owned, and the step's guarantee with their
  stability keeps them true of the new memory. The postcondition gives the thread's next assertion
  and, after a spawn, the child's (on the empty resource after an unordered one), with the ghost
  state updated.
- *A join.* The joined thread's `Post` goes to the joiner, and with the joiner's `Wt` gives the
  joiner's `Inv`.
- *A wake-up.* The memory stays, and the waiting thread's `Wt` becomes its `Inv`.
- *A detach.* The memory stays, the detacher's right is consumed in the ghost state, and the `Inv`
  that its assertion held while it waited becomes its assertion.
- *A barrier move.* The ghost component's law for its own moves keeps the invariant.

## Adequacy and safety
%%%
tag := "pool-logic-adequacy-and-safety"
%%%

If a configuration satisfies the invariant, every move keeps it, so every configuration that any
interleaving reaches from it satisfies it too. This is _pool adequacy_
({name}`FVM.Concurrency.adequacy`), an induction on the moves.

Write `PInv sp po g k` for the invariant of the specification `sp` at the ghost state `g` and the
configuration `k`, where `po`, the pool oracle, holds each thread's oracle, the source of its
choices, which the thread's assertions receive, and the scheduler's answers, which the invariant
does not read ({ref "pool-layer-scheduling-and-the-run"}[Scheduling and the run]). Adequacy says: if
`PInv sp po g₀ k₀` holds and `k` is reached from `k₀` under the same oracles, then `PInv sp po g k`
holds at some ghost state `g`. That state may differ from `g₀`, but the ghost state records each
thread's specification index ({ref "pool-logic-ghost-components"}[Ghost components]), and `g`
gives every thread of `k₀` the index it had there, so the postconditions read off it are the ones
the client chose.

The results use the pool's vocabulary for errors and what follows them:

- A fault ends a move: a thread error, a bad join or a failed detach, both a join fault
  ({name}`FVM.Concurrency.Fault.join`), or a failed barrier or rendezvous operation, a barrier fault
  ({name}`FVM.Concurrency.Fault.bar`) ({ref "pool-layer-errors-and-their-kinds"}[Errors and their
  kinds]).
- Each thread error has an error kind, which the program's error classifier assigns. The kind
  {name FVM.Memory.ErrKind.ub}`ub` is undefined behaviour; the kind
  {name FVM.Memory.ErrKind.unsupported}`unsupported` marks what the semantics makes no claim about;
  the others are a trap or an exhausted resource. A bad join, a failed detach and a barrier fault
  have the kinds the program gives the pool's own faults: by default
  {name FVM.Memory.ErrKind.ub}`ub` too, except a breach of exit order, at a barrier or a
  rendezvous, which is of kind {name FVM.Memory.ErrKind.unsupported}`unsupported`.
- The memory layer's error assertion by kind applies the classifier to the error it receives and
  excludes {name FVM.Memory.ErrKind.ub}`ub` and {name FVM.Memory.ErrKind.unsupported}`unsupported`
  ({ref "memory-layer-error-kinds-in-triples"}[Error kinds in triples]).
- A model of runs is a predicate on runs, such as one that checks which write each read takes its
  value from; a run that it accepts is consistent
  ({ref "pool-layer-models-of-runs"}[Models of runs]).
- A judgement after undefined behaviour says how a run goes on after a fault of kind
  {name FVM.Memory.ErrKind.ub}`ub`, and which events the run log, the events that the run records,
  holds for the faulting move. Two of them are truncation, which stops the pool there, and arbitrary
  continuation, which lets the faulting thread do anything. A judgement reports undefined
  behaviour for a model when the model accepts some run that the judgement builds and that holds a
  fault of kind {name FVM.Memory.ErrKind.ub}`ub`
  ({ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour]).

The results are read off the invariant at a reached configuration:

- *Results.* A finished thread not yet joined owns its postcondition.
- *Errors.* A thread error that is reached satisfies the erring thread's error assertion. With
  error assertions by kind, it is a trap or an exhausted resource.
- *Bad joins, failed detaches and barrier faults.* None is reached, by the ghost component's
  laws.

Two more results need an argument beyond adequacy, because they speak of runs that adequacy does
not describe:

- *The pool's interpreter.* `Concurrency.Pool` defines the run that a scheduler drives as a
  computation of its own, and shows that it follows some interleaving
  ({ref "pool-layer-scheduling-and-the-run"}[Scheduling and the run]). Through that link, with
  error assertions by kind, a run that ends in a fault ends in a thread error of an allowed kind,
  whatever the scheduler's answers, under any oracles at which the start satisfies the invariant.
- *Undefined behaviour.* Arbitrary continuation follows a run past its first fault, where
  reachability stops. But every report starts with a first fault of kind
  {name FVM.Memory.ErrKind.ub}`ub` that some interleaving reaches, and the results of this section
  exclude one: no thread error reached is of that kind, and no bad join, failed detach or barrier
  fault is reached. So, with error assertions by kind, neither arbitrary continuation nor
  truncation reports undefined behaviour, for any model
  ({name}`FVM.Concurrency.safe_no_report`).

The error assertions must be by kind for the program's own classifier: the judgements after
undefined behaviour read that classifier, so error assertions by kind for another one could allow
an error that the program's classifier calls {name FVM.Memory.ErrKind.ub}`ub`.

For the lock, main's postcondition says that its result is `1`, so main's result is `1` in every
interleaving in which main finishes and no thread has joined it. The lock's error assertions are by
kind, so no error reached is undefined behaviour; and the pool's interpreter, whatever its
scheduler's answers, ends neither in a bad join nor in an error that is undefined behaviour. The
test also runs the pool under several schedules, and in each run main finishes with `1`; that main
finishes in every run is outside the logic
({ref "pool-logic-what-the-pool-logic-leaves-open"}[What the library leaves open]).

## Judgements after undefined behaviour
%%%
tag := "pool-logic-judgements-after-undefined-behaviour"
%%%

`Concurrency.Pool` has more judgements than the two of the previous section: in the others, the
judgements with silenced threads, the faulting thread is silenced, takes no further move, and
the other threads go on ({ref "pool-layer-runs-with-silenced-threads"}[Runs with silenced
threads]). Each is named by its judge, which admits, for each faulting move, the lists of events
that the run log may hold in place of the move's events; a model of runs may read those events.
How FVM reads undefined behaviour is told once in
{ref "ideas-undefined-behaviour"}[Undefined behaviour, from one thread to a pool].

The judgement called letter-first, the one with silenced threads whose judge
{name}`FVM.Concurrency.Judge.whole` keeps every event of the faulting move, needs no argument of
its own. It lies between truncation and arbitrary continuation: truncation's reports are among its
reports, and its reports among arbitrary continuation's
({ref "pool-layer-letter-first"}[Letter-first]). So the previous section's result for arbitrary
continuation covers it. A judge that removes events is not bounded above by arbitrary
continuation, which keeps every event of the faulting move. Take a
faulting operation that writes a cell before its bound check fails, and a model that accepts
exactly the runs without that write: every run of arbitrary continuation with the fault holds it,
so the model rejects them all, and it accepts the run from which the judge removed the write. So
the judgement of such a judge may report undefined behaviour that arbitrary continuation does not
({ref "pool-layer-the-events-of-a-faulting-move"}[The events of a faulting move]).

For these judgements, then, the logic proves a result of its own: a program proved with error
assertions by kind reports no undefined behaviour with silenced threads, for every judge and every
model ({name}`FVM.Concurrency.PSpec.not_reportsJ`).

The argument is a property of the pool alone ({name}`FVM.Concurrency.not_reportsJ_of_reach`). The
first thread to be silenced is silenced at a fault of kind {name FVM.Memory.ErrKind.ub}`ub`, taken
from a configuration reached with no thread silenced yet, which ordinary reachability reaches. If
no such fault is reachable, no thread is ever silenced, and the fault that a report needs does not
exist. Pool adequacy supplies that hypothesis, so the silenced runs need no invariant of their own.

# Ghost state
%%%
tag := "pool-logic-ghost-state"
%%%

The assertions of a pool specification take two arguments that the configuration does not record:
the thread's specification index and its ghost view. This part says where they come from.

## Ghost components
%%%
tag := "pool-logic-ghost-components"
%%%

Some facts a proof needs are not in the configuration: which code a thread runs, which thread may
join which, or which threads are members of a barrier
({ref "pool-layer-the-barrier-object"}[The barrier object]). The logic keeps them as ghost state
beside the configuration, which only the pool's moves change, and gives each thread a view of it.
Rather than one logic per kind of ghost state, the logic is stated once, over any _ghost
component_ ({name}`FVM.Concurrency.PGhost`).

A component gives the following. The middle column says what the invariant's proof uses each for,
and the last what the default component of the next section puts there:

:::table +header
*
  * a component gives
  * used for
  * at the join permissions
*
  * its state, and each thread's specification index
  * the index selects each thread's assertions
  * the indices, and who may join each thread
*
  * each thread's view of the state, its ghost view
  * the argument `v` of the thread's assertions
  * the permissions to join that the thread holds
*
  * what a spawn passes the child, and the views after it
  * a spawn: the parent's and the child's assertions at their new views
  * some of the parent's permissions; the parent gains the permission to join the child
*
  * the right to join a thread, and the view after a join or a detach of it
  * a join: which postcondition the joiner receives; a detach: the right it consumes
  * holding the thread's permission, which a join or a detach consumes
*
  * what its state says of a configuration: its agreement with it
  * the invariant's agreement clause; no bad join or failed detach
  * each permission is held by an existing thread, for another existing thread neither joined nor
    detached
*
  * how a step may end, for the thread's index and view
  * a step keeps the agreement
  * any end
:::

The last row is there because a step changes its thread's status, which a component's agreement
may read. So the law for a step need keep the agreement only for the ends that the thread's view
allows, and the specification proves, in its field {name FVM.Concurrency.PSpec.ends}`ends`, that
its steps end only so. At the join permissions every end is allowed, and
{name FVM.Concurrency.PSpec.ends}`ends` holds by default; at the components with barriers or
rendezvous, the ends allowed are those of the component's end condition, which the thread's slots
set ({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule],
{ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]).

*Barrier requests.* The component's own moves answer the barrier requests, so the component,
rather than the specification, says what a thread at a request must hold. Every component gives
three more things for barrier requests, rendezvous requests among them, each trivial at the join
permissions; the library's other components, for barriers, for rendezvous and for both, are where
they matter ({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule],
{ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule],
{ref "pool-logic-barriers-and-rendezvous-together"}[Barriers and rendezvous together]):

- resources that the ghost state holds, which the invariant's split counts beside the threads'
  (none; at the components with barriers or rendezvous, what those objects hold);
- the assertion of a thread blocked at a barrier request, in place of its `Wt` ({name}`False`);
- what its own moves, the barrier moves, need of the specification's assertions, which the
  specification proves in its field {name FVM.Concurrency.PSpec.ob}`ob` (nothing).

The laws say what each kind of move does to the ghost state, and each gives a case of the
invariant's proof:

- *the start* agrees with a pool of one thread, gives every id the start thread's index, until a
  spawn chooses another for the id it creates, and holds nothing: the invariant at the start;
- *a step, a spawn, a join, a detach and a wake-up* keep the agreement and the resources that the
  component holds: the agreement clause and the split after each move;
- *views and indices:* only the views of the moving thread and of a spawned child change, and the
  index of an existing thread stays: the other threads' assertions keep their arguments;
- *a spawn* of either kind: the id that a running thread gives its next creation, which no thread
  has, is _fresh_ for that thread's view, and a spawn's triple, by its form, is stated for fresh
  ids: the spawn case. Freshness belongs to the spawner: a component whose view names the
  thread's next child, as a count of creations does, holds that count to the thread's in its
  agreement, and another id that no thread has need not be fresh. At the join permissions, an id
  is fresh when the view holds nothing for it, such as a right to join it;
- *a join or a detach:* the right to join a thread names that thread's index, and is held only for
  another thread, one that exists and has been neither joined nor detached: the join and detach
  cases, and no bad join or failed detach;
- *a barrier move* keeps the agreement, changes only the moving thread's view, passes resources
  only between that thread's assertion and the component, and takes no fault: the barrier case,
  and no barrier fault.

Every theorem of the previous part holds for every component, so a new one proves only its laws.

## Join permissions
%%%
tag := "pool-logic-join-permissions"
%%%

The default component, {name}`FVM.Concurrency.joinGhost`, records each thread's specification
index and who holds the right to join each thread. A thread's ghost view is the _join permissions_
it holds ({name}`FVM.Concurrency.Perms`): each names a thread and that thread's index. Permissions
change at a spawn, a join and a detach only:

- *a spawn* gives the parent the permission to join the child, at the index chosen for it; the
  parent may also pass some of its own permissions to the child, so that a thread can join a
  sibling;
- *a join* consumes the joiner's permission, and hands the joiner the joined thread's postcondition
  at the index that the permission names;
- *a detach* consumes the detacher's permission too, and hands it nothing: the detached thread's
  postcondition goes to no one, and the resources it describes stay with that thread.

The index in the permission is what makes a join informative. In the lock, main's join of `A`
receives `A`'s postcondition at index `wa`, "the result is `1`", because `wa` was chosen when main
spawned `A`.

The ghost state records one holder per permission, and a thread blocked on a join or a detach
holds the permission of the thread it names. With the agreement clause of the table, a permission
is held by an existing thread for another existing thread neither joined nor detached. So the bad
joins are excluded: joining oneself, joining a thread not created yet (ids are values that a
program can compute), and joining a thread already joined or detached; so are the failed detaches,
of a thread not created yet, joined or detached already ({ref "pool-layer-waits"}[Waits]).

The detach must consume the permission. If the detacher kept it, it could join the thread later,
and a join of a detached thread is a bad join; or it could pass the permission to a child, which
could join it. Consuming it makes a detach the last use of the right, as a join is. A detach of
oneself, which the pool allows, has no rule:
{ref "pool-logic-what-the-pool-logic-leaves-open"}[What the library leaves open] says why.

The tests check that this is not vacuous. On small programs, each of the bad joins and a second
detach is reached; since pool adequacy would exclude it, no specification of those programs
satisfies the invariant at their start under the oracles with which it is reached, and the tests
prove that too.

## Barriers and the phase rule
%%%
tag := "pool-logic-barriers-and-the-phase-rule"
%%%

At the join permissions, a thread at a barrier has the assertion {name}`False`. A step's triple then
shows that no step from the thread's assertion makes a barrier request, and no configuration that
satisfies the invariant has a thread at a barrier. So, by adequacy, if some interleaving under the
threads' oracles takes a thread from a start to a barrier request, no specification at the join
permissions has its invariant hold at that start under those oracles. Yet a program whose threads
meet at a barrier relies on it: after a phase, a thread reads what another wrote before it. The
library's second component, {name}`FVM.Concurrency.barGhost`, gives a thread at a barrier an
assertion, and lets a barrier pass resources between its members.

*The barrier operations.* A barrier counts its members in phases
({ref "pool-layer-barriers"}[Barriers]). A thread creates one by a request that names the number
of members, whether the barrier is strict and whether it keeps exit order; a member arrives, with
an arrival key, and, by default, waits for the current phase to complete and leaves once it has;
or it drops, leaving the members for good. Each operation is a barrier request, which the thread's
step makes and the pool's next move of the thread answers
({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]). An arrival that waits takes two:
the answer to the arrive request leaves the thread at a wait for a phase, a request of its own,
which a later move answers once the phase has completed: the thread's leave. A thread may also test
a phase, which never waits, and free the barrier; this section takes both up after the arrivals
that do not wait.

An arrival and a drop each have a kind, which changes nothing in the pool's run: a model of runs
reads it off the event ({ref "pool-layer-the-barrier-object"}[The barrier object]). An arrival
_synchronises_ by default, and a drop of kind {name FVM.Concurrency.DropKind.sync}`sync` does: it
orders its thread's earlier events before what the threads waiting for the phase do once the phase
completes. One of kind {name FVM.Concurrency.DropKind.unsync}`unsync` _synchronises with
nothing_: it orders nothing among the members, so the graph of a run has no barrier edge from it
({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]); it still
counts toward the phase, and an arrival of this kind still waits unless it says otherwise.

Apart from its kind, an arrival may also not wait, letting its thread run on; and it may name the
count of arrivals, members gone not counting, that completes its phase. A strict barrier asks its
members to agree on the key of each phase; a barrier with exit order asks that no member arrives
once another has dropped, and none drops while the phase has arrivals. Strictness serves a language
whose members must reach the same instance of a barrier, which the key names, so that a mismatch,
or a member that never comes, is the program's error; exit order serves a group whose members must
all reach each phase while none has ended
({ref "pool-layer-the-barrier-object"}[The barrier object]). An operation that breaks the
barrier's rules faults:

- an arrival, a drop, a test or a free that names no barrier, or a barrier freed;
- a member that dropped arriving or dropping again;
- a key mismatch at a strict barrier;
- an arrival naming a count other than the one an earlier arrival of the phase named;
- with exit order, an arrival after a drop, or a drop while the phase has arrivals;
- an operation that asks one of the checks that read the barrier's state, off by default, and
  fails it: a bound on the pending count, a test of the phase before, not completing its phase or
  not exceeding what the phase still expects; this section takes them up later, and
  {ref "pool-layer-the-barrier-object"}[The barrier object] states when each faults;
- a pool _stuck_ with a thread waiting at a strict barrier: no thread can move by the other rules,
  a thread waiting on a condition counting as able to. Another deadlock is a _stop_, an end of the
  run without a fault ({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]).

*The barrier protocol.* The program's request names only the number of members, whether the
barrier is strict and whether it keeps exit order. The proof of the step that makes it chooses the
rest, as it chooses a spawned child's index: the _barrier protocol_ of the barrier
({name}`FVM.Concurrency.BarProtocol`), fixed from then on. The barrier counts one member per
_slot_, numbered from `0`: a right to arrive at the barrier, held by one thread at a time. The
barrier protocol gives the number of phases that every slot goes through and, for each phase `n`
and slot `s`, two assertions on resources: `pre n s`, what the holder of slot `s` hands in when it
arrives with it at phase `n`, and `post n s`, what it takes out when it leaves. Its one obligation
is the _phase rule_: at each phase, what all the slots hand in, separately, entails what they all
take out ({name FVM.Concurrency.BarProtocol.phase_rule}`phase_rule`). A thread may hold several
slots of one barrier, as the barrier's creator holds them all at first, but it arrives with one
only while every other slot of that barrier that it holds has its phases over, and drops one only
when it holds no other slot of that barrier.

The rule covers an arrival that waits for its phase and names no count, of either kind, so that a
phase is every slot handing in once and taking out once: of the options that an arrival carries
({name}`FVM.Concurrency.ArrOpt`), its kind is free, and whether it waits and the count it names
are at their defaults and it is an arrival ({name}`FVM.Concurrency.ArrOpt.WaitsNoCount`); its
change to the pending count is the protocol's amount for its slot, none in a protocol without
transactions ({ref "pool-logic-pending-counts"}[Pending counts]). An arrival that names a count can
complete a phase before every slot has handed in, so a thread making one has the assertion
{name}`False` ({ref "pool-logic-what-a-generalised-phase-rule-needs"}[What a generalised phase rule
needs]).

An arrival that does not wait is covered too ({name}`FVM.Concurrency.ArrOpt.ArrivesNoWait`). Its
thread runs on, and its slot stays _pending_:
arrived at the phase, not yet out ({name}`FVM.Concurrency.BarSlot`). The thread takes its share
out with a _test_ of the phase that answers true ({name}`FVM.Concurrency.BarReq`, the request
`test`): a test answers at once, true once the phase has completed and false before, and never
waits ({ref "pool-layer-the-barrier-object"}[The barrier object]). On a true answer the thread
takes out `post` as a leave would, by the specification's leave obligation; on a false one it
resumes with nothing, so it may poll. A pending slot's entry in the thread's view sits past every
phase, so the thread can neither arrive again with the slot nor drop it before it is out; the
level rule and the end of a thread read it at the phase after
({name}`FVM.Concurrency.BarProtocol.nextAt`), so its holder neither ends nor waits at a phase of
the same or a lower level while the next phase needs the slot. The rights a pending owner is
issued for the next phase are lent to its slot and reach its view at the true test, when their
phase is open. The test module
`FVM.Tests.Concurrency.PoolLogic.TxPoll` proves a producer that polls: main arrives at a barrier
with a pending count without waiting, a child that holds the completion right writes a cell and
completes, main polls until the test answers true, takes the cell, and hands it into a second
barrier, from which a reader takes it out and reads the write. `TxPollTwoPhases` does it over two
phases, the second phase's right reaching main at its first true test.

_Provisional_ (CONTRIBUTING, "Stability tiers"): the rule's lemma for the checks that read the
barrier's state, {name}`FVM.Concurrency.BarOk.spend_txOut_false`, has no language user yet; the
field {name FVM.Concurrency.BarProtocol.polls}`polls` that serves them,
{name}`FVM.Concurrency.BarProtocol.ArrAsks` and {name}`FVM.Concurrency.BarProtocol.upSum` are
stable, since the rule's agreement states them.

An arrival, waiting or not, may also ask the checks that read the barrier's state: a bound on the
pending count, a test of the phase before, not exceeding what its phase still expects, and, if it
does not wait, not completing its phase. Each check's fault is the language's undefined behaviour,
and the rule shows that none can happen, from what the ghost state knows of the phase, under the
conditions the arrival's assertion states ({name}`FVM.Concurrency.BarProtocol.ArrAsks`). Not
exceeding needs nothing: the arriving slot has not handed in yet, so the phase's arrivals are not
all in. A bound must be at least what the slots raise the pending count by together
({name}`FVM.Concurrency.BarProtocol.upSum`): the count is what the slots that handed in raised,
less what the spent rights lowered, so it stays within that amount either way. That is also the
least bound the rule admits: it does not see the order of the hand-ins and spends, so it covers
both extremes, and a smaller bound that the program's order would keep the count under is refused.
A test of the phase
before needs the slot to have left that phase by a test of its own: the protocol says which slots
_poll_ which phases ({name}`FVM.Concurrency.BarProtocol.polls`), arriving there without waiting,
and the barrier keeps the mark of a true test of the phase before until the current phase completes,
which the agreement reads ({name}`FVM.Concurrency.BarOk`). A wait's leave leaves no such mark, so a
slot that waited at the phase before cannot ask for the test: such an arrival faults where a barrier
that counts a wait as the observation does not ({ref "pool-layer-the-barrier-object"}[The barrier
object]), a limit of the library
({ref "pool-logic-what-the-pool-logic-leaves-open"}[What the library leaves open]). Not completing
needs the thread to
hold another member slot of the barrier at the phase, which keeps its arrivals from being all in; a
waiting arrival holds none, by the level rule, so it does not ask it. A completion may ask a bound
too, under the same condition: after it the count is what the slots that handed in raised, less
what the spent rights lowered, its own included ({name}`FVM.Concurrency.BarOk.spend_txOut_false`);
the other three checks read arrivals only. The test module
`FVM.Tests.GpuKit.LogicChecks` proves a launch in which one thread creates a barrier of two phases
whose slot polls both, arrives at each without waiting asking a bound, a test of the phase before
and no excess, while a child it spawns completes the phase asking the same bound; its siblings
test the barrier by parity with observer rights carried by a launch barrier's phase and hand them
back, and the creator then frees it: no barrier fault in any run.

A thread may also test a barrier it is not a member of. A protocol's _observer rights_
({name}`FVM.Concurrency.BarProtocol.observers`, at {name}`FVM.Concurrency.BarProtocol.oIdx`) are
ghost entries past the completion rights, held past every phase. They go to the creator and pass
at a spawn as slots do. A test made with one answers like any test, takes nothing out and leaves
the right with its holder; no arrival or drop takes it, and it binds its holder to no phase. What
the observer may read afterwards reaches it through another barrier. The test module
`FVM.Tests.Concurrency.PoolLogic.TxObservers` proves one producer and two pollers: the pollers test
the producer's barrier as observers, then meet main at a second barrier, which hands one of them
the cell main took out.

A protocol may make its observer rights carry a phase instead
({name}`FVM.Concurrency.BarProtocol.obsGate`, false by default, so that existing protocols are
unchanged). It takes effect when the barrier's over slots move and it has a member
({name}`FVM.Concurrency.BarProtocol.obsPhased`). An observer right's entry is then
{name}`FVM.Concurrency.BarProtocol.obsAt` `m`: the phase `m` its holder tests next, idle there as a
member slot's entry is, until the right is done with the phases, when it is past every phase as an
ungated right always is. A gated right binds its holder like an idle slot (the level rule, a
thread's end), and a meeting carries it like one. The test request has a third case: the holder of a
gated right at phase `n`, before the last, tests with a selector that selects `n`, follows the level
rule at the level of phase `n` (its waiting is a spin) and has its assertion at both answers. A true
answer moves the right to `obsAt (n + 1)`; a false one changes nothing. In exchange, a member
arrives at a phase `n` after the first only while holding every observer right of the barrier, each
at `n` or later ({name}`FVM.Concurrency.BarProtocol.ObsGate`, part of
{name}`FVM.Concurrency.BarProtocol.ArrAsks`). So no observer is lapped
({name}`FVM.Concurrency.BarOk.obs_lag`): a right at phase `n` has the barrier at `n` or `n + 1`,
which is what {name}`FVM.Concurrency.BarSel.answer_of_selects` needs for a parity test to answer
whether phase `n` has completed. It holds whether an arrival or a completion closes the phase,
since a phase closes only once every member slot has arrived at it, and each arrival passed the gate
(the invariant {name}`FVM.Concurrency.BarProtocol.ObsLag`, field `lag` of
{name}`FVM.Concurrency.BarOk`).

The gate is a deviation from the exact form, in which each observer right is only at phase `n` or
later, wherever it is held ({name}`FVM.Concurrency.BarProtocol.ObsGateAt`, which the proofs below
the rule use). The rule sees only the arriving thread's view, in which a right another thread holds
does not show, so the gate asks the arriving thread to hold every right. It is sound for what the
logic proves, and it restricts. At a gated barrier with an observer right, no member waits at a
phase after the first: each right is then at that phase, and the waiting arrival's level rule, at
the level of the phase, reads the right it holds and refuses. Every later arrival is therefore one
that does not wait, made by a thread that holds every observer right; so while a spinner holds its
right at such a phase no other member arrives there, and the spinner is released by completions, or
by arrivals it makes itself before it tests. The exact form needs a lower-bound witness of each
right's phase, minted by the observer and carried like a done right; the library does not
provide it.

A thread that holds two gated rights of one barrier at the same phase can test neither: the test's
level rule at one right reads the other, at the same phase, and refuses, and only a test moves a
gated right on. So before a free, which needs every right past every phase, the rights are spread
over threads, each testing its own, until every one has been tested through the phases left.

Entries move from a parent to a child at a spawn, and through a barrier's phase between its
members, siblings included. At an arrival a member may hand in observer rights of other barriers
for the phase to carry: they leave its view, held by no thread, and at its leave (or true test)
each member's share joins its view. What each slot may hand in and take out is the
specification's ({name}`FVM.Concurrency.BarSpec`, its fields `carryIn` and `carryOut`), with the
obligation that some partition of what was handed in gives each slot its share; by default nothing
is carried. The leave obligation receives the share, and with it the fact that the share holds
observer rights of other barriers only ({name}`FVM.Concurrency.BarView.Carried`), as each hand-in
does, so the barrier left is none of them. The test module
`FVM.Tests.Concurrency.PoolLogic.TxObserverCarry` passes an observer right between two sibling
threads through another barrier's phase. A phase carries observer rights only.

The combined component of barriers and rendezvous carries the same way: its specification
({name}`FVM.Concurrency.SyncSpec`) has the same three fields and the same leave obligation, and a
specification in the phase rule keeps what its phases carry when it becomes a combined one. So a
GPU kernel launch, whose threads are all the host's children and so siblings of one another, can
hand observer rights between its threads through a launch barrier's phase. The test module
`FVM.Tests.GpuKit.LogicCarry` does: one thread creates a barrier, hands its observer rights in at a
launch barrier's first phase, the others take one each out and poll the new barrier with it, and
hand them back at the second phase. A sibling's specification names that barrier by the id the
pool gives a thread's first creation. The test writes its specification in the phase rule
({name}`FVM.Concurrency.BarSpec`), whose creation clause holds for every id the creator's view
holds nothing of, since that view does not count creations; its proof cannot use that id, so the
creating thread checks it before handing its rights in. A specification written at the combined
component is asked the creation at the id the pool gives alone, and needs no such check
({ref "pool-logic-barriers-and-rendezvous-together"}[Barriers and rendezvous together]).

A free ({name}`FVM.Concurrency.BarReq.free`) ends a barrier, and every later request on it faults
({ref "pool-layer-the-barrier-object"}[The barrier object]). The rule allows a thread to free a
barrier once it holds every entry of it: each member's slot, with every phase over, and each
observer right ({name}`FVM.Concurrency.BarView.HoldsAll`); a gated observer right is past every
phase only once tested through each phase left, and a thread holding two at one phase can test
neither, so the rights are spread over threads before the free, each testing its own. No other
thread then holds an entry of the barrier or waits at one of its phases, and none of its rights is
in transit through another barrier's phase; since every request on a barrier needs an entry of it,
no later request reaches the freed one. The thread resumes without the barrier's entries
({name}`FVM.Concurrency.BarView.clear`). A slot its member dropped is held by no thread, so a
barrier one of whose members has left cannot be freed under the rule. In
`FVM.Tests.GpuKit.LogicCarry` the creating thread frees its barrier once the launch barrier's
second phase has handed both observer rights back; a variant that frees it before handing them
out breaks the rule, and its runs stop when a sibling's test faults on the freed barrier.

An arrival that synchronises with nothing, and waits as the rule asks, hands in only pure facts, on
the empty resource ({name}`FVM.Concurrency.BarProtocol.handIn`): nothing orders what it would hand
in before the other members' leaves, as nothing orders what a parent would pass at an unordered
spawn. Its holder may still take out memory at its leave, since the synchronising arrivals that
handed that memory in are ordered before every leave of the phase. A barrier whose arrivals all
synchronise with nothing, with a protocol that moves no resource, then only makes its members wait
for one another, ordering nothing between them; at a strict barrier they also agree on a key.

The barrier holds what is handed in until the phase completes, then what is to be taken out, until
each member has left. The rule is sound because a phase of the arrivals that the rule covers
completes only once every member has arrived: the move that completes it finds every member's `pre`
with the barrier, and exchanges them all for the `post`s, which the members then take out one by
one. A member takes out only its own `post`, which need not be what it handed in: one member's
`post` may hold what several others handed in. And since `pre` and `post` read nothing but
resources, what the barrier holds survives every thread's step, as any resource outside the stepping
thread's does, with no stability asked.

The barrier protocol gives two more things. At a strict barrier, it gives the key that each
phase's arrivals carry. And it gives each phase a _level_, a number: a thread may wait at a phase
only if every other slot it holds whose phases are not over has its _next phase_, the one it
arrives at next, at a higher level. This _level rule_ keeps the pool from being stuck, as the end
of this section shows.

Levels belong to phases rather than to barriers so that a thread may alternate between barriers.
With phase `n` of one barrier at level `2 * n` and of another at `2 * n + 1`, a thread that holds a
slot of each arrives at them in turn: at each arrival, its other slot's next phase is one level
higher. With one level per barrier, its first two arrivals would ask each barrier's level to be
higher than the other's.

*The tree reduction.* The test module `FVM.Tests.Concurrency.PoolLogic.PhaseRule` shows a barrier
handing cells from one worker to another, in a program that sums in a tree four inputs `v 0` to
`v 3`, which are parameters of the program. Main creates a strict barrier of four members, holding
its four slots, whose barrier protocol has two phases, and spawns four workers, passing worker `j`
slot `j` and cell `j` at its spawn. Each worker `j` writes `v j`, its input, into its cell and
arrives. After phase `0`, each even worker adds its partner's cell into its own, and every worker
arrives again. After phase `1`, worker `0` adds cell `2` into cell `0`, and every worker drops its
slot and finishes. Main joins the four workers and returns cell `0`. The barrier protocol, which
takes the inputs as parameters as the program does, moves the cells:

:::table +header
*
  * phase
  * slot `j` hands in
  * slot `j` takes out
*
  * `0`
  * cell `j`, holding its input
  * slot `0`: cells `0` and `1`; slot `2`: cells `2` and `3`; the others: nothing
*
  * `1`
  * slots `0` and `2`: their two cells, the first holding the pair's sum; the others: nothing
  * slot `0`: all four cells; the others: nothing
:::

Notice that a member takes out what others handed in: slot `0` takes out cell `1` at phase `0`,
and cells `2` and `3` at phase `1`. At each phase the rule is a reassociation of the same four
cells. Worker `0` ends with all four, and its postcondition hands them to main at the join. So the
module proves that whenever main finishes, its result is the sum of the inputs, in every
interleaving; that no two threads are ever about to run steps that access the same cell, since a
step accesses only cells that its thread owns; and that no barrier operation fails.

*Slots in the ghost state.* A slot is a right, as a join permission is, and a spawn passes the
child some of the parent's slots, as it passes permissions. The ghost state records each slot's
holder and its _slot state_: before its next arrival, or arrived at a phase and not yet left it; a
dropped slot has none. A thread's ghost view at this component is its join permissions and its
slots, each with its barrier protocol and the number of phases its holder has arrived at. The
component's agreement with a configuration adds to the join permissions' that each barrier matches
its slot states: its arrivals of the current phase are as many as its slots waiting at it, its
members gone as many as its slots gone, and a thread waits for a phase exactly when a slot that it
holds waits there ({name}`FVM.Concurrency.BarsOk`). As with permissions, slots are ghost state
rather than resources of the memory.

*What a barrier request asks.* A thread blocked at a barrier request has the assertion that this
component gives, since the component's own move answers the request
({ref "pool-logic-the-pool-specification"}[The pool specification]). A specification at this
component is written with {name}`FVM.Concurrency.BarSpec`: the shared resource, the assertions,
those with a ghost view taking the thread's slots beside its join permissions, and the obligations
of a pool specification, plus the obligation of the wait for a phase in the list that follows.
{name}`FVM.Concurrency.BarSpec.toBarPSpec` makes it a pool specification at this component. The
assertion at each request is:

- *create:* for every id at which the thread holds no slot, such as the new barrier's, there is a
  barrier protocol of the requested count and strictness, whatever the exit order, such that the
  thread's assertion at its resumption holds with every slot of the new barrier, at phase `0`;
- *arrive:* the thread holds a slot `s` of the barrier, at phase `n`, whose phases are not over; it
  carries the phase's key at a strict barrier and follows the level rule; and it owns `pre n s`,
  on the empty resource if it synchronises with nothing, beside its `Wt` at the wait for phase
  `n`, with the slot moved on a phase;
- *wait for a phase:* the specification's `Wt` at that wait; once the phase completes, the leave
  hands it `post n s`, and the specification proves that the two together give its assertion at
  the resumption, the obligation that this component sets;
- *drop:* the slot is the thread's only one of that barrier, its phases are all over, the
  barrier's protocol does not let its over slots move at a meeting
  ({name}`FVM.Concurrency.BarProtocol.moves` is false, its default;
  {ref "pool-logic-entries-carried-by-a-meeting"}[Entries carried by a meeting]), and the
  assertion at the resumption holds without it. A thread that dropped may not arrive at the
  barrier or drop again, so it may keep no other slot of the barrier.

A step also ends only as the slots allow, by the _end condition_
({name}`FVM.Concurrency.BarEndOk`): a thread finishes, or blocks on a join, only once every slot
it holds has its phases over, and no step ends at a wait for a phase, which only the answer to an
arrival leads to, nor at a rendezvous request, which the phase rule does not cover. Otherwise a
slot whose phases are not over could stay with a thread that never arrives, and the argument at
the end of this section that the pool is never stuck would fail. At this component, the end
condition is the last row of the table of
{ref "pool-logic-ghost-components"}[Ghost components]: a specification written with
{name}`FVM.Concurrency.BarSpec` states it in the postconditions of its step triples, and the field
{name FVM.Concurrency.PSpec.ends}`ends` follows from them.

*What it proves.* The invariant's split now counts, beside the threads' assertions, what the
barriers hold, and the barrier moves keep it by the exchange that the phase rule allows. So
adequacy holds at this component, with every result of
{ref "pool-logic-adequacy-and-safety"}[Adequacy and safety].

No barrier fault is reached ({name}`FVM.Concurrency.BarPSpec.no_bar_fault`). A thread arrives or
drops only with a slot, so at a barrier that exists, and not after its own drop. At a strict
barrier, its arrival carries the barrier protocol's key; its arrival names no count; and it drops
only after the last phase, when no member can arrive any more, so exit order is kept.

The last fault, a pool stuck with a thread at a strict barrier, needs the levels, in the proof of
the component's law for its moves. Two threads that each hold a slot of two barriers `b` and `c`,
the first waiting at a phase of `b` and the second at a phase of `c`, would wait for each other for
good. The level rule forbids it. The first thread's slot of `c` has not arrived at the phase that
the second waits at, so that phase is the slot's next one, and likewise for the second thread's
slot of `b`. So the rule asks, at the first thread's wait, the phase of `c` to be of a higher level
than the phase of `b`, and at the second's wait the reverse.

In general, if a thread waits for a phase that has not completed, some slot of that barrier has not
arrived at it, so that phase is the slot's next one. By the end condition, its holder has not
finished and does not wait for a join, since that slot's phases are not over; nor does it wait for
a rendezvous meeting, since at this component no thread does
({name}`FVM.Concurrency.Cfg.NoMeetWait`). It runs, waits on a condition, makes a detach or a
barrier request other than a wait for a phase, or waits to leave a phase that has completed, and
each keeps the pool from being stuck; or it waits for another phase that has not completed. By the
level rule, that other phase has a lower level than the slot's next one, the phase waited for at
the start. So each thread in the chain of waits waits at a lower level than the one before it, and
the chain ends, by induction on the level, at a thread that can move.

The argument holds at a barrier that is not strict too, where a stuck pool would be a stop rather
than a fault: the invariant excludes it there as well, but no theorem states that for the
configurations that a run reaches.

## Rendezvous and the meeting rule
%%%
tag := "pool-logic-rendezvous-and-the-meeting-rule"
%%%

At the join permissions and at the barriers' component, a thread at a rendezvous request has the
assertion {name}`False`, so a program whose threads meet at a rendezvous has no proof there, though
a meeting, like a barrier's phase, may pass resources between its members. The library's third
component, {name}`FVM.Concurrency.rdvGhost`, gives a thread at a rendezvous request an assertion,
under the _meeting rule_, the phase rule's counterpart for meetings.

*What a rendezvous does.* The pool's rendezvous ({ref "pool-layer-rendezvous"}[Rendezvous]) holds
several meetings at once. A thread arrives with an arrival key, a member list, the threads it meets,
itself among them, and a payload, the value it brings; the pending arrivals with one key and one
member list form a meeting. It completes once each listed member has arrived or quit, and each
member that arrived leaves with the meeting's gather: each arrived member with its payload, in
member order. A quit leaves the rendezvous for good: the thread counts as arrived at every meeting
that lists it, and is absent from what they gather.

*What its flags are for.* A rendezvous has a barrier's two flags, strictness and exit order, which
the language sets at each creation
({ref "pool-layer-the-rendezvous-object"}[The rendezvous object]). Strictness serves a language
whose members must reach one meeting together, the key naming which one, so that a clash, or a
deadlock at a meeting, is the program's error. Exit order serves groups whose members must all reach
each meeting while none has ended. The rendezvous's faults
({ref "pool-layer-the-rendezvous-object"}[The rendezvous object]), with the pool's two own
({ref "pool-layer-rendezvous-in-the-pool"}[Rendezvous in the pool]), are:

- an arrival or a quit at an id that names no rendezvous;
- a thread that has quit arriving or quitting again;
- an arrival whose member list does not name its thread;
- at a strict rendezvous, a clash: an arrival whose list shares a thread that has not quit with a
  pending arrival's list, and differs from it in list or key (the protocol's nesting excludes it:
  *Nested member lists*, further on);
- with exit order, an arrival whose list names a thread that has quit, or a quit while an arrival
  pends at a meeting that lists the quitting thread;
- a pool stuck with a thread waiting for a meeting of a strict rendezvous, as at a strict barrier;
  at a rendezvous that is not strict, such a deadlock is a stop.

*The rendezvous protocol.* The proof of the step that creates a rendezvous chooses its _rendezvous
protocol_ ({name}`FVM.Concurrency.RdvProtocol`), fixed from then on, as a barrier's creation chooses
a barrier protocol. The protocol lists the rendezvous's members by thread id, and a finite number of
meetings, numbered from `0`, each with the key and the member list that the program passes it and a
level (*Levels per meeting*, further on). For meeting `j` and member `t`, it gives `pre j t v`, the
resource that `t` hands in when it brings payload `v`, and `post j t g`, the one it takes out of a
meeting that gathered `g`.

The protocol's order of meetings is not an order in time: meetings whose lists share no member may
be open together and complete in either order. It is each member's order: a member arrives at the
meetings it attends one after the other, in that order, and leaves each only once it has completed.
The pool numbers meetings as they open instead
({ref "pool-layer-the-rendezvous-object"}[The rendezvous object]), in an order that depends on the
run, and a thread waits for its meeting by the pool's number; so the ghost state records the pool's
number of each protocol meeting once it opens.

*Slots and the count of creations.* The rendezvous counts arrivals by thread id, so its slots are
named by its members: slot `t` is the right of thread `t` to arrive, and only thread `t` arrives
with it. As at a barrier, the creator holds every slot at first, and a spawn passes some to the
child. A slot records how many of the protocol's meetings are _behind_ it; a meeting _ahead_ of it
is a later one that lists its member, who arrives with the slot at the first meeting ahead, which is
then behind it. And since the protocol names its members before they exist, a member must be spawned
as the very thread the protocol named: a thread's ghost view also holds its _count of creations_,
which names its next child ({ref "pool-layer-thread-ids"}[Thread ids]), and a spawn's triple is
stated for that id alone.

*Members that end early.* A language whose meetings wait only for the members that have not ended
asks for a quit at each thread's end, and its member lists may still name a member that has ended,
such as a list of the whole group. So the protocol gives, for each meeting, the members that
_attend_ it, those that arrive at it, in member order
({name FVM.Concurrency.RdvProtocol.live}`live`): all its listed members unless it says otherwise. A
member gets past a meeting it does not attend only by quitting, so it arrives at no later meeting. A
quit is allowed only once every meeting ahead of the member's slot is one it does not attend
({name FVM.Concurrency.RdvProtocol.Quits}`Quits`), and, with such a meeting ahead, only at a
rendezvous without exit order: with exit order, the arrivals at that meeting, whose list names the
member, would fault once it has quit. Attendance is fixed with the protocol, at the creation, so its
proof must know then which members will have ended by each meeting
({ref "pool-logic-what-the-pool-logic-leaves-open"}[What the library leaves open]).

*The meeting rule.* The protocol's central obligation is the meeting rule
({name FVM.Concurrency.RdvProtocol.rule}`rule`): at each meeting, whatever payloads its attending
members bring, what they hand in, separately, entails what they all take out of the gather those
payloads make. It is asked for every choice of payloads because the arriving thread's run chooses
its payload, possibly from its oracle; the protocol constrains it only through `pre`. A protocol
whose `pre` and `post` are pure facts about the payloads and the gather lets values alone travel.

*The trio.* A small protocol recurs in the rest of this section: at the end condition, the nested
lists, the members known gone, the levels and the stuck pool. Main creates a strict rendezvous
without exit order, its first creation, so of id main's child `0`
({ref "pool-layer-thread-ids"}[Thread ids]). Its members are main itself, `M`, and main's children
`1` and `2`, `A` and `C`, which the protocol names before they exist; main then spawns them, passing
each its own slot, and `C` quits at once, as a thread that ends before the group's first meeting
does. What the members hand in does not matter here. Meeting `0` is the whole group's; meetings `1`
and `2` each name `C`, as a smaller group's list may name a member that has ended, and share only
`C`: they are there to show a member known gone. The meetings are:

:::table +header
*
  * meeting
  * member list
  * attending
  * level
*
  * `0`
  * `[M, A, C]`
  * `M` and `A`
  * `0`
*
  * `1`
  * `[M, C]`
  * `M`
  * `1`
*
  * `2`
  * `[A, C]`
  * `A`
  * `1`
:::

Notice the run: `M` and `A` meet at meeting `0`, which completes once `C` has quit; then `M` arrives
at meeting `1` and `A` at meeting `2`, and each completes at its one arrival, since `C` has quit.
`C`'s slot has the three meetings ahead, none of which `C` attends, so `C` may quit at once. After
meeting `0`, `A`'s slot has meeting `2` ahead, but not meeting `1`, which does not list `A`.

*The end condition.* A slot with a meeting ahead must stay with a thread that will move; otherwise
the meeting could wait for good on a slot held by a thread that has finished or waits for a join,
and the argument that the pool is never stuck would fail. So a step ends only as the _end condition_
({name}`FVM.Concurrency.RdvEndOk`) allows: a thread finishes, or blocks on a join, only once no slot
it holds has a meeting ahead; no step ends at a wait for a meeting, which only the answer to an
arrival leads to; and no step makes a request to a barrier, which this component does not cover.
In the trio, main may neither finish nor join a thread before it has passed on `A`'s and `C`'s
slots and arrived at meeting `1`.

*Nested member lists.* A strict rendezvous's protocol must exclude a clash, so it asks that the
member lists _nest_ ({name FVM.Concurrency.RdvProtocol.uniform}`uniform`): of two meetings whose
lists share a thread, the members attending the later one are all listed at the earlier, unless each
thread the two lists share is known gone at one of them (*Members known gone*, further on). A group,
then one of its members alone, nests; so does a group, then the same group with one more member that
does not attend, such as one that has ended. In the trio, meetings `0` and `1` share `M`, the one
member attending meeting `1`, which meeting `0` lists; meetings `0` and `2` share `A`, likewise.
Meetings `1` and `2` share only `C`, and `A`, which attends meeting `2`, is not listed at meeting
`1`: they do not nest, and the trio's protocol is admitted only because `C` is known gone at one of
them, here at both.

Nesting refuses pairs that then meet as a group of four, or that regroup into other pairs, and at a
strict rendezvous the pool clashes there in some run, unless something other than the meetings
orders the groups. Once `W` and `X` have met as the pair `[W, X]`, `W` may arrive with
`[W, X, Y, Z]` before `Y` arrives with `[Y, Z]`: the two lists share `Y`, which has not quit, and
differ, so `Y`'s arrival is a clash, as is `W`'s if `Y` arrives first. Only a run in which both
pairs complete before any arrival at the group avoids it, and no meeting orders that. A program
whose groups grow or regroup so uses a rendezvous that is not strict, where the protocol does not
ask for nested lists. Where a barrier's phase, the shared memory or a spawn orders the groups, the
pool does not clash there, yet the rule refuses the program all the same, as it does for a quit that
something other than the meetings orders (further on).

*Members known gone.* Lists that share only a thread that has quit cannot clash, since a clash
counts only threads that have not quit, and the order of the meetings can tell such a quit
({name}`FVM.Concurrency.RdvProtocol.GoneAt`). Member `u` is _known gone_ at meeting `j` when each
member attending `j` is listed at an earlier meeting that lists `u` and that `u` does not attend,
not necessarily the same meeting for each. Each such member attends that earlier meeting too, since
a quit would keep it from `j`, and leaves it only once it has completed, which needs `u`'s quit,
since `u` never arrives there. So in every run, `u` has quit before any arrival at `j`.

In the trio, `C` is known gone at meetings `1` and `2`: `M` and `A`, the members attending them, are
each listed at meeting `0`, which lists `C` and which `C` does not attend. So meetings `1` and `2`
need not nest. Without meeting `0`, the two lists share `C`, known gone at neither, and do not nest,
so the protocol is refused; and the pool would clash if `A` arrived with `[A, C]`, then `M` with
`[M, C]`, both before `C` quit. The test module `FVM.Tests.Concurrency.PoolLogic.RdvGone` proves
such meetings, the quit ordered by an earlier meeting of the whole group, and runs two lists that
share only the member that quits, with nothing ordering its quit, into a clash.

Nested lists, with this exception, exclude a clash. Take an arrival and a pending one at two
different meetings whose lists share a thread that has not quit. That thread is known gone at
neither meeting, since each has an arrival, so the lists nest. Whichever of the two arriving threads
is at the later meeting attends it, so it is listed at the earlier one and, going through its
meetings in the protocol's order, has left it: the earlier meeting has completed. Yet the other
arrival still pends there, so it has not. So arrivals whose lists share a thread that has not quit
are at one meeting, with one member list and key, and none clashes; keys may still differ from one
meeting to the next.

Only the order of the meetings tells the rule that a member has quit. In the trio without meeting
`0`, with the protocol naming `C` as main's child `1` and `A` as its child `2`, main could spawn
`C`, join it, then spawn `A`: the join puts `C`'s quit before both arrivals, and the pool never
clashes. The rule refuses the protocol all the same, and the end condition the join, since main
would block on it while it holds its own slot and `A`'s, each with a meeting ahead. At this
component a join alone never puts a quit first (at the combined one, a join of a steady thread can:
{ref "pool-logic-steady-threads"}[Steady threads: a holder blocked on a join]): each thread that
holds an arriving member's slot, from the creator down to the member, holds it with a meeting
ahead until it passes it on at a spawn or arrives with it, so it blocks on no join meanwhile.
Whatever else puts the quit first, at a strict rendezvous two lists
that share only that member must still nest: a barrier's phase, another object, the shared memory,
or the member's own later spawns, when it quits while it still holds the slots of the members
attending one of the meetings and passes them on afterwards.

*Levels per meeting.* As at barriers, levels order the waits, here one per meeting, on the scale of
the barriers' phases. As with barriers, a thread may alternate between two rendezvous, with meeting
`j` of one at level `2 * j` and of the other at `2 * j + 1`. A thread arrives at a meeting only if
every other slot it holds, of any rendezvous, has every meeting ahead of it at a higher level than
that meeting: the level rule ({name}`FVM.Concurrency.RdvView.LevelOk`). So a thread never waits at a
meeting that still waits for a member whose slot it holds. In the trio, had main arrived at meeting
`0` before spawning `A`, it would hold `A`'s slot, with meeting `0` ahead at level `0`, not higher:
the rule refuses that arrival, which would leave main waiting for good for a thread it has not
spawned.

The level rule does not read the slot a thread arrives with, so it says nothing of a member waited
for at meeting `j` whose own slot waits at an earlier meeting of the same rendezvous, still open. A
barrier has no such case: its phases come one at a time for all its slots, so a slot missing at the
phase waited for has that phase as its next one, and the level rule puts any wait of its holder at a
lower level. Meetings of different groups may be open at once, so for that case the protocol asks
that levels never decrease along each member's meetings: of two meetings that list a thread, the
later is of a level at least the earlier's
({name FVM.Concurrency.RdvProtocol.level_mono}`level_mono`).

Without that order, a chain of waits could close into a cycle, though every arrival follows the
level rule. At a rendezvous that is not strict, let meeting `0` list `t` and `u`, at level `5`, and
meeting `1` list `t` and `w`, at level `1`; let a meeting of a second rendezvous list `u` and `w`,
at level `3`; each thread holds only its own slots. Then `w` may wait at meeting `1` for `t`, `t` at
meeting `0` for `u`, and `u` at the second rendezvous for `w`. Each arrival follows the level rule:
`t` holds no other slot, `u`'s other slot is due at level `5`, higher than `3`, and `w`'s at level
`3`, higher than `1`. The link that rises is `w`'s wait for `t`, whose own slot waits at the earlier
meeting `0`, of the higher level `5`; `level_mono` refuses the protocol, since `t`'s meetings go
from level `5` down to `1`.

The protocol asks this order of every rendezvous, strict or not, though at a strict one nested lists
already exclude the case while the earlier meeting is open, as they exclude a clash. So the example
is not strict: there, meetings `0` and `1` share `t`, and `w`, which attends meeting `1`, is not
listed at meeting `0`.

*What a rendezvous request asks.* The assertion at each request
({name}`FVM.Concurrency.rdvRequestAssn`) is:

- *create:* a protocol of the requested strictness and exit order, and the thread's assertion at
  its resumption at the new rendezvous's id, holding every slot of it, with no meeting behind, its
  count of creations moved on;
- *meet:* the thread holds its own slot; the arrival is at the first meeting ahead of it, one the
  thread attends, with that meeting's key and member list, and follows the level rule; and the
  thread owns what it hands in with the payload it brings, beside its `Wt` at the wait for the
  meeting, whatever number the pool gives it, with that meeting now behind the slot. An arrival has
  a kind, as at a barrier, and one that synchronises with nothing hands in only pure facts, on the
  empty resource;
- *wait for a meeting:* the specification's `Wt`. Once the meeting completes with gather `g`, the
  leave hands the thread `post j t g`, and the fact that `g` lists the meeting's attending members
  with some payloads, the thread's own entry being the one it brought; the specification proves that
  these give its assertion at its resumption, its control applied to `g`
  ({name}`FVM.Concurrency.rdvObligation`). That fact ties the gather to a payload the run chose,
  which `post`, fixed at the creation, cannot name;
- *quit:* the thread holds its own slot and may quit, as *Members that end early* says, and its
  assertion at the resumption holds without the slot.

{name}`FVM.Concurrency.RdvSpec` writes a specification at this component from its parts, as
{name}`FVM.Concurrency.BarSpec` does at the barriers': each step's postcondition states the end
condition, and the leave of a meeting is an obligation of its own.

*Why the rule is sound.* A slot waiting at meeting `j`, having brought `v`, leaves `pre j t v` with
the rendezvous until the meeting completes with gather `g`, then `post j t g` until its member
leaves. A meeting completes only once each attending member has arrived and each other member has
quit. So the move that completes it, the last attending member's arrival or the last absent member's
quit, finds the `pre` of every attending member with the rendezvous, at the payloads they brought,
and exchanges them all for the `post`s of the gather, by the meeting rule; each member then takes
out its own. A quit may complete several meetings at once, each one the thread was the last missing
member of; a slot waits at one meeting at a time, so no member attends two of them, and the rule
applies to each apart.

*What it proves.* Adequacy holds at this component, with every result of
{ref "pool-logic-adequacy-and-safety"}[Adequacy and safety], and none of the faults listed under
*What its flags are for* is reached ({name}`FVM.Concurrency.RdvPSpec.no_bar_fault`). A member
arrives or quits only with its slot, which its quit gives up: so at a rendezvous that exists, never
after its quit, and it quits once. Its arrival's member list is the protocol's, which lists it. With
exit order, a member quits only with no meeting ahead, so no arrival pending or to come names it. At
a strict rendezvous, the nested lists exclude a clash.

The stuck fault needs the end condition and the levels ({name}`FVM.Concurrency.MeetsOk.no_stuck`).
A thread waiting for a meeting that has not completed waits for a member that has neither arrived
nor quit, and whose slot has not got past the meeting. Either that slot waits at an earlier meeting
of the same rendezvous, which lists the member and so, by `level_mono`, is of a level at most this
one's; or the slot has this meeting ahead, so by the end condition its holder has neither finished
nor blocked on a join: it runs, waits on a condition or for a detach, or makes a request, each able
to move; or it waits at a meeting of a lower level, by the level rule. No thread waits for a phase,
since this component covers no barrier.

In the trio, `M` waiting at meeting `0` for `A` finds `A` able to move, since a wait elsewhere would
be at a level lower than `0`, and `C` too, until it quits. In general, each link of the chain lowers
the level, or keeps it and moves to an earlier meeting of one rendezvous, so an induction on the
level, then on the meeting, ends the chain at a thread that can move.

*A butterfly sum.* The test module `FVM.Tests.Concurrency.PoolLogic.RdvRule` proves, for every input
and under every schedule, that four peers, spawned by main after it creates a strict rendezvous, sum
their inputs `v 0` to `v 3` in two rounds: in round `k`, peer `l` adds the payload of peer
`l xor 2^k` to its running value. Meeting in pairs would be refused, since the pairs of round `1`
cross those of round `0`, so each round is one meeting of all four, from whose gather each peer
reads its partner's payload. Only pure facts about the payloads are handed in and taken out. Every
peer ends with `v 0 + v 1 + v 2 + v 3`, and no barrier fault is reached, the stuck fault included.

## Barriers and rendezvous together
%%%
tag := "pool-logic-barriers-and-rendezvous-together"
%%%

Each of the two components covers one object: at the barriers', a rendezvous request has the
assertion {name}`False`, and at the rendezvous's, a request to a barrier has it. A program whose
threads meet at both, such as the threads of a group that wait at the group's barrier and meet in
smaller groups at collective operations, needs one component that holds both ghost states,
{name}`FVM.Concurrency.syncGhost`.

A thread's ghost view there is its join permissions, its slots of both kinds and its count of
creations, which a creation of either kind moves on. Its assertion at a request to a barrier is the
phase rule's, and at a rendezvous request the meeting rule's, with one exception, a barrier's
creation. The phase rule's creation holds for every id its view holds nothing of, since that view
does not count creations, but here the count names the id the pool gives, the thread's id extended
by its count, as a spawn's child is named, and the creation's assertion is asked at that id alone
({name}`FVM.Concurrency.barNewAssn`). So a thread's specification can say which barrier its
creation makes, and a sibling's specification can name a barrier its parent or a sibling created,
with no check of the id at run time. The specification owes the leaves of both kinds. The end
condition joins the two: a thread finishes, or blocks on a join, only once no slot it holds has a
phase or a meeting ahead, a join of a steady thread aside
({ref "pool-logic-steady-threads"}[Steady threads: a holder blocked on a join]).

*The level rule across kinds.* Each rule's levels order only its own kind, so a pool can be stuck
across kinds. Let threads `A` and `B` each hold one slot of a barrier of two members and their own
slot of a rendezvous whose one meeting lists both. If `A` arrives at the barrier's phase while `B`
arrives at the meeting, the phase waits for `B`'s barrier slot and the meeting for `A`, for good.
Yet each kind's own rule lets both arrivals through: `A` holds no other barrier slot and `B` no
other rendezvous slot, so neither rule has a slot to read.

The component adds the _level rule across kinds_ ({name}`FVM.Concurrency.BarCross`,
{name}`FVM.Concurrency.RdvCross`), on one scale for phases and meetings. A thread arrives at a phase
only if every meeting ahead of each rendezvous slot it holds is of a higher level, and at a meeting
only if the next phase of each barrier slot it holds whose phases are not over is of a higher level.
In the deadlock, `A`'s arrival asks the meeting to be of a higher level than the phase, and `B`'s
the reverse, so one of the two is refused. With each kind's own rule, a thread thus waits only while
every other slot it holds, of either kind, is next due at a higher level.

The test module `FVM.Tests.Concurrency.PoolLogic.SyncRule` proves such a program. Main creates a
strict barrier of two members, whose one phase is at level `1`, and a strict rendezvous of members
`A` and `B`, whose one meeting is at level `0`, and passes each thread its rendezvous slot and a
barrier slot. Each meets with list `[A, B]`, adds up the gather, then arrives at the barrier; both
end with the sum, and no barrier fault is reached, a pool stuck at either object included
({name}`FVM.Concurrency.SyncPSpec.no_bar_fault`). Notice the levels: each meets while its barrier
slot is due at the higher level `1`, and arrives at the barrier once its rendezvous slot has no
meeting ahead, so an arrival at the barrier before the meeting, `A`'s in the deadlock, is refused.

*Why no pool is stuck.* A chain of threads, each waiting at a phase or a meeting for the next, goes
down: from one kind to the other in level, by the level rule across kinds, and within a kind by that
kind's own argument. So it ends at a thread that can move ({name}`FVM.Concurrency.sync_no_stuck`).
The proof runs each kind's argument one level at a time, by a strong induction on the level. At
level `L`, a kind's argument takes two facts as hypotheses: no thread waits at a lower level, and no
holder of a slot of this kind due at `L` waits at the other kind. The first is the induction's
hypothesis; the second follows from it, since the level rule across kinds puts such a holder's wait
at a lower level.

A thread may also wait for a phase without blocking: it arrives without waiting, then tests the
phase until a test finds it completed, running on in between. Such a thread _spins_ at the phase
({name}`FVM.Concurrency.SpinsAt`): it waits for no phase and no meeting, the phase is its
barrier's open phase, it holds what it may test the phase with (its slot pending at the phase, or its
observer right at the phase), and it keeps the level rule of a thread waiting there, but at those
entries. That rule is a hypothesis, which the specification of its test provides from the thread's
view, since an arrival that does not wait asks for none: for a thread that tests through its slot
pending at the phase, the spinning follows from it ({name}`FVM.Concurrency.SpinsAt.of_pend`). For a thread that tests through an observer right that carries a
phase, the phase rule's test gives it ({name}`FVM.Concurrency.SpinsAt.of_obs`): the test asks the
level rule at the right, and no arrival laps the right, so the phase it spins on is the open one;
only the level rule across kinds, which the test does not ask, stays the specification's. The chain argument holds with spinners counted as waiters at
their phase, the barriers' step stated for every open phase that is not full
({name}`FVM.Concurrency.BarsOk.progress_level`, {name}`FVM.Concurrency.MeetsOk.progress_level`):
in a pool where every thread that can move spins, none can ({name}`FVM.Concurrency.sync_progress`),
so a pool with a thread that can move has one that can and does not spin
({name}`FVM.Concurrency.exists_live_not_spinning`), and, when no thread waits on a condition, a pool
with a thread ready to move has one ready to move that does not spin
({name}`FVM.Concurrency.exists_ready_not_spinning`). A pool whose threads that can move all spun
would never be stuck, yet no thread would get on; the levels rule it out. That gives the premise of
the fair measure rule ({ref "pool-layer-termination-of-pool-runs"}[Termination of pool runs]) that a
helper exists, not the helper: a thread ready and not spinning is one at a ghost state that the pool
invariant gives only as existing, so a termination proof defines its helpers on the configuration,
and the rank, the helper's distance and the premises on the moves stay that proof's.


Since levels belong to phases and meetings, a thread may alternate between the kinds, provided the
levels rise along its order. In a loop whose round `j` is meeting `j` of a rendezvous at level
`2 * j`, then phase `j` of a barrier at `2 * j + 1`, each arrival finds the other slot due one level
higher; the test module `FVM.Tests.Concurrency.PoolLogic.SyncLoop` proves such a loop of two threads
for every number of rounds.

A specification at this component is written with {name}`FVM.Concurrency.SyncSpec`, as one at the
meeting rule's is with {name}`FVM.Concurrency.RdvSpec`. One written with
{name}`FVM.Concurrency.BarSpec`, for a program that meets at barriers only, becomes one here whose
threads hold no rendezvous slot, with what its phases carry
({name}`FVM.Concurrency.BarSpec.toSyncSpec`), where the level rule across kinds holds at once; so
the rules a library proves at this component, such as the launch rule of GPU kernel launches
({ref "gpu-kit-the-launch-rule"}[The launch rule]), serve that program too.

## Steady threads: a holder blocked on a join
%%%
tag := "pool-logic-steady-threads"
%%%

_Provisional_ (CONTRIBUTING, "Stability tiers"): the relation `jn` of this section's agreements, the
steady threads and their module `PoolLogic.SyncRule.Steady` have no language user yet. No front end
reaches the steady threads: {name}`FVM.Concurrency.SyncSpec.toSyncPSpec`, and so the launch rule,
names none, so a specification that uses them is written at {name}`FVM.Concurrency.SyncPSpec`
directly.

The end condition of the combined component lets a thread block on a join only once no slot it
holds has a phase or a meeting ahead. So a thread that hands a piece of work to a helper, waits for
the helper's result with a join, and brings the result to its next meeting cannot be proved: across
the join it holds its rendezvous slot, whose meeting is ahead. The condition serves the argument
against a stuck pool, which needs each holder of a slot that is not over to be able to move or to
wait at a lower level, and a join has no level. The join is harmless, though, when the thread it
waits for never waits at a join, a phase or a meeting: in a stuck pool, where no thread can move,
that thread could move.

*Join holders.* The agreements of the barriers and of the rendezvous take a relation `jn` between a
holder and the thread it waits to join ({name}`FVM.Concurrency.BarsOk`,
{name}`FVM.Concurrency.MeetsOk`): a holder of a slot that is not over is neither finished nor
blocked on a join, except a join `jn` admits. With no join admitted, the default, they are the
agreements of the earlier sections. The combined agreement at `jn` is
{name}`FVM.Concurrency.SyncOkJ`, and {name}`FVM.Concurrency.SyncOkAll` is it at no join. The
argument against a stuck pool takes one hypothesis on `jn`, {name}`FVM.Concurrency.Cfg.JoinsLive`:
each thread that a holder may so wait for, while the join of it cannot move, exists and can move
itself. In a stuck pool no thread can move, so no holder is blocked on such a join, and the
induction on levels runs as before. At the default the hypothesis holds by itself
({name}`FVM.Concurrency.Cfg.joinsLive_none`), and the lemmas fill it in.

*Steady threads.* The combined component's last parameter names the indices of the threads that
the specification makes _steady_: `syncGhost X cy rc (some q)`, and `SyncPSpec p X cy rc (some q)`;
with `none`, the default, nothing changes. A thread of an index that `q` names is never blocked on
a join, never waits for a phase or a meeting, and never makes a request that would make it wait
there, an arrival that waits or a meet ({name}`FVM.Concurrency.Status.Steady`,
{name}`FVM.Concurrency.SteadyOk`); it may hold slots, arrive at a barrier without waiting, test,
create, drop and spawn. In exchange, a thread that is not steady may block on a join of a steady
thread while it holds slots of both kinds that are not over, when it holds the steady thread's join
permission ({name}`FVM.Concurrency.steadyJn`). The end condition reads both from the thread's index
and view ({name}`FVM.Concurrency.SyncEndOkS`): a steady thread's step ends as
{name}`FVM.Concurrency.SteadyEnd` says, and every thread's as {name}`FVM.Concurrency.SyncEndJoin`
says. The agreement is {name}`FVM.Concurrency.SyncOkJ` at the joins that `steadyJn` admits,
together with {name}`FVM.Concurrency.SteadyOk` ({name}`FVM.Concurrency.SyncOkS`).

Every law of the component holds at `some q`, so {name}`FVM.Concurrency.SyncPSpec.no_bar_fault`
holds there too ({name}`FVM.Concurrency.syncGhostS_bar_fault`). In a stuck pool, a steady thread
that a holder waits to join has not finished, since the join cannot move, and its status is
steady, so it can move ({name}`FVM.Concurrency.SteadyOk.joinsLive`): that is
{name}`FVM.Concurrency.Cfg.JoinsLive` at {name}`FVM.Concurrency.steadyJn`. A steady thread may
still wait on a condition or at a detach, which the pool counts as able to move
({ref "pool-logic-what-the-pool-logic-leaves-open"}[What the library leaves open], _Progress_), so
a thread joining it may wait there for good: a stop that no theorem excludes, as for any wait on a
condition.

The test module `FVM.Tests.Concurrency.PoolLogic.SyncSteadyRun` proves such a program, at
`sd := some never`, where `never` names the helpers' role. Main, a member, creates a strict barrier
of two slots, whose one phase is at level `1`, and a strict rendezvous of itself and `A`, whose one
meeting is at level `0`. It spawns `A`, passing it a barrier slot and `A`'s rendezvous slot, and
then a helper `H` with an input `v`, passing nothing. It blocks on the join of `H` while it holds
its own barrier slot and rendezvous slot, neither over; with `H`'s result it meets `A`, bringing
that result, arrives at the barrier and finishes. `H` finishes with `v + 1`; `A` meets main, takes
its payload, arrives and finishes with it. Under every schedule every thread that has finished ends
with `v + 1`, and no barrier or rendezvous fault is reached, a pool stuck at either included. Notice
main's join: without steady threads the end condition forbids it, since main's barrier slot has its
phase ahead (`join_not_endOk` in the test). `FVM.Tests.Concurrency.PoolLogic.SyncSteady` checks the
end condition on both sides of the line it draws: a member may block on a join of a helper
whatever slots it holds, and on a join of another member only with every slot over; a helper never
blocks on a join, never arrives waiting and never meets.

## Hand-overs: joining a thread spawned by a thread joined
%%%
tag := "pool-logic-hand-overs"
%%%

_Provisional_ (CONTRIBUTING, "Stability tiers"): the hand-overs, the parameter `hd` of the combined
component and of {name}`FVM.Concurrency.SyncSpec`, and their modules `PoolLogic.Logic.Hand` and
`PoolLogic.SyncRule.Hand` have no language user yet.

A thread that finishes holding the join permissions of threads it did not join loses them
({ref "pool-logic-join-permissions"}[Join permissions]): nobody may join those threads. So a
program in which the root spawns `A`, `A` spawns `B` and finishes without joining it, and the root
then joins `A` and `B`, has no proof: the root never holds `B`'s permission. A hand-over lets the
joined thread pass such permissions to its joiner, together with its postcondition; which ones
it passes is fixed by its index, as its postcondition is.

The combined component's last parameter names the hand-overs: `syncGhost X cy rc sd (some es)`,
`SyncPSpec p X cy rc sd (some es)` and `SyncSpec p X (some es)`; with `none`, the default, nothing
changes. For each index `x`, `es x` names the permissions that a finished thread of index `x` hands
over ({name}`FVM.Concurrency.estOf`, none when `es x = none`). The rule has three parts:

- *the end*: the step that finishes a thread of index `x` holds what `x` hands over in its view
  ({name}`FVM.Concurrency.HandEnd`, part of the end condition {name}`FVM.Concurrency.SyncEndOkH`;
  in a {name}`FVM.Concurrency.SyncSpec`, its field
  {name FVM.Concurrency.SyncSpec.hands_end}`hands_end`);
- *the join*: a join moves them to the joiner ({name}`FVM.Concurrency.Ghost.joinH`), whose view
  after the join is its own without the joined thread's permission, with them besides
  ({name}`FVM.Concurrency.syncJoined`, {name}`FVM.Concurrency.Perms.handed`); the specification's
  `join` resumes the joiner at that view. A detach hands nothing over;
- *the agreement* ({name}`FVM.Concurrency.SyncOkH`) adds that no chain of holders comes back
  ({name}`FVM.Concurrency.Ghost.Acyclic`), so a joiner never receives its own permission
  ({name}`FVM.Concurrency.HoldOk.joinH`), and that every finished thread not joined yet holds what
  it hands over ({name}`FVM.Concurrency.EstOk`).

Every law of the component holds at `some es` ({name}`FVM.Concurrency.syncGhostH_ok_join`,
{name}`FVM.Concurrency.syncGhostH_view_join` and the other moves), so the pool logic's theorems
hold there: adequacy, {name}`FVM.Concurrency.no_join_fault`, and
{name}`FVM.Concurrency.SyncPSpec.no_bar_fault`. In the example, `A`'s index hands over `B`'s
permission; `A` finishes holding it, and the root's join of `A` resumes it with `B`'s permission, so
its join of `B` is a good join.

The rule has three limits.

- *By index.* `es x` names fixed thread ids, so every thread of index `x` hands over the
  permissions of the same threads. Threads that share an index cannot each hand over a child of
  their own, unless the index names the child (an index type that carries the child's id).
  Hand-overs per thread, which that would not need, are not given.
- *No race freedom.* The memory binding's race freedom for the combined component is proved at
  its defaults ({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]), so
  a program proved with hand-overs has no race-freedom theorem.
- *In a launch.* GpuKit's launch rule lifts the hand-overs, and a launched thread's index hands
  nothing over, since its joiner is the host: a launched thread cannot leave a child to the host.

The test module `FVM.Tests.Concurrency.PoolLogic.SyncHandRun` proves the example as a program at
`SyncSpec prog Role (some es)`: under every schedule, the invariant holds at the start through
{name}`FVM.Concurrency.SyncSpec.init`, no join, barrier or rendezvous fault is reached, the root's
join of `B` included, and the root ends with `3`, `A`'s `1` plus `B`'s `2`.
`FVM.Tests.Concurrency.PoolLogic.SyncHand` follows the ghost state along the same moves and checks
the line the hand-over draws: without it, the root never gets `B`'s permission, and a thread that
hands nothing over is joined as before.

## Entries carried by a meeting
%%%
tag := "pool-logic-entries-carried-by-a-meeting"
%%%

A barrier's entries do not always stay with the thread that created the barrier or move only to
the threads it spawns. In a group whose members elect one of them, a program may want the elected
member to arrive at a barrier, complete its phase or free it, whoever is elected: the election
decides at run time which thread holds which entry. At the combined component, a rendezvous
meeting may carry barrier entries between its members. Each member hands some entries in with its
arrival, and each takes out a share of what the attending members handed in. The share may depend
on the meeting's gather, as an election's leader is read off the gather.

What a member may hand in and take out is the specification's, keyed by the rendezvous protocol, as
for a barrier phase ({name}`FVM.Concurrency.RdvCarry`). It has three parts: `meetIn`, what a
member may hand in with a given payload; `meetOut`, what it takes out of a given gather; and
`meet_split`, the obligation that, whatever payloads the members bring, some partition of what they
handed in gives each member what it may take out. The partition is indexed by thread ids
({name}`FVM.Concurrency.BarView.SharesL`). By default nothing is handed in. An arrival hands in
entries the thread holds and sees, of the kinds a meeting may carry
({name}`FVM.Concurrency.BarView.MCarried`): idle slots, unspent completion rights of the open
phase, observer rights, and slots whose phases are over of a barrier whose protocol lets them move
({name}`FVM.Concurrency.BarProtocol.moves`). None of these changes while it travels, since a phase
that waits for an idle slot or an unspent right cannot complete without it. A member hands
something in only at a meeting all of whose members attend it, so that a meeting that carries
entries is completed by an arrival, never by a quit. The member's leave of the meeting takes out its
share, with what `meetOut` says of it, and resumes with the share in its barrier view.

An entry in transit stays held by a thread ({name}`FVM.Concurrency.BarGhost.mtransit`). It is held
by the member that handed it in until the meeting completes, then by the member whose share holds
it ({name}`FVM.Concurrency.BarGhost.reassign`), until that member leaves the meeting
({name}`FVM.Concurrency.BarGhost.mreveal`). Meanwhile no thread's view shows it
({name}`FVM.Concurrency.BarGhost.mview`): no thread uses it, and the completion, which changes its
holder, changes no view. Since the entry is held all along, the argument against a stuck pool still
holds. Its holder waits at the meeting, and the level rule across kinds at the arrival placed the
meeting at a lower level than the entry's next phase. That serves both the member that handed the
entry in and the one that takes it out, since they wait at the same meeting. A drop asks the
protocol's over slots not to move, so no member that dropped a barrier gets one of its slots back.
The component's agreement keeps what is in transit ({name}`FVM.Concurrency.MeetCarryOk`).

A meeting carries no memory. An arrival that synchronises with nothing hands in pure facts only,
since nothing orders the hander's earlier accesses before the receiver's. Memory travels only in a
synchronising meeting's `pre` and `post`.

The test module `FVM.Tests.Concurrency.PoolLogic.MeetViews` follows the ghost state of one slot
through a meeting. When the slot is handed in, it stays with the member that handed it in but
leaves that member's view. The share-out gives it to the receiver, still hidden, and the receiver's
leave shows it in the receiver's view. The test module `FVM.Tests.Concurrency.PoolLogic.MeetCarry`
proves an election. Two threads meet, and the gather elects the one with the larger input. One of
them hands in the slot and the completion right of a barrier whose over slot may move, and the
share-out gives both to the leader. The leader spends the right, arrives, completing the phase,
leaves the barrier and frees it. For every input and under every schedule, the leader finishes only
after its free, and no barrier or rendezvous fault is reached. `FVM.Tests.GpuKit.LogicMeetCarry`
proves the same election at a kernel launch.

## Pending counts
%%%
tag := "pool-logic-pending-counts"
%%%

_Provisional_ (CONTRIBUTING, "Stability tiers"): the lemmas of the phase rule for completion
rights, such as {name}`FVM.Concurrency.BarProtocol.full_rule`,
{name}`FVM.Concurrency.BarProtocol.spent_all` and {name}`FVM.Concurrency.barGhost_step_spend`, and
the module `PoolLogic.TxRule` have no language user yet. What a language states its protocol with,
the protocol's fields and {name}`FVM.Concurrency.ArrOpt.Completes`, is stable.

A phase may wait for transactions as well as for its members, through its pending count
({ref "pool-layer-the-barrier-object"}[The barrier object]), and the phase rule covers it. A barrier
protocol's transaction fields ({name}`FVM.Concurrency.BarProtocol`) fix the amount each slot raises
with its arrival (`up`), the phase's _completion rights_ (`rights`), each lowering the count by a
positive amount (`down`) and handing in a resource (`give`), and what a slot hands in with its
arrival (`hand`). Balance: the slots raise what the rights lower. The transaction rule turns what
the slots and the rights hand in into the slots' `pre`, which the phase rule redistributes
({name}`FVM.Concurrency.BarProtocol.full_rule`). Defaults make every protocol written without
these fields a protocol without transactions.

A right is a ghost slot of its barrier past the members', one per right and phase in two banks
that phases use in turn ({name}`FVM.Concurrency.BarProtocol.rIdx`). The rights of phase `0` go to
the barrier's creator at the creation; those of each later phase go to the holder of the slot that
owns them (`owner`), at its arrival at the phase before, and become usable when it leaves that
phase, or at its true test when it did not wait. A protocol with rights is not strict, and its
levels rise from phase to phase. A thread passes a right at a spawn as it passes a slot, and
spends it with a _completion_
({name}`FVM.Concurrency.ArrOpt.Completes`): an operation on the pending count alone, which lowers
the count by the right's amount, hands in its resource and does not wait. Any thread that holds the
right may make it, a member or not. It may name a bound on the count, as an arrival may; the rule
asks the same of it, a bound of at least what the slots raise the count by together, which is the
least it admits, as for an arrival, and the count after a completion stays within that amount
({name}`FVM.Concurrency.BarOk.spend_txOut_false`). The rule covers a completion that names no count
and asks none of the checks that read arrivals only: its options pin `need`, `noComplete`,
`needTested` and `noExcess` to their defaults, on purpose, since the barrier reads none of them at a
non-arrival, so a completion that sets one gets the assertion {name}`False`, and so would a field
added to the options later. A right counts as a slot at the phase for the
level rule, so its holder neither waits at a phase of the same or a lower level nor finishes before
spending it.
That keeps a pool from sticking at a phase whose count is pending: the holder of an unspent right
can always move. Nor does a member drop holding a right: it drops after the last phase, holding no
other entry of the barrier, and by then every right is spent, so no right is lost with a member
gone.

_The judgement._ The barrier's agreement with its ghost state counts the pending count as what the
slots waiting at the phase raised less what the spent rights lowered. A complete phase has every
slot arrived, so every slot raised its amount, which balance makes what all the rights lower. Its
count is zero, so the spent rights lowered as much. Each lowers a positive amount, so every right
was spent ({name}`FVM.Concurrency.BarProtocol.spent_all`). The members leaving the phase take out
what the phase rule gives them, from all that the slots and the rights handed in.

The test module `FVM.Tests.Concurrency.PoolLogic.TxPool` proves a toy program with it. Main creates
a barrier of one member and one right, and spawns a child with the right and a cell. The child
writes the cell, then spends the right, handing the cell to the barrier. Main arrives raising the
count by one, waits, and reads the child's write in every schedule; no barrier or join fault is
reached. `FVM.Tests.Concurrency.PoolLogic.TxTwoPhases` does it over two phases: main is issued the
second phase's right at its first arrival and passes it to a second child after it leaves, and
finishes with the sum of the two writes. `FVM.Tests.Concurrency.PoolLogic.TxBound` is `TxPool`
with the child's completion bounded by one: the child may complete before main arrives, the count
then minus one, or after it, the count then zero, and neither leaves the bound. What a completion
means for memory, the writes of its transaction, is the language's: the resource the completion
hands in stands for them.

The accounting of `PoolLogic.TxRule` ({name}`FVM.Concurrency.TxAcct`) judges the same phases on the
barrier object alone, for several phases and for an expectation made apart from an arrival
({name}`FVM.Concurrency.TxAcct.expect`): a complete phase has every completion in
({name}`FVM.Concurrency.TxAcct.full_all`). The barriers' ghost component does not admit an
expectation apart from an arrival. Drops and counts named by arrivals are not covered.

## Agreed groups
%%%
tag := "pool-logic-agreed-groups"
%%%

_Provisional_ (CONTRIBUTING, "Stability tiers"): the module `PoolLogic.AgreedRule`, with its
modules, has no language user yet.

Some programs have several threads write the same value to the same cells with no order between
their writes, as when every member of a group computes the same maximum and stores it. A write needs
the cell in full, and every holder's entry records the cell's value, so the cell cannot be shared
out in fractions: a writer would leave the other holders' entries stale, and a view could not
contain them. The agreed rule keeps the cells in full in the ghost state instead, and gives the
writers tokens.

A thread that holds cells `W` in full opens a group on them with one of its steps. It names the
value `V` each member will write and the number of tokens, and receives all of them. The ghost
state then holds the cells in full, at the values they hold now
({name}`FVM.Concurrency.AgG`, {name}`FVM.Concurrency.AgG.held`). That holder follows the memory
and stays part of its view. A token is not a fraction of the cells: it is an entry of the thread's
view of the groups ({name}`FVM.Concurrency.AgV`), which says the cells, the value, how many tokens
the thread holds and which cells it wrote ({name}`FVM.Concurrency.AgTok`). A thread passes some of
its tokens to a thread it spawns with the spawn's gift ({name}`FVM.Concurrency.AgV.GiftOk`). The
rule sits beside any ghost component: {name}`FVM.Concurrency.agGhost` pairs a component's views and
ghost states with the groups', and its resources held with the open groups' cells.

A specification of the rule ({name}`FVM.Concurrency.AgPSpec`) has the pool specification's fields,
its assertions reading the thread's view of the groups, and names for each step the group it uses.
If the thread holds a token of that group, the step's triple has the group's cells lent beside its
precondition, as the shared resource is, at whatever values they hold, with the fact that the cells
the thread wrote hold `V` ({name}`FVM.Concurrency.AgV.lent`). The postcondition says what the step
did to the groups ({name}`FVM.Concurrency.AgAct`) and gives back what that asks
({name}`FVM.Concurrency.AgAct.back`). A member's step leaves each cell at its old value or at `V`
at its end, and the cells it says it wrote at `V`. The rule checks the values at the step's end,
not each write: a step that writes another value and then `V`, or writes a cell's old value back,
passes, and the run's graph sees those writes. That is a deviation from the exact form, in which
every write to `W` carries `V`; it is sound for the pool, whose steps are atomic, and a write the
graph sees with another value is the client's to rule out. Opening hands cells the thread holds to
a new group. Closing is for a thread that holds
every token, which gets the cells back at the values they hold, knowing that those it wrote hold
`V`. The ghost state keeps, for each thread, the cells it wrote, and its agreement says that a cell
some member wrote holds `V` ({name}`FVM.Concurrency.AgG.Ok`). Each member therefore knows the value
of the cells it wrote, whoever wrote them last, and a read of them returns `V`. Such a read races
with the other members' writes unless the run orders it against them, an order that the route of
{ref "bindings-writes-that-agree"}[Writes that agree] asks for.

A spawn's gift passes tokens at a spawn of either kind, so the child of an unordered spawn gets
tokens and its first step borrows the cells, though the pool logic passes no memory at such a spawn
({ref "pool-logic-the-pool-specification"}[The pool specification]). That is a deviation from the
logic's rule for unordered spawns; the logic's proofs do not need the order, and the run's graph
judges what the child does with the cells.

A step's act changes the ghost state, the stepping thread's view and nothing else
({name}`FVM.Concurrency.AgG.act`). The other moves of the pool are the component's, the groups
unchanged. The invariant ({name}`FVM.Concurrency.AgPInv`) is the pool invariant at
{name}`FVM.Concurrency.agGhost`, and one move keeps it ({name}`FVM.Concurrency.AgPInv.step`), so
adequacy holds for any number of threads ({name}`FVM.Concurrency.AgPSpec.adequacy`,
{name}`FVM.Concurrency.AgPSpec.adequacy_done`). The logic's other guarantees carry over: a thread
error reached satisfies its error assertion ({name}`FVM.Concurrency.AgPSpec.safety`), by kind under
{name}`FVM.Memory.kindQE` ({name}`FVM.Concurrency.AgPSpec.safety_kind`,
{name}`FVM.Concurrency.AgPSpec.fault_kind`); no join fault, nor any barrier or rendezvous fault, is
reached ({name}`FVM.Concurrency.AgPSpec.no_join_fault`,
{name}`FVM.Concurrency.AgPSpec.no_bar_fault`); the scheduler-driven run is safe and reports no UB
({name}`FVM.Concurrency.AgPSpec.run_safe`, {name}`FVM.Concurrency.AgPSpec.safe_no_report`).

The rule proves what a run computes, not that it is free of races, and it gives none of what a
proof of race freedom needs. Two members' writes to one cell are not ordered. The route of
{ref "bindings-writes-that-agree"}[Writes that agree] lets writes of one value to one location go
unordered, but asks each read of a group's cell to be ordered, under the order it is given,
against the other members' writes; a client proves that on the run's graph. The test programs of
this section log no memory events, so they have no graph to judge.

The test module `FVM.Tests.Concurrency.PoolLogic.Agreed` proves two threads. `main` owns a cell,
opens a group on it with two tokens, and spawns a child with one of them. Each then writes `5` into
the cell, with no order between the writes, reads the cell and finishes with what it read. Under
every schedule, each thread finishes with `5`. The same module proves a closing: a thread opens a
group with one token, writes `5`, closes the group, and finishes owning the cell again, which holds
`5`.

## Agreed groups closed at a meeting
%%%
tag := "pool-logic-agreed-groups-closed-at-a-meeting"
%%%

_Provisional_ (CONTRIBUTING, "Stability tiers"): the module `PoolLogic.AgreedMeet`, with its
modules, and the slots' moves it reads ({name}`FVM.Concurrency.RdvSlotMove`,
{name}`FVM.Concurrency.RdvSlotStep`, {name}`FVM.Concurrency.syncGhost_bar_step_slots`) have no
language user yet.

The members of a group often meet before and after they write. Their writes then sit between two
meetings of one rendezvous: an opening meeting, after which they may write, and a closing meeting,
after which every member reads the cells. A token cannot follow that pattern
({ref "pool-logic-agreed-groups"}[Agreed groups]): it moves only at a spawn, so it reaches neither
threads that already run nor, at the end, the thread that should close the group. This rule needs
no token. *The right to write is the right to arrive*: a thread that holds the rendezvous slot of
a member, past the opening meeting and not past the closing one, writes the group's cells. Slots
already move as the meeting rule moves them
({ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]), so nothing
new moves at a meeting.

A plan ({name}`FVM.Concurrency.AgPlan`), keyed by the rendezvous's protocol as the entries a meeting
carries are, names for a closing meeting the group it closes ({name}`FVM.Concurrency.AgMeet`): the
opening meeting, the member that opens the group, its cells `W`, the value `V` its members write
to each cell, its members, the cells each member writes (its write set, every cell of `W` unless
the plan says otherwise), and what each attending member of the closing meeting takes out. The plan
splits `W`, in full at `V`, into those shares. The members attend both meetings, and each cell is in
some member's write set ({name}`FVM.Concurrency.AgPlan.cover`). `V` is a cell's value, so cells
written by different members may hold different values: one group can hold several sets of cells,
each written by its own members with its own values. When every member writes every cell, the
cover follows from the group having a member ({name}`FVM.Concurrency.AgPlan.cover_whole`).

The opener hands `W` in full to the ghost state with one of its steps, before it arrives at the
opening meeting. The ghost state keeps, for each opened group, the values its cells hold now, the
cells each thread wrote, whether the cells were split and which threads took their share
({name}`FVM.Concurrency.AgMG`). Its agreement with the rendezvous's ghost state
({name}`FVM.Concurrency.AgMG.Ok`) reads the members' slots:
- a group not yet opened has its opener's slot before the opening meeting, so a member past that
  meeting, which completed, finds the group opened;
- a cell some thread wrote holds `V`;
- once the slot of a member whose write set holds a cell has reached the closing meeting, that cell
  holds `V`;
- the cells are split only once every member's slot has reached the closing meeting.

A step of the rule ({name}`FVM.Concurrency.AgMSpec`) names what it uses of a group
({name}`FVM.Concurrency.AgMUse`). A writer's step borrows `W` at the values it holds, with the fact
that the cells the thread wrote hold `V` ({name}`FVM.Concurrency.AgMV.lent`); it gives `W` back with
each cell at its old value or at `V` ({name}`FVM.Concurrency.AgMAct.back`), as at the agreed rule.
An arrival owes the groups two facts ({name}`FVM.Concurrency.AgMArrive`): the opener arrives at the
opening meeting only once it opened the group, and a member arrives at the closing meeting only
once it wrote every cell of its write set ({name}`FVM.Concurrency.AgMArrive_whole` restates the
second fact when every member writes every cell). A member's step may still write any cell of `W`,
at `V`. When the closing meeting has completed, every member's slot has reached it, so nobody writes
`W` any more, and every cell, being in the write set of a member that arrived, holds `V`. A thread
whose own slot is past the closing meeting then takes its share out with one of its steps; the
first such step splits `W` as the plan says.

The component ({name}`FVM.Concurrency.agMeetGhost`) is the combined component of barriers and
rendezvous with the groups beside it. Its moves are the combined component's. They move the slots
only as the meeting rule does ({name}`FVM.Concurrency.RdvSlotStep`,
{name}`FVM.Concurrency.syncGhost_bar_step_slots`), which, with the arrival's two facts, keeps the
groups' agreement ({name}`FVM.Concurrency.AgMG.Ok.barStep`). A step's act changes the ghost state
and the stepping thread's view only ({name}`FVM.Concurrency.AgMG.act`). The invariant
({name}`FVM.Concurrency.AgMInv`) is the pool invariant at this component, one move keeps it
({name}`FVM.Concurrency.AgMInv.step`), and adequacy, safety and the absence of join, barrier and
rendezvous faults follow ({name}`FVM.Concurrency.AgMSpec.adequacy`,
{name}`FVM.Concurrency.AgMSpec.safety`, {name}`FVM.Concurrency.AgMSpec.no_join_fault`,
{name}`FVM.Concurrency.AgMSpec.no_bar_fault`), with the runs' safety by kind
({name}`FVM.Concurrency.AgMSpec.run_safe`, {name}`FVM.Concurrency.AgMSpec.safe_no_report`).

A specification is easier to write by its parts ({name}`FVM.Concurrency.AgMSyncSpec`), as the
combined logic's is
({ref "pool-logic-barriers-and-rendezvous-together"}[Barriers and rendezvous together]). Its
step's postcondition after the act ({name}`FVM.Concurrency.agmNextAssn`) names a spawn's child by
the thread's count of creations and says how the step ends; stability is asked of the running, the
finished and the blocked assertion each; the leaves of a phase and of a meeting are fields at full
views. {name}`FVM.Concurrency.AgMSyncSpec.toAgMSpec` derives the rest. A writer knows its view after
its write without deciding again whether it may write ({name}`FVM.Concurrency.AgMAct.view_stay`).

As with the agreed rule, the logic proves what a run computes, and the values are checked at a
step's end, not at each write. Race freedom is not the logic's: a client proves it on the run's
graph ({ref "bindings-writes-that-agree"}[Writes that agree]), where each read of a group's cell
must be ordered against the other members' writes. A writer borrows every cell of the group, so it
may read cells the others are writing, a read that races with their writes.

Memory passes here where the logic's rules for unordered spawns and meetings pass none
({ref "pool-logic-the-pool-specification"}[The pool specification],
{ref "pool-logic-entries-carried-by-a-meeting"}[Entries carried by a meeting]); these are
deviations. Opening and taking a share are a step's acts, not what a meeting carries, and neither
the plan, the arrival owed nor the groups' agreement reads a meeting's kind: the cells reach the
writers across an opening meeting whose arrivals order nothing, and a share reaches a thread
across a closing meeting that orders nothing. A thread that an unordered spawn started, given a
member's slot, writes the cells or takes a share, as the child of an ordered spawn does. The
logic's proofs do not need the order; the run's graph judges the accesses.

The test module `FVM.Tests.Concurrency.PoolLogic.AgreedMeet` gives a plan for a rendezvous of two
members, whose second meeting closes a group on one cell that the first opens, and checks the
rule's pieces on it. A second plan closes, at the same meeting, a group of two cells, each written
by its own member with its own value; a member then arrives at the closing meeting having written
its own cell alone. `FVM.Tests.Concurrency.PoolLogic.AgreedMeetRun` proves a program at a plan of
the first kind, on one cell. `main` owns the cell, creates the rendezvous, spawns `A`, passing it
the cell, then `B`, and finishes. `A` opens the group and arrives at the first meeting; `A` and `B`
then each write `5` into the cell, with no order between the writes, and arrive at the second
meeting; `A` takes the cell back in full,
reads it and finishes with what it read. Under every schedule `A` finishes with `5`, and no
barrier or rendezvous fault is reached.

# Proving a program
%%%
tag := "pool-logic-proving-a-program"
%%%

A client writes a specification, proves one local triple per step and the other obligations,
proves the invariant at the start, and reads its results off pool adequacy. This part gives the
tools for each.

## Specifications on the owned memory
%%%
tag := "pool-logic-specifications-on-the-owned-memory"
%%%

Most specifications, the lock's among them, have assertions about owned resources only. A local
triple's assertion may also read the thread's oracle, its language state and its history of events
({ref "memory-layer-the-local-triple"}[The local triple]); these read none of them, nor any fact
about memory that no one owns. Such assertions are stable under every change of the memory, so the
rest of a pool specification is the same for all of them:

- stability holds, and the guarantees are `True`;
- a thread blocked on a condition has its `Inv` at the resumption, so its wake-up needs nothing.

A _specification on the owned memory_ ({name}`FVM.Concurrency.SSpec`) asks only for the rest: the
shared resource, the assertions, the error assertions, the step triples and the join obligation.
From them it builds the pool specification at the join permissions.

## Moving a specification between programs
%%%
tag := "pool-logic-moving-a-specification-between-programs"
%%%

A program gives the pool four things ({ref "pool-layer-programs-and-pool-configurations"}[Programs
and pool configurations]): a lens, which finds the memory in a thread's language state; its steps;
a hook, which logs the memory events of a step; and its error classifier. A model of runs that
reads memory events needs the hook ({ref "pool-layer-memory-events-in-the-run"}[Memory events in
the run]), but the proofs need not see it. A pool specification reads only the lens and the steps,
so it is also a specification of every other program with the same lens and steps
({name}`FVM.Concurrency.PSpec.transport`). A program with a hook is thus specified by the
specification of the same program without it. The results by error kind carry over only with the
same error classifier.

## The client kit
%%%
tag := "pool-logic-the-client-kit"
%%%

The same small facts recur in every client, and the kit states them once: separation facts, facts
for the step proofs, and consequences of pool adequacy. For instance, when a shared resource is a
fact on the memory beside an owned part, {name}`FVM.Concurrency.withS_guard` splits it, beside a
thread's assertion, into the fact and the owned part, which a step proof can then use apart. The
"guard" in its name is that fact, a condition on the memory, not a guard location of the guard
discipline. The
main consequence of adequacy is mutual exclusion from a cell owned in full
({name}`FVM.Concurrency.adequacy_excl`).

The argument has two steps. The invariant puts the assertions of two distinct threads, neither of
them finished, on separate resources, and two separate resources cannot both own one cell in full.
So if every assertion at some statuses owns a cell in full, two threads are never at such statuses
at once. Finished threads are left out because a finished thread may have been joined, and then its
postcondition lies with its joiner.

The lock's mutual exclusion is this argument. Its critical sections are the controls between taking
and releasing the lock, and each assertion there owns `dc` in full. So the two threads are never
in their critical sections together, in any interleaving, with no reasoning about schedules. The
test module `FVM.Tests.Concurrency.PoolLogic.Mutex` proves it by this argument from pool adequacy,
and `FVM.Tests.Concurrency.PoolLogic.Kit` proves it again from
{name}`FVM.Concurrency.adequacy_excl`.

## Symbolic execution of a step
%%%
tag := "pool-logic-symbolic-execution-of-a-step"
%%%

The step triples are most of a client's work, and the memory layer's symbolic executor `lvcgen` does
their walk ({ref "memory-layer-the-symbolic-executor"}[The symbolic executor]). The pool's triples
are stated with the pool's assertion formers: the shared resource beside an assertion, and the
assertion that a step's end calls for. The module `FVM.Libraries.Concurrency.PoolLogic.VCGen` marks
them for unfolding, so `lvcgen` sees through them, and adds the tactic `ghost_simp`, which evaluates
the join permissions after a spawn, a join or a detach at a given thread.

The lock's two test modules divide the work. `FVM.Tests.Concurrency.PoolLogic.Mutex` states the
specification, proves every step's triple by hand, and reads the results off adequacy. Its steps
call two helper programs, one that takes the lock and one that releases it, and it proves a triple
for each helper once, with the shared resource in it. `FVM.Tests.Concurrency.PoolLogic.Kit`
proves the steps again with `lvcgen`. The executor uses the helpers' triples and those of the
memory's load and store as specifications where a step calls them, and, given the two forms of the
shared resource as hints, proves every step but the spawn. The spawn's postcondition asks for a
choice of the child's index and of the permissions passed to it, which the proof by hand gives: `wa`
and none.

# How the parts fit
%%%
tag := "pool-logic-how-the-parts-fit"
%%%

The proof that one move keeps the invariant, and the results read off it, use the parts of the
specification as follows; the ghost component's laws, and the two obligations it sets the
specification ({name FVM.Concurrency.PSpec.ends}`ends`, {name FVM.Concurrency.PSpec.ob}`ob`), are
in {ref "pool-logic-ghost-components"}[Ghost components]. A detach uses no part, and so has no
row: the triple of the step that makes it already gives the detacher's assertion at the
resumption, and the move only consumes the right to join
({ref "pool-logic-join-permissions"}[Join permissions]).

:::table +header
*
  * part
  * what it asks
  * where it is used
*
  * {name FVM.Concurrency.PSpec.triple}`triple`
  * each step's local triple, with the shared resource on both sides
  * a step: the thread's next assertion, and a spawned child's
*
  * {name FVM.Concurrency.PSpec.guar}`guar`
  * each step changes the memory within its thread's guarantee
  * a step: the change that the other threads' assertions must survive
*
  * {name FVM.Concurrency.PSpec.stable}`stable`
  * each assertion survives the other threads' guarantees
  * a step: the other threads' assertions at the new memory
*
  * {name FVM.Concurrency.PSpec.join}`join`
  * a blocked joiner and the joined thread's postcondition give the joiner's assertion
  * a join
*
  * {name FVM.Concurrency.PSpec.wake}`wake`
  * a thread blocked on a condition that holds has its assertion at the resumption
  * a wake-up
*
  * {name FVM.Concurrency.PSpec.QE}`QE`
  * what holds after a step that ends in a thread error
  * the errors reached
:::

# What the library leaves open
%%%
tag := "pool-logic-what-the-pool-logic-leaves-open"
%%%

The logic does not state or does not prove the following.

- *Permissions through memory.* Join permissions change only at a spawn, a join and a detach; they
  do not pass through memory, and the permissions of a finished thread are lost, unless its join
  hands them over: at the combined component with hand-overs (`syncGhost`'s option `hd`), a
  finished thread hands its joiner the permissions its index names, so a thread may join a thread
  spawned by a thread it joined ({ref "pool-logic-hand-overs"}[Hand-overs: joining a thread spawned
  by a thread joined], with its limits). A program in which
  a thread gets the right to join another only by reading its id from memory is not covered: it
  needs the permissions as resources of the memory, and the memory layer's resources are cells and
  block records only.
- *Memory at an unordered spawn.* The child of an unordered spawn receives no resource. A language
  whose parent orders its earlier accesses before such a child by a fence, an instruction that
  orders accesses without accessing memory, would want a rule that passes the child the memory
  that the fence orders. That needs fences in the logic, and in the order of a run's events from
  which the race freedom is derived
  ({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]); neither has
  them.
- *Detaching oneself.* The pool allows a thread to detach itself, but the logic has no rule for it:
  the detacher's assertion asks it to hold the permission to join the thread it detaches, and no
  thread holds a permission to join itself. A rule would have to take the permission to join the
  detacher from the thread that holds it, if any, which the detacher's ghost view does not
  show.
- *Barriers beyond the phase rule.* The barriers' component gives the assertion {name}`False` to
  an arrival that names a count, to a drop before the member's last phase, and to a drop at a
  barrier whose protocol lets its over slots move at a meeting
  ({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule]). So an early end has
  no rule of its own at barriers: a thread that ends early while it holds barrier slots cannot drop
  one with a phase ahead. It can only hand its slots on first, to a child at a spawn or, at the
  combined component, its idle slots to another member at a meeting that every member it lists
  attends ({ref "pool-logic-entries-carried-by-a-meeting"}[Entries carried by a meeting]). What a
  rule for them needs is the next section's subject. A slot that waits at a phase cannot then ask,
  at its next arrival, a test of that phase: a wait's leave marks no test, so such an arrival
  faults where a barrier that counts a wait as the observation does not
  ({ref "pool-layer-the-barrier-object"}[The barrier object]). The component admits no expectation
  made apart from an arrival, which the accounting of `PoolLogic.TxRule` judges on the barrier
  object alone ({ref "pool-logic-pending-counts"}[Pending counts]). A barrier one of whose members
  has dropped cannot be freed under the rule, since no thread holds the dropped slot.
- *Barrier slots through memory.* Slots move only at a spawn and, at the combined component,
  through a meeting ({ref "pool-logic-entries-carried-by-a-meeting"}[Entries carried by a
  meeting]), not through memory, so a thread already running gets no slot from another but at a
  meeting it attends. A meeting carries entries only when every member it lists attends it, and
  carries no memory when its arrivals synchronise with nothing: the elected member of a group gets
  the entries the election hands it, but any memory it needs must reach it through an earlier
  synchronisation. The race freedom of runs ({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the
  pool logic to DRF-SC]) is proved for the combined component at its defaults: no barrier phase or
  meeting carries anything and no thread is steady; the route by program order asks moreover that
  no step make an atomic access to a cell.
- *Agreed groups beyond spawns and meetings.* Tokens move only at an opening and a spawn
  ({ref "pool-logic-agreed-groups"}[Agreed groups]): a join hands the joiner the joined thread's
  postcondition, and the joiner's view after it depends only on its own view, so no token comes
  back at a join, and a phase carries none. Closing needs every token, so a group whose tokens went
  to two threads never closes. A step uses one group, a group's value is fixed when it opens, and
  the thread that closes it learns only that the cells it wrote hold that value. A group between
  two meetings of one rendezvous needs no token
  ({ref "pool-logic-agreed-groups-closed-at-a-meeting"}[Agreed groups closed at a meeting]), but
  its plan is fixed with the protocol: its cells, their values and each member's write set are known
  when the rendezvous is created, and the shares the closing meeting gives out do not read its
  gather. A meeting closes at most one group, named by the rendezvous and the meeting; cells
  written by different members with different values go into one group, each member's write set
  naming its own. One opener hands the group's cells in full to the ghost state, so cells that
  several threads hold must first be gathered to that thread before the opening meeting. A group
  opened or closed at a barrier's phase is not covered.
- *Agreed groups and the order of runs.* Both rules check a written cell's value at the step's end,
  not each write, and pass memory where the logic's rules pass none: tokens at an unordered spawn,
  and the cells and shares across meetings whose arrivals order nothing
  ({ref "pool-logic-agreed-groups"}[Agreed groups],
  {ref "pool-logic-agreed-groups-closed-at-a-meeting"}[Agreed groups closed at a meeting]). These
  deviations are sound for what the logic proves, and leave the order to the run's graph. The
  groups cannot be used inside a specification proved race free by the logic
  ({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]), and the rules
  give none of the graph's hypothesis: a client proves race freedom on the run's graph
  ({ref "bindings-writes-that-agree"}[Writes that agree]), ordering each read of a group's cell
  against the other members' writes.
- *Rendezvous beyond the meeting rule.* A protocol fixes the meetings, their member lists and the
  members that attend each when the rendezvous is created, and slots move only at a spawn
  ({ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]): a member
  whose early end depends on the run, which the protocol cannot say in advance, is not covered, and
  a member quits before a meeting that lists it only at a rendezvous without exit order. At a
  strict rendezvous, two member lists that share a member not known gone must nest, so groups that
  grow or regroup, such as pairs that then meet as a group of four, are refused even where a
  barrier's phase, the shared memory or a spawn orders them and the pool does not clash.
- *Quits ordered outside the meetings.* At a strict rendezvous, two member lists that share only a
  member that has quit before both meetings need not nest when the order of the meetings tells that
  quit: when every member attending one of the two meetings went through an earlier meeting that
  lists the member who quit and that this member did not attend
  ({name}`FVM.Concurrency.RdvProtocol.GoneAt`). A quit ordered only by a join is not covered, though
  the pool, which counts a clash only over members that have not quit, reports none there. The end
  condition refuses most such programs before the nesting matters: a thread blocks on a join only
  once no slot it holds has a meeting ahead
  ({ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]), unless the
  thread it joins is steady ({ref "pool-logic-steady-threads"}[Steady threads: a holder blocked on
  a join]); a steady member may quit, and the rule does not read a join of it either. A quit
  ordered only by a barrier's phase, by another object, by the shared memory (a condition set
  after the quit, or after a join of the member that quit), or by the quitting member's own later
  spawns, when it still holds, as it quits, the slots of the members attending one of the two
  meetings and passes them on afterwards, is not covered either: the rule reads the order of the
  rendezvous's own meetings only.
- *Joins beyond steady threads.* A holder of slots may block only on a join of a steady thread
  whose permission it holds ({ref "pool-logic-steady-threads"}[Steady threads: a holder blocked on
  a join]), and a steady thread may not block on any join, even one holding no slot: so a steady
  thread cannot join another, and a holder cannot join a thread that waits at phases or meetings.
  A rule for them would give a join a level: a holder could wait to join a thread whose own waits
  are all at levels lower than those of the slots it holds.
- *Sequences fixed at creation.* A barrier protocol fixes the number of phases and their keys, and a
  rendezvous protocol its meetings with their keys and member lists, when the object is created. A
  thread finishes, blocks on a join, drops a barrier slot or quits a rendezvous only once no phase
  or meeting of the slot is ahead (a meeting it does not attend aside, for a quit, and a join of a
  steady thread, after which the thread still holds the slot), so a protocol longer than the run
  cannot be cut short. A program is covered only when the proof of the creation can tell the whole
  sequence from what it knows then, such as the program's parameters. That excludes, when the
  values involved are not known at the creation: a loop whose number of phases or meetings depends
  on what a meeting gathered or on data that the threads read, such as a loop
  repeated until a vote over the group says stop, or a retry loop whose members meet once per
  attempt until an update succeeds; a member list computed from an earlier meeting's gather or from
  data read from memory; and keys that count the iterations of such a loop, at a rendezvous or a
  strict barrier. A rule for them would choose each next phase or meeting from what the earlier ones
  gathered, or let the last members close the protocol.
- *Progress.* Every theorem says what holds in the configurations reached; none says that a thread
  finishes. Of deadlocks, the components with barriers or rendezvous exclude one kind only: a pool
  stuck with a thread waiting for a phase or a meeting that has not completed, where a thread
  waiting on a condition counts as able to move; at a strict barrier or rendezvous that would be a
  fault, and at another a stop, which only the component's invariant excludes. A thread that waits
  forever on a lock satisfies its specification.

## What a generalised phase rule needs
%%%
tag := "pool-logic-what-a-generalised-phase-rule-needs"
%%%

A wider rule for barriers would admit, for instance, a producer that arrives at every phase without
waiting and without testing in between (the rule asks a pending slot to be tested out before its
next arrival), while a consumer waits and takes out what the producer handed in; a member that drops
before the last phase, such as a thread that ends early and drops its slot first; and a loop whose
number of phases is not known when the barrier is created. The pool runs each of them at a barrier
without exit order: an arrival that does not wait lets its thread run on, and a drop before the
last phase counts as the member's arrival at its phase and every later one
({ref "pool-layer-the-barrier-object"}[The barrier object]). With exit order, a member may drop
only while its phase has no arrival, and no member may arrive after it. A rule for them, a
_generalised phase rule_, needs four things.

- *A status per slot and phase* in the barrier protocol: at each phase the slot arrives and waits,
  arrives without waiting, drops, or has gone. The protocol admits some maps of statuses at each
  phase, those that its members' code can produce, and the phase rule holds at every admitted map:
  what the slots hand in (`pre` for an arrival, a resource that the protocol sets for a drop,
  nothing for a slot gone) entails what they take out (`post` for a slot that waits, nothing for
  the others). The phase rule of this chapter is the case in which every slot arrives at every
  phase and takes its `post` out, by a wait's leave or, after an arrival that does not wait, by a
  true test before its next arrival, and none drops before its last phase: a slot tested out so
  counts as one that waits.
- *Phases without a fixed number*: `pre`, `post` and the drop's resource at every phase, each
  slot's last phase being the one at which it drops; a thread finishes or blocks on a join only
  once it has dropped every slot, whereas the end condition asks only that every slot's phases be
  over ({name}`FVM.Concurrency.BarEndOk`). The pool drops no slot at a thread's end, so the thread's
  code drops them; a language whose threads leave their barriers at their end puts those drops
  there.
- *Slot states, and a counting, for the new statuses*: an arrival that does not wait has its slot
  state (pending) and is counted until its holder's test lets it out; a holder that arrives again
  before that, which the pool allows and counts, needs a state that counts several arrivals. The
  component's agreement counts slots by the pool's counting of a barrier's slots
  ({ref "pool-layer-uniform-arrivals"}[Uniform arrivals]), which already counts a drop at any phase
  as a member gone (from the next phase, after an arrival in this one), and counts a pending slot as
  handed in ({name}`FVM.Concurrency.BarSlot.account`), once per slot and phase; it must also count
  a slot's repeated arrivals. The move that
  completes a phase applies the phase rule at the map of statuses that the ghost state recorded.
  The protocol admits that map, because each slot's holder makes only the requests that its
  assertion allows.
- *Drops that synchronise with nothing* hand in only pure facts, on the empty resource, as
  arrivals that synchronise with nothing do under the phase rule.

The level rule, and the argument that the pool is never stuck, would carry over: a slot not yet
dropped is held by a thread that has neither finished nor blocked on a join.

A count named by an arrival stays out of reach. Such a count is met by arrivals alone, members gone
not counting. One smaller than the number of slots not gone completes a phase before some of them
have arrived. Their next arrivals then fall in the next phase, though their holders' views place
them in the one that completed. The rule would need to know which slots each phase waits for, which
neither the protocol nor the ghost state records. One greater than it completes the phase only
through a second arrival of some slot, or never. One equal to it changes nothing while no member
goes during the phase.

# Reference
%%%
tag := "pool-logic-reference"
%%%

Modules `FVM.Libraries.Concurrency.PoolLogic.*`: `Logic.Ghost`, `Logic`, `Kit`, `Simple`, `VCGen`,
`LogicAfterUB`, `PhaseRule` and `TxRule`, one section each, and `RdvRule`, `SyncRule`,
`AgreedRule` and `AgreedMeet`, each a section with its modules, gathered by the library's root
`FVM.Libraries.Concurrency.PoolLogic`. Every section lists its main declarations, then shows the
docstrings of the most important ones.

The library's imports: `PoolLogic.Logic.Ghost` imports the pool's run with its ids
(`FVM.Libraries.Concurrency.Pool.Run.Ids`) and the memory layer's program logic
(`FVM.Core.Memory.Prog`); `PoolLogic.Logic` imports `PoolLogic.Logic.Ghost` and the pool's post-UB
rules (`FVM.Libraries.Concurrency.Pool.PostUB`); `PoolLogic.Kit` imports `PoolLogic.Logic` and the
memory layer's separation tactics (`FVM.Core.Memory.SepTactic`); `PoolLogic.Simple` imports
`PoolLogic.Kit`; `PoolLogic.VCGen` imports `PoolLogic.Simple` and the memory layer's symbolic
executor (`FVM.Core.Memory.VCGen`); `PoolLogic.LogicAfterUB` imports `PoolLogic.Logic` and the
pool's runs with silenced threads (`FVM.Libraries.Concurrency.Pool.LetterFirst`); and
`PoolLogic.PhaseRule` imports `PoolLogic.Logic` and the pool's counting of a barrier's slots
(`FVM.Libraries.Concurrency.Pool.Barrier.Uniform.Phase`); `PoolLogic.RdvRule.Defs` imports
`PoolLogic.PhaseRule` and the pool's rendezvous moves
(`FVM.Libraries.Concurrency.Pool.Barrier.Rendezvous.Moves`); the other modules of `RdvRule`, and
those of `SyncRule`, `AgreedRule` and `AgreedMeet`, import only modules of the library.

The tests are `FVM.Tests.Concurrency.PoolLogic.{Logic,Kit,Simple,LogicAfterUB,PhaseRule,MeetViews}`,
`FVM.Tests.Concurrency.PoolLogic.{TxRule,TxPool,TxBound,TxTwoPhases,TxPoll,TxPollTwoPhases}`,
`FVM.Tests.Concurrency.PoolLogic.{TxObservers,TxObserverCarry}`,
`FVM.Tests.Concurrency.PoolLogic.{RdvRule,RdvSpec,RdvMemory,RdvGone}`,
`FVM.Tests.Concurrency.PoolLogic.{SyncRule,SyncLoop,Levels,MeetCarry,SyncSteady,SyncSteadyRun}`
and `FVM.Tests.Concurrency.PoolLogic.{Agreed,AgreedMeet,AgreedMeetRun}`, on the memory layer's
test instance and the pool's toy language, and
`FVM.Tests.Concurrency.PoolLogic.Mutex`, a lock proved with the logic, which the tests of `Kit`
reuse: two threads take a lock, the lock word and the data cell it protects in the shared resource
while the lock is free.

## `FVM.Libraries.Concurrency.PoolLogic.Logic.Ghost`
%%%
tag := "pool-logic-fvmconcurrencypoollogiclogicghost"
%%%

What the logic keeps beside a pool configuration
({ref "pool-logic-join-permissions"}[Join permissions],
{ref "pool-logic-ghost-components"}[Ghost components]).

- Separating conjunctions over the threads: the memory layer's {name}`FVM.Memory.MProp.sepAll`,
  over the threads' ids.
- The shared resource beside an assertion: {name}`FVM.Concurrency.withS`.

- Join permissions and the ghost state: {name}`FVM.Concurrency.Perms`,
  {name}`FVM.Concurrency.Perms.add`, {name}`FVM.Concurrency.Perms.erase`,
  {name}`FVM.Concurrency.Perms.without`, {name}`FVM.Concurrency.Ghost`,
  {name}`FVM.Concurrency.Ghost.start`, {name}`FVM.Concurrency.Ghost.spawn`,
  {name}`FVM.Concurrency.Ghost.join`, {name}`FVM.Concurrency.HoldOk`,
  {name}`FVM.Concurrency.HoldOk.spawn`, {name}`FVM.Concurrency.HoldOk.join`,
  {name}`FVM.Concurrency.HoldOk.detach`.
- Ghost components: {name}`FVM.Concurrency.PGhost`, {name}`FVM.Concurrency.wtOf`,
  {name}`FVM.Concurrency.stOf`, {name}`FVM.Concurrency.joinGhost`.

Tests: none of its own; those of `PoolLogic.Logic` go through it.

{docstring FVM.Concurrency.Perms}

{docstring FVM.Concurrency.Ghost}

{name}`FVM.Concurrency.PGhost`: a ghost component of the pool's logic, its data and one law per
move of the pool (the join's and the detach's apart); its fields' docstrings are in
`PoolLogic.Logic.Ghost`. The structure is not rendered here: with its laws, its docstring compiles
to a term deeper than the code generator allows.

{docstring FVM.Concurrency.joinGhost}

## `FVM.Libraries.Concurrency.PoolLogic.Logic`
%%%
tag := "pool-logic-fvmconcurrencypoollogic"
%%%

The specification, the invariant and their adequacy, for every ghost component
({ref "pool-logic-the-pool-specification"}[The pool specification],
{ref "pool-logic-the-shared-resource"}[The shared resource],
{ref "pool-logic-guarantees-and-stability"}[Guarantees and stability],
{ref "pool-logic-the-pool-invariant"}[The pool invariant],
{ref "pool-logic-adequacy-and-safety"}[Adequacy and safety]).


- The specification: {name}`FVM.Concurrency.wtK`, {name}`FVM.Concurrency.stK`,
  {name}`FVM.Concurrency.nxK`, {name}`FVM.Concurrency.wtA`, {name}`FVM.Concurrency.stA`,
  {name}`FVM.Concurrency.nxA`, {name}`FVM.Concurrency.PSpec`,
  {name}`FVM.Concurrency.guar_of_viaRun`.
- The invariant: {name}`FVM.Concurrency.threadAssn`, {name}`FVM.Concurrency.PInv`,
  {name}`FVM.Concurrency.PInv.init`, {name}`FVM.Concurrency.PInv.step`.
- Adequacy and safety: {name}`FVM.Concurrency.adequacy`, {name}`FVM.Concurrency.adequacy_done`,
  {name}`FVM.Concurrency.safety`, {name}`FVM.Concurrency.safety_kind`,
  {name}`FVM.Concurrency.PInv.no_bar_wait`, {name}`FVM.Concurrency.no_join_fault`,
  {name}`FVM.Concurrency.no_bar_fault`, {name}`FVM.Concurrency.fault_kind`,
  {name}`FVM.Concurrency.run_safe`, {name}`FVM.Concurrency.safe_no_report`.

Tests: `FVM.Tests.Concurrency.PoolLogic.Logic` proves five programs over the memory layer's
test instance, whose threads have roles as specification indices. In a hand-over, main spawns a
child that stores into a cell main gave it and into a shared cell, then joins it and finishes with
the child's value in every interleaving; its error assertions allow no undefined behaviour, so no
model of runs gets a report. With two workers, each join hands back that worker's cell and result.
In a sibling join, a thread joins a sibling with the permission its parent passed it. In a
detach, main detaches its child, consuming the permission, and finishes with its own result in
every interleaving, with no join fault. On the toy language, a self-join, a join of a thread not
created yet, a second join, a join of a detached thread and a second detach each reach a join
fault, so no specification's invariant holds at their start under the oracle with which the fault
is reached. With an unordered spawn, main starts a child and passes it the permission to join its
sibling; the child joins the sibling and main joins the child, finishing with the sibling's result
plus one in every interleaving. And an unordered spawn whose child's first
assertion owns a cell has no proof: its assertion after the step does not hold.



{docstring FVM.Concurrency.PSpec}

{docstring FVM.Concurrency.PInv}

{docstring FVM.Concurrency.PInv.step}

{docstring FVM.Concurrency.adequacy}

{docstring FVM.Concurrency.adequacy_done}

{docstring FVM.Concurrency.safety_kind}

{docstring FVM.Concurrency.no_join_fault}

{docstring FVM.Concurrency.run_safe}

{docstring FVM.Concurrency.safe_no_report}

{docstring FVM.Concurrency.guar_of_viaRun}

## `FVM.Libraries.Concurrency.PoolLogic.Kit`
%%%
tag := "pool-logic-fvmconcurrencypoolkit"
%%%

The facts that every client would otherwise prove again
({ref "pool-logic-the-client-kit"}[The client kit]).

- Separation facts and separating conjunctions over a list are the memory layer's
  ({ref "memory-layer-fvmmemorysep"}[`FVM.Core.Memory.Sep`]): {name}`FVM.Memory.MProp.sep_mono_l`,
  {name}`FVM.Memory.sep_mono`, {name}`FVM.Memory.MProp.sep_ac`,
  {name}`FVM.Memory.MProp.sepAll`.

- Exclusion: {name}`FVM.Concurrency.HasCell`, {name}`FVM.Concurrency.hasCell_sep_l`,
  {name}`FVM.Concurrency.hasCell_agree`, {name}`FVM.Concurrency.full_sep_l`,
  {name}`FVM.Concurrency.sep_full_excl`, {name}`FVM.Concurrency.sep_full_full`.
- The shared resource beside an assertion: {name}`FVM.Concurrency.withS_mono`,
  {name}`FVM.Concurrency.withS_pure`, {name}`FVM.Concurrency.withS_guard`,
  {name}`FVM.Concurrency.withS_emp`, {name}`FVM.Memory.LTriple.retS`,
  {name}`FVM.Memory.LTriple.of_falseS`, {name}`FVM.Memory.LTriple.pure_preS`,
  {name}`FVM.Memory.LTriple.withS`.
- Consequences of adequacy: {name}`FVM.Concurrency.fault_err`,
  {name}`FVM.Concurrency.run_fault_err`, {name}`FVM.Concurrency.adequacy_pair`,
  {name}`FVM.Concurrency.adequacy_excl`.

Tests: `FVM.Tests.Concurrency.PoolLogic.Kit` instantiates the consequences of adequacy on the
mutex of `FVM.Tests.Concurrency.PoolLogic.Mutex`: mutual exclusion from the data cell owned in
full, the two threads' assertions on separate resources, and every fault reached an allowed error.
It runs the separation facts and the triple helpers on small examples, and the symbolic executor on
the mutex's steps: the critical sections, the lock taken or blocked, the release and the returns.

{docstring FVM.Concurrency.HasCell}

{docstring FVM.Concurrency.sep_full_excl}

{docstring FVM.Concurrency.withS_guard}

{docstring FVM.Concurrency.fault_err}

{docstring FVM.Concurrency.adequacy_pair}

{docstring FVM.Concurrency.adequacy_excl}

## `FVM.Libraries.Concurrency.PoolLogic.Simple`
%%%
tag := "pool-logic-fvmconcurrencypoolsimple"
%%%

Specifications whose assertions read only the owned memory, and the transport of a specification
({ref "pool-logic-specifications-on-the-owned-memory"}[Specifications on the owned memory],
{ref "pool-logic-moving-a-specification-between-programs"}[Moving a specification between
programs]).

- Transport: {name}`FVM.Concurrency.PSpec.transport`.
- Specifications on the owned memory: {name}`FVM.Memory.MProp.lift`,
  {name}`FVM.Concurrency.simpleWt`, {name}`FVM.Concurrency.nxS`, {name}`FVM.Concurrency.SSpec`,
  {name}`FVM.Concurrency.SSpec.toPSpec`, {name}`FVM.Concurrency.SSpec.adequacy_done`,
  {name}`FVM.Concurrency.SSpec.init`.
- Defaults for the spawn and the join: {name}`FVM.Concurrency.nxA_spawn`,
  {name}`FVM.Concurrency.nxA_spawnU`, {name}`FVM.Concurrency.joinTo`,
  {name}`FVM.Concurrency.joinTo_join`.

Tests: `FVM.Tests.Concurrency.PoolLogic.Simple` transports the two workers' specification of
`FVM.Tests.Concurrency.PoolLogic.Logic` to the same steps with a logging hook, and reads main's
result off the transported postcondition. A specification on the toy memory in which main spawns a
child with a cell, the child writes into it and main gets it back at the join gives main's result in
every interleaving.

{docstring FVM.Concurrency.PSpec.transport}

{docstring FVM.Concurrency.SSpec}

{docstring FVM.Concurrency.SSpec.toPSpec}

{docstring FVM.Concurrency.nxA_spawn}

{docstring FVM.Concurrency.joinTo}

## `FVM.Libraries.Concurrency.PoolLogic.VCGen`
%%%
tag := "pool-logic-fvmconcurrencypoolvcgen"
%%%

The symbolic executor on the pool's steps
({ref "pool-logic-symbolic-execution-of-a-step"}[Symbolic execution of a step]): the pool's
assertion formers marked for unfolding, the join permissions' updates at a thread, and the tactic
`ghost_simp`.

- Permissions at a thread: {name}`FVM.Concurrency.Perms.add_ne`,
  {name}`FVM.Concurrency.Perms.erase_ne`, {name}`FVM.Concurrency.Perms.empty_apply`,
  {name}`FVM.Concurrency.Perms.without_apply`.

Tests: `FVM.Tests.Concurrency.PoolLogic.Kit` runs the executor on the mutex's steps.

{docstring FVM.Concurrency.Perms.without_apply}

## `FVM.Libraries.Concurrency.PoolLogic.LogicAfterUB`
%%%
tag := "pool-logic-fvmconcurrencypoollogicsilent"
%%%

The logic's safety under the judgements with silenced threads
({ref "pool-logic-judgements-after-undefined-behaviour"}[Judgements after undefined behaviour]).

- The pool alone: {name}`FVM.Concurrency.ReachJ.nil_of_reach`,
  {name}`FVM.Concurrency.not_reportsJ_of_reach`.
- The logic: {name}`FVM.Concurrency.PSpec.fault_not_ub`, {name}`FVM.Concurrency.PSpec.not_reportsJ`,
  {name}`FVM.Concurrency.PSpec.not_reportsJ_ubAlways`,
  {name}`FVM.Concurrency.PSpec.not_reportsJ_keep`,
  {name}`FVM.Concurrency.PSpec.not_reports_letterFirst`.

Tests: `FVM.Tests.Concurrency.PoolLogic.LogicAfterUB` shows that the hand-over of
`FVM.Tests.Concurrency.PoolLogic.Logic` reports no undefined behaviour under the judgements
with silenced threads, for every model, with the events of a faulting move judged whole
(letter-first) or filtered ({name}`FVM.Concurrency.Judge.keep`,
{name}`FVM.Concurrency.Judge.ubAlways`).

{docstring FVM.Concurrency.not_reportsJ_of_reach}

{docstring FVM.Concurrency.PSpec.not_reportsJ}

{docstring FVM.Concurrency.PSpec.not_reportsJ_ubAlways}

## `FVM.Libraries.Concurrency.PoolLogic.PhaseRule`
%%%
tag := "pool-logic-fvmconcurrencypoollogicphaserule"
%%%

The logic at the barriers' component, with the phase rule
({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule]).

- Barrier protocols, slots and views: {name}`FVM.Concurrency.BarProtocol`,
  {name}`FVM.Concurrency.BarProtocol.full_rule`, {name}`FVM.Concurrency.BarProtocol.spent_all`,
  {name}`FVM.Concurrency.ArrOpt.Completes`, {name}`FVM.Concurrency.ArrOpt.completes_iff`,
  {name}`FVM.Concurrency.BarOk.spend_txOut_false`, {name}`FVM.Concurrency.barGhost_step_spend`,
  {name}`FVM.Concurrency.BarProtocol.handIn`, {name}`FVM.Concurrency.BarSlot`,
  {name}`FVM.Concurrency.BarView`,
  {name}`FVM.Concurrency.BarView.LevelOk`, {name}`FVM.Concurrency.BarView.Idle`,
  {name}`FVM.Concurrency.BarView.HoldsAll`, {name}`FVM.Concurrency.BarView.clear`,
  {name}`FVM.Concurrency.BarGhost`, {name}`FVM.Concurrency.BarGhost.view`,
  {name}`FVM.Concurrency.BarGhost.free`.
- The assertions at a barrier and a specification by its parts:
  {name}`FVM.Concurrency.barWaitAssn`, {name}`FVM.Concurrency.barStatusAssn`,
  {name}`FVM.Concurrency.BarEndOk`, {name}`FVM.Concurrency.barNextAssn`,
  {name}`FVM.Concurrency.BarSpec`, {name}`FVM.Concurrency.barStatusAssn_stable`.
- What the barriers hold and their agreement with the ghost state:
  {name}`FVM.Concurrency.BarProtocol.held`, {name}`FVM.Concurrency.barHeld`,
  {name}`FVM.Concurrency.barsHeld`, {name}`FVM.Concurrency.BarOk`, {name}`FVM.Concurrency.BarsOk`,
  {name}`FVM.Concurrency.BarOk.held_arrive`, {name}`FVM.Concurrency.BarOk.held_leave`,
  {name}`FVM.Concurrency.BarsOk.no_stuck_level`, {name}`FVM.Concurrency.BarsOk.no_stuck`,
  {name}`FVM.Concurrency.BarsOk.free`, {name}`FVM.Concurrency.barGhost_step_free`.
- The component: {name}`FVM.Concurrency.barRequestAssn`, {name}`FVM.Concurrency.barObligation`,
  {name}`FVM.Concurrency.Cfg.NoMeetWait`, {name}`FVM.Concurrency.barGhost_bar_step`,
  {name}`FVM.Concurrency.barGhost_bar_fault_of`, {name}`FVM.Concurrency.barGhost_bar_fault`,
  {name}`FVM.Concurrency.barGhost`.
- The logic at the component: {name}`FVM.Concurrency.BarPSpec`, {name}`FVM.Concurrency.BarPInv`,
  {name}`FVM.Concurrency.BarSpec.toBarPSpec`, {name}`FVM.Concurrency.BarPInv.init`,
  {name}`FVM.Concurrency.BarPSpec.adequacy`, {name}`FVM.Concurrency.BarPSpec.adequacy_done`,
  {name}`FVM.Concurrency.BarPSpec.safety`, {name}`FVM.Concurrency.BarPSpec.safety_kind`,
  {name}`FVM.Concurrency.BarPSpec.no_join_fault`, {name}`FVM.Concurrency.BarPSpec.no_bar_fault`,
  {name}`FVM.Concurrency.BarPSpec.fault_kind`, {name}`FVM.Concurrency.BarPSpec.run_safe`,
  {name}`FVM.Concurrency.BarPSpec.safe_no_report`.

Tests: `FVM.Tests.Concurrency.PoolLogic.PhaseRule` proves the tree reduction of
{ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule] on the memory layer's
test instance, for every input: once main finishes, its result is the sum and cell `0` holds it;
no two threads are ever about to run steps that access the same cell, as the test lists each
step's cells; no barrier fault is reached; a fault that
the pool's run ends in is a thread error of an allowed kind; and no undefined behaviour is reported
for any model. The program uses every barrier move that the
logic covers: a creation, arrivals, the last of each phase completing it, leaves and drops, with
slots passed at spawns. Two schedules are also run, and both end with the sum. In a second program,
main creates a barrier of two members and starts a child with an unordered spawn, passing it a
slot and no memory; both arrive, the child with an arrival that synchronises with nothing and hands
in nothing, then drop their slots, and main detaches the child and finishes with its own result, in
every interleaving, with no barrier or join fault. An arrival that synchronises with nothing, at a
phase whose protocol hands in a cell, has no proof: what it hands in holds of no resource.
`FVM.Tests.Concurrency.PoolLogic.MeetViews` follows the barriers' ghost state of one slot through a
meeting that carries it ({ref "pool-logic-entries-carried-by-a-meeting"}[Entries carried by a
meeting]).

{docstring FVM.Concurrency.BarProtocol}

{docstring FVM.Concurrency.BarSpec}

{docstring FVM.Concurrency.barGhost}

{docstring FVM.Concurrency.BarPSpec}

{docstring FVM.Concurrency.BarsOk.no_stuck}

{docstring FVM.Concurrency.BarPSpec.adequacy}

{docstring FVM.Concurrency.BarPSpec.no_bar_fault}

## `FVM.Libraries.Concurrency.PoolLogic.TxRule`
%%%
tag := "pool-logic-fvmconcurrencypoollogictxrule"
%%%

The accounting of a phase's pending count, with its judgement and leave rule
({ref "pool-logic-pending-counts"}[Pending counts]). It imports `PoolLogic.PhaseRule`.
_Provisional_ (CONTRIBUTING, "Stability tiers"): no language uses this module yet.

- Sums over flags: {name}`FVM.Concurrency.flagSum`, {name}`FVM.Concurrency.flagSum_set`,
  {name}`FVM.Concurrency.all_of_flagSum_eq`, {name}`FVM.Concurrency.setIdx`.
- Protocols: {name}`FVM.Concurrency.TxProtocol`, {name}`FVM.Concurrency.TxProtocol.ups`,
  {name}`FVM.Concurrency.TxProtocol.held`.
- The accounting and its rules: {name}`FVM.Concurrency.TxAcct`,
  {name}`FVM.Concurrency.TxAcct.start`, {name}`FVM.Concurrency.TxAcct.mk'`,
  {name}`FVM.Concurrency.TxAcct.arrive`, {name}`FVM.Concurrency.TxAcct.complete`,
  {name}`FVM.Concurrency.TxAcct.full_all`,
  {name}`FVM.Concurrency.TxAcct.not_full_of_missing`, {name}`FVM.Concurrency.TxAcct.settle_cases`,
  {name}`FVM.Concurrency.TxAcct.leave`.

Tests: `FVM.Tests.Concurrency.PoolLogic.TxRule`, the toy client of
{ref "pool-logic-pending-counts"}[Pending counts].

{docstring FVM.Concurrency.TxProtocol}

{docstring FVM.Concurrency.TxAcct}

{docstring FVM.Concurrency.TxAcct.full_all}

{docstring FVM.Concurrency.TxAcct.leave}

## `FVM.Libraries.Concurrency.PoolLogic.RdvRule`
%%%
tag := "pool-logic-fvmconcurrencypoollogicrdvrule"
%%%

The logic at the rendezvous's component, with the meeting rule
({ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]), in the root
module `PoolLogic.RdvRule` and its modules `Defs` (protocols, slots, views, the ghost state and the
assertions), `Object` (one rendezvous's moves against its protocol), `Stuck` (no stuck pool at a
meeting), `Pool` (the pool's other moves), `Moves` (the rendezvous's own moves) and `Spec` (the
specification by its parts).

- Protocols, slots and views: {name}`FVM.Concurrency.RdvProtocol`,
  {name}`FVM.Concurrency.RdvProtocol.gatherOf`, {name}`FVM.Concurrency.RdvProtocol.ahead`,
  {name}`FVM.Concurrency.RdvProtocol.Quits`, {name}`FVM.Concurrency.RdvProtocol.Quits.of_not_ahead`,
  {name}`FVM.Concurrency.RdvProtocol.GoneAt`,
  {name}`FVM.Concurrency.RdvProtocol.level_mono`, {name}`FVM.Concurrency.RdvProtocol.above`,
  {name}`FVM.Concurrency.RdvProtocol.above_of_next`,
  {name}`FVM.Concurrency.RdvProtocol.above_of_not_ahead`,
  {name}`FVM.Concurrency.RdvProtocol.handIn`, {name}`FVM.Concurrency.RSlot`,
  {name}`FVM.Concurrency.RdvView`, {name}`FVM.Concurrency.RdvView.LevelOk`,
  {name}`FVM.Concurrency.RdvView.Idle`, {name}`FVM.Concurrency.RdvGhost`,
  {name}`FVM.Concurrency.RdvV`, {name}`FVM.Concurrency.RdvG`.
- The assertions: {name}`FVM.Concurrency.rdvRequestAssn`, {name}`FVM.Concurrency.rdvObligation`,
  {name}`FVM.Concurrency.RdvEndOk`.
- The agreement and what the rendezvous hold: {name}`FVM.Concurrency.MeetOk`,
  {name}`FVM.Concurrency.MeetOk.gone_of_absent`, {name}`FVM.Concurrency.MeetsOk`,
  {name}`FVM.Concurrency.RdvOkAll`, {name}`FVM.Concurrency.rdvsHeld`,
  {name}`FVM.Concurrency.Cfg.NoPhaseWait`,
  {name}`FVM.Concurrency.MeetsOk.no_stuck_level`, {name}`FVM.Concurrency.MeetsOk.no_stuck`.
- The component and the logic at it: {name}`FVM.Concurrency.rdvGhost_bar_step`,
  {name}`FVM.Concurrency.rdvGhost_bar_fault_of`, {name}`FVM.Concurrency.rdvGhost_bar_fault`,
  {name}`FVM.Concurrency.rdvGhost`, {name}`FVM.Concurrency.RdvPSpec`,
  {name}`FVM.Concurrency.RdvPSpec.no_bar_fault`.
- The specification by its parts: {name}`FVM.Concurrency.rdvStatusAssn`,
  {name}`FVM.Concurrency.rdvNextAssn`, {name}`FVM.Concurrency.RdvSpec`,
  {name}`FVM.Concurrency.rdvStatusAssn_stable`, {name}`FVM.Concurrency.RdvSpec.toRdvPSpec`,
  {name}`FVM.Concurrency.RdvSpec.init`.

Tests: `FVM.Tests.Concurrency.PoolLogic.RdvRule` proves, for every input and under every schedule,
four programs whose values travel in payloads: an exchange between two threads, each ending with
the other's input; the butterfly sum of four threads
({ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]); an
exchange of payloads drawn from each thread's oracle, whose results are bounded; and three threads
of which one quits before a second meeting that lists it but that it does not attend, the two
others meeting without it whichever comes first, its quit or their arrivals. Each is free of
rendezvous faults, the stuck fault included, and runs under a few schedules with the results the
theorems give. `FVM.Tests.Concurrency.PoolLogic.RdvSpec` proves the exchange again through
{name}`FVM.Concurrency.RdvSpec`. `FVM.Tests.Concurrency.PoolLogic.RdvMemory` proves two more: a
cell handed in at a meeting by one member and taken out by another, which reads it, while a third
member's arrival synchronises with nothing; and four threads that meet in pairs, then all
together, at a rendezvous that is not strict, whose member lists do not nest.
`FVM.Tests.Concurrency.PoolLogic.RdvGone` proves, under every schedule, meetings whose member lists
share only a member whose quit an earlier meeting of the whole group orders, and shows that the
control, with nothing ordering that quit, has no strict protocol and faults under one schedule.

{docstring FVM.Concurrency.RdvProtocol}

{docstring FVM.Concurrency.rdvRequestAssn}

{docstring FVM.Concurrency.rdvGhost}

{docstring FVM.Concurrency.RdvSpec}

{docstring FVM.Concurrency.MeetsOk.no_stuck}

## `FVM.Libraries.Concurrency.PoolLogic.SyncRule`
%%%
tag := "pool-logic-fvmconcurrencypoollogicsyncrule"
%%%

The logic at one component for barriers and rendezvous together
({ref "pool-logic-barriers-and-rendezvous-together"}[Barriers and rendezvous together]), in the
root module `PoolLogic.SyncRule` and its modules `Carry`, `Defs`, `Pool`, `Moves`, `Steady`,
`Hand`, `Spec`, `Lift`, `Empty` and `Progress`.

- Views, ghost state and the level rule across kinds: {name}`FVM.Concurrency.SyncV`,
  {name}`FVM.Concurrency.SyncG`, {name}`FVM.Concurrency.CrossOk`,
  {name}`FVM.Concurrency.SyncOkAll`, {name}`FVM.Concurrency.syncHeld`,
  {name}`FVM.Concurrency.BarCross`, {name}`FVM.Concurrency.RdvCross`.
- The assertions: {name}`FVM.Concurrency.syncRequestAssn`, {name}`FVM.Concurrency.syncObligation`,
  {name}`FVM.Concurrency.SyncEndOk`.
- The component and the logic at it: {name}`FVM.Concurrency.sync_no_stuck`,
  {name}`FVM.Concurrency.syncGhost_bar_step`, {name}`FVM.Concurrency.syncGhost_bar_fault`,
  {name}`FVM.Concurrency.syncGhost`, {name}`FVM.Concurrency.SyncPSpec`,
  {name}`FVM.Concurrency.SyncPSpec.no_bar_fault`.
- The specification by its parts: {name}`FVM.Concurrency.syncStatusAssn`,
  {name}`FVM.Concurrency.syncNextAssn`, {name}`FVM.Concurrency.SyncSpec`,
  {name}`FVM.Concurrency.syncStatusAssn_stable`, {name}`FVM.Concurrency.SyncSpec.toSyncPSpec`,
  {name}`FVM.Concurrency.SyncSpec.init`.
- A barrier specification in the combined logic: {name}`FVM.Concurrency.BarSpec.toSyncSpec`.
- Threads that spin on a phase: {name}`FVM.Concurrency.SpinsAt`,
  {name}`FVM.Concurrency.BarsOk.wait_open`, {name}`FVM.Concurrency.BarsOk.pend_open`,
  {name}`FVM.Concurrency.BarsOk.progress_level`, {name}`FVM.Concurrency.MeetsOk.progress_level`,
  {name}`FVM.Concurrency.sync_progress_level`, {name}`FVM.Concurrency.sync_progress`,
  {name}`FVM.Concurrency.sync_progress_ready`, {name}`FVM.Concurrency.exists_live_not_spinning`,
  {name}`FVM.Concurrency.Cfg.mem_readyList_of_live`,
  {name}`FVM.Concurrency.exists_ready_not_spinning`, {name}`FVM.Concurrency.SpinsAt.of_pend`,
  {name}`FVM.Concurrency.SpinsAt.of_obs`.
- Entries carried by a meeting ({ref "pool-logic-entries-carried-by-a-meeting"}[Entries carried by
  a meeting]): {name}`FVM.Concurrency.RdvCarry`, {name}`FVM.Concurrency.RdvCarry.share`,
  {name}`FVM.Concurrency.RdvCarry.share_spec`, {name}`FVM.Concurrency.MeetCarryOk`,
  {name}`FVM.Concurrency.SyncSpec.rcarry`; the default carry's lemmas, for a proof that carries
  nothing: {name}`FVM.Concurrency.syncRequestAssn_meet_of`,
  {name}`FVM.Concurrency.gathered_of_none`.
- Join holders and steady threads, provisional ({ref "pool-logic-steady-threads"}[Steady threads: a
  holder blocked on a join]), but for {name}`FVM.Concurrency.SyncOkJ`, stable but for its
  parameter `jn`: {name}`FVM.Concurrency.SyncOkS`,
  {name}`FVM.Concurrency.Status.Steady`, {name}`FVM.Concurrency.SteadyOk`,
  {name}`FVM.Concurrency.steadyJn`, {name}`FVM.Concurrency.SteadyEnd`,
  {name}`FVM.Concurrency.SyncEndJoin`, {name}`FVM.Concurrency.SyncEndOkS`,
  {name}`FVM.Concurrency.Cfg.JoinsLive`, {name}`FVM.Concurrency.Cfg.joinsLive_none`,
  {name}`FVM.Concurrency.SteadyOk.joinsLive`, {name}`FVM.Concurrency.syncGhostS_bar_fault`.
- Hand-overs, provisional ({ref "pool-logic-hand-overs"}[Hand-overs: joining a thread spawned by a
  thread joined]): {name}`FVM.Concurrency.syncJoined`, {name}`FVM.Concurrency.syncJoin`,
  {name}`FVM.Concurrency.HandEnd`, {name}`FVM.Concurrency.SyncEndOkH`,
  {name}`FVM.Concurrency.SyncOkH`, {name}`FVM.Concurrency.HandEndO`,
  {name}`FVM.Concurrency.syncGhostH_ok_join`, {name}`FVM.Concurrency.syncGhostH_view_join`; in the
  module `PoolLogic.Logic.Hand`, the hand-over's data and agreement:
  {name}`FVM.Concurrency.Perms.handed`, {name}`FVM.Concurrency.estOf`,
  {name}`FVM.Concurrency.Ghost.joinH`, {name}`FVM.Concurrency.Ghost.Acyclic`,
  {name}`FVM.Concurrency.HoldOk.joinH`, {name}`FVM.Concurrency.EstOk`.

Tests: `FVM.Tests.Concurrency.PoolLogic.SyncRule` proves the two threads that sum through a meeting
and then wait at a barrier ({ref "pool-logic-barriers-and-rendezvous-together"}[Barriers and
rendezvous together]), for every input and under every schedule, and runs them under a few
schedules. `FVM.Tests.Concurrency.PoolLogic.SyncLoop` proves two threads that, in each of `N`
rounds, meet and then wait at a barrier, meeting `j` at level `2 * j` and phase `j` at
`2 * j + 1`: for every `N` and under every schedule, both end with `N` and no barrier or rendezvous
fault is reached, a pool stuck at either included. `FVM.Tests.Concurrency.PoolLogic.Levels` checks
the level rule at each arrival of sequences that alternate between objects (a meeting before each
phase, in a loop of any number of rounds; two rendezvous in turn), and gives two strict protocols
whose lists nest: a group and then one of its members alone, and a group and then a sub-group.
`FVM.Tests.Concurrency.PoolLogic.SyncSteady` checks the end condition with steady threads on both
sides of the line it draws, and `FVM.Tests.Concurrency.PoolLogic.SyncSteadyRun` proves a member
that joins a steady helper while it holds slots of both kinds
({ref "pool-logic-steady-threads"}[Steady threads: a holder blocked on a join]).
`FVM.Tests.Concurrency.PoolLogic.SyncHand` follows a hand-over on the ghost state, and
`FVM.Tests.Concurrency.PoolLogic.SyncHandRun` proves a program whose root joins a thread spawned by
a thread it joined ({ref "pool-logic-hand-overs"}[Hand-overs: joining a thread spawned by a thread
joined]).
`FVM.Tests.Concurrency.PoolLogic.MeetCarry` proves an election whose meeting carries a barrier's
slot and completion right to the leader, which completes the phase and frees the barrier
({ref "pool-logic-entries-carried-by-a-meeting"}[Entries carried by a meeting]).
`FVM.Tests.Concurrency.PoolLogic.SyncProgress` checks that the holder of a slot pending at a phase
that has not completed, waiting for nothing and keeping the level rule, spins at the open phase;
that a thread holding only an observer right that carries a phase, at a phase that has not
completed, spins there, and that with one other thread, that thread can move and does not spin;
that with a thread spinning at a barrier, not every thread that can move spins, and with one other
thread, that thread can move and does not spin; and that two threads, each spinning at one
barrier's phase while it holds the other barrier's slot idle at its phase, a livelock, cannot both
keep the level rule. `FVM.Tests.Concurrency.PoolLogic.SpinTerm` proves a program where a thread
spins: main creates a barrier of one member and one phase whose observer right carries a phase,
spawns a tester with the right, arrives and finishes; the tester tests the phase through the right
until the answer is true. Under every schedule there is no barrier or join fault and the right is
not lapped (which one phase gives by itself: the barrier is at phase `0` or `1`), and at every
schedule weakly fair to every thread the program terminates, by the fair measure rule, a helper
existing by progress at the levels (a thread that can move and does not
spin), the tester spinning by {name}`FVM.Concurrency.SpinsAt.of_obs`.
`FVM.Tests.Concurrency.PoolLogic.SpinMeet` proves the same with two phases, in the combined logic:
main arrives at the second phase only holding the right (the observer gate), which the tester,
after its true test of the first phase, hands back at a meeting, the only way an entry at a phase
travels between running threads; so the right is not lapped, and the program terminates under
every weakly fair schedule.
`FVM.Tests.Concurrency.PoolLogic.SpinWork` proves, for every amount of work `N`, a program where a
member spins through its pending slot while another works: main creates a barrier of two members
and one phase, spawns a worker with the second slot, arrives without waiting and tests the phase
until the answer is true; the worker takes `N` steps of work, then arrives and waits. Under every
schedule there is no barrier or join fault, and at every schedule weakly fair to every thread the
program terminates, by the fair measure rule with a distance of the helper's own, its moves left
before its arrival: main is the helper until it arrives, the worker after, a helper existing by
progress at the levels, main spinning by {name}`FVM.Concurrency.SpinsAt.of_pend`.

{docstring FVM.Concurrency.syncGhost}

{docstring FVM.Concurrency.CrossOk}

{docstring FVM.Concurrency.SyncEndOkS}

{docstring FVM.Concurrency.SyncSpec}

{docstring FVM.Concurrency.sync_no_stuck}

{docstring FVM.Concurrency.SpinsAt}

{docstring FVM.Concurrency.sync_progress}

{docstring FVM.Concurrency.SpinsAt.of_pend}

{docstring FVM.Concurrency.SpinsAt.of_obs}

## `FVM.Libraries.Concurrency.PoolLogic.AgreedRule`
%%%
tag := "pool-logic-fvmconcurrencypoollogicagreedrule"
%%%

The agreed rule ({ref "pool-logic-agreed-groups"}[Agreed groups]), in the root module
`PoolLogic.AgreedRule` and its modules `Defs`, `Ghost` and `Act`. _Provisional_ (CONTRIBUTING,
"Stability tiers"): no language uses these modules yet.

- Ghost state and views: {name}`FVM.Concurrency.AgGrp`, {name}`FVM.Concurrency.AgTok`,
  {name}`FVM.Concurrency.AgV`, {name}`FVM.Concurrency.AgG`, {name}`FVM.Concurrency.AgG.view`,
  {name}`FVM.Concurrency.AgG.held`, {name}`FVM.Concurrency.AgG.Ok`.
- Its moves: {name}`FVM.Concurrency.AgG.opn`, {name}`FVM.Concurrency.AgG.set`,
  {name}`FVM.Concurrency.AgG.cls`, {name}`FVM.Concurrency.AgG.give`, and what a step does:
  {name}`FVM.Concurrency.AgAct`, {name}`FVM.Concurrency.AgV.lent`,
  {name}`FVM.Concurrency.AgAct.back`, {name}`FVM.Concurrency.AgG.act`.
- The component and the logic: {name}`FVM.Concurrency.agGhost`, {name}`FVM.Concurrency.AgPSpec`,
  {name}`FVM.Concurrency.AgPInv`, {name}`FVM.Concurrency.AgPInv.init`,
  {name}`FVM.Concurrency.AgPInv.step`, {name}`FVM.Concurrency.AgPSpec.adequacy`,
  {name}`FVM.Concurrency.AgPSpec.adequacy_done`, {name}`FVM.Concurrency.AgPSpec.safety`,
  {name}`FVM.Concurrency.AgPInv.no_join_fault`, {name}`FVM.Concurrency.AgPSpec.no_join_fault`,
  {name}`FVM.Concurrency.AgPInv.no_bar_fault`, {name}`FVM.Concurrency.AgPSpec.no_bar_fault`.

Tests: `FVM.Tests.Concurrency.PoolLogic.Agreed` proves two threads that write one value into a cell
with no order between their writes and each read it back, and a group closed by the holder of its
one token, who gets the cell back ({ref "pool-logic-agreed-groups"}[Agreed groups]).

{docstring FVM.Concurrency.AgPSpec}

{docstring FVM.Concurrency.AgG.act}

{docstring FVM.Concurrency.AgPInv.step}

## `FVM.Libraries.Concurrency.PoolLogic.AgreedMeet`
%%%
tag := "pool-logic-fvmconcurrencypoollogicagreedmeet"
%%%

Agreed groups closed at a meeting
({ref "pool-logic-agreed-groups-closed-at-a-meeting"}[Agreed groups closed at a meeting]), in the
root module `PoolLogic.AgreedMeet` and its modules `Defs`, `Act`, `Ghost` and `Parts`; the slots'
moves are in `PoolLogic.SyncRule.Moves`. _Provisional_ (CONTRIBUTING, "Stability tiers"): no
language uses these modules or the slots' moves yet.

- The plan and the ghost state: {name}`FVM.Concurrency.AgMeet`, {name}`FVM.Concurrency.AgPlan`,
  {name}`FVM.Concurrency.AgMSt`, {name}`FVM.Concurrency.AgMTv`, {name}`FVM.Concurrency.AgMG`,
  {name}`FVM.Concurrency.AgMG.held`, {name}`FVM.Concurrency.AgMG.Ok`,
  {name}`FVM.Concurrency.AgMArrive`.
- What a step does: {name}`FVM.Concurrency.AgMUse`, {name}`FVM.Concurrency.AgMAct`,
  {name}`FVM.Concurrency.AgMWrites`, {name}`FVM.Concurrency.AgMTakes`,
  {name}`FVM.Concurrency.AgMV.lent`, {name}`FVM.Concurrency.AgMAct.back`,
  {name}`FVM.Concurrency.AgMG.act`.
- The slots' moves and the component: {name}`FVM.Concurrency.RdvSlotMove`,
  {name}`FVM.Concurrency.RdvSlotStep`, {name}`FVM.Concurrency.syncGhost_bar_step_slots`,
  {name}`FVM.Concurrency.AgMG.Ok.barStep`, {name}`FVM.Concurrency.agMeetGhost`.
- The logic: {name}`FVM.Concurrency.AgMSpec`, {name}`FVM.Concurrency.AgMInv`,
  {name}`FVM.Concurrency.AgMInv.step`, {name}`FVM.Concurrency.AgMSpec.adequacy`,
  {name}`FVM.Concurrency.AgMSpec.adequacy_done`, {name}`FVM.Concurrency.AgMSpec.safety`,
  {name}`FVM.Concurrency.AgMSpec.no_join_fault`, {name}`FVM.Concurrency.AgMSpec.no_bar_fault`,
  {name}`FVM.Concurrency.AgMSpec.safety_kind`, {name}`FVM.Concurrency.AgMSpec.run_safe`,
  {name}`FVM.Concurrency.AgMSpec.safe_no_report`.
- By its parts (`Parts`): {name}`FVM.Concurrency.AgMSyncSpec`, {name}`FVM.Concurrency.agmNextAssn`,
  {name}`FVM.Concurrency.syncStatusAssn_stable_of`, {name}`FVM.Concurrency.AgMSyncSpec.toAgMSpec`,
  {name}`FVM.Concurrency.AgMSyncSpec.init`, {name}`FVM.Concurrency.AgMAct.view_stay`,
  {name}`FVM.Concurrency.AgMAct.view_take`, {name}`FVM.Concurrency.AgMAct.view_opn`,
  {name}`FVM.Concurrency.AgMAct.view_none`.

Tests: `FVM.Tests.Concurrency.PoolLogic.AgreedMeet` gives a plan for a rendezvous of two members and
checks the rule's pieces on it; `FVM.Tests.Concurrency.PoolLogic.AgreedMeetRun` proves two threads
that write one value between the two meetings, after which one takes the cell and reads it
({ref "pool-logic-agreed-groups-closed-at-a-meeting"}[Agreed groups closed at a meeting]).

{docstring FVM.Concurrency.AgPlan}

{docstring FVM.Concurrency.AgMG.Ok}

{docstring FVM.Concurrency.AgMSpec}

{docstring FVM.Concurrency.AgMSyncSpec}

## Using the pool logic
%%%
tag := "pool-logic-using-the-pool-logic"
%%%

:::table +header
*
  * you have
  * you get
  * how
*
  * a pool program, a shared resource, and for each thread an assertion at each status, an error
    assertion and a guarantee
  * a pool specification, once each step has its local triple and keeps its thread's guarantee,
    and the stability, join and wake-up obligations hold
  * {name}`FVM.Concurrency.PSpec`, at the join permissions by default
    ({name}`FVM.Concurrency.joinGhost`)
*
  * assertions that read only the owned memory
  * a pool specification whose stability, guarantees and wake-ups are already proved
  * {name}`FVM.Concurrency.SSpec`, then {name}`FVM.Concurrency.SSpec.toPSpec`; for a spawn whose
    child gets no permission, {name}`FVM.Concurrency.nxA_spawn`, and for an unordered one,
    {name}`FVM.Concurrency.nxA_spawnU`; for a blocked joiner's assertion
    and its join obligation, {name}`FVM.Concurrency.joinTo` and
    {name}`FVM.Concurrency.joinTo_join`
*
  * a well-formed memory, and one thread whose first assertion, at the start's ghost view, holds
    beside the shared resource
  * the pool invariant at the start
  * {name}`FVM.Concurrency.PInv.init`, or {name}`FVM.Concurrency.SSpec.init`
*
  * the invariant at a start, and a configuration that an interleaving reaches from it under the
    same oracles
  * the invariant there, and the postcondition of each finished thread not yet joined
  * {name}`FVM.Concurrency.adequacy`, {name}`FVM.Concurrency.adequacy_done`, or
    {name}`FVM.Concurrency.SSpec.adequacy_done`
*
  * the invariant at a start
  * every fault reached under the start's oracles is a thread error that its error assertion
    allows: no bad join, no barrier fault
  * {name}`FVM.Concurrency.safety`, {name}`FVM.Concurrency.no_join_fault`,
    {name}`FVM.Concurrency.no_bar_fault`; together, {name}`FVM.Concurrency.fault_err`, and for the
    pool's run, {name}`FVM.Concurrency.run_fault_err`
*
  * the invariant at a start, and error assertions by kind for the program's own classifier, with a
    single trap assertion
  * under the start's oracles, every fault reached, and every fault that the pool's run ends in, is
    a thread error of an allowed kind; neither truncation nor arbitrary continuation reports
    undefined behaviour, for any model
  * {name}`FVM.Memory.kindQE` at {name FVM.Concurrency.Prog.kind}`Prog.kind`;
    {name}`FVM.Concurrency.safety_kind`, {name}`FVM.Concurrency.fault_kind`,
    {name}`FVM.Concurrency.run_safe`; {name}`FVM.Concurrency.safe_no_report`, and for truncation
    {name}`FVM.Concurrency.PostUB.Reports.stop_arb`. The former is the hypothesis of
    {name}`FVM.Concurrency.arb_sound`: when the program's hook emits nothing on an unchanged memory,
    a replacement of the steps that end in undefined behaviour adds no consistent finite run to the
    program's, under the start's oracles
*
  * the same
  * under the start's oracles, no undefined behaviour reported with silenced threads, for every
    judge of the events of faulting moves and every model
  * {name}`FVM.Concurrency.PSpec.not_reportsJ`; its instance for letter-first,
    {name}`FVM.Concurrency.PSpec.not_reports_letterFirst`
*
  * a start and oracles under which no reachable fault is of kind
    {name FVM.Memory.ErrKind.ub}`ub`, however proved
  * no undefined behaviour reported with silenced threads, for every judge and every model
  * {name}`FVM.Concurrency.not_reportsJ_of_reach`
*
  * the invariant at a start, and a cell that every thread's assertion owns in full at some
    statuses, none of them finished
  * mutual exclusion under the start's oracles: two distinct threads are never at such statuses at
    once
  * {name}`FVM.Concurrency.adequacy_excl`; the separation it rests on, for any two distinct
    threads not finished, {name}`FVM.Concurrency.adequacy_pair`
*
  * a shared resource made of a fact on the memory beside an owned part
  * step triples proved on the fact and the owned part apart
  * {name}`FVM.Concurrency.withS_guard`, {name}`FVM.Memory.LTriple.withS`; for a fact alone,
    {name}`FVM.Concurrency.withS_emp`
*
  * facts on the memory's global part in the assertions, and steps that are unknown code
    ({ref "memory-layer-unknown-code"}[Unknown code]) over a lawful memory model
  * the memory model's rely as every thread's guarantee
  * {name}`FVM.Memory.ViaRun`, then {name}`FVM.Concurrency.guar_of_viaRun`
*
  * a program that differs from a specified one only in its hook or its error classifier
  * the same specification and its results; those by error kind only with the same classifier
  * {name}`FVM.Concurrency.PSpec.transport`
*
  * step triples to prove, and helper programs that the steps call
  * the symbolic executor through the pool's assertion formers, the helpers' triples used where a
    step calls them, and join permissions evaluated at a thread
  * `lvcgen`, with `FVM.Libraries.Concurrency.PoolLogic.VCGen` imported and each helper's triple
    tagged `@[lspec]`; the tactic `ghost_simp`
*
  * threads that meet at barriers, and for each barrier a barrier protocol: what each member hands
    in and takes out at each phase, provided that what all hand in entails what all take out, with
    a level per phase that orders the waits
  * a pool specification at the barriers' component, its invariant at the start, adequacy, and no
    barrier fault, a pool stuck at a strict barrier included
  * {name}`FVM.Concurrency.BarProtocol`, {name}`FVM.Concurrency.BarSpec`, then
    {name}`FVM.Concurrency.BarSpec.toBarPSpec`; {name}`FVM.Concurrency.BarPInv.init`,
    {name}`FVM.Concurrency.BarPSpec.adequacy`, {name}`FVM.Concurrency.BarPSpec.no_bar_fault`, and
    the other results of the pool logic restated at the component
*
  * threads that meet at rendezvous, and for each rendezvous a rendezvous protocol: its members by
    id, its meetings in order, and what each member hands in with its payload and takes out of the
    gather, provided that, for any payloads, what all hand in entails what all take out, with a
    level per meeting, never decreasing along each member's meetings, and, at a strict rendezvous,
    member lists that nest
  * a pool specification at the rendezvous's component, its invariant at the start, adequacy, and
    no rendezvous fault, a pool stuck at a strict rendezvous included
  * {name}`FVM.Concurrency.RdvProtocol`, {name}`FVM.Concurrency.RdvSpec`, then
    {name}`FVM.Concurrency.RdvSpec.toRdvPSpec`; {name}`FVM.Concurrency.RdvSpec.init`,
    {name}`FVM.Concurrency.RdvPSpec.no_bar_fault`
*
  * threads that meet at barriers and at rendezvous, with one scale of levels for both
  * the same, at one component for both, with the level rule across kinds
  * {name}`FVM.Concurrency.SyncSpec`, then {name}`FVM.Concurrency.SyncSpec.toSyncPSpec`;
    {name}`FVM.Concurrency.SyncSpec.init`, {name}`FVM.Concurrency.SyncPSpec.no_bar_fault`
*
  * ghost state other than the join permissions and the slots of barriers and rendezvous
  * adequacy and the results read off it, for that component
  * a {name FVM.Concurrency.PGhost}`PGhost`, which gives its own right to join, and its laws; the
    specification's fields {name FVM.Concurrency.PSpec.ends}`ends` and
    {name FVM.Concurrency.PSpec.ob}`ob`
:::
