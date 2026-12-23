import VersoManual
import FVM.Core
import FVM.Libraries.FrontendKit.Loops
import FVM.Libraries.GpuKit

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "GPU kernel launches" =>
%%%
tag := "gpu-kit"
%%%

A _GPU kernel_ is a function that a _launch_ runs in many threads at once. A _host_ thread starts
the launch's threads, its _grid_, split into _thread groups_ of one size, which some languages
gather into larger units. The threads of a thread group wait for each other at barriers, and in
some languages small groups of them meet at collective operations, where each brings a value and
leaves with the values of all. Every language with GPU kernels needs the same pieces to give a
launch a meaning: a numbering of the threads and of the objects they wait at; a host that creates
those objects, spawns the threads and joins them; and a name for the point at which a thread waits,
one that tells apart the iterations of a loop around it.

This library gives those pieces once, for any language. The launch's _geometry_ numbers the threads
and the objects in advance and gives each thread its coordinates in the grid. The host's skeleton
creates, spawns and joins. The arrival key names the point a thread waits at, with the loops that
the {ref "frontend-kit"}[front-end toolkit]'s analysis finds
({ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and reducibility]). A launch rule
proves the host's half of a launch once, so that a proof about a kernel is a proof about its
threads. The library builds on the Concurrency libraries: the {ref "pool-layer"}[pool], which gives
threads, their spawns and joins, and the objects they wait at; the {ref "pool-logic"}[pool logic];
and the {ref "graphs-and-models"}[graphs] of the pool's runs, where a memory model with scopes reads
the coordinates of each access's thread. It reaches the core only through those libraries, and
neither the core nor the pool imports it.

:::table +header
*
  * part
  * what it gives a language
*
  * {ref "gpu-kit-the-arrival-key"}[The arrival key]
  * a name for the point a thread reached, from the sites of its frames and the counts of the loops
    around them
*
  * {ref "gpu-kit-counting-iterations"}[Counting iterations]
  * the loop counts each launched thread keeps, beside the ids of the objects it waits at
*
  * {ref "gpu-kit-the-geometry"}[The geometry]
  * the levels of a launch, each thread's coordinates, and the ids of the threads and of the
    objects each level's units wait at
*
  * {ref "gpu-kit-places-in-the-graph"}[Places in the graph]
  * that the coordinates a memory model with scopes reads off each access are the geometry's
*
  * {ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]
  * the host's steps (its creations, spawns and joins) and a launched thread's end
*
  * {ref "gpu-kit-the-launch-rule"}[The launch rule]
  * a specification of a whole launch in the pool logic, from a specification of its threads
*
  * {ref "gpu-kit-barriers-that-wait-for-transactions"}[Barriers that wait for transactions]
  * a barrier's protocol with transactions, its obligations proved once, from a plan of its numbers
    and payloads; provisional
*
  * {ref "gpu-kit-agreed-groups-in-a-launch"}[Agreed groups in a launch]
  * the launch rule for threads that write one value to the same cells between two meetings;
    provisional
:::

The next sections say how a language uses the library: what it supplies, what it offers, an
example, what is guaranteed and where the library stops. A section per part then shows how it
works.

```lean -show
namespace GpuKitChapter

open FVM.Concurrency FVM.GpuKit FVM.FrontendKit.Loops
```

# What a language supplies
%%%
tag := "gpu-kit-what-a-language-supplies"
%%%

A launch is a pool program ({ref "pool-layer-programs-and-pool-configurations"}[Programs and pool
configurations]) whose first thread, the one the pool starts with, is the host. The library gives
the parts that do not depend on the language; the language supplies the rest. Both are stated in
the pool's terms, which the pool's chapters define and this list only recalls.

*The pool's objects, in brief.*

- A _barrier_ counts its members' arrivals in _phases_, its rounds of waiting. An arrival carries an
  _arrival key_, the language's name for the dynamic instance of the barrier that the thread
  reached. At a _strict_ barrier, an arrival whose key differs from an earlier arrival's of the same
  phase is the fault {name FVM.Concurrency.BarFail.diverge}`diverge`, and a pool stuck with a thread
  waiting there is the fault {name FVM.Concurrency.BarFail.stuck}`stuck`
  ({ref "pool-layer-the-barrier-object"}[The barrier object]).
- A member leaves a barrier for good by a _drop_. Without _exit order_, a flag fixed at the
  barrier's creation, it counts as arrived from then on, so the others wait only for the members
  that remain; with it, a drop while the phase has arrivals, or an arrival after a drop, is the
  fault {name FVM.Concurrency.BarFail.exit}`exit`.
- A _rendezvous_ holds _meetings_: a thread arrives with an arrival key, a _member list_ (the
  threads it is to meet) and a _payload_, a value encoded in naturals, and the pending arrivals with
  one key and one list make up a meeting. It completes once each member has arrived or left the
  rendezvous, and each member that arrived leaves with the meeting's _gather_: each arrived member
  with its payload, in member order ({ref "pool-layer-the-rendezvous-object"}[The rendezvous
  object]).
- A thread leaves a rendezvous for good by _quitting_ it. Without exit order, a quit counts as its
  arrival at every meeting that lists it; with it, a quit while an arrival pends at a meeting that
  lists the thread, or an arrival whose list names a thread that has quit, is the fault
  {name FVM.Concurrency.BarFail.exit}`exit`. The order is kept per meeting, so the other meetings
  go on.
- At a strict rendezvous, two pending arrivals whose lists share a thread that has not quit, and
  differ in list or key, _clash_: the two meetings cannot both complete while that thread waits at
  one of them, so the clash is the fault {name FVM.Concurrency.BarFail.diverge}`diverge` rather than
  a wait. A thread that has quit counts as arrived at both, so it causes no clash.
- A fault's error kind is the language's: undefined behaviour by default, but
  {name FVM.Memory.ErrKind.unsupported}`unsupported` for a breach of exit order
  ({ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]).
- In the pool logic, each barrier and rendezvous has a _protocol_: what each _slot_, a right to
  arrive held by one thread at a time, hands in and takes out at each phase or meeting, and each
  phase's and meeting's _level_, a number (not a level of a launch's geometry) that orders the
  waits, so that no threads wait for each other in a cycle
  ({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule],
  {ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]).

*What the language supplies.* A language that uses the launch rule's program, a host program the
library gives ({name}`FVM.GpuKit.launchProg`, {ref "gpu-kit-the-hosts-skeleton"}[The host's
skeleton]), gives the first three items, the threads' step and the launch's success status as the
fields of a {name}`FVM.GpuKit.Launch`, and writes no host control.

- *The launch's configuration:* the number of thread groups and their size, or a geometry
  ({name}`FVM.GpuKit.Geometry`, {ref "gpu-kit-the-geometry"}[The geometry]), with the flags of the
  barriers and rendezvous, which have no default
  ({ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]).
- *The host's check and set-up:* the check may refuse the launch with a status, and then no thread
  runs; the set-up allocates and writes what the launch needs first, such as the GPU kernel's
  arguments. The launch rule's program fixes both before the run ({ref "gpu-kit-limits"}[Limits]).
- *Each launched thread's first state and control,* from its index and the ids the host recorded.
  The control holds the thread's coordinates in the grid, its _bookkeeping_
  ({name}`FVM.GpuKit.BarBook`) and its first step. The bookkeeping holds the ids of the thread's
  barriers and rendezvous, the counts of the loops the thread is in, and an _answered mark_, for a
  language whose thread resumes at the barrier call it waited at
  ({ref "gpu-kit-counting-iterations"}[Counting iterations]).
- *The host's controls,* only for a language that builds its own host program from the skeleton:
  one per stage, each holding what the stage reads, such as the ids created so far
  ({ref "pool-layer-programs-and-pool-configurations"}[Programs and pool configurations]).
- *The threads' own step,* which runs the GPU kernel and keeps the bookkeeping:
  - at each jump of a function's control-flow graph, it tells {name}`FVM.GpuKit.BarBook.edge`
    whether the jump closes an iteration of a loop, and at each call it starts the callee's counts
    ({name}`FVM.GpuKit.BarBook.enter`);
  - at a barrier call, it arrives at the barrier with the arrival key it builds from its frames;
  - at a collective operation, it arrives at its unit's rendezvous with a key, the members' ids,
    which {name}`FVM.GpuKit.Geometry.memberTid` computes from their indices in the unit, and its
    payload. The key names the operation's dynamic instance, as at a barrier, since arrivals meet
    only with arrivals of the same key and member list;
  - at its end, it quits each of its rendezvous and drops from each of its barriers, in the order
    and of the kind the language's definition gives
    ({ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]).
- *The arrival key's layout:* for each frame, a list of naturals that holds its _site_, the
  position in the code of the call it runs or waits at (such as its function, block and index in
  the block), then each loop around the site with its count. The library makes one arrival key of
  the frames' lists ({name}`FVM.GpuKit.flatKey`).
- *Each function's control-flow graph,* for the front-end toolkit's analysis of loops
  ({ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and reducibility]): its jumps,
  a dominance test (its {ref "frontend-kit-dominators-as-a-certificate"}[dominators] give one), and
  a fuel that bounds the analysis's searches.
- *What to do with a function that is not reducible*
  ({ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and reducibility]), in which
  the counts may not tell apart two visits of a site ({ref "gpu-kit-limits"}[Limits]).

The parts fit in this order. For each function, the language finds the jumps that close a loop and
the loops around each block, and checks that the function is reducible; these depend only on the
program. The host then creates the barriers and the rendezvous, records their ids, and spawns the
threads, each with its coordinates and its bookkeeping. As a thread runs, its step updates the
counts at every jump and call; at a barrier call, it builds the arrival key from its frames and
arrives; at a collective operation, it meets. The host ends once it has joined every thread.

# What it offers
%%%
tag := "gpu-kit-what-it-offers"
%%%

The {ref "gpu-kit-reference"}[Reference] gives the signatures. A loop's header is the block where it
starts again at each iteration, and a loop-closing jump is a jump into the header from a block of
its loop ({ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and reducibility]). An
activation is named by its depth, the place of its frame in the thread's stack, from `1` for the
outermost. The three creation functions are cases of one another, for configurations of growing
size ({ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]).

:::table +header
*
  * definition
  * takes
  * gives
*
  * {name}`FVM.GpuKit.hostCreate`
  * the number of thread groups and their size, the strictness, the exit order, the barriers
    created so far, the control to go on at with the new barrier's id recorded, the control of
    the spawns
  * a request for the next barrier, with that strictness and exit order, or the spawning stage
*
  * {name}`FVM.GpuKit.hostCreateN`
  * a plan of barriers (each one's expected members, strictness and exit order), the barriers
    created so far, the same two controls
  * a request for the plan's next barrier, or the spawning stage
*
  * {name}`FVM.GpuKit.hostCreateAll`
  * a plan of barriers and one of rendezvous (each one's strictness and exit order), the objects
    created so far, the same two controls
  * a request for the next barrier, then for the next rendezvous, or the spawning stage
*
  * {name}`FVM.GpuKit.Geometry`
  * (a structure: the levels, outermost first)
  * {name}`FVM.GpuKit.Geometry.placeOf`: a thread's place; {name}`FVM.GpuKit.Geometry.barPlan` and
    {name}`FVM.GpuKit.Geometry.rdvPlan`: the plans of its barriers and rendezvous;
    {name}`FVM.GpuKit.Geometry.tidOf`: a thread's id; {name}`FVM.GpuKit.Geometry.memberTid`: the id
    of a unit's thread from its index in the unit
*
  * {name}`FVM.GpuKit.Geometry.geo`
  * a prefix, the place given to the other threads, a thread's number in the graph
  * that thread's place
*
  * {name}`FVM.GpuKit.hostSpawn`
  * the number of threads and of objects created before them (barriers and rendezvous), the
    thread's index, its control and state, the host's control after the spawn, the joining control
  * the spawn of that thread, or the joining stage
*
  * {name}`FVM.GpuKit.hostJoin`
  * the number of threads and objects the host created, the index of the next to join, the
    joining control, the success status
  * the join of that thread, or the host's end with the status
*
  * {name}`FVM.GpuKit.exitDrop`
  * the thread's bookkeeping, the drop's kind, the control of the rest of its drops, from the
    bookkeeping left, the control at which its end goes on
  * a drop of that kind from its first barrier, or, with no barrier, that control
*
  * {name}`FVM.GpuKit.exitQuit`
  * the thread's bookkeeping, the quit's kind, the control of the rest of its quits, the control
    of the rest of its end
  * a quit from its first rendezvous, or, with no rendezvous, that control
*
  * {name}`FVM.GpuKit.BarBook`
  * (a structure)
  * the thread's barriers and rendezvous, the iteration counts, the answered mark
*
  * {name}`FVM.GpuKit.BarBook.edge`
  * a depth, the jump's target, whether the jump closes an iteration
  * the bookkeeping after the jump
*
  * {name}`FVM.GpuKit.BarBook.enter`
  * a depth
  * the bookkeeping when a new activation takes that depth
*
  * {name}`FVM.GpuKit.BarBook.iter`
  * a depth and a header
  * that loop's iteration count in that activation
*
  * {name}`FVM.GpuKit.BarBook.pass`, {name}`FVM.GpuKit.BarBook.unpass`
  * the bookkeeping
  * the bookkeeping with the answered mark set, or cleared
*
  * {name}`FVM.GpuKit.flatKey`
  * a list of lists of naturals, one per frame
  * one arrival key
*
  * {name}`FVM.GpuKit.launchProg`
  * a {name}`FVM.GpuKit.Launch`: the plans of barriers and rendezvous, the number of threads, the
    thread program, each thread's first control and state from its index and the recorded ids,
    the success status, the check, the set-up
  * the launch as a pool program
*
  * {name}`FVM.GpuKit.syncLaunchSpec`
  * a {name}`FVM.GpuKit.SyncLaunchSpec`: the threads' specification, the protocols of the barriers
    and rendezvous, the threads' slots and resources, the set-up's triple
  * the launch's specification in the pool logic, with
    {name}`FVM.GpuKit.sync_launch_no_bar_fault` and {name}`FVM.GpuKit.sync_launch_done`
*
  * {name}`FVM.GpuKit.agmLaunchSpec`
  * an {name}`FVM.GpuKit.AgMLaunchSpec`: a {name}`FVM.GpuKit.SyncLaunchSpec`'s fields over a
    thread specification under the rule for agreed groups, at a plan of groups
  * the launch's specification under that rule, with {name}`FVM.GpuKit.agm_launch_no_bar_fault`
    and {name}`FVM.GpuKit.agm_launch_done`; provisional
*
  * {name}`FVM.GpuKit.TransactionPlan.toBarProtocol`,
    {name}`FVM.GpuKit.TransactionPlan.toTxProtocol`
  * a {name}`FVM.GpuKit.TransactionPlan`: a barrier's phases and their levels, its completion
    rights and their amounts, the amount its member expects, what the member and the rights hand
    in, the payload, and facts on them; for the second, whether the expectation is made apart from
    the arrival
  * the barrier's protocol in the pool logic, and its transaction protocol on the barrier object,
    with {name}`FVM.GpuKit.TransactionPlan.full_rule`; provisional
:::

# A barrier inside a loop, and a meeting
%%%
tag := "gpu-kit-a-barrier-inside-a-loop"
%%%

*Running example: a barrier inside a loop.* A GPU kernel has five blocks. Block `0` jumps to block
`1`, the header of a loop ({ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and
reducibility]). Block `1` branches on the thread: to block `2`, which calls the barrier at its first
position, or straight to block `3`. Block `2` jumps to `3`, and block `3` jumps back to `1` or out
to block `4`. In the loop's first iteration, one thread of a thread group takes the barrier and
another skips it; the second reaches the barrier in the loop's second iteration, in the same phase
as the first. The example recurs in {ref "gpu-kit-counting-iterations"}[Counting iterations].

The language supplies the jumps and the dominance, where block `0` dominates every block, block
`1` every block but `0`, and block `3` block `4`:

```lean
def succs : Nat → List Nat
  | 0 => [1]
  | 1 => [2, 3]
  | 2 => [3]
  | 3 => [1, 4]
  | _ => []

def dom (x y : Nat) : Bool :=
  x == y || x == 0 || (x == 1 && y != 0) || (x == 3 && y == 4)
```

The front-end toolkit's analysis finds the loop, with a fuel of `5`, the number of blocks
({ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and reducibility]). The jump
from `3` to `1` closes an iteration, since `1` dominates `3`; the loop of header `1` is around
block `2`; and the graph is reducible, given for each block its jumps that close no loop:

```lean
example : backEdges [0, 1, 2, 3, 4] succs dom = [(3, 1)] := rfl

example : loopsAround succs 5 [(3, 1)] 2 = [1] := rfl

example : reducible 0 succs 5 (fun u => (succs u).filter fun v => !dom v u) = true := rfl
```

Each thread's step keeps its bookkeeping: `c.enter d` starts an activation at depth `d`,
`c.edge d h b` records a jump of that activation into block `h`, loop-closing when `b`, and
`c.iter d h` reads the count of the loop of header `h`. The GPU kernel's activation is the
thread's outermost, at depth `1`. Both threads enter the loop by the jump from `0` to `1`; the
second also takes the jump from `3` back to `1` before it reaches the barrier. The jumps into
blocks that head no loop change nothing and are left out. A frame's list is its block, its
position, then the loop around it with its count:

```lean
def first : BarBook := (({} : BarBook).enter 1).edge 1 1 false

def second : BarBook := first.edge 1 1 true

def key (c : BarBook) : BKey := flatKey [[2, 0, 1, c.iter 1 1]]

example : key first = [4, 2, 0, 1, 0] := rfl

example : key second = [4, 2, 0, 1, 1] := rfl
```

Notice the leading `4`: {name}`FVM.GpuKit.flatKey` puts each frame's length before its list
({ref "gpu-kit-the-arrival-key"}[The arrival key]). The two arrival keys differ only in the count.

At the strict barrier of their thread group, the second arrival is a key mismatch: the barrier's
fault {name FVM.Concurrency.BarFail.diverge}`diverge`, undefined behaviour under the default kinds
({ref "pool-layer-the-barrier-object"}[The barrier object]). The next check runs the pool's barrier
object itself. In it, `Bar.mk' b n s eo` is a barrier of id `b` for `n` members, strict when `s`,
with exit order when `eo`, and `o.arrive i { key := k }` records thread `i`'s arrival with the
arrival key `k`, or fails with the barrier's fault. The ids are those that
{ref "gpu-kit-the-hosts-skeleton"}[the host's skeleton] gives the first thread group of a launch of
two thread groups of two threads:

```lean
example :
    ((Bar.mk' [0] 2 true false).arrive [2] { key := key first }).bind
      (·.arrive [3] { key := key second }) =
      .error .diverge :=
  rfl
```

Notice that the two threads reached the same site in the same phase; only the count told the
arrivals apart.

*A meeting, then a quit.* Two threads meet at their unit's rendezvous, each bringing a number, as
at a collective sum; in another run, one of them ends while the other waits. The example recurs in
{ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton] and {ref "gpu-kit-the-launch-rule"}[The
launch rule]. Its {name}`FVM.GpuKit.Geometry` has one {name}`FVM.GpuKit.Level`
({ref "gpu-kit-the-geometry"}[The geometry]), of two threads and one strict rendezvous, its exit
order a parameter; the level's barrier flags are spelled out, though it has no barrier, since no
flag has a default. The host creates the
rendezvous, its child `[0]`, then the threads `[1]` and `[2]`: the host's child `k` has the id
`[k]` ({ref "pool-layer-thread-ids"}[Thread ids]). `g.rdvsOf i` lists thread `i`'s rendezvous, and
`g.members l i` the threads of its unit of level `l`:

```lean
def duo (eo : Bool) : Geometry :=
  ⟨[{ ext := [2], strict := false, exitOrd := false, rdvs := 1, rdvStrict := true,
      rdvExitOrd := eo }]⟩

example : (duo false).rdvsOf 0 = [[0]] ∧ (duo false).members 0 0 = [[1], [2]] :=
  ⟨rfl, rfl⟩
```

The next checks run the pool's rendezvous object ({ref "pool-layer-the-rendezvous-object"}[The
rendezvous object]), which numbers its meetings. `Rdv.mk' r s eo` is a rendezvous of id `r`, strict
when `s`, with exit order when `eo`. `o.meet i k ms v` records thread `i`'s arrival with key `k`,
member list `ms` and payload `v`, and answers the rendezvous and the meeting's number, or fails;
`o.quit i` records thread `i`'s quit, or fails. `o.result n` is `some` of meeting `n`'s gather once
the meeting has completed, `none` before. Both threads arrive with one key, the empty one here:

```lean
example :
    (do
      let (o, _) ← (Rdv.mk' [0] true false).meet [1] [] [[1], [2]] [10]
      let (o, n) ← o.meet [2] [] [[1], [2]] [20]
      return o.result n) =
      (.ok (some [([1], [10]), ([2], [20])]) : Except BarFail _) :=
  rfl
```

Notice that each thread leaves with both payloads, each named by its thread, and computes the sum
itself: the rendezvous passes values and computes nothing.

A thread's end quits its rendezvous ({ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton] shows
the request, with this example). If thread `[2]` ends while
thread `[1]` waits at their meeting, its quit completes the meeting without exit order, the gather
holding `[1]`'s payload alone, as in the pool's example
({ref "pool-layer-the-rendezvous-object"}[The rendezvous object]); with exit order, the quit is the
fault {name FVM.Concurrency.BarFail.exit}`exit`:

```lean
example :
    (do
      let (o, _) ← (Rdv.mk' [0] true true).meet [1] [] [[1], [2]] [10]
      o.quit [2]) =
      (.error .exit : Except BarFail Rdv) :=
  rfl
```

Notice that the quit faults because a pending meeting lists `[2]`. The test module
`FVM.Tests.GpuKit.LogicSync` proves a launch of this geometry without exit order whose threads both
meet and then quit ({ref "gpu-kit-the-launch-rule"}[The launch rule]); a thread that may end before
its meeting, as `[2]` does here, has no such proof ({ref "gpu-kit-limits"}[Limits]).

# What it guarantees
%%%
tag := "gpu-kit-what-it-guarantees"
%%%

The bookkeeping, the arrival key, the geometry, the places in the graph and the launch rule come
with theorems. The launch rule proves its host's steps; of the skeleton's functions, which a
language's own program uses, only the creations have theorems
({name}`FVM.GpuKit.hostCreate_eq_hostCreateN`, {name}`FVM.GpuKit.hostCreateAll_nil`). The
front-end toolkit's analysis of loops, which the counts rely on, is only tested (that toolkit's
{ref "frontend-kit-what-the-toolkit-guarantees"}[What it guarantees]).

- *The counts move as described:* a loop-closing jump adds one to its loop's count
  ({name}`FVM.GpuKit.BarBook.iter_back`), another jump into the header sets it to `0`
  ({name}`FVM.GpuKit.BarBook.iter_entry`), a jump leaves the other loops' counts alone
  ({name}`FVM.GpuKit.BarBook.iter_edge_ne`), and a new activation counts its loops from `0`
  ({name}`FVM.GpuKit.BarBook.iter_enter`).
- *The arrival key reads back uniquely* ({name}`FVM.GpuKit.flatKey_inj`): two lists of frames with
  one arrival key are equal. So, when the language builds every arrival key with
  {name}`FVM.GpuKit.flatKey`, two arrivals at a strict barrier in one phase are a key mismatch
  exactly when the lists of their frames differ.
- *The barriers' ids are the geometry's:* the host creates as many barriers as the geometry counts
  ({name}`FVM.GpuKit.Geometry.barPlan_length`), and the plan's entry for barrier `j` of a unit of
  level `l` expects that unit's threads, with the level's strictness and exit order
  ({name}`FVM.GpuKit.Geometry.barPlan_barIdx`). One-barrier-per-group creation is such a plan
  ({name}`FVM.GpuKit.hostCreate_eq_hostCreateN`).
- *A place names its units:* two threads of the grid share a unit of level `s` exactly when their
  first `s` coordinates agree ({name}`FVM.GpuKit.Geometry.placeOf_take_eq_iff`), so distinct
  threads have distinct places ({name}`FVM.GpuKit.Geometry.placeOf_inj`); and a unit's member of
  index `k` is one of its threads exactly when `k` is smaller than the unit's size
  ({name}`FVM.GpuKit.Geometry.memberTid_mem_members_iff`).
- *The places in the graph are the geometry's* when every access a step appends carries its
  thread's place: from the run's log ({name}`FVM.GpuKit.poolRunGraph_placesAgree`), or from an
  invariant of the configurations that every move keeps ({name}`FVM.GpuKit.Reach.placesAgree`, and
  {name}`FVM.GpuKit.Reach.placesAgree_geo` over a launch's geometry).
- *The launch rule* ({name}`FVM.GpuKit.syncLaunchSpec`): when the language gives a specification of
  its threads, a protocol per barrier and per rendezvous, and a triple for the host's set-up
  ({name}`FVM.GpuKit.SyncLaunchSpec`), a launch has, from a start on a well-formed memory where the
  host owns what the set-up needs:
  - no barrier or rendezvous fault, a stuck pool's included
    ({name}`FVM.GpuKit.sync_launch_no_bar_fault`), and no join fault;
  - once the host has finished, in a launch whose check passes, the shared resource back beside
    every thread's postcondition ({name}`FVM.GpuKit.sync_launch_done`, or what the language reads
    off each thread's index, {name}`FVM.GpuKit.sync_launch_done_of`);
  - safety by kind: a thread's error is one the language's kinds allow, when the error assertions
    of the threads' specification and of the set-up, what they say of an error, are those the
    kinds give ({name FVM.Memory.kindQE}`kindQE`,
    {ref "pool-logic-adequacy-and-safety"}[Adequacy and safety];
    {name}`FVM.GpuKit.sync_launch_safety_kind`).
- *The launch rule over a geometry:* the language gives each rendezvous's protocol over its unit's
  threads, and the rest is proved: the barriers' slots, that each rendezvous's protocol has its
  plan entry's strictness and exit order, and that its members are threads of the launch
  ({name}`FVM.GpuKit.GeoSyncLaunchSpec.toSyncLaunchSpec`).
- *A launch without rendezvous* may be specified for barriers alone ({name}`FVM.GpuKit.LaunchSpec`);
  it is a case of the launch rule ({name}`FVM.GpuKit.LaunchSpec.toSync`), with the same guarantees
  ({name}`FVM.GpuKit.launch_no_bar_fault`, {name}`FVM.GpuKit.launch_done`,
  {name}`FVM.GpuKit.launch_done_of`, {name}`FVM.GpuKit.launch_safety_kind`).
- *The launch rule with agreed groups* ({name}`FVM.GpuKit.agmLaunchSpec`,
  {ref "gpu-kit-agreed-groups-in-a-launch"}[Agreed groups in a launch]) is provisional: no language
  uses it yet, so it may change without an alias. Under the rule for agreed groups, a launch has
  the launch rule's guarantees: no barrier or rendezvous fault
  ({name}`FVM.GpuKit.agm_launch_no_bar_fault`), no join fault
  ({name}`FVM.GpuKit.agm_launch_no_join_fault`), the host's end
  ({name}`FVM.GpuKit.agm_launch_done`), safety by kind and a safe run
  ({name}`FVM.GpuKit.agm_launch_safety_kind`, {name}`FVM.GpuKit.agm_launch_run_safe`). The test
  module `FVM.Tests.GpuKit.LogicAgreed` proves one launch with it.
- *A transaction plan's protocols*
  ({ref "gpu-kit-barriers-that-wait-for-transactions"}[Barriers that wait for transactions]) are
  provisional too, for the same reason. Their obligations are proved from the plan's facts
  ({name}`FVM.GpuKit.TransactionPlan.toBarProtocol`,
  {name}`FVM.GpuKit.TransactionPlan.toTxProtocol`), and the member leaving a phase takes out what
  it handed in and the payload ({name}`FVM.GpuKit.TransactionPlan.full_rule`). The test module
  `FVM.Tests.GpuKit.TransactionPlan` applies them to a copy loop.
- *Tested, not proved:* beside the analysis of loops, the skeleton's spawn and join, which
  `FVM.Tests.GpuKit.Places` and `FVM.Tests.GpuKit.Book` run on small cases. The
  {ref "gpu-kit-reference"}[Reference] says what each test module checks.

A language that proves its GPU kernels free of key mismatches has two ways. The theorems of
`Concurrency.Pool` on {ref "pool-layer-uniform-arrivals"}[uniform arrivals] give conditions under
which no move faults with a key mismatch; for a barrier inside a loop, whose arrival key changes
from phase to phase, the language uses the theorem for one key per phase. Those theorems ask that
no thread be about to meet at a rendezvous, so a kernel whose threads meet at one takes the other
way: the launch rule, whose absence of barrier faults covers key mismatches too.

# Limits
%%%
tag := "gpu-kit-limits"
%%%

- *Loops, tested only.* The loops around a site come from the front-end toolkit's analysis, which
  has no theorem and stops at its fuel
  (the front-end toolkit's {ref "frontend-kit-what-the-toolkit-leaves-open"}[Limits]).
- *Reducible functions.* In an irreducible function the counts may not tell apart a site's visits
  by one activation ({ref "gpu-kit-counting-iterations"}[Counting iterations]), and for a
  reducible one the library does not prove that they do: it is the language's argument. A
  language may answer `unsupported` for a GPU kernel whose functions are not all reducible.
- *Arrivals only.* Arrival keys compare arrivals: threads of a thread group that take different
  branches around a barrier, none of them reaching it, raise nothing, though a language may
  require its threads to agree on such a branch.
- *Two rules for an end.* A thread's end drops from each of its barriers
  ({name}`FVM.GpuKit.exitDrop`), each drop of the kind the language gives
  ({name}`FVM.Concurrency.DropKind`: whether the end orders the thread's earlier accesses), and
  quits each of its rendezvous ({name}`FVM.GpuKit.exitQuit`). Each object's exit order gives its
  drop or quit one of two rules ({ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]). A
  language whose rule for an end is neither checks that rule itself.
- *The host's shape.* The host is the thread the pool starts with, since {name}`FVM.GpuKit.hostJoin`
  joins the children of that thread, {name FVM.Concurrency.Tid.root}`Tid.root`. Its first creation
  is the launch's first object, its first barrier or, in a launch without barriers, its first
  rendezvous: it creates no thread, barrier or rendezvous before, since the joins number its
  children from there ({ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]).
  The ids that {name}`FVM.GpuKit.Geometry.bar`, {name}`FVM.GpuKit.Geometry.rdv` and
  {name}`FVM.GpuKit.Geometry.tidOf` compute are the pool's only then. The library does not check
  that the threads the host spawns are the geometry's, and it does not read the threads' results:
  the host ends with the language's success status once it has joined every thread.
- *Uniform levels.* Every unit of a level has the same extents, the same barriers and rendezvous,
  and the same strictness and exit order for each kind; a barrier expects every thread of its
  unit. A launch whose last thread group is partial, or a barrier for some of a unit's threads, is
  the language's to build from the pool's barriers.
- *The host's end names no thread id.* The launch rule's host keeps the threads it joins as distinct
  ids, each with its index ({ref "gpu-kit-the-launch-rule"}[The launch rule]), so its end gives each
  thread's postcondition at some id and result. A postcondition that reads the thread's index loses
  nothing ({name}`FVM.GpuKit.sync_launch_done_of`); reading one back at the id the geometry computes
  ({name}`FVM.GpuKit.Geometry.tidOf`) is not proved.
- *A launch fixed before the run.* The launch rule's program ({name}`FVM.GpuKit.Launch`) fixes the
  threads, the plans of barriers and rendezvous, the check, and each thread's first control and
  state before the run, and its set-up ({name}`FVM.GpuKit.Launch.setup`) returns nothing. A
  language that reads its launch's configuration in the host's first step, or hands its threads
  values its set-up computed, cannot state its launch in that form: it builds its own program from
  the host's skeleton ({ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]), which the launch
  rule does not cover.
- *A thread's end after its meetings.* The combined logic's meeting rule gives a thread's quit
  ({name}`FVM.GpuKit.exitQuit`) a rule when no meeting ahead of it lists it, and, at a rendezvous
  without exit order, also when every meeting ahead that lists it is one it does not attend
  ({ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]). So a
  thread that ends while a meeting it attends is still ahead of it has no proof of its end, which
  the launch rule's specification of the threads asks for.
- *No hand-over to the host.* A launched thread's index hands nothing over
  ({name FVM.GpuKit.SyncLaunchSpec.hands_launched}`hands_launched`), since the host's joins resume
  it with the launched threads' permissions only. A launched thread that ends without joining a
  thread it spawned leaves that thread to nobody; a hand-over goes from a thread spawned in the
  launch to the thread that joins it ({ref "gpu-kit-the-launch-rule"}[The launch rule]).
- *The host's end, if it comes.* The launch rule says what holds once the host has finished
  ({name}`FVM.GpuKit.sync_launch_done`), not that it finishes: a thread that runs forever, or waits
  forever at a barrier or a meeting, keeps the host at its joins, and nothing in a launch's
  specification bounds the threads' steps. A language that needs its launches to end proves it
  from its threads' own bounds.
- *The invariant is the language's.* The places' step-by-step form
  ({name}`FVM.GpuKit.Reach.placesAgree`) asks for an invariant of whole configurations: what lets
  each thread know its place (its state's coordinates, and for the host the count of the threads
  it has spawned) is the language's to state and keep, move by move.
- *A fixed order.* The host spawns the threads with the outermost level first and the first
  dimension fastest within a level ({name}`FVM.GpuKit.Level.dims`), and creates the barriers level
  by level, then the rendezvous likewise; a language that numbers its threads otherwise maps its
  numbers to the geometry's.
- *The answered mark is only stored;* the language's barrier step sets and clears it
  ({ref "gpu-kit-counting-iterations"}[Counting iterations]).
- *No transactions at the launch's barriers.* The barriers the host creates have protocols with no
  completion or observer rights ({name}`FVM.GpuKit.SyncLaunchSpec`), since the host hands its
  threads slots only; a barrier that waits for transactions is one a thread creates
  ({ref "gpu-kit-barriers-that-wait-for-transactions"}[Barriers that wait for transactions]).
- *Transaction plans, in part.* A plan's arrivals name no count, and neither of its protocols
  covers a member that drops before its last phase. Only the barrier protocol
  ({name}`FVM.GpuKit.TransactionPlan.toBarProtocol`) serves a program's proof; the transaction
  protocol ({name}`FVM.GpuKit.TransactionPlan.toTxProtocol`), the only form with an expectation
  apart from the arrival, judges a phase on the barrier object alone
  ({ref "pool-logic-pending-counts"}[Pending counts]).
- *No test of the phase before at a plan's barrier.* The plan's slot polls no phase, so its
  arrivals cannot ask a test of the phase before. A wait's leave sets no
  {name FVM.Concurrency.Bar.tested}`tested` flag
  ({ref "pool-layer-the-barrier-object"}[The barrier object]), so an arrival that asks
  {name FVM.Concurrency.ArrOpt.needTested}`needTested` after its thread waited for the phase
  faults where a barrier that counts a wait as the observation does not
  ({ref "gpu-kit-barriers-that-wait-for-transactions"}[Barriers that wait for transactions]).
- *Agreed groups, as the pool logic has them.* The launch rule with agreed groups keeps the pool
  logic rule's deviations and limits ({ref "pool-logic-what-the-pool-logic-leaves-open"}[What the
  pool logic leaves open]): a written cell's value is checked at a step's end, not at each write;
  the rule reads neither a meeting's nor a spawn's kind, so the cells and shares pass across
  meetings whose arrivals order nothing, and race freedom is left to the run's graph. A meeting
  closes at most one group, opened at an earlier meeting of the same rendezvous that its opener
  and its members attend; one opener hands the group's cells in full, so cells that several
  threads hold are first gathered to it; and the plan of the groups is fixed with the
  rendezvous's protocol.
- *No memory.* Memory shared by a thread group, or private to a thread, is the language's.

# How it works
%%%
tag := "gpu-kit-how-it-works"
%%%

## The arrival key
%%%
tag := "gpu-kit-the-arrival-key"
%%%

A strict barrier compares the arrival keys of one phase ({ref "pool-layer-the-barrier-object"}[The
barrier object]). For a GPU kernel the arrival key names the barrier call's _dynamic instance_:
not only its site, but the calls that led there and the loop iterations around them. A site alone
is not enough: in the
running example both threads reach the same site, in different iterations of the loop around it,
and they have not reached the same barrier. Nor is the innermost frame: one function that calls
the barrier, called from two sites of the GPU kernel, is reached through different calls.

The dynamic instance is therefore a list, one item per frame of the thread, innermost first: the
frame's site, then the iteration count of each loop around it in that frame's activation. The
language lays out each item as a list of naturals. {name}`FVM.GpuKit.flatKey` makes one arrival key
of the list, each item preceded by its length. Plain concatenation would not do: `[[0, 1], [2]]`
and `[[0], [1, 2]]` both concatenate to `[0, 1, 2]`, while their arrival keys are
`[2, 0, 1, 1, 2]` and `[1, 0, 2, 1, 2]`. With the lengths, the arrival key reads back
({name}`FVM.GpuKit.flatKey_inj`), so, when the language lays out different items as different lists,
two arrivals of one phase at a strict barrier are a key mismatch exactly when their dynamic
instances differ.

## Counting iterations
%%%
tag := "gpu-kit-counting-iterations"
%%%

Each launched thread's control carries its bookkeeping ({name}`FVM.GpuKit.BarBook`): the ids of its
barriers and rendezvous, the iteration counts of the loops its activations are in, and the answered
mark. An _iteration count_ is kept per activation, named by its depth, and per header: the number
of loop-closing jumps into the header that the activation has taken since it last entered the
loop.

The thread's step updates the counts as it runs, with two operations:

- {name}`FVM.GpuKit.BarBook.edge` on a jump into a block: a loop-closing jump adds one, any other
  jump into the block sets its count to `0`, since the activation enters the loop afresh;
- {name}`FVM.GpuKit.BarBook.enter` when a new activation takes a depth: the counts at that depth or
  deeper belong to activations that have ended, and are forgotten.

A count is reset when its loop is entered, not when it is left: every way into a loop is a jump into
its header, which the step sees as it takes it, while a loop is left by a jump to any block outside
it, or by a return, so resetting on the way in needs no knowledge of the loop's blocks. In the
running example, the jump from `0` to `1` enters the loop and the jump from `3` to `1` closes an
iteration, so the two arrivals read the counts `0` and `1`. Depths keep apart two activations of one
function, such as a recursive call and its caller.

Reducibility, which the front-end toolkit tests beside finding the loops
({ref "frontend-kit-natural-loops-and-reducibility"}[Natural loops and reducibility]), is why the
counts are meant to be enough. In a reducible graph every cycle runs through a loop-closing jump
into a block that dominates the cycle's blocks, so the cycle lies in that block's natural loop:
between two visits of a site by one activation, a loop around the site closes an iteration. That the
counts then differ is the language's argument; the library does not prove it, since it has no notion
of an activation's walk through its function. In a graph where the first block jumps to blocks `1`
and `2`, which jump to each other, neither of the two dominates the other: no jump closes a loop,
and a site in block `1` reached twice carries the same counts.

The answered mark serves a language whose thread resumes, once its arrival's phase has completed,
at the barrier call itself. The call's first run asks for the arrival. The control it gives the
pool to resume at is the same call, with the mark set ({name}`FVM.GpuKit.BarBook.pass`). The call's
second run sees the mark, does nothing, and clears it ({name}`FVM.GpuKit.BarBook.unpass`).

## The geometry
%%%
tag := "gpu-kit-the-geometry"
%%%

A language with more than one level of threads needs each thread's coordinates at each level,
which its step reads as its position and which a memory model with scopes compares (the graphs'
{ref "graphs-and-models-scopes-places-and-proxies"}[Scopes, places and proxies]); and the ids of
the barriers and rendezvous each thread uses, several per thread group and some at larger levels.

The launch is a tree of _levels_. The grid is the one unit of the outermost level; each unit of a
level holds the same number of units of the next level, and each unit of the innermost level holds
threads. A {name}`FVM.GpuKit.Geometry` is the list of levels, outermost first. A
{name}`FVM.GpuKit.Level` gives a unit's _extent_ along each dimension, which counts the units of the
next level it holds (or threads, at the innermost level); the number of barriers and of rendezvous
each unit has; and their flags, whether the barriers are strict and keep exit order, and the same
for the rendezvous.

The flags have no default, since a wrong one makes a launch fault where the language's barrier
allows it, or accept what its definition leaves undefined ({ref "gpu-kit-the-hosts-skeleton"}[The
host's skeleton]); a level with neither barriers nor rendezvous reads none of them and is
{name}`FVM.GpuKit.Level.plain`. Levels, dimensions and barriers differ from one language to another
(a level between the grid and the thread groups or none, one barrier per thread group or several),
so all of them are the language's, as is which level it calls its thread group; the library fixes
only the orders.

A thread's _place_ ({name}`FVM.GpuKit.Geometry.placeOf`) is its list of coordinates, one per
level, read off its index `i` in the order of the spawns, in which the outermost coordinate changes
slowest. At level `l`, the coordinate is the index of the thread's unit of the next level within
its unit of level `l` (at the innermost level, the thread's own index in its unit): `i` divided by
the number of threads in a unit of the next level, modulo the number of units that a unit of level
`l` holds. A coordinate splits into one per dimension, the first dimension fastest. Places compare
by prefix: two threads of the grid share a unit of level `s` exactly when their first `s`
coordinates agree, which is how a scope at that level reads them
({name}`FVM.GpuKit.Geometry.placeOf_take_eq_iff`).

The host creates the barriers before any thread: level by level, unit by unit, then each unit's
barriers in order ({name}`FVM.GpuKit.Geometry.barPlan`, which {name}`FVM.GpuKit.hostCreateN`
follows). Since the pool numbers a thread's children in the order it creates them
({ref "pool-layer-thread-ids"}[Thread ids]), every id is a number the geometry computes: barrier `j`
of thread `i`'s unit of level `l` is the host's child that {name}`FVM.GpuKit.Geometry.bar` gives,
and thread `i` is its child after all the barriers and rendezvous
({name}`FVM.GpuKit.Geometry.tidOf`). Under the launch rule, a thread takes its barriers' ids from
those the host recorded instead ({ref "gpu-kit-the-launch-rule"}[The launch rule] says why):
{name}`FVM.GpuKit.Geometry.barsIn` picks them out, and when the host created nothing before its
barriers, they are those {name}`FVM.GpuKit.Geometry.barsOf` computes
({name}`FVM.GpuKit.Geometry.barsIn_range`).

In the next example, the levels are the grid, of two middle units; a middle unit, of two thread
groups, with one barrier that is not strict; and a thread group of two by two threads, with two
strict barriers. Their units hold 16, 8 and 4 threads, so thread `5` has the coordinates
`5 / 8 % 2 = 0`, `5 / 4 % 2 = 1` and `5 % 4 = 1`: middle unit `0`, its thread group `1`, and index
`1` there, which is `x = 1, y = 0`. Its barriers ({name FVM.GpuKit.Geometry.barsOf}`barsOf`) are
the middle level's first, then its thread group's two, after the two middle barriers and the two of
thread group `0`; and its id comes after the ten barriers:

```lean
def geom : Geometry :=
  ⟨[.plain [2],
    { ext := [2], bars := 1, strict := false, exitOrd := false, rdvStrict := false,
      rdvExitOrd := false },
    { ext := [2, 2], bars := 2, strict := true, exitOrd := false, rdvStrict := false,
      rdvExitOrd := false }]⟩

example : geom.threads = 16 ∧ geom.nbars = 10 := ⟨rfl, rfl⟩

example : geom.placeOf 5 = [0, 1, 1] ∧ Level.dims [2, 2] 1 = [1, 0] := ⟨rfl, rfl⟩

example : geom.barsOf 5 = [[0], [4], [5]] ∧ geom.tidOf 5 = [15] := ⟨rfl, rfl⟩
```

A level may also give each of its units rendezvous ({name FVM.GpuKit.Level.rdvs}`rdvs`), for a
language whose threads meet in groups at collective operations. A rendezvous's meetings are named
by member lists, so one rendezvous serves any group of its unit's threads. A thread names the
members of its unit of level `l` by their index `k` in it: `g.memberTid l i k` is the id of that
unit's thread `k`, for thread `i`, and `g.members l i` lists them all
({name}`FVM.GpuKit.Geometry.memberTid`, {name}`FVM.GpuKit.Geometry.members`). An index past the
unit's size names a thread of another unit, or past the grid
({name}`FVM.GpuKit.Geometry.memberTid_mem_members_iff`).

Small groups of a thread group, such as threads that exchange values at a collective operation, get
their meetings in one of two ways. A level inside the thread group whose units are the small groups
gives each its own rendezvous; it fits when the small groups tile the thread group, its size a
multiple of theirs, since every unit of a level has the same extents
({ref "gpu-kit-limits"}[Limits]). One rendezvous per thread group, whose meetings name the small
group's members, fits any sizes; the small groups share it, and their meetings, whose member lists
share no thread, neither wait for nor clash with each other, exit order included, since a
rendezvous keeps it per meeting ({ref "pool-layer-the-rendezvous-object"}[The rendezvous object]).

The level says whether its rendezvous are strict and keep exit order
({name FVM.GpuKit.Level.rdvStrict}`rdvStrict`, {name FVM.GpuKit.Level.rdvExitOrd}`rdvExitOrd`):
a strict one faults at a clash and when a launch is stuck with a thread waiting at one of its
meetings; one without exit order lets a thread that ends release the meetings that wait only for
it.

The host creates the rendezvous after every barrier ({name}`FVM.GpuKit.Geometry.rdvPlan`,
{name}`FVM.GpuKit.hostCreateAll`), and the threads after every object. So rendezvous move no
barrier's id, and in a geometry without rendezvous the threads come right after the barriers
({name}`FVM.GpuKit.Geometry.rdvPlan_nil`). A thread takes its rendezvous from the ids the host
recorded as it takes its barriers ({name}`FVM.GpuKit.Geometry.rdvsIn`), and keeps them in its
bookkeeping ({name FVM.GpuKit.BarBook.rdvs}`rdvs`).

In the next example, a grid of two thread groups, each of two units of four threads, has a barrier
per thread group and a rendezvous per unit of four. The two barriers are the host's children `0`
and `1`, the four rendezvous its children `2` to `5`, and the threads its children from `6` on.
Thread `5`, the second thread of the second unit of four, has rendezvous `[3]` and id `[11]`; its
unit, at level `2`, holds the threads `4` to `7`, whose ids
{name FVM.GpuKit.Geometry.members}`members` lists, and
{name FVM.GpuKit.Geometry.memberTid}`memberTid` reads it back as that unit's thread `1`:

```lean
def grid : Geometry :=
  ⟨[.plain [2],
    { ext := [2], bars := 1, strict := true, exitOrd := false, rdvStrict := false,
      rdvExitOrd := false },
    { ext := [4], strict := false, exitOrd := false, rdvs := 1, rdvStrict := true,
      rdvExitOrd := false }]⟩

example : grid.nbars = 2 ∧ grid.nrdvs = 4 ∧ grid.rdvsOf 5 = [[3]] ∧ grid.tidOf 5 = [11] :=
  ⟨rfl, rfl, rfl, rfl⟩

example : grid.members 2 5 = [[10], [11], [12], [13]] ∧ grid.memberTid 2 5 1 = grid.tidOf 5 :=
  ⟨rfl, rfl⟩
```

## Places in the graph
%%%
tag := "gpu-kit-places-in-the-graph"
%%%

A memory model with scopes reads an access's place off its access mode, which the language stamps
with the place of the issuing thread
({ref "graphs-and-models-scopes-places-and-proxies"}[Scopes, places and proxies]). A proof about
scopes wants to read those places off the thread numbers instead, through the geometry, as
{name}`FVM.Concurrency.Graph.PlacesAgree` states. Nothing makes the two agree by itself: the
geometry is chosen at run time, and the pool's ids carry no coordinates, so the agreement is a
property of the language's steps.

The graph of a pool run numbers each thread by its id's _code_, a natural number that encodes the
id (the pool graph's {ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the
keys]), and {name}`FVM.GpuKit.Geometry.geo` reads a launched thread's place back from that code.
Its two other arguments are the language's: `pre`, its coordinates outside the grid, such as a
device, which come before the thread's place; and `other`, the place it gives the host, the
barriers, the rendezvous and any thread the launch did not spawn.

The agreement holds when every access in the run's log carries the place of its own thread's code
({name}`FVM.GpuKit.poolRunGraph_placesAgree`): only the pool's memory events carry modes, so nothing
else can break it. A language proves that log property step by step: only a running thread's step
appends accesses, and they are its own ({name}`FVM.GpuKit.MoveOk.mem_step`). So an invariant of the
configurations that holds at the start and that every move keeps, under which every access a
thread's step appends carries that thread's place, gives the agreement for the graph of every
reached run ({name}`FVM.GpuKit.Reach.placesAgree`). Over a launch's geometry the obligation splits
in two: a step of launched thread `i` stamps `pre` followed by its place, and a step of any other
thread stamps `other`.

## The host's skeleton
%%%
tag := "gpu-kit-the-hosts-skeleton"
%%%

The host runs three stages, at most one request per step (the launch rule's program checks the
launch and sets it up first, {ref "gpu-kit-the-launch-rule"}[The launch rule]):

1. _Barriers and rendezvous:_ one barrier per thread group, with the strictness and the exit order
   the language gives, expecting the thread group's size ({name}`FVM.GpuKit.hostCreate`), or the
   barriers of a geometry's plan ({name}`FVM.GpuKit.hostCreateN`), or a plan of barriers then one of
   rendezvous ({name}`FVM.GpuKit.hostCreateAll`), each id recorded as the pool answers;
2. _Spawns:_ the threads of the grid in order, each in the state and at the control the language
   gives it ({name}`FVM.GpuKit.hostSpawn`);
3. _Joins:_ the threads in the same order, then the success status ({name}`FVM.GpuKit.hostJoin`).

The order fixes every id. The threads, barriers and rendezvous a thread creates are numbered
together from `0` ({ref "pool-layer-thread-ids"}[Thread ids]), so with two thread groups of two
threads the barriers are the host's children `0` and `1`, and the threads its children `2` to `5`.
Each object exists before the threads that use it are spawned, so a thread's bookkeeping can hold
its id, as the host recorded it.

In `hostSpawn threads nobjs i child st next joining`, `threads` counts the threads and `nobjs` the
objects created before them; `i` is the index of the thread to spawn, `child` and `st` its control
and state, and `next` the host's control after the spawn, which the language makes hold `i + 1`.
After the last thread, the host goes on at `joining n j`, the control that joins child `j` of its
`n` children, here `nobjs` of `nobjs + threads`. In `hostJoin n j joining ok`, `n` is fixed, so
`joining` takes the next child alone: the host joins child `j` and goes on at `joining (j + 1)`, or
ends with the status `ok` once `j` reaches `n`.

In the next two examples, a control is a pair of numbers built by `joining` (`Prod.mk`), then a
number (`id`); `next`, `child` and the state are placeholders. Once four threads are spawned after
two objects, the host goes on to join child `2` of `6`; after child `5`, it ends with the status:

```lean
example :
    (hostSpawn 4 2 4 (0, 0) () (0, 0) Prod.mk : Next Unit Unit (Nat × Nat) Nat) =
      .cont (6, 2) :=
  rfl

example : (hostJoin 6 6 id 9 : Next Unit Unit Nat Nat) = .done 9 := rfl
```

*Three creations, two spawns, two joins.* The creation functions are cases of one another, so a
language takes the one its configuration fits: {name}`FVM.GpuKit.hostCreate`, one barrier per
thread group, is {name}`FVM.GpuKit.hostCreateN` at a plan of equal barriers
({name}`FVM.GpuKit.hostCreate_eq_hostCreateN`), which is {name}`FVM.GpuKit.hostCreateAll` with no
rendezvous ({name}`FVM.GpuKit.hostCreateAll_nil`). The spawn and the join come in two forms:
{name}`FVM.GpuKit.hostSpawn` and {name}`FVM.GpuKit.hostJoin` name the host's children by number,
while {name}`FVM.GpuKit.hostSpawnId` and {name}`FVM.GpuKit.hostJoinIds` record the id each spawn
returns and join those; in every run they are the same threads.

*The launch rule's program* ({name}`FVM.GpuKit.launchProg`) is this skeleton as a pool program for
a {name}`FVM.GpuKit.Launch`, which holds the language's part. Its host's first step runs the
launch's check and set-up; then it creates with {name}`FVM.GpuKit.hostCreateAll`, spawns with
{name}`FVM.GpuKit.hostSpawnId` and joins with {name}`FVM.GpuKit.hostJoinIds`, recording every id
the pool answers. The launch rule proves these steps once, and says which recorded ids it needs
({ref "gpu-kit-the-launch-rule"}[The launch rule]). {name}`FVM.GpuKit.hostCreate`,
{name}`FVM.GpuKit.hostCreateN`, {name}`FVM.GpuKit.hostSpawn` and {name}`FVM.GpuKit.hostJoin` serve a
program of the language's own, which the rule does not cover ({ref "gpu-kit-limits"}[Limits]).

Whether the barriers are strict is the language's choice ({name}`FVM.GpuKit.hostCreate`'s third
argument), by what its definition says of threads of a thread group that wait at different dynamic
instances of their barrier. A strict barrier fits a language whose barrier waits for its thread
group at one dynamic instance: an arrival at another, and a launch stuck at the barrier, are then
faults of the kinds the language gives, not a deadlock
({ref "pool-layer-the-barrier-object"}[The barrier object]). A barrier that is not strict fits a
language whose barrier counts the arrivals whatever their instance: a launch stuck there is a
deadlock.

*A thread's end.* A launched thread that ends leaves its objects for good, one per step: it quits
each of its rendezvous ({name}`FVM.GpuKit.exitQuit`) and drops from each of its barriers
({name}`FVM.GpuKit.exitDrop`). Each function takes the thread's bookkeeping, whose lists of ids say
which objects are left; the kind of every quit or drop; the control of the rest, a function of the
bookkeeping left, whose step calls the function again; and the end's control. With one object
left, the request resumes at the end's control; with more, at the control of the rest. The end's
control is where the language puts the other half of the end: {name}`FVM.GpuKit.exitQuit`'s may be
the control whose step drops, or {name}`FVM.GpuKit.exitDrop`'s the one whose step quits.

The _kind_ of a drop ({name}`FVM.Concurrency.DropKind`) says whether the end orders the thread's
earlier accesses: of kind {name FVM.Concurrency.DropKind.sync}`sync`, before what the threads
waiting at the first phase it counts in do once that phase completes; of kind
{name FVM.Concurrency.DropKind.unsync}`unsync`, before nothing
({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]). A quit orders nothing
whatever its kind, which it carries so that a language can give one kind to its whole end
({ref "pool-layer-rendezvous-in-the-pool"}[Rendezvous in the pool]).

Thread `[2]` of the meeting example, of index `1`, has one rendezvous, so its quit resumes at the
end's control, `7`, and the control of the rest goes unused. Thread `5` of `geom` has three
barriers, so its first drop resumes at the control of the rest, here the number of barriers left,
`2`. A quit is a rendezvous request, `.rdv`, inside the pool's barrier requests, `.bar`
({ref "pool-layer-rendezvous-in-the-pool"}[Rendezvous in the pool]):

```lean
example :
    (exitQuit { rdvs := (duo false).rdvsOf 1 } .unsync (fun _ => 0) 7 :
        Next Unit Unit Nat Nat) =
      .block (.bar (.rdv (.quit [0] .unsync 7))) :=
  rfl

example :
    (exitDrop { bars := geom.barsOf 5 } .unsync (fun b => b.bars.length) 7 :
        Next Unit Unit Nat Nat) =
      .block (.bar (.drop [0] .unsync 2)) :=
  rfl
```

A barrier's exit order ({ref "pool-layer-the-barrier-object"}[The barrier object]) says what a drop
from it does, so the language chooses it, as {name}`FVM.GpuKit.hostCreate`'s fourth argument,
by what its barrier asks of a thread that ends:

- *No exit order* fits a barrier that waits only for the threads of the thread group that have not
  ended. The drop counts as the thread's arrival at the phase it drops in and at every later one
  (at a phase whose count an arrival named, the arrivals alone meet it), so a thread that ends
  while others wait releases them once the rest have arrived. A thread that arrived in that phase
  with an arrival that does not wait ({name}`FVM.Concurrency.ArrOpt`) counts there by that arrival
  alone, and its drop counts from the next phase ({name}`FVM.Concurrency.Bar.late`,
  {ref "pool-layer-the-barrier-object"}[The barrier object]).
- *Exit order* fits a barrier that every thread of the thread group must reach at each phase while
  none has ended. A drop while the phase has arrivals and an arrival after a drop are then faults.

The error kind of these faults is the language's ({name}`FVM.Concurrency.PoolKinds`). By default
it is {name FVM.Memory.ErrKind.unsupported}`unsupported`, the kind of a run the semantics makes no
claim about: a triple's preconditions exclude it as they exclude {name FVM.Memory.ErrKind.ub}`ub`,
but it is not undefined behaviour. It fits a language whose definition is unclear, or contradicts
itself, about these ends; one that makes them undefined behaviour gives them the kind
{name FVM.Memory.ErrKind.ub}`ub`. A thread group whose threads end only once all of them have
passed their last barrier meets no such fault. A rendezvous's exit order gives a quit the same two
rules, per meeting (the meeting of
{ref "gpu-kit-a-barrier-inside-a-loop"}[A barrier inside a loop, and a meeting]).

{name}`FVM.GpuKit.hostCreate` takes the strictness and the exit order without a default, as do the
pool's request ({name}`FVM.Concurrency.BarReq.new`) and a level ({name}`FVM.GpuKit.Level`): with
the wrong ones, a launch faults at a key mismatch or an end that the language's barrier allows, or
accepts one that the language's definition leaves unclear or undefined.

## The launch rule
%%%
tag := "gpu-kit-the-launch-rule"
%%%

A proof about a GPU kernel is a proof about its threads, but the pool logic asks for a specification
of the whole program, host included ({ref "pool-logic"}[pool logic]). The host is the same for every
language, so its half is proved once, for the launch rule's program
({name}`FVM.GpuKit.launchProg`, {ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]). The rule
({name}`FVM.GpuKit.syncLaunchSpec`) is stated in the combined logic of barriers and rendezvous
({ref "pool-logic-barriers-and-rendezvous-together"}[Barriers and rendezvous together]), so a
launch may use both.

*The shared resource.* A specification in the pool logic has a _shared resource_, a resource that no
thread owns, which the _pool invariant_ holds between steps beside each thread's assertion and what
the barriers and rendezvous hold ({ref "pool-logic-the-shared-resource"}[The shared resource],
{ref "pool-logic-the-pool-invariant"}[The pool invariant]). In a launch, the host's set-up makes it,
beside the resources the host hands the threads at their spawns.

*What the language gives,* a {name}`FVM.GpuKit.SyncLaunchSpec`, is the threads' half of the proof
and what joins it to the host's:

- the _thread specification_, of the thread program alone, with its obligations at every control
  and its shared resource;
- each thread's index in it: the thread specification states its assertions at indices of a type
  the language chooses, such as a thread's number or role, and thread `i` takes the one given here;
- one barrier protocol per barrier of the plan, of the barrier's size, at least one, and
  strictness, with no completion right and no observer right
  ({ref "gpu-kit-limits"}[Limits]);
- each thread's slot of each barrier it is a member of, each slot held by exactly one thread, so
  that the host hands out every slot, and none twice;
- one rendezvous protocol per rendezvous, of its strictness and exit order, whose members are
  threads of the launch;
- the resource the host hands each thread at its spawn;
- the threads' start, which joins the two halves: each thread, spawned with its slots and its
  resource, satisfies the thread specification at its first control;
- a triple for the host's set-up, from what the host owns at the start to the shared resource
  beside every thread's resource.

A barrier protocol has no exit order: the phase rule lets a thread drop only after its slot's last
phase, when no member can arrive any more, which keeps exit order either way
({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule]). A rendezvous protocol
has one, since the meeting rule lets a thread quit before a meeting that lists it only without exit
order ({ref "pool-logic-rendezvous-and-the-meeting-rule"}[Rendezvous and the meeting rule]).

*The meeting example's specification.* The test module `FVM.Tests.GpuKit.LogicSync` proves the
meeting example's launch without exit order, each thread meeting with its input, adding up the
gather, then quitting. Each thread holds its own slot of the rendezvous until it quits; every thread
has the same index, its assertions reading its id; there is no barrier, no resource handed at a
spawn, the values travelling in the payloads, and no set-up. The rendezvous protocol has the members
`[1]` and `[2]` and one meeting of both: each hands in that its payload is its input and takes out
that the gather holds both inputs. So a thread that ends does so with the sum, under every
interleaving.

*What the rule gives.* From a {name}`FVM.GpuKit.SyncLaunchSpec`, the rule builds a specification of
the launch: the host starts with every thread's resource, holds every slot of the barriers and
rendezvous it creates, and, as it spawns each thread, hands it its barrier slots, its own slot of
each rendezvous that lists it, and its resource. The pool logic's adequacy then gives the launch the
guarantees {ref "gpu-kit-what-it-guarantees"}[What it guarantees] lists, among them no barrier or
rendezvous fault, a pool stuck at either included ({name}`FVM.GpuKit.sync_launch_no_bar_fault`). A
pool stuck at a barrier or rendezvous that is not strict would be a stop, not a fault: the pool
logic's invariant excludes it too, but no theorem of the rule states that
({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase rule]).

*Which ids the rule knows.* The semantics computes every id, since the host's children are numbered
in the order it creates them ({ref "gpu-kit-the-geometry"}[The geometry]). The combined logic knows
less. At a spawn or a rendezvous's creation, it names the new id from the creator's count of
creations, so the rule knows each rendezvous's id and thread `i`'s, the host's child after the
barriers and the rendezvous ({name}`FVM.GpuKit.Launch.tid`); a rendezvous protocol needs the
threads' ids, since it names its members by thread id before they exist. At a barrier's creation the
count moves on, but the logic keeps the phase rule's assertion, which names no id and holds for any
id at which the creator holds no slot, so the rule knows the barriers' ids only as distinct ones.

So the host of {name}`FVM.GpuKit.launchProg` records the id of every object it creates, and makes
each thread's first control and state from that record, where the thread finds its barriers
({name}`FVM.GpuKit.Geometry.barsIn`) and its rendezvous. It also records the ids its spawns return,
and joins those. The rule needs no record to know a thread's id, which is
{name}`FVM.GpuKit.Launch.tid`'s, but its assertions keep the joined threads as distinct ids, each
with its index, so the host's end names no thread id ({ref "gpu-kit-limits"}[Limits]).

*The set-up.* Before its barriers, the host checks the launch and sets it up, in one step. A failed
check ({name}`FVM.GpuKit.Launch.check`) ends the host at once with its status, and no thread runs.
The set-up ({name}`FVM.GpuKit.Launch.setup`) allocates and writes what the launch needs before any
barrier or thread exists, group memory and parameters, say. The logic starts after it, since its
invariant holds the shared resource, which the set-up makes: a run of the launch stays at its first
configuration, ends at a failed check, or goes on from the configuration after the set-up
({name}`FVM.GpuKit.reach_setup`), where the invariant holds ({name}`FVM.GpuKit.sync_launch_start`).

The rule's `_ready` forms ({name}`FVM.GpuKit.sync_launch_ready`,
{name}`FVM.GpuKit.sync_launch_done_ready`, {name}`FVM.GpuKit.sync_launch_safety_kind_ready`) start
from the configuration after the set-up instead, given that the host owns the shared resource beside
the threads' resources there: they are the rule without the set-up stage. For a launch with no
set-up, that configuration is the pool's first one with the host at its first creation
({name}`FVM.GpuKit.afterSetup_nil`).

*Hand-overs.* The thread specification may name hand-overs, the join permissions a thread of an
index gives the thread that joins it, as the combined logic allows (a parameter of
{name}`FVM.Concurrency.SyncSpec`): a thread that a launched thread spawns may then end holding the
right to join another thread and pass it to the thread that joins it. The launch rule lifts them to
the launch's indices ({name}`FVM.GpuKit.liftHd`); a launched thread's own index hands nothing over
({name FVM.GpuKit.SyncLaunchSpec.hands_launched}`hands_launched`), so the host, which joins it,
holds the launched threads' permissions only. A hand-over therefore goes from a thread spawned in
the launch to the thread that joins it, never to the host: a launched thread cannot leave a child
to the host ({ref "gpu-kit-limits"}[Limits]). Every guarantee of the rule holds at any
hand-overs: after the set-up no thread has finished and no chain of holders comes back, so the
agreement with hand-overs holds there as it does without them
({name}`FVM.GpuKit.sync_launch_ready`). The test module `FVM.Tests.GpuKit.LogicHand` proves a
launch whose one launched thread spawns `A`, which spawns `B` and finishes holding `B`'s
permission; the launched thread joins `A`, receives the permission, and joins `B`.

*Over a geometry.* When the plans and the threads are a geometry's, so are the slots: thread `i`
holds slot `i % unitThreads l` of each barrier of its unit of level `l`, where `unitThreads l`
counts the threads of such a unit ({name}`FVM.GpuKit.Geometry.slot`). A
{name}`FVM.GpuKit.GeoSyncLaunchSpec` asks what a {name}`FVM.GpuKit.SyncLaunchSpec` asks but the
slots, and with each protocol given by place:

- the launch's plans and threads the geometry's, and its grid not empty, since the rule asks each
  barrier to expect a member and a barrier expects its unit's threads;
- a barrier protocol per level, unit and index, with one slot per thread of the unit and the
  level's strictness, and no completion or observer right;
- a protocol per rendezvous of each unit, over the unit's threads
  ({name}`FVM.GpuKit.Geometry.members`), with the level's strictness and exit order.

{name}`FVM.GpuKit.GeoSyncLaunchSpec.toSyncLaunchSpec` proves the rest: that each slot of each
barrier is exactly one thread's, that each rendezvous's protocol has its plan entry's strictness and
exit order, and that its members are threads of the launch.

*Without rendezvous.* A launch that declares no rendezvous may be specified for barriers alone
({name}`FVM.GpuKit.LaunchSpec`), with the thread specification in the phase rule, whose views hold
no rendezvous slot and no count ({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the
phase rule]): a simpler specification for a kernel with barriers alone. It is a case of the rule
({name}`FVM.GpuKit.LaunchSpec.toSync`), with its guarantees: the thread specification is lifted to
the combined logic with every thread holding no rendezvous slot, so that the level rule across
kinds, which the combined logic adds at each barrier arrival and which reads those slots, holds at
once ({ref "pool-logic-barriers-and-rendezvous-together"}[Barriers and rendezvous together]). The
{ref "gpu-kit-reference"}[Reference] gives the case over a geometry.

## Barriers that wait for transactions
%%%
tag := "gpu-kit-barriers-that-wait-for-transactions"
%%%

Some processors copy memory asynchronously: a thread starts a copy and runs on, and the copy, once
it has written, reports the amount it moved to a barrier, whose phase completes when its members
have arrived and the amounts reported add up to what a member said it expects. The pool logic gives
such a barrier a protocol with transactions ({ref "pool-logic-pending-counts"}[Pending counts]):
each phase has completion rights, each lowering the phase's pending count by its amount and handing
in a resource, here the memory its copy wrote. The protocol carries obligations from balance to the
transaction rule, which every such barrier would prove again.

For the common shape, one member that arms the barrier and takes out what the copies wrote, a
language gives a _transaction plan_ instead ({name}`FVM.GpuKit.TransactionPlan`): the phases and
their levels, the number of rights and the amount of each, the amount the member expects, what the
member hands in, what each right hands in, the observers, and what the member takes out of the
rights' resources, the _payload_ (all of them side by side by default). Its facts are about these
numbers: the member expects what the rights lower, each right lowers a positive amount, and a plan
with rights has a phase and its levels rise. One more is the transaction rule at one slot, in its
exact form: what the member and the rights hand in gives what the member hands in beside the
payload, so that a payload may state what the two give only together, such as a value that the
member's share of a cell and the copies' shares agree on;
{name}`FVM.GpuKit.TransactionPlan.payload_of_rights` builds it from a fact on the rights'
resources alone.

From a plan, {name}`FVM.GpuKit.TransactionPlan.toBarProtocol` builds the barrier protocol: one
slot that raises the expected amount with its arrival and owns every right, not strict.
{name}`FVM.GpuKit.TransactionPlan.toTxProtocol` builds the transaction protocol that judges a phase
on the barrier object, with the expectation made with the arrival or, with `apart`, before it.
Only the first serves a program's proof in the pool logic, whose barriers' component admits no
expectation apart from an arrival; the second judges a phase on the barrier object alone, without
drops or named counts ({ref "pool-logic-pending-counts"}[Pending counts]). Both prove the
protocol's obligations from the plan's facts, and a proof then uses
{name}`FVM.GpuKit.TransactionPlan.full_rule`: the member leaving a phase takes out what it handed
in and the payload, from what it and every right handed in. The piece is provisional: no language
uses it yet, so it may change without an alias.

The plan's slot polls no phase ({name FVM.Concurrency.BarProtocol.polls}`polls`), and once its
phases are over it does not move at a meeting ({name FVM.Concurrency.BarProtocol.moves}`moves`).
So the member's arrivals at a phase after the first cannot ask a test of the phase before
({name FVM.Concurrency.ArrOpt.needTested}`needTested`), which the phase rule allows only to a slot
that polled that phase ({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase
rule]). In the pool, a wait's leave sets no {name FVM.Concurrency.Bar.tested}`tested` flag
({ref "pool-layer-the-barrier-object"}[The barrier object]): an arrival that asks for the test
after its thread waited for the phase faults where a barrier that counts a wait as the observation
does not ({ref "gpu-kit-limits"}[Limits]).

```lean -show
end GpuKitChapter
```

## Agreed groups in a launch
%%%
tag := "gpu-kit-agreed-groups-in-a-launch"
%%%

Threads of a launch often write one value to the same cells with no order between their writes,
meet, and read the cells after the meeting: each writes the result the group agreed on. The pool
logic proves such writes with agreed groups closed at a meeting
({ref "pool-logic-agreed-groups-closed-at-a-meeting"}[Agreed groups closed at a meeting]); this
rule brings them to a launch. The plan of the groups ({name}`FVM.Concurrency.AgPlan`), keyed by the
rendezvous's protocols, is a parameter of the launch, as what barrier phases and meetings carry
are.

The language gives an {name}`FVM.GpuKit.AgMLaunchSpec`: what a {name}`FVM.GpuKit.SyncLaunchSpec`
asks, but with the thread specification written by its parts under the rule for groups
({name}`FVM.Concurrency.AgMSyncSpec`), each thread starting with no group seen. The launch rule
({name}`FVM.GpuKit.agmLaunchSpec`) builds the launch's specification by its parts under the same
rule. The host's steps are those of {name}`FVM.GpuKit.syncLaunchSpec` and use no group; a thread's
step uses the group its specification names, at the same view of the groups. The rule is
provisional: no language uses it yet, so it may change without an alias.

The rule's guarantees then hold for the whole launch
({ref "gpu-kit-what-it-guarantees"}[What it guarantees]): no barrier or rendezvous fault
({name}`FVM.GpuKit.agm_launch_no_bar_fault`), no join fault, the host's end
({name}`FVM.GpuKit.agm_launch_done`), safety by kind and a safe run
({name}`FVM.GpuKit.agm_launch_safety_kind`, {name}`FVM.GpuKit.agm_launch_run_safe`), with the
`_ready` forms from the configuration after the set-up ({name}`FVM.GpuKit.agm_launch_ready`). The
pool logic's deviations come with them: a written value is checked at a step's end, not at each
write, and the rule reads no meeting's kind, so it does not check that the meeting orders the
writes before the reads; race freedom is left to the run's graph ({ref "gpu-kit-limits"}[Limits]).

A thread's specification uses a group in four places. The opener's step before the opening
meeting hands the cells in full to the group. A member's step between the two meetings names the
group it writes (its {name FVM.Concurrency.AgMSyncSpec.uses}`uses`), borrows the cells, and gives
them back, each cell at its old value or at the group's, the cells it wrote at the group's value;
{name}`FVM.Concurrency.AgMAct.view_stay` gives its view after the write. Its arrival
at the closing meeting owes that it wrote every cell of its write set. After the closing meeting,
a thread that attended it takes its share out with one of its steps. A step that uses no group
still says what it did to the groups: it gives nothing back, at some values of the cells
({name}`FVM.Concurrency.AgMAct`). The host's steps are such steps, so the rule assumes that a value
of the cells exists (`Nonempty Cell`).

The test module `FVM.Tests.GpuKit.LogicAgreed` proves a launch of two threads and one rendezvous of
two meetings. The host hands the first thread a cell, which that thread opens a group on before the
first meeting; both threads write `5` into the cell, with no order between the writes, and arrive
at the second meeting, which closes the group; the first thread then takes the cell back in full
and reads it. Under every interleaving, no barrier, rendezvous or join fault is reached, and when
the first thread has finished and is not joined, with a launched thread's result `some n` (the
host's is `none`), `n` is `5`.

# Reference
%%%
tag := "gpu-kit-reference"
%%%

The root module `FVM.Libraries.GpuKit` gathers the library's modules. The library imports no module
of the core; it imports the pool's `FVM.Libraries.Concurrency.Pool.Basic` and, for the places in the
graph, `FVM.Libraries.Concurrency.PoolGraph.Basic` and `FVM.Libraries.Concurrency.Model.Scope`, and,
for the launch rule, the pool logic's `FVM.Libraries.Concurrency.PoolLogic.SyncRule.Lift` and, for
a launch specified for barriers alone, `FVM.Libraries.Concurrency.PoolLogic.PhaseRule`, for agreed
groups in a launch, `FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Parts` and, for transaction
plans, `FVM.Libraries.Concurrency.PoolLogic.TxRule`. The tests are the modules
`FVM.Tests.GpuKit.Book`, `FVM.Tests.GpuKit.Geometry`, `FVM.Tests.GpuKit.Places`,
`FVM.Tests.GpuKit.Logic`, `FVM.Tests.GpuKit.LogicSync`, `FVM.Tests.GpuKit.LogicSyncGeo`,
`FVM.Tests.GpuKit.LogicChecks`, `FVM.Tests.GpuKit.LogicCarry`, `FVM.Tests.GpuKit.LogicMeetCarry`,
`FVM.Tests.GpuKit.LogicHand`, `FVM.Tests.GpuKit.LogicAgreed` and
`FVM.Tests.GpuKit.TransactionPlan`, each in the namespace of its
name:
`#guard`s and `example`s, checked when the tests build. The analysis of loops is the front-end
toolkit's (`FVM.FrontendKit.Loops`).

## `FVM.Libraries.GpuKit.Book`
%%%
tag := "gpu-kit-gpukitbook"
%%%

A launched thread's bookkeeping, the arrival key and the thread's end
({ref "gpu-kit-the-arrival-key"}[The arrival key], {ref "gpu-kit-counting-iterations"}[Counting
iterations], {ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]).

- The bookkeeping: {name}`FVM.GpuKit.BarBook`, with the fields
  {name FVM.GpuKit.BarBook.bars}`bars`, {name FVM.GpuKit.BarBook.rdvs}`rdvs`,
  {name FVM.GpuKit.BarBook.iters}`iters` and {name FVM.GpuKit.BarBook.passed}`passed`;
  {name}`FVM.GpuKit.BarBook.iter`, {name}`FVM.GpuKit.BarBook.edge`,
  {name}`FVM.GpuKit.BarBook.enter`, {name}`FVM.GpuKit.BarBook.pass`,
  {name}`FVM.GpuKit.BarBook.unpass`.
- The counts' laws: {name}`FVM.GpuKit.BarBook.iter_back`, {name}`FVM.GpuKit.BarBook.iter_entry`,
  {name}`FVM.GpuKit.BarBook.iter_edge_ne`, {name}`FVM.GpuKit.BarBook.iter_enter`.
- The arrival key: {name}`FVM.GpuKit.flatKey`, {name}`FVM.GpuKit.flatKey_inj`.
- The thread's end: {name}`FVM.GpuKit.exitQuit`, {name}`FVM.GpuKit.exitDrop`.

Tests: `FVM.Tests.GpuKit.Book` checks the counts after a jump into a loop and two loop-closing
jumps, read at their depth and at another, and after a new activation at that depth or a deeper one;
the answered mark; two arrival keys; and the thread's end, with no barrier, one and two, and with
no rendezvous, one and two, and, on a rendezvous built as the pool builds the one the host
requests, that a thread's quit completes the meeting another member waits at without exit order,
and is a fault with it. The pool's tests check a drop and a quit in every interleaving of two small
pool programs, one per exit order (`FVM.Tests.Concurrency.Pool.Barrier.Basic`,
`FVM.Tests.Concurrency.Pool.Barrier.Rendezvous.Moves`).

{docstring FVM.GpuKit.BarBook}

{docstring FVM.GpuKit.BarBook.iter}

{docstring FVM.GpuKit.BarBook.edge}

{docstring FVM.GpuKit.BarBook.enter}

{docstring FVM.GpuKit.flatKey}

{docstring FVM.GpuKit.exitQuit}

{docstring FVM.GpuKit.exitDrop}

## `FVM.Libraries.GpuKit.Geometry`
%%%
tag := "gpu-kit-gpukitgeometry"
%%%

A launch's geometry: its levels, the threads' places, the barriers' order and ids
({ref "gpu-kit-the-geometry"}[The geometry]).

- The levels: {name}`FVM.GpuKit.Level`, {name}`FVM.GpuKit.Level.size`,
  {name}`FVM.GpuKit.Level.dims`, {name}`FVM.GpuKit.Level.plain`,
  {name}`FVM.GpuKit.Level.plain_ext`, {name}`FVM.GpuKit.Level.plain_bars`,
  {name}`FVM.GpuKit.Level.plain_rdvs`; {name}`FVM.GpuKit.Geometry`, {name}`FVM.GpuKit.below`,
  {name}`FVM.GpuKit.placeIn`.
- Counts: {name}`FVM.GpuKit.Geometry.threads`, {name}`FVM.GpuKit.Geometry.unitThreads`,
  {name}`FVM.GpuKit.Geometry.units`, {name}`FVM.GpuKit.Geometry.unitOf`,
  {name}`FVM.GpuKit.Geometry.level`.
- Places: {name}`FVM.GpuKit.Geometry.placeOf`, {name}`FVM.GpuKit.Geometry.placeOf_length`,
  {name}`FVM.GpuKit.Geometry.geo`; a place's coordinates: {name}`FVM.GpuKit.placeIn_getElem?`,
  {name}`FVM.GpuKit.Geometry.placeOf_getElem?`, {name}`FVM.GpuKit.Geometry.placeOf_getElem`, and for
  a grid of groups of threads {name}`FVM.GpuKit.Geometry.placeOf_two`,
  {name}`FVM.GpuKit.Level.size_single`, {name}`FVM.GpuKit.Level.dims_single`.
- Barriers and ids: {name}`FVM.GpuKit.BarNew`, {name}`FVM.GpuKit.Geometry.barPlan`,
  {name}`FVM.GpuKit.Geometry.barBase`, {name}`FVM.GpuKit.Geometry.nbars`,
  {name}`FVM.GpuKit.Geometry.barIdx`, {name}`FVM.GpuKit.Geometry.bar`,
  {name}`FVM.GpuKit.Geometry.barsOf`, {name}`FVM.GpuKit.Geometry.barsIn`,
  {name}`FVM.GpuKit.Geometry.tidOf`; {name}`FVM.GpuKit.Geometry.barPlan_length`,
  {name}`FVM.GpuKit.Geometry.barPlan_barIdx`, {name}`FVM.GpuKit.Geometry.getElem?_flatMap_range`,
  {name}`FVM.GpuKit.Geometry.barsIn_range`, {name}`FVM.GpuKit.Geometry.barsIn_range_of_le`.
- Rendezvous and members: {name}`FVM.GpuKit.RdvNew`, {name}`FVM.GpuKit.Geometry.rdvPlan`,
  {name}`FVM.GpuKit.Geometry.rdvBase`, {name}`FVM.GpuKit.Geometry.nrdvs`,
  {name}`FVM.GpuKit.Geometry.nobjs`, {name}`FVM.GpuKit.Geometry.rdvIdx`,
  {name}`FVM.GpuKit.Geometry.rdv`, {name}`FVM.GpuKit.Geometry.rdvsOf`,
  {name}`FVM.GpuKit.Geometry.rdvsIn`, {name}`FVM.GpuKit.Geometry.memberTid`,
  {name}`FVM.GpuKit.Geometry.members`; {name}`FVM.GpuKit.Geometry.rdvPlan_length`,
  {name}`FVM.GpuKit.Geometry.rdvPlan_nil`, {name}`FVM.GpuKit.Geometry.rdvBase_succ`,
  {name}`FVM.GpuKit.Geometry.rdvBase_mono`, {name}`FVM.GpuKit.Geometry.rdvIdx_lt`,
  {name}`FVM.GpuKit.Geometry.rdvsIn_range`, {name}`FVM.GpuKit.Geometry.memberTid_self`,
  {name}`FVM.GpuKit.Geometry.tidOf_inj`, {name}`FVM.GpuKit.Geometry.members_nodup`,
  {name}`FVM.GpuKit.Geometry.tidOf_mem_members`.
- Counts and barriers, lemmas: {name}`FVM.GpuKit.below_append`,
  {name}`FVM.GpuKit.Geometry.threads_eq`, {name}`FVM.GpuKit.Geometry.unitOf_lt`,
  {name}`FVM.GpuKit.Geometry.unitThreads_pos`, {name}`FVM.GpuKit.Geometry.barBase_succ`,
  {name}`FVM.GpuKit.Geometry.barBase_mono`, {name}`FVM.GpuKit.Geometry.barIdx_lt`,
  {name}`FVM.GpuKit.Geometry.barIdx_inj`.
- A plan's entry read back: {name}`FVM.GpuKit.Geometry.barAt`,
  {name}`FVM.GpuKit.Geometry.barAt_some`, {name}`FVM.GpuKit.Geometry.barAt_exists`,
  {name}`FVM.GpuKit.Geometry.barAt_barIdx`.
- Slots: {name}`FVM.GpuKit.Geometry.slot`, {name}`FVM.GpuKit.Geometry.slot_eq_some`,
  {name}`FVM.GpuKit.Geometry.slot_barIdx`, {name}`FVM.GpuKit.Geometry.slot_inj`,
  {name}`FVM.GpuKit.Geometry.slot_all`, {name}`FVM.GpuKit.Geometry.slot_lt`.

Tests: `FVM.Tests.GpuKit.Geometry` checks, on a geometry of three levels, the counts, places,
per-dimension coordinates, the barriers' order and ids, the threads' ids, and the place read back
from a thread's number; on a geometry with a rendezvous per unit of its innermost level, the
rendezvous's order and ids read off recorded ids, a unit's members and the threads' ids after them;
on a grid of groups of 128 threads, that thread `n` is thread `n % 128` of group `n / 128`; that a
level without barriers or rendezvous plans nothing; and, on a geometry with rendezvous at two
levels, two per unit at one of them and with another strictness and exit order at the other, their
order, ids and plan, and that every thread reads its own off the recorded ids.

{docstring FVM.GpuKit.Level}

{docstring FVM.GpuKit.Geometry}

{docstring FVM.GpuKit.Geometry.placeOf}

{docstring FVM.GpuKit.Geometry.barPlan}

{docstring FVM.GpuKit.Geometry.bar}

{docstring FVM.GpuKit.Geometry.geo}

{docstring FVM.GpuKit.Geometry.barPlan_barIdx}

## `FVM.Libraries.GpuKit.Places`
%%%
tag := "gpu-kit-gpukitplaces"
%%%

The places in the graph of a run ({ref "gpu-kit-places-in-the-graph"}[Places in the graph]).

- The log: {name}`FVM.GpuKit.accMode`, {name}`FVM.GpuKit.mode?_lab`, {name}`FVM.GpuKit.LogPlaced`,
  {name}`FVM.GpuKit.LogPlaced.check`, {name}`FVM.GpuKit.logPlaced_of_check`,
  {name}`FVM.GpuKit.poolRunGraph_placesAgree`.
- A run: {name}`FVM.GpuKit.MoveOk.mem_step`, {name}`FVM.GpuKit.Reach.logPlaced`,
  {name}`FVM.GpuKit.Reach.placesAgree`.
- A launch: {name}`FVM.GpuKit.Geometry.geo_enc_tidOf`, {name}`FVM.GpuKit.Geometry.geo_tid_cases`,
  {name}`FVM.GpuKit.Reach.placesAgree_geo`.
- Places and units: {name}`FVM.GpuKit.Geometry.unitThreads_eq_mul`,
  {name}`FVM.GpuKit.Geometry.unitThreads_of_le`, {name}`FVM.GpuKit.Geometry.placeOf_take_eq_iff`,
  {name}`FVM.GpuKit.Geometry.placeOf_inj`, {name}`FVM.GpuKit.Geometry.memberTid_mem_members_iff`,
  {name}`FVM.GpuKit.Geometry.memberTid_mem_members`.

Tests: `FVM.Tests.GpuKit.Places` checks the places of a launch of three threads read back from
their codes, a log whose accesses carry them, the agreement of its graph; on a geometry of two
levels, that the threads of one unit are those whose places agree up to its level, for every pair
of threads and level, and which indices name a unit's members; a launch whose threads stamp their
accesses with their places, proved to agree with the geometry step by step from an invariant
every move keeps, and run; and the axioms of the theorems.

{docstring FVM.GpuKit.LogPlaced}

{docstring FVM.GpuKit.poolRunGraph_placesAgree}

{docstring FVM.GpuKit.Reach.placesAgree}

{docstring FVM.GpuKit.Reach.placesAgree_geo}

{docstring FVM.GpuKit.Geometry.placeOf_take_eq_iff}

{docstring FVM.GpuKit.Geometry.memberTid_mem_members_iff}

## `FVM.Libraries.GpuKit.Logic`
%%%
tag := "gpu-kit-gpukitlogic"
%%%

A launch's program, the indices and slot views of its specification, its set-up stage, and its
specification without rendezvous ({ref "gpu-kit-the-launch-rule"}[The launch rule]). It imports
the pool logic's `FVM.Libraries.Concurrency.PoolLogic.PhaseRule`.

- The program: {name}`FVM.GpuKit.LaunchCtl`, {name}`FVM.GpuKit.Launch`,
  {name}`FVM.GpuKit.launchProg`, {name}`FVM.GpuKit.hostSpawnId`, {name}`FVM.GpuKit.hostJoinIds`,
  {name}`FVM.GpuKit.launchStep_create`.
- Indices and slots: {name}`FVM.GpuKit.LaunchIdx`, {name}`FVM.GpuKit.liftP`,
  {name}`FVM.GpuKit.lowerP`, {name}`FVM.GpuKit.slotView`.
- The set-up: {name}`FVM.GpuKit.afterSetup`, {name}`FVM.GpuKit.afterSetup_nil`,
  {name}`FVM.GpuKit.reach_setup`.
- Without rendezvous: {name}`FVM.GpuKit.LaunchSpec`, {name}`FVM.GpuKit.LaunchSpec.doneR`,
  {name}`FVM.GpuKit.GeoLaunchSpec`, {name}`FVM.GpuKit.GeoLaunchSpec.toLaunchSpec`,
  {name}`FVM.GpuKit.GeoLaunchSpec.proto_at`, {name}`FVM.GpuKit.slotView_slot`; the launch rule's
  case and its theorems are in `FVM.Libraries.GpuKit.LogicSync`.

Tests: `FVM.Tests.GpuKit.Logic` proves a launch of two thread groups of two threads, one barrier
each, whose threads arrive once and end, specified for barriers alone and lifted to the launch rule:
free of barrier and join faults, with its slots given by hand and by its geometry, and the host's
end; it locks the axioms.

{docstring FVM.GpuKit.LaunchSpec}

{docstring FVM.GpuKit.GeoLaunchSpec}

{docstring FVM.GpuKit.Geometry.slot}

## `FVM.Libraries.GpuKit.LogicSync`
%%%
tag := "gpu-kit-gpukitlogicsync"
%%%

The launch rule, in the combined logic ({ref "gpu-kit-the-launch-rule"}[The launch rule]), and a
launch without rendezvous as its case. It imports `FVM.Libraries.GpuKit.Logic` and the pool logic's
`FVM.Libraries.Concurrency.PoolLogic.SyncRule.Lift`.

- The threads' ids and rendezvous slots: {name}`FVM.GpuKit.Launch.tid`,
  {name}`FVM.GpuKit.Launch.tid_inj`, {name}`FVM.GpuKit.Launch.rleft`, {name}`FVM.GpuKit.rdvSelView`,
  {name}`FVM.GpuKit.rdvSlotView`.
- The specification: {name}`FVM.GpuKit.SyncLaunchSpec`, {name}`FVM.GpuKit.SyncLaunchSpec.doneR`,
  {name}`FVM.GpuKit.syncLaunchSpec`, {name}`FVM.GpuKit.sync_launch_start`,
  {name}`FVM.GpuKit.sync_launch_ready`, {name}`FVM.GpuKit.sync_launch_no_bar_fault`,
  {name}`FVM.GpuKit.sync_launch_no_join_fault`, {name}`FVM.GpuKit.sync_launch_done`,
  {name}`FVM.GpuKit.sync_launch_done_of`, {name}`FVM.GpuKit.sync_launch_done_ready`,
  {name}`FVM.GpuKit.sync_launch_safety_kind`, {name}`FVM.GpuKit.sync_launch_safety_kind_ready`,
  {name}`FVM.GpuKit.SyncLaunchSpec.host_not_joined`.
- Hand-overs through the launch: {name}`FVM.GpuKit.liftHd`, {name}`FVM.GpuKit.syncJoined_lift`,
  {name}`FVM.GpuKit.SyncLaunchSpec.joined_launched`; the theorems above hold at any hand-overs.
- Over a geometry: {name}`FVM.GpuKit.Geometry.rdvNum`, {name}`FVM.GpuKit.Geometry.rdvGeo`,
  {name}`FVM.GpuKit.Geometry.rdvAt`, {name}`FVM.GpuKit.Geometry.rdvsIn_of_drop`,
  {name}`FVM.GpuKit.Launch.tid_eq_tidOf`, {name}`FVM.GpuKit.rdvSlotView_rdv`,
  {name}`FVM.GpuKit.GeoSyncLaunchSpec`, {name}`FVM.GpuKit.GeoSyncLaunchSpec.toSyncLaunchSpec`.
- Without rendezvous: {name}`FVM.GpuKit.noRdvProto`, {name}`FVM.GpuKit.LaunchSpec.toSync`,
  {name}`FVM.GpuKit.launch_no_bar_fault`, {name}`FVM.GpuKit.launch_no_join_fault`,
  {name}`FVM.GpuKit.launch_done`, {name}`FVM.GpuKit.launch_done_of`,
  {name}`FVM.GpuKit.launch_safety_kind`, {name}`FVM.GpuKit.GeoLaunchSpec.toGeoSync`; the thread
  specification's lift is the pool logic's {name}`FVM.Concurrency.BarSpec.toSyncSpec`.

A geometry's rendezvous are read per level, unit and index as its barriers are: by the barrier
reading ({name}`FVM.GpuKit.Geometry.barAt`) of the geometry whose levels count their rendezvous as
barriers ({name}`FVM.GpuKit.Geometry.rdvGeo`).

Tests: `FVM.Tests.GpuKit.LogicSync` proves a launch of two threads that sum their inputs through one
rendezvous, with no barrier, then with a barrier of both threads whose phase has a higher level than
the meeting, in the pool logic's sense, and the first over its geometry. The first is free of
barrier, rendezvous and join faults, with the host's end, each thread's result and, under error
assertions that are the kinds', safety by kind; the second is free of barrier and rendezvous faults,
with the host's end and each thread's result; the geometry form is free of barrier and rendezvous
faults, with each thread's result. The module runs the first two under three schedules, each ending
with both sums, and locks the theorems' axioms. `FVM.Tests.GpuKit.LogicSyncGeo` proves a launch over
a geometry of two thread groups of two threads, each group with a barrier and a rendezvous: free of
barrier, rendezvous and join faults, with the host's end and each thread's result, the sum of its
group's inputs.

Three test modules prove launches whose threads use barriers of their own, which a thread creates,
since the launch's barriers have no completion or observer rights. `FVM.Tests.GpuKit.LogicChecks`
proves one whose thread arrives at its own barrier, with a pending count, asking the checks that
read the barrier's state ({ref "pool-logic-barriers-and-the-phase-rule"}[Barriers and the phase
rule]); `FVM.Tests.GpuKit.LogicCarry` one whose launch barrier's phase carries a thread's barrier's
observer rights to its siblings; `FVM.Tests.GpuKit.LogicMeetCarry` one whose meeting elects a
leader and carries it a thread's barrier's entries
({ref "pool-logic-entries-carried-by-a-meeting"}[Entries carried by a meeting]).

{docstring FVM.GpuKit.SyncLaunchSpec}

{docstring FVM.GpuKit.syncLaunchSpec}

{docstring FVM.GpuKit.Launch.tid}

{docstring FVM.GpuKit.GeoSyncLaunchSpec}

{docstring FVM.GpuKit.LaunchSpec.toSync}

{docstring FVM.GpuKit.GeoLaunchSpec.toGeoSync}

## `FVM.Libraries.GpuKit.LogicAgreed`
%%%
tag := "gpu-kit-gpukitlogicagreed"
%%%

The launch rule with agreed groups closed at a meeting
({ref "gpu-kit-agreed-groups-in-a-launch"}[Agreed groups in a launch]); provisional. It imports
`FVM.Libraries.GpuKit.LogicSync` and the pool logic's
`FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Parts`.

- The specification: {name}`FVM.GpuKit.AgMLaunchSpec`, {name}`FVM.GpuKit.AgMLaunchSpec.doneR`,
  {name}`FVM.GpuKit.agmLaunchSpec`, {name}`FVM.GpuKit.agmStart`,
  {name}`FVM.GpuKit.agm_launch_ready`, {name}`FVM.GpuKit.agm_launch_start`.
- The threads' steps lifted: {name}`FVM.GpuKit.AgMLaunchSpec.req_lift`,
  {name}`FVM.GpuKit.AgMLaunchSpec.agmNextAssn_mapCtl`.
- The guarantees: {name}`FVM.GpuKit.agm_launch_no_bar_fault`,
  {name}`FVM.GpuKit.agm_launch_no_join_fault`, {name}`FVM.GpuKit.agm_launch_safety_kind`,
  {name}`FVM.GpuKit.agm_launch_safety_kind_ready`, {name}`FVM.GpuKit.agm_launch_fault_kind`,
  {name}`FVM.GpuKit.agm_launch_run_safe`, {name}`FVM.GpuKit.agm_launch_done`,
  {name}`FVM.GpuKit.agm_launch_done_ready`, {name}`FVM.GpuKit.agm_launch_done_of`,
  {name}`FVM.GpuKit.AgMLaunchSpec.host_not_joined`.

Tests: `FVM.Tests.GpuKit.LogicAgreed` proves a launch of two threads that write one value into a
cell between two meetings of a rendezvous, after which one of them takes the cell and reads it: free
of barrier, rendezvous and join faults, with the host's end, that thread's result and, under error
assertions that are the kinds', safety by kind and a safe run. The module runs the launch under
three schedules and locks the theorems' axioms.

{docstring FVM.GpuKit.AgMLaunchSpec}

{docstring FVM.GpuKit.agmLaunchSpec}

## `FVM.Libraries.GpuKit.Host`
%%%
tag := "gpu-kit-gpukithost"
%%%

The host's launch skeleton ({ref "gpu-kit-the-hosts-skeleton"}[The host's skeleton]).

- {name}`FVM.GpuKit.hostCreate`, {name}`FVM.GpuKit.hostCreateN`,
  {name}`FVM.GpuKit.hostCreate_eq_hostCreateN`, {name}`FVM.GpuKit.hostCreateAll`,
  {name}`FVM.GpuKit.hostCreateAll_nil`, {name}`FVM.GpuKit.hostSpawn`, {name}`FVM.GpuKit.hostJoin`.

Tests: `FVM.Tests.GpuKit.Book` checks {name}`FVM.GpuKit.hostCreate`'s barrier request with either
strictness and either exit order and its move to the spawns, what a thread's end does at that
barrier under each, and {name}`FVM.GpuKit.hostJoin`'s join and final status,
{name}`FVM.GpuKit.hostCreateAll`'s rendezvous request after the barriers and its move to the spawns;
{name}`FVM.GpuKit.hostSpawn` is tested in `FVM.Tests.GpuKit.Places`, whose launch spawns with it,
and this chapter's {ref "gpu-kit-the-hosts-skeleton"}[example] checks its move to the joins.

{docstring FVM.GpuKit.hostCreate}

{docstring FVM.GpuKit.hostCreateN}

{docstring FVM.GpuKit.hostCreateAll}

{docstring FVM.GpuKit.hostSpawn}

{docstring FVM.GpuKit.hostJoin}

## `FVM.Libraries.GpuKit.TransactionPlan`
%%%
tag := "gpu-kit-gpukittransactionplan"
%%%

A barrier whose phases wait for transactions, from a plan
({ref "gpu-kit-barriers-that-wait-for-transactions"}[Barriers that wait for transactions]);
provisional.

- {name}`FVM.GpuKit.TransactionPlan`, {name}`FVM.GpuKit.TransactionPlan.toBarProtocol`,
  {name}`FVM.GpuKit.TransactionPlan.toTxProtocol`, {name}`FVM.GpuKit.TransactionPlan.full_rule`,
  {name}`FVM.GpuKit.TransactionPlan.payload_of_rights`,
  {name}`FVM.GpuKit.TransactionPlan.toBarProtocol_up_sum`.

Tests: `FVM.Tests.GpuKit.TransactionPlan` gives a made-up double-buffered copy loop as two plans,
one per buffer, and checks the protocols they give (one slot, not strict, the rights' amounts and
owner, the expected amount with the arrival or apart from it, the levels in the loop's order), that
the plan's phase rule gives the member the tile, that a new barrier of the protocol agrees with it,
and, on the barrier object, that the member's arrival and the two copies' completions close a phase
and the member leaving takes out the tile, at both phases with the expectation made with the
arrival, and at the first apart from it. Two one-phase plans check the rest: a member that hands
in a resource, uneven copies, the default payload and its fact, and a payload that the member's
resource and the copies' give only together.

{docstring FVM.GpuKit.TransactionPlan}

{docstring FVM.GpuKit.TransactionPlan.toBarProtocol}

{docstring FVM.GpuKit.TransactionPlan.toTxProtocol}

{docstring FVM.GpuKit.TransactionPlan.full_rule}
