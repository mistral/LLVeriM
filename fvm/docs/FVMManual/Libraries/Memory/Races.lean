import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Races
import FVM.Libraries.Memory.WeakModels.RC11

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Races along a run" =>
%%%
tag := "races"
%%%

A language bound to a graph model reads its races from the model's happens-before, a relation on a
graph ({ref "graphs-and-models-graph-models"}[Graph models]), and may give a racing access a
meaning of its own, such as undefined behaviour. A language that judges its runs in order must
decide at each access whether an earlier conflicting access happens before it, and a proposition
about a whole graph does not compute that. This library gives the computation: the _clock pass_
({name}`FVM.Memory.Races.hbAccs`), which computes a happens-before of its own along a pool run, one
event at a time, from the pool's operations and the access modes, and the races it finds. It builds
on the Concurrency libraries' {ref "pool-layer"}[pool], whose run log it reads, and on the access
modes of {ref "graphs-and-models"}[graphs and models], which it reads through their type class of
classifiers; it imports no layer of the core itself, and neither the core nor those libraries
import it. The pass is tested, not proved: no theorem relates it to a
graph model's happens-before.

:::table +header
*
  * part
  * what it gives
*
  * What a language supplies
  * the classifiers of its access modes, how its locations meet, its readings of synchronisation,
    and which reads read no write
*
  * What it offers
  * the pass over a run log, the races among its accesses, and the pass one event at a time
*
  * The flag program
  * the pass at work on one program, with and without synchronisation
*
  * What it guarantees
  * the pass tested, not proved; laws of its clocks and of its races proved
*
  * Limits
  * runs read as sequentially consistent, only the exact same location synchronises, what the
    readings leave out; what the library leaves open
*
  * How it works
  * clocks, stamps, synchronisation and races
:::

The pass keeps, for each thread, a _clock_: for every thread, how many of that thread's memory
events, spawns, joins, and barrier and rendezvous operations that order, it has seen. An access
happens before a later point of a thread when the thread's clock there has seen it;
{ref "races-how-the-pass-works"}[How it works] gives the rules.

# What a language supplies
%%%
tag := "races-what-a-language-supplies"
%%%

A language gives the pass five things:

- *Its run log.* The pass reads the pool's events, each tagged with its thread, whose memory events
  carry the labels of graphs and models: reads, writes and updates, each with its mode and location,
  and fences, each with its mode ({ref "graphs-and-models-events-and-graphs"}[Events and graphs]).
  The pool's run log holds them when the language's memory reports its accesses as memory events
  ({ref "pool-layer-memory-events-in-the-run"}[Memory events in the run]).
- *Its access modes, classified.* An instance of the type class of graphs and models
  {name}`FVM.Concurrency.ModeClass` for its mode type, which says whether an access of a mode is
  atomic, releases and acquires ({ref "graphs-and-models-access-modes"}[Access modes]), and, under
  the readings below, whether two modes are apart and what a fence of a mode orders. The pass
  reads a mode only through it, so it is written once for every mode type. The type class's
  {name FVM.Concurrency.ModeClass.sc}`sc` has no default, so the instance gives it too, though the
  pass reads it at most through what a fence orders.
- *How its locations meet*, an {name}`FVM.Memory.Races.HbCfg`: {name FVM.Memory.Races.HbCfg.ov}`ov`
  says when two locations overlap, {name FVM.Memory.Races.HbCfg.same}`same` when they are the exact
  same one, and {name FVM.Memory.Races.HbCfg.bars}`bars` whether barrier phases and rendezvous
  meetings ({ref "pool-layer-the-barrier-object"}[The barrier object],
  {ref "pool-layer-the-rendezvous-object"}[The rendezvous object]) order, which they do by default.
- *Its readings of synchronisation*, three more fields of the configuration, each off by default,
  where languages read synchronisation differently:
  - {name FVM.Memory.Races.HbCfg.apart}`apart`: two atomic accesses of the exact same location act
    together ({ref "bindings-what-a-race-does"}[What a race does] in Bindings), synchronising and
    not racing, only when their modes are not apart
    ({ref "graphs-and-models-access-modes"}[Access modes]). A language that folds scopes and proxies
    into apartness ({ref "graphs-and-models-scopes-places-and-proxies"}[Scopes, places and
    proxies]) then has two atomic accesses out of each other's scope race. By default every two
    atomic accesses of the exact same location act together.
  - {name FVM.Memory.Races.HbCfg.relThread}`relThread`: a release continues through its thread's
    later atomic writes to the exact same location, a _release pattern_: an acquiring read of such a
    write synchronises with the release. By default only an update continues a release, the one of
    the write it reads, as in C++20's release sequence.
  - {name FVM.Memory.Races.HbCfg.fenceOrders}`fenceOrders`: a fence acquires when it orders the
    reads before it with every access after it, and releases when it orders every access before it
    with the writes after it, by the classifier {name FVM.Concurrency.ModeClass.orders}`orders`. By
    default a fence acquires and releases as its mode does. A mode type that keeps the default
    {name FVM.Concurrency.ModeClass.orders}`orders`, and whose sequentially consistent modes acquire
    and release, sees the same fences either way
    ({name}`FVM.Memory.Races.HbCfg.fenceAcq_eq_of_orders`).
- *Reads that read no write*, a predicate `noSrc` on a read's position among the run's memory
  events, fences included, and its location: for a language whose memory can tell that a read takes
  its value from no write of the run. Such a read acquires nothing. `fun _ _ => false` marks no
  read.

# What it offers
%%%
tag := "races-what-it-offers"
%%%

The pass is executable: a check calls it on a run log, or one event at a time as the run grows.

:::table +header
*
  * name
  * takes
  * gives
*
  * {name}`FVM.Memory.Races.hbAccs`
  * the configuration, `noSrc`, a run log
  * the run's memory events, accesses and fences, oldest first, each an
    {name}`FVM.Memory.Races.HbRec`: its position, thread, clock, label, the clock it releases, and
    the position of the write it reads
*
  * {name}`FVM.Memory.Races.hbPairs`
  * the configuration, the accesses oldest first, as {name}`FVM.Memory.Races.hbAccs` gives them
  * the racing pairs, each as (earlier, later), in the order of the later access
*
  * {name}`FVM.Memory.Races.HbRec.hb`
  * two accesses
  * whether the first happens before the second
*
  * {name}`FVM.Memory.Races.HbRec.races`
  * the configuration, two accesses
  * whether they race ({ref "races-how-the-pass-works"}[How it works])
*
  * {name}`FVM.Memory.Races.HbRun.step`
  * the configuration, `noSrc`, the pass's state, one event
  * the state after the event, for a check that judges the run as it goes
:::

The {ref "races-reference"}[reference] gives the signatures.

# The flag program
%%%
tag := "races-the-flag-program"
%%%

*The flag program*, the example of {ref "graphs-and-models"}[Graphs and models], shows the pass at
work. Thread `0` writes `0` to a data cell `x` and to a flag `y`, then spawns threads `1` and `2`;
thread `1` writes `x := 1`, then `y := 1`; thread `2` reads `y`, then `x`. The example has its own
mode type, with four modes: plain, relaxed (atomic, and neither releasing nor acquiring), releasing
and acquiring:

```lean -show
namespace RacesChapter
```

```lean
open FVM.Concurrency FVM.Memory.Races

/-- The example's modes. -/
inductive Mode where
  | plain | relaxed | releasing | acquiring

instance : ModeClass Mode where
  atomic | .plain => false | _ => true
  rel | .releasing => true | _ => false
  acq | .acquiring => true | _ => false
  sc _ := false
```

Its configuration takes equality for both {name FVM.Memory.Races.HbCfg.ov}`ov` and
{name FVM.Memory.Races.HbCfg.same}`same`, one cell per location, and `fun _ _ => false` marks no
read as reading no write. A label `Lab Mode Nat Nat Unit` takes the example's modes, `Nat` cells as
locations, `Nat` values and `Unit` observable events; a run log's entry pairs a thread with a pool
event, whose own events carry `Unit`. The accesses of `x` and thread `0`'s write of `y` are plain,
thread `1`'s flag write has the mode `wm` and thread `2`'s flag read the mode `rm`, and a
clock is shown as its counts of threads `0`, `1` and `2`:

```lean
/-- Thread `1`, the first child of thread `0`. -/
def t₁ : Tid := Tid.child Tid.root 0

/-- Thread `2`, the second child of thread `0`. -/
def t₂ : Tid := Tid.child Tid.root 1

/-- The flag program's run: `x` is `0` and `y` is `1`. -/
def flagRun (wm rm : Mode) : List (Ev Unit (Lab Mode Nat Nat Unit)) :=
  [(Tid.root, .mem (.wr .plain 0 0)), (Tid.root, .mem (.wr .plain 1 0)),
   (Tid.root, .spawn t₁), (Tid.root, .spawn t₂),
   (t₁, .mem (.wr .plain 0 1)), (t₁, .mem (.wr wm 1 1)),
   (t₂, .mem (.rd rm 1 1)), (t₂, .mem (.rd .plain 0 1))]

/-- One cell per location. -/
def cfg : HbCfg Nat := { ov := (· == ·), same := (· == ·) }

/-- Each access's clock, as its counts of threads `0`, `1` and `2`. -/
def clocks (wm rm : Mode) : List (Nat × Nat × Nat) :=
  (hbAccs cfg (fun _ _ => false) (flagRun wm rm)).map fun a =>
    (a.clock.get Tid.root, a.clock.get t₁, a.clock.get t₂)

/-- The threads of each racing pair of accesses. -/
def racers (wm rm : Mode) : List (Tid × Tid) :=
  (hbPairs cfg (hbAccs cfg (fun _ _ => false) (flagRun wm rm))).map fun p => (p.1.tid, p.2.tid)

#guard clocks .releasing .acquiring ==
  [(1, 0, 0), (2, 0, 0), (3, 1, 0), (3, 2, 0), (4, 2, 1), (4, 2, 2)]
#guard racers .releasing .acquiring == []
#guard clocks .relaxed .acquiring ==
  [(1, 0, 0), (2, 0, 0), (3, 1, 0), (3, 2, 0), (4, 0, 1), (4, 0, 2)]
#guard racers .relaxed .acquiring == [(t₁, t₂)]
```

```lean -show
end RacesChapter
```

With a releasing flag write, the write stores the clock `(3, 2, 0)` and the acquiring read takes it,
so thread `2`'s read of `x` counts two events of thread `1`: the write of `x`, stamped with count
`1` for thread `1`, happens before it, and nothing races. With a relaxed flag write, nothing is
stored, thread `2` counts no event of thread `1`, and thread `1`'s write of `x` races with thread
`2`'s read of it. That flag write is relaxed rather than plain so that it is atomic: a plain one
would race with the acquiring read of the flag too.

# What it guarantees
%%%
tag := "races-what-it-guarantees"
%%%

The pass itself is not proved: no theorem relates its happens-before to a graph model's, or its
races to the races a binding reads from a model. Only laws of it are, for proofs about the pass. A
test checks that, at its default readings, it relates the same events as RC11's happens-before with
C++20's release sequence ({name}`FVM.Memory.WeakModels.RC11.rs20`) on 14034 small runs read as
sequentially consistent, but for a plain update, through which RC11's release sequence continues
and the pass's does not (`FVM.Tests.Memory.Races.HbModel`).
A proof that the pass orders two events compares their clocks thread by thread: setting a thread's
count changes that count only ({name}`FVM.Memory.Races.VClock.get_set`), and a join holds at least
either clock ({name}`FVM.Memory.Races.VClock.le_get_join_left`,
{name}`FVM.Memory.Races.VClock.le_get_join_right`). A proof that two lists of accesses have the same
races may drop records that race with nothing: from accesses in position order, as
{name}`FVM.Memory.Races.hbAccs` gives them ({name}`FVM.Memory.Races.hbAccs_pairwise`), that keeps
the races pair for pair ({name}`FVM.Memory.Races.hbPairs_filter`).

The pass is tested on small runs over the modes of the tests of graphs and models, in
`FVM.Tests.Memory.Races.Hb`:

- message passing synchronised by a releasing write read by an acquiring read, by fences around
  relaxed accesses, by a releasing or an acquiring fence on one side, through a relaxed update
  between the releasing write and the acquiring read, by a barrier phase or a synchronising drop,
  by a rendezvous's meeting, which an unsynchronised arrival, another meeting or a quit does not
  give, and by spawn and join;
- a chain through a fence that acquires before it releases;
- each of these runs with its edge removed, which races; and message passing in which no location
  is the exact same as another, where the atomic flag accesses race and synchronise nothing;
- each reading against the default on one run: a release pattern, which synchronises only when
  releases continue in their thread, and not when the later write is another thread's; message
  passing between two blocks at block scope, which synchronises by default and races when the pass
  reads apartness, but not at a scope that holds both blocks; and message passing through fences
  that order only through {name FVM.Concurrency.ModeClass.orders}`orders`, which races by default
  and synchronises when fences are read by the kinds they order, while that reading changes no
  verdict over modes with the default fence classifier;
- a true test of a barrier phase, which leaves it as a wait does and so follows every arrival at it,
  and a test that finds no completed phase, which orders nothing;
- a synchronising drop and a named count, on the pool run under two schedules: a phase whose count
  an arrival named counts no member gone, so a synchronising drop orders neither read (two races,
  as with a drop that orders nothing); a phase with no count named counts it, and the drop orders
  both (none); the first phase the drop counts in, which orders the second reads only (two races,
  against four); and a late drop, which first counts at a later phase (four, against six);
- the races of every interleaving of such a program, in `FVM.Tests.Memory.Races.HbEveryRun`: two in
  every run with a count named, also through a relaxed flag that orders nothing, or with a drop that
  orders nothing, and none in every run with no count named.

A language that relies on the pass relies on these tests, and on its own. The readings' defaults are
fixed by definition ({name}`FVM.Memory.Races.HbCfg.default`): at them a fence acquires and releases
as its mode does ({name}`FVM.Memory.Races.HbCfg.fenceAcq_default`), no two accesses act apart
({name}`FVM.Memory.Races.HbCfg.apartL_default`) and a write continues no release of its thread
({name}`FVM.Memory.Races.HbRun.access_default`).

# Limits
%%%
tag := "races-limits"
%%%

Three choices fix what the pass sees:

- *Runs read as sequentially consistent.* A read reads the latest overlapping write before it in the
  run log, or none when the language marks the read as reading no write. On a run of a memory under
  sequential consistency (SC), where a run's result is that of one interleaving
  ({ref "graphs-and-models-sequential-consistency"}[Sequential consistency]), and where overlapping
  accesses always cover the same memory, that write is the read's source, so the pass needs no
  graph. The cost shows when a read takes its value from a write that the run log puts later, as in
  the running example of {ref "pool-graph"}[The graph of a pool run]: no write precedes the read, so
  the pass gives it no source, and no synchronisation from it, while the graph's reads-from names
  the later write. On a memory whose reads need not take the latest write, the pass's sources may
  differ from the graph's, and its races from the model's.
- *Only the exact same location synchronises.* An access's extent is the memory it covers. A read
  acquires nothing from a write whose extent differs from its own, even when they overlap. The pass
  treats such accesses as graphs and models treat apart modes, whose accesses do not act atomically
  together, so that reads-from between them passes on no release
  ({ref "graphs-and-models-access-modes"}[Access modes]). The cost: atomic accesses of overlapping
  memory but different extents never synchronise, and race unless happens-before orders them, even
  when the language's modes do not make them apart.
- *What the readings leave out.* By default the pass reads whether a mode is atomic, releases and
  acquires, and nothing else; the readings a language chooses
  ({ref "races-what-a-language-supplies"}[What a language supplies]) add apartness and the kinds a
  fence orders, and releases continued in their thread. Still not read: sequential consistency, so
  two sequentially consistent fences never synchronise with each other directly, as they do in a
  model that orders such fences totally; the acquiring counterpart of a release pattern, a relaxed
  read of a location followed by an acquiring access of it in program order; and whether the first
  write of a release pattern acts together with the read that acquires from its last.

A quit orders nothing, even one that completes a meeting: its event names no meeting, so the pass
may report a race that the language's meeting orders
({ref "pool-layer-rendezvous-in-the-pool"}[Rendezvous in the pool]).

What the library leaves open:

- a theorem relating the pass's happens-before to a graph model's; a test shows that it agrees with
  RC11's, under C++20's release sequence and but for plain updates, on 14034 small runs
  (`FVM.Tests.Memory.Races.HbModel`);
- a pass that takes each read's source from the keys its events carry, as the graph of a pool run
  does ({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]), rather
  than from the run log's order;
- the orders that memory allocation puts between threads;
- a combination with the step check of the graph of a pool run.

Which races a language reports, and what they mean, belong to its binding.

# How it works
%%%
tag := "races-how-the-pass-works"
%%%

The pass computes a happens-before of its own, from the pool's operations and the access modes,
over a run whose accesses are labelled as in the graph. It keeps a clock for each thread, and
treats each event of the run log in order ({name}`FVM.Memory.Races.HbRun.step`):

- *Stamps.* Each memory event (an access or a fence), spawn that orders, and join, and, when
  {name FVM.Memory.Races.HbCfg.bars}`bars` holds, each synchronising arrival at a barrier's phase or
  a rendezvous's meeting, each leave of either (a true test of a phase leaves it, as the graph of a
  pool run labels it), and each _synchronising drop_ (a member's drop of kind `sync`, which orders
  the leaves of the first phase it counts in), advances its thread's own count; an access is
  stamped with its thread's clock after it.
- *Happens-before.* An access of thread `u` stamped with count `k` for `u` happens before a later
  point of thread `t` exactly when `t`'s clock there counts at least `k` events of `u`.
- *Synchronisation.* An atomic write that releases stores its thread's clock with it, and an atomic
  update also stores what the write it reads, of the exact same location, stored. A read that
  acquires and reads from it takes, for every thread, the greater of its own count and the stored
  one. A spawned thread starts with its parent's clock, unless the spawn is unordered
  ({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]). A join takes the joined
  thread's clock. A leave of a barrier phase `m`, or a true test of it, takes the clock of the
  phase's synchronising arrivals and, when the leave follows drops (`some k`), the clocks of the
  synchronising drops logged at phases `k` to `m`, which the pass keeps apart for each phase
  ({name}`FVM.Memory.Races.HbRun.dropClock`, {name}`FVM.Memory.Races.HbRun.leaveClock`); a leave of
  a rendezvous's meeting, likewise, takes the clocks of the meeting's synchronising
  arrivals ({ref "pool-layer-rendezvous-in-the-pool"}[Rendezvous in the pool]), as the graph of a
  pool run orders them, which labels a meeting as a phase
  ({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]). An atomic
  read that does not acquire keeps the stored clock for its thread's next acquiring fence, and a
  releasing fence fixes a clock that its thread's later atomic writes store
  ({name}`FVM.Memory.Races.HbThr`).
  When the pass reads apartness, a read takes nothing from a write whose mode is apart from its own;
  when releases continue in their thread, an atomic write stores besides what its thread's latest
  atomic write to the exact same location stored.
- *Races.* Two accesses _race_ when they overlap, one of them writes, they do not act together,
  and neither happens before the other. They act together when both are atomic accesses of exactly
  the same location and, if the pass reads apartness, their modes are not apart in either order
  ({name}`FVM.Memory.Races.HbCfg.apartL`).

An unsynchronised drop or arrival, a barrier's or a rendezvous's creation, a quit of either kind,
a detach ({ref "pool-layer-waits"}[Waits]), a fault and a thread's own events order nothing. A
clock counts only the threads it has seen, since threads are spawned along the run
({name}`FVM.Memory.Races.VClock`).

# Reference
%%%
tag := "races-reference"
%%%

The library `Memory.Races`, in the group of the {ref "memory-libraries"}[Memory libraries]: two
modules, gathered by the umbrella `FVM.Libraries.Memory.Races`. It imports the pool's
`FVM.Libraries.Concurrency.Pool.Basic`, for the pool's events, and the mode classifiers of graphs
and models, `FVM.Libraries.Concurrency.Model.Modes`. Everything is in the namespace
`FVM.Memory.Races`, except {name}`FVM.Concurrency.Lab.acc?`, which extends the labels of graphs and
models so that dot notation reaches it, and so keeps their namespace `FVM.Concurrency`.

## `FVM.Libraries.Memory.Races.Hb`
%%%
tag := "races-memoryraceshb"
%%%

The clock pass: clocks, a thread's part of happens-before and its transitions by the access modes,
the pass over a run read as sequentially consistent, and the races it finds
({ref "races-how-the-pass-works"}[How it works]).

- Definitions: {name}`FVM.Memory.Races.VClock`, {name}`FVM.Memory.Races.VClock.sees`,
  {name}`FVM.Concurrency.Lab.acc?`, {name}`FVM.Memory.Races.HbThr`,
  {name}`FVM.Memory.Races.HbThr.acquire`, {name}`FVM.Memory.Races.HbThr.fence`,
  {name}`FVM.Memory.Races.HbThr.release`, {name}`FVM.Memory.Races.HbCfg`,
  {name}`FVM.Memory.Races.HbCfg.apartL`, {name}`FVM.Memory.Races.HbCfg.fenceAcq`,
  {name}`FVM.Memory.Races.HbCfg.fenceRel`, {name}`FVM.Memory.Races.HbCfg.default`,
  {name}`FVM.Memory.Races.HbRec`, {name}`FVM.Memory.Races.HbRun`,
  {name}`FVM.Memory.Races.HbRun.access`, {name}`FVM.Memory.Races.HbRun.step`,
  {name}`FVM.Memory.Races.HbRun.dropClock`, {name}`FVM.Memory.Races.HbRun.leaveClock`,
  {name}`FVM.Memory.Races.hbAccs`, {name}`FVM.Memory.Races.HbRec.hb`,
  {name}`FVM.Memory.Races.HbRec.races`, {name}`FVM.Memory.Races.hbPairs`.
- Theorems: {name}`FVM.Memory.Races.HbCfg.apartL_default`,
  {name}`FVM.Memory.Races.HbCfg.fenceAcq_default`, {name}`FVM.Memory.Races.HbCfg.fenceRel_default`,
  {name}`FVM.Memory.Races.HbRun.access_default`,
  {name}`FVM.Memory.Races.HbCfg.fenceAcq_eq_of_orders`,
  {name}`FVM.Memory.Races.HbCfg.fenceRel_eq_of_orders`: the readings at their defaults, and the
  fence reading at a default fence classifier; the tests check the pass on small runs.

Tests: `FVM.Tests.Memory.Races.Hb`, the runs of {ref "races-what-it-guarantees"}[What it
guarantees].

{docstring FVM.Memory.Races.VClock}

{docstring FVM.Memory.Races.VClock.sees}

{docstring FVM.Memory.Races.HbThr}

{docstring FVM.Memory.Races.HbThr.acquire}

{docstring FVM.Memory.Races.HbThr.fence}

{docstring FVM.Memory.Races.HbThr.release}

{docstring FVM.Memory.Races.HbCfg}

{docstring FVM.Memory.Races.HbRec}

{docstring FVM.Memory.Races.HbRec.hb}

{docstring FVM.Memory.Races.HbRun}

{docstring FVM.Memory.Races.HbRun.access}

{docstring FVM.Memory.Races.HbRun.dropClock}

{docstring FVM.Memory.Races.HbRun.leaveClock}

{docstring FVM.Memory.Races.HbRun.step}

{docstring FVM.Memory.Races.hbAccs}

{docstring FVM.Memory.Races.HbRec.races}

{docstring FVM.Memory.Races.hbPairs}

## `FVM.Libraries.Memory.Races.Clock`
%%%
tag := "races-memoryracesclock"
%%%

The laws of the pass: what setting a count and a join do to each thread's count, for proofs that
compare two clocks thread by thread, and which records the races can do without, for proofs that
compare two lists of accesses ({ref "races-what-it-guarantees"}[What it guarantees]).

- Theorems: {name}`FVM.Memory.Races.VClock.get_set`,
  {name}`FVM.Memory.Races.VClock.le_get_join_left`,
  {name}`FVM.Memory.Races.VClock.le_get_join_right`, {name}`FVM.Memory.Races.VClock.join_nil`,
  {name}`FVM.Memory.Races.hbAccs_pairwise`, {name}`FVM.Memory.Races.hbPairs_filter`.

The join's laws are inequalities: a clock may name a thread twice,
{name}`FVM.Memory.Races.VClock.get` reads the first entry, and the join takes the greater of every
entry. The pass's own clocks name each thread once.

Tests: `FVM.Tests.Memory.Races.Clock`, an instance of each law; a clock that names a thread twice,
whose join exceeds the greater of the two counts; threads compared by a `==` that is not lawful,
under which setting a count does not set it; and three records, a write, a fence and a read: the
fence dropped, an instance of {name FVM.Memory.Races.hbPairs_filter}`hbPairs_filter`; the fence
first, out of position order, where dropping it adds a race; the write dropped, which loses one; and
the positions of a small run's accesses, with an instance of
{name FVM.Memory.Races.hbAccs_pairwise}`hbAccs_pairwise`.

{docstring FVM.Memory.Races.VClock.get_set}

{docstring FVM.Memory.Races.VClock.le_get_join_left}

{docstring FVM.Memory.Races.VClock.le_get_join_right}

{docstring FVM.Memory.Races.hbAccs_pairwise}

{docstring FVM.Memory.Races.hbPairs_filter}
