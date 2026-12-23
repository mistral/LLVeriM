import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Model
import FVM.Libraries.Concurrency.Pool
import FVM.Libraries.Concurrency.Graph.NoLeave

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Graphs and models" =>
%%%
tag := "graphs-and-models"
%%%

Threads that share a memory can produce outcomes that no single order of their steps explains,
since processors and compilers reorder and buffer memory accesses. A graph model says which of
these outcomes are allowed. The models that allow some are known as _weak memory models_; the one
that allows none is _sequential consistency_ (SC), the classical model of the literature on
multiprocessors, defined in 1979. Such an outcome cannot be read off the order in which a run's
events occur, since the order in which the writes to a location take effect need not follow it.

Two threads that run together give the smallest case; the next chapter, {ref "pool-layer"}[The
pool], gives such runs a meaning. Thread `A` writes `x := 1`, then `y := 1`; thread `B` writes
`y := 2`, then `x := 2`. The outcome `x = 1`, `y = 2` puts `y := 1` before `y := 2` and `x := 2`
before `x := 1`: with each thread's own order, a cycle that no order of the run's events follows.
Some weak models allow it, and SC rejects it; the section
{ref "graphs-and-models-sequential-consistency"}[Sequential consistency] returns to it.

This chapter covers two of the {ref "concurrency-libraries"}[Concurrency libraries].
`Concurrency.Graph` records such orders in an _execution graph_: each thread's events in order, with
relations between events of different threads. It also says what a model is: a predicate that
judges a graph alone, with no scheduler and no memory to run. `Concurrency.Model` writes models in a
relational language, gives SC and a variant of it, and states what a programming language that
judges its runs by a model asks of the model. Since a graph is judged and not run, the two build
on the core only up to its {ref "trace-layer"}[trace layer], whose partial streams give the threads
of a graph that never ends ({ref "graphs-and-models-infinite-graphs"}[Infinite graphs]).

A language whose runs a model judges checks each run either as it goes, one event at a time, or
once, when it is whole. Either way, the model must not stop a run at an access that the program
could make: a graph that the model accepts must stay accepted when a thread that nothing joins makes
one of the next steps that the section {ref "graphs-and-models-extension-by-a-sink"}[Extension
by a sink] lists, such as a write, a read or an update that takes the last write to its
location, a fence or an observable event. And one thread alone must behave as a sequential
memory, as the language's sequential programs expect.
Checked as it goes, a run also needs the graphs reached step by step to be exactly those the model
accepts.

The chapter has three parts:

- *Graphs*: events, the relations between them, and program order across threads.
- *Models*: what a model is, the graphs reached one event at a time, the relational language that
  models are written in, the classifiers through which models read modes, models checked partly
  on the whole run, the initial state, graphs that never end, SC, and the order that a run puts on
  events that order nothing, which every model of the libraries reads beside program order.
- *Extending a consistent graph*: a next step that keeps a run consistent, one thread alone, and
  accesses wider than a location, in the part checked at each step and in a model's order.

The weak models of a programming language's atomic accesses and of an instruction set are built on
these two libraries, in the library {ref "graph-models"}[Weak memory models].

*Running examples.* One example runs through the chapter, the _flag program_. Thread `0` writes `0`
to a data cell `x` and to a flag `y`, then spawns threads `1` and `2`. Thread `1` writes `x := 1`,
then sets the flag, `y := 1`. Thread `2` reads `y`, then `x`. The question is whether thread `2` can
see the flag set and the old data: `y = 1`, then `x = 0`. A second program, the _crossed reads_,
has a structure that the flag program lacks, a cycle of program order and reads-from, and recurs
in graph models, the construction, split models and SC: two threads each read a location, then
write the location that the other reads, each read taking its value from the other's write. The
pool's chapter returns to it ({ref "pool-layer-models-of-runs"}[Models of runs]).

```lean -show
namespace GraphsChapter
```

```lean
open FVM.Concurrency

variable {Md X V O : Type}
```

# Graphs
%%%
tag := "graphs-and-models-graphs"
%%%

A graph records what each thread did and which write each read saw. It does not record when.

## Events and graphs
%%%
tag := "graphs-and-models-events-and-graphs"
%%%

A graph's four type parameters are the programming language's: the access modes `Md` (relaxed or
release, say), the locations `X`, the values `V`, and the payloads `O` of _observable events_,
events with no memory effect that the outside world sees, such as an output. A graph
({name}`FVM.Concurrency.Graph`) has three fields:

- `thr`: each thread's _event labels_, in the thread's order. An event label
  ({name}`FVM.Concurrency.Lab`) says what an event does: a read, a write, an _update_ (one event
  that reads a value and writes another, as a successful atomic exchange or increment does), a
  fence, an observable event, or a thread or barrier operation. The fence label also carries the
  events of an instruction set that access no memory, such as a cache maintenance operation, and
  its mode says which ({ref "graphs-and-models-events-of-an-instruction-set"}[Events of an
  instruction set]).
- `rf`: _reads-from_, a partial function from a read to the write it takes its value from, its
  _source write_. A read with none (`rf r = none`) is a _sourceless read_.
- `co`: the _coherence order_: for each location, a strict total order of the writes to it, the
  order in which they take effect.

An event is named by its thread and its index in that thread, written `⟨t, i⟩`. Well-formedness
({name}`FVM.Concurrency.Graph.Wf`) asks that a read reads from a write to its location, and that the
coherence order order the writes to each location totally. That a read returns the value of its
source write is checked separately.

Reads-from is partial so that a model, not the graph, decides what a sourceless read returns
({ref "graphs-and-models-the-initial-state"}[The initial state]); a total one would need a write to
each location before any read.

A read is _from-reads_ before every write that overwrites the value it read: the writes after its
source write in the coherence order, or, for a sourceless read, every write to its location.
Reads-from, the coherence order and from-reads are the _communication_ edges.

The flag program's outcome is this graph:

- thread `0`: write `x` `0`, write `y` `0`, spawn `1`, spawn `2`;
- thread `1`: write `x` `1`, write `y` `1`;
- thread `2`: read `y` `1`, read `x` `0`;
- reads-from: `⟨2, 0⟩` reads from `⟨1, 1⟩`, and `⟨2, 1⟩` from `⟨0, 0⟩`;
- coherence order: `⟨0, 0⟩` before `⟨1, 0⟩` at `x`, and `⟨0, 1⟩` before `⟨1, 1⟩` at `y`.

Notice that the read of `x`, `⟨2, 1⟩`, is from-reads before `⟨1, 0⟩`: it read `0`, which `x := 1`
overwrites. Nothing says when the read happened.

## Program order across threads
%%%
tag := "graphs-and-models-program-order-across-threads"
%%%

A thread starts after its creation, and a join waits for its thread to end. A barrier holds its
members in phases: each member arrives at a phase, and none leaves it before the phase completes, by
default once every member has arrived. A member may also drop out for good: a drop counts as its
arrival from the phase it drops in on, or from the next one if the member arrived at that phase
without waiting, except at a phase whose count an arrival names, which only arrivals meet; the
drop's label carries the phase it is logged at. A synchronising drop is an arrival at the first
phase it counts in, and precedes that phase's leaves, as a synchronising arrival does, while an
unsynchronised drop only counts ({ref "pool-layer-the-barrier-object"}[The barrier object]); an
arrival has the same two kinds, as this section says further on. A leave's label says which drops
precede it, `leave b n d`: `d` is `some k` when the phases `k` to `n - 1` had named counts, and
phase `k - 1`, if any, and `n` did not, the drops logged from `k` on counting first at `n`, and
`none` when an arrival named `n`'s count, so that no drop precedes it.

So that every model sees these orders without a rule of its own, they are part of _program order_
({name}`FVM.Concurrency.Graph.po`), the transitive closure of these edges:

- within a thread, from each event to every later one;
- from a synchronising `spawn u` to every event of `u`;
- from every event of `u` to a `join u`, whatever spawned `u`;
- from a synchronising `spawn u` to a `join u`;
- for a failed join of `u`, the two edges given after this list;
- at a phase `n` of a barrier, from every synchronising arrival at it to every leave of it, and from
  a synchronising drop logged at `n` to every leave of a phase `m` with `d = some k` and `k ≤ n ≤
  m`.

The graph of a pool run labels a rendezvous's meeting as a barrier's phase, so a meeting orders its
synchronising arrivals before its leaves through these edges
({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]).

The spawn-join edge covers a thread `u` with no event: without it, a write before `spawn u` and a
read after `join u` in another thread would be unordered.

A join _fails_ when its thread was not created yet (`early u`) or was joined or detached already
(`rejoin u`; a detach is described below); the pool gives no label to a join that failed for
another reason, such as another join of its thread waiting
({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]). A language may
log a failed join as an event, as the pool does
({ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds]), so a graph can hold one. The
graph records no time, so edges place the failure: `early u` precedes a synchronising `spawn u`,
and `join u` precedes `rejoin u`. A detach places nothing in program order, and neither
does an unordered spawn (below), so a join that fails after a detach, or before an unordered spawn,
has no program-order edge of its own: in program order it is ordered only as every event of its
thread is (below); the run's order on it is a causal edge
({ref "graphs-and-models-the-causal-order"}[The causal order]).

Not every spawn or arrival orders memory, and no detach does. A thread may start another that runs
beside it, such as a memory copy carried out in the background, with nothing making its earlier
writes visible to the new thread: an unordered spawn
({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]). An edge from that spawn would
let a model conclude an order the language does not give: a write before the spawn would be seen by
the new thread, and a race between them would go unreported. Likewise, a member may arrive at a
phase only to count, so that the phase completes, with nothing it wrote passed to the members that
leave; and a thread may detach another ({ref "pool-layer-waits"}[Waits]), giving up the right to
join it, which synchronises nothing.

So a spawn and an arrival carry a kind, as a drop does ({name}`FVM.Concurrency.DropKind`): `sync`,
the default, has the edges listed above, and `unsync` has none of its own. A detach is a label of
its own, `detach u`, with no program-order edge of its own either. An unordered spawn, an arrival or
a drop of kind `unsync`, and a detach are still ordered as every event of their thread is: within
the thread, after the thread's synchronising spawn, and before a join of the thread. A join of a
thread started by an unordered spawn therefore still waits for that thread's events, since that edge
belongs to the join. A run still orders such events against others, an unordered spawn before the
events of the thread it starts, say; those orders give no visibility, and the graph records them
apart from program order ({ref "graphs-and-models-the-causal-order"}[The causal order]).

Each of these edges is read off the names and labels of its two events alone
({name}`FVM.Concurrency.Lab.poEdge`). That one description defines the edges of a finite graph
({name}`FVM.Concurrency.Graph.poStep`), of a possibly infinite one
({ref "graphs-and-models-infinite-graphs"}[Infinite graphs]) and of program order in the models'
language ({ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational
language]), so the three agree by definition.

A graph's thread operations are well formed ({name}`FVM.Concurrency.Graph.SyncWf`) when each thread
but `0` that has an event is spawned, by a spawn of either kind, and thread `0` never is; a joined
thread was spawned; threads are spawned and joined at most once; and program order has no cycle.
Nothing is asked of detaches, as nothing of failed joins.

Of a barrier's phases nothing is asked but that acyclicity, which still rejects a thread that leaves
a phase before its own synchronising arrival at it. A pool's runs have threads that arrive and
leave a phase in other ways than once each, in order: a thread that signals a phase without waiting
may arrive at it several times, each arrival counting; a thread that waits for a phase without
arriving leaves a phase it never arrived at; and a thread may wait for one phase twice and leave it
twice. A label does not say whether its arrival waits, so no condition that a thread arrive at a
phase once, or leave it once and only after arriving, holds of every run.

Only the survival of these conditions in closed prefixes, the parts of a graph that keep with each
event its program-order and reads-from predecessors
({ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
construction]), is proved ({name}`FVM.Concurrency.Graph.SyncWf.restrict`), and for a prefix that
keeps the unordered spawn of every thread it keeps an event or a join of: no edge leads from such a
spawn to its thread, so closure alone does not keep it. No other theorem of the two libraries
assumes them, so well-formedness, which most of them ask for, leaves them out. A model that needs
them assumes them.

The same flag graph is a Lean value whose program-order edges, before their transitive closure, can
be computed. A label takes its mode, then its location and value: `.wr () 0 0` writes `0` to `x`,
with `x` as `0` and `y` as `1`. The modes are `Unit` and the payloads `Empty`, since the program
has neither modes nor observable events:

```lean
/-- The flag program's outcome. -/
def flag : Graph Unit Nat Nat Empty where
  thr := [[.wr () 0 0, .wr () 1 0, .spawn 1, .spawn 2],
    [.wr () 0 1, .wr () 1 1],
    [.rd () 1 1, .rd () 0 0]]
  rf r := if r = ⟨2, 0⟩ then some ⟨1, 1⟩ else if r = ⟨2, 1⟩ then some ⟨0, 0⟩ else none
  co a b := (a = ⟨0, 0⟩ ∧ b = ⟨1, 0⟩) ∨ (a = ⟨0, 1⟩ ∧ b = ⟨1, 1⟩)

example : flag.poStep ⟨0, 3⟩ ⟨2, 0⟩ := by decide

example : ¬ flag.poStep ⟨1, 1⟩ ⟨2, 0⟩ := by decide
```

Notice that `spawn 2` precedes thread `2`'s first read, while no program-order edge joins the flag
write to the read of the flag, and none leaves thread `1`: program order leaves them to reads-from.

# Models
%%%
tag := "graphs-and-models-models"
%%%

This part asks when a model can be checked one event at a time, and what it reads. It ends with
sequential consistency, the model that `Concurrency.Model` gives, with a variant in
{ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location], and with
the causal order, which a model reads apart from program order.

## Graph models
%%%
tag := "graphs-and-models-graph-models"
%%%

A _graph model_ ({name}`FVM.Concurrency.GraphModel`) has two fields:

- `cons`: the graphs it accepts, which are _consistent_;
- `hb`: its _happens-before_ on each graph, the order the model puts between events.

_Binding_ a programming language to a graph model judges its runs by the model: the language
supplies the events its steps log, with their modes, and the source write each read takes.
Neither library defines a binding: `Concurrency.Model` states what a binding asks of a model, and
the library {ref "pool-graph"}[The graph of a pool run] reads the graphs that a binding judges off
the runs of the pool's threads. A run is judged in one of two ways:

- _Judged in order_: each step's events are appended to the graph, which is checked at each step,
  so a run that the model rejects stops at the step that goes wrong. The graphs that pass the check
  at every step must then be exactly the consistent graphs
  ({ref "graphs-and-models-split-models-and-truncation-exactness"}[Split models and
  truncation-exactness]).
- _Judged on whole runs_: only the graph of a whole run is checked. A model that accepts a graph
  that no step-by-step construction reaches, such as the crossed reads, can only be judged so.

A _bundle_ gathers what one way of judging asks of a model
({ref "graphs-and-models-how-the-parts-fit"}[How the parts fit]).

Happens-before is part of the model because each model orders events its own way, and a binding
may measure its races with it. Which accesses race, and what a race does, is the binding's race
rule ({ref "bindings-what-a-race-does"}[What a race does]). Under one rule, two conflicting
accesses race when they are not both atomic and happens-before leaves them unordered, and a race
is undefined behaviour; other rules read more of the modes, such as their apartness
({ref "graphs-and-models-access-modes"}[Access modes]) or bookkeeping accesses
({ref "graphs-and-models-accesses-outside-coherence"}[Accesses outside coherence]). Neither library
defines a race. For a language judged in order, which must decide at each access whether a
conflicting access happens before it, the library {ref "races"}[Races along a run] computes a
happens-before of its own, one event at a time; no theorem relates it to a model's.

The word "model" has two more senses in the manual: a model of runs, which judges runs
({ref "pool-layer-models-of-runs"}[Models of runs]), and the memory layer's memory model, which
describes a memory by the requests its handler answers ({ref "memory-layer-memory-models"}[Memory
models]).

## Closed prefixes and the construction
%%%
tag := "graphs-and-models-closed-prefixes-and-the-construction"
%%%

A run produces its graph one event at a time. A model checked as the run goes must reach this way
exactly its consistent graphs: no inconsistent one, and none lost.

*Closed prefixes.* A _closed prefix_ of a graph keeps an initial segment of each thread and, with
every event it keeps, that event's program-order and reads-from predecessors
({name}`FVM.Concurrency.Graph.PorfClosed`):

- a read's source write;
- the synchronising spawn of each thread it keeps an event of;
- the synchronising spawn and the events of each thread it keeps a join of;
- every `early u` before a kept synchronising `spawn u`, and the `join u` before a kept `rejoin u`;
- the synchronising arrivals and drops that precede each leave it keeps.

A model is _prefix-closed_ when every closed prefix of a well-formed consistent graph is
consistent. It is _porf-acyclic_ when no well-formed consistent graph has a cycle of program order,
reads-from and the causal edges ({ref "graphs-and-models-the-causal-order"}[The causal order]), the
orders every run puts on events; in particular none of program order and reads-from, the part the
construction reads. The causal edges are included so that the events of a consistent graph can be
listed in an order that every run respects, which a run re-ordered along its graph needs.

*The construction.* A graph is _built_ ({name}`FVM.Concurrency.Built`) when it is reached from a
graph with no event by adding events one at a time, each at the end of its thread, with
well-formedness and consistency checked on every graph on the way. No event already present may
follow the new one in program order or reads-from: a read comes after its source write, a thread's
events after its synchronising spawn (an unordered spawn has no edge to them, so they may come
first). The coherence order is not followed: a write added later may come first in it, since the
order in which a run produces writes need not be the order in which they take effect.
The _construction theorem_ says that the two properties suffice:

```lean
example (m : GraphModel Md X V O) [m.PrefixClosed] [m.PorfAcyclic] (G : Graph Md X V O) :
    Built m G ↔ G.Wf ∧ m.cons G :=
  built_iff G
```

From left to right is immediate: every graph on the way was checked. From right to left,
porf-acyclicity leaves the graph no cycle of program order and reads-from, so some event has nothing
after it in them. Removing it leaves a closed prefix, consistent by prefix-closure
({name}`FVM.Concurrency.drop_maximal`), and induction builds that prefix. Porf-acyclicity cannot be
dropped: a built graph never has such a cycle, whatever the model. Since any such event can be
removed, every order of the events that extends program order and reads-from builds the graph.

The flag program's outcome is well formed and has no cycle of program order and reads-from, so
every prefix-closed model that accepts it builds it, in this order: thread `0`'s four events, thread
`1`'s two writes, then thread `2`'s two reads, each after its source write.

The crossed reads have no such order: each read's source write follows the other thread's read, a
cycle. Notice that no model builds this graph, whether or not it accepts it.

## Models in a relational language
%%%
tag := "graphs-and-models-models-in-a-relational-language"
%%%

Proving prefix-closure model by model would repeat one argument. Models are written in a small
_relational language_ instead, and the argument is made once, for the relational language.

*Expressions* ({name}`FVM.Concurrency.RE`) denote relations on a graph's events:

- _static relations_, any Boolean function of two events' names and event labels: the order within a
  thread, program order's edges before their closure, same location, a filter on event labels or on
  modes;
- the _dynamic_ relations: reads-from, the coherence order, and from-reads;
- union, intersection, sequence, transitive closure and inverse.

Further operators and relations are derived from these. The identity on events is a static
relation, and the _reflexive closure_ `r?` of an expression `r` is its union with the identity, a
step of `r` or none ({name}`FVM.Concurrency.RE.opt`). The _extended coherence order_ `eco`
({name}`FVM.Concurrency.RE.eco`) is the transitive closure of the communication edges: one or more
steps of reads-from, the coherence order and from-reads.

*A model* ({name}`FVM.Concurrency.Cat`, named after cat, a language for such models of which the
relational language is a fragment) is a list of axioms, each `acyclic r`, `irrefl r` or
`empty r` for an expression `r`, with a happens-before expression and a list of flags. Its
graph model takes one more argument, `src`, the rule for sourceless reads: forbidden, or any value
({ref "graphs-and-models-the-initial-state"}[The initial state]). A graph is consistent when values
follow reads-from, the rule holds, and every axiom holds. On a finite, well-formed graph this is
decided by evaluation, each expression's relation computed on the graph's events and
checked closed; a check that fails leaves the answer open rather than wrong
({ref "graphs-and-models-fvmconcurrencymodelcheck"}[`Model.Check`]).

Two kinds of axiom recur. A _main axiom_ asks for one order of all the events, whatever their
locations, that agrees with the edges it lists: SC's is `acyclic (po ∪ rf ∪ co ∪ fr)`
({ref "graphs-and-models-sequential-consistency"}[Sequential consistency]). A _coherence axiom_
constrains the accesses to each location through the communication edges between them:
`irrefl (hb ; eco?)`, say, forbids an event to happen before an event that precedes it through
communication edges. SC's one coherence axiom is update atomicity, which the section Sequential
consistency states; its main axiom orders the accesses to each location too.

*Every model of the relational language is prefix-closed*, with no proof per model:

```lean
example (src : Sourceless) (c : Cat Md X V O) : (c.toModel src).PrefixClosed :=
  Cat.prefixClosed src c
```

The proof takes three steps:

- each static or dynamic relation of a closed prefix is contained in the graph's;
- every operator is monotone, so every expression's relation on the prefix is contained in its
  relation on the graph;
- each axiom form survives shrinking its relation, which has then no more cycles, reflexive pairs or
  edges.

A static relation reads only names and labels, so it is the same on a prefix's events as on the
graph, and may use difference and complement. A difference of dynamic relations may not: immediate
coherence, coherence minus its two-step paths, relates the first and the last of three writes on a
prefix that drops the middle one, but not on the graph.

*Flags.* A model may also carry _flags_: checks that report instead of rejecting. A flag is a name
and a check of an axiom's form, which consistency does not read. A graph that fails the check
_raises_ the flag ({name}`FVM.Concurrency.Cat.Raises`), and a binding decides what that means for
the run, undefined behaviour say. A test gives SC a flag whose check is `empty r`, with `r` the
from-reads of sourceless reads: a sourceless read and a write to its location raise it, and the
graph stays consistent under the rule any value. Since a check has an axiom's form, a flag raised
on a prefix stays raised on the graph: no later event discharges it.

## Access modes
%%%
tag := "graphs-and-models-access-modes"
%%%

Each programming language has its own mode type, so a model reads a mode only through classifiers,
and is defined once for every mode type. The classifiers are a type class,
{name}`FVM.Concurrency.ModeClass`:

- whether an access is atomic, whether it releases (on a write or a fence), acquires (on a read or a
  fence), and is sequentially consistent;
- whether two modes are _apart_: their accesses do not act atomically together even when both are
  atomic, as two accesses of different extents (the memory an access covers) to overlapping
  memory. A model that synchronises only through _synchronising reads-from_
  ({name}`FVM.Concurrency.RE.rfS`), the reads-from edges from a write whose mode is not apart from
  the read's, lets no read synchronise with the write it reads from when that write's mode is apart
  from its own;
- whether an access is _untorn_: when it covers several locations and races, it acts as one access
  rather than as one per location, by default exactly when it is atomic
  ({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location]);
- for models that order accesses as an instruction set's model does, four more, with defaults
  that other models never read ({ref "graph-models"}[Weak memory models]).

Apartness need not be symmetric for a model to read it, so the type class does not ask it. A rule
symmetric in two accesses, such as a binding's rule of which pairs of accesses race, can ask it of
the mode type through a law of its own, the type class {name}`FVM.Concurrency.ModeClass.ApartSymm`,
which every mode type with no apart modes meets.

Without the law, the order in which a rule passes two modes matters. When they are the modes of a
write and of an access that reads from it, the libraries pass the write's mode first, as
synchronising reads-from does, and so do the joint sources of an access wider than a location
({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location]). So
the reads-from edge from a joint source is synchronising reads-from, whatever the mode type.

Three more groups of classifiers serve languages that need more than these. The four ordering
classifiers say how fences, dependencies and split read-modify-writes order a thread's accesses;
these say what an event is and which accesses act together: an instruction set's events beyond
the accesses that its instructions name
({ref "graphs-and-models-events-of-an-instruction-set"}[Events of an instruction set]); accesses
that take part in no coherence order, and the accesses that a language adds to encode an order of
its model ({ref "graphs-and-models-accesses-outside-coherence"}[Accesses outside coherence]); and a
GPU's scopes and methods of access ({ref "graphs-and-models-scopes-places-and-proxies"}[Scopes,
places and proxies]). Each classifier has a default under which a language classifies as if it
lacked it. A language sets only those it has, and a model that reads none of them judges every graph
as it would without them.

A language may map its modes onto another mode type, to use a model written for that type. The
model on the relabelled graph is the model's _pull-back_, which applies the map before each mode
filter ({name}`FVM.Concurrency.Cat.cons_mapMd`). The pull-back is the model itself when the map
keeps the classifiers its filters read; which classifiers those are depends on the model's
expressions, so this is proved model by model, in the library
{ref "graph-models"}[Weak memory models].

Whether apartness stops synchronisation is each model's choice. RC11 ("repaired C11", a model of the
atomic accesses of C and C++ from the literature, which differs from C++20's in places;
{ref "graph-models-known-wrong-answers"}[Known wrong answers of this release]), in the library Weak
memory models, synchronises through synchronising reads-from
({ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]). SC reads no mode, apartness
included: its happens-before contains every reads-from edge, so under SC a read is ordered after its
source write whatever their modes.

## Events of an instruction set
%%%
tag := "graphs-and-models-events-of-an-instruction-set"
%%%

An instruction set's run does more than the reads and writes that its instructions name. The machine
fetches each instruction, and may read the translation tables to translate an address: accesses that
a model must tell from the program's reads. Other events access no memory: cache maintenance,
maintenance of the TLB (the translation lookaside buffer, a cache of address translations), an
exception's entry and return. And the fences order finer classes than reads and writes: writes
before later instruction fetches, writes before later translation-table walks, device inputs and
outputs.

*Event kinds.* What an event is to the instruction set is a classifier of its mode, its _event
kind_ ({name}`FVM.Concurrency.EventKind`): the mode already carries what the language says about
each event, so the labels need no new case. The kinds sort events into three families, and an
instruction set may number kinds of its own:

- an _explicit access_ is a read or a write that the instruction names, to memory or to a device,
  each with a kind of its own; a fence that the instruction names has the kind of an explicit
  access to memory, which is also the _default kind_, every mode's unless the language sets it;
- an _implicit access_ is a read or a write that the machine makes on the instruction's behalf: an
  instruction fetch, or an access of a translation-table walk;
- a _system event_ accesses no memory: a cache or TLB maintenance operation, an exception's entry
  or return, an event of the interrupt controller.

*Why a system event is a fence label.* A system event accesses no memory and orders events through
its mode, as a fence does. So it is a fence label whose mode has a kind other than explicit
({name}`FVM.Concurrency.Lab.isSystem`): a language logs it as it logs a fence
({ref "pool-graph-the-logging-memory"}[The logging memory]), and a model that reads fences through
their modes sees in it only what its mode says. A label of its own would add a case to every
function that matches on labels; its one gain, a location, would serve only relations that the
graphs do not record, such as an order of maintenance operations among the writes. The address that
a maintenance operation covers can go in its mode, for a static relation to read; the libraries
define none.

*Fence classes.* A fence's mode says which classes of events it orders before it with which after
it: reads and writes, and finer classes read off the kinds, such as fetches and maintenance
operations. This is one of the four ordering classifiers
({ref "graphs-and-models-access-modes"}[Access modes]), {name}`FVM.Concurrency.ModeClass.orders`;
by default it orders only reads and writes, as the fence's release, acquire and sequential
consistency say.

A read is counted in the class of reads in one of two ways: by direction, every read, a fetch
included; by kind, only an explicit access to memory, so that a fetch is in the class of fetches
alone. Writes are counted alike. Counted by kind, the classes are disjoint, but for an explicit
update, which reads and writes and so is in two. Each count gives a fence order, by direction
({name}`FVM.Concurrency.RE.fenced`) or by kind ({name}`FVM.Concurrency.RE.fencedOfKind`): an event
of a class `k` before a fence, and an event of a class `k'` after it, when the fence's mode orders
`k` before `k'`.

*Example: self-modifying code.* The example shows why fences need finer classes, and why a fetch is
counted by kind. A thread writes `x := 1`, the bytes of an instruction, runs a fence, then fetches
`x` and reads the old `0`. A toy model has one axiom, over the fence order by kind from writes to
fetches: a fetch ordered after a write does not read a value that the write overwrites. It forbids
the outcome with a fence that orders writes before fetches, and allows it with a fence of reads and
writes only, or with none (`FVM.Tests.Concurrency.Model.Kinds`, `smc_fetchFence`, `smc_rwFence`,
`smc_noFence`).

Notice the count. With a fence that orders writes before reads, the same axiom stated for writes
before reads forbids the old value when the fence order counts by direction, the fetch being then a
read, and allows it by kind (`fenced_fetch`, `fencedOfKind_fetch`). The second verdict is the one
the fence means: a fetch is not one of the program's reads, and a fence that orders writes before
reads does not order a write before a later fetch.

Counting by kind is what a graph with implicit accesses needs, and it changes nothing on a graph
whose accesses and fences all have the default kind ({name}`FVM.Concurrency.Graph.AllExplicit`):
there the two counts agree, and so do the fence orders between reads and writes
({name}`FVM.Concurrency.RE.den_fencedOfKind`); every graph of a language that leaves the kind at
its default is one. A device access is explicit but not of the default kind: by direction it is a
read or a write, by kind a device input or output, so on a graph with one the counts differ. The
model of the RISC-V instruction set in the library Weak memory models, RVWMO (RISC-V Weak Memory
Ordering), is a model of explicit accesses to memory only, and counts by direction
({ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an ordering model]).

*Context synchronisation.* An event is _context-synchronising_ when the instructions after it in
its thread are fetched and translated anew, in the context that its effects leave, as after an
instruction barrier. A classifier of the mode, false by default, says so.

*Instructions.* An event may also name its instruction, by an identifier unique in its thread, so
that a model tells the events of one instruction from those of another, and may leave them
unordered: an instruction's fetch and its data access, or the bytes of a misaligned access, which
the graph records as one event each. Being of one instruction is read off two events' threads and
labels, a static relation, so a model may use its complement too
({ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language]). The
identifier is not the access group, which says which events a check or a model treats as one access
({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location]).

## Accesses outside coherence
%%%
tag := "graphs-and-models-accesses-outside-coherence"
%%%

Some languages have atomic accesses that take part in no coherence order: two such reads of one
location, in one thread, may see two writes in either order, and the language promises only that a
read sees a write that happens-before allows. A model's coherence axioms
({ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language]) would
forbid one of the two orders: a later read could not see a write older than one that an earlier read
saw. The section ends with the converse case: accesses that take part in coherence but that the
program does not make.

*Coherence, filtered.* A mode is _coherent_ when its accesses take part in coherence; the classifier
holds of every mode by default. A model keeps the others out by filtering its coherence axioms:
reads-from, the coherence order and from-reads count there only between coherent events
({name}`FVM.Concurrency.RE.coherentOn`). Happens-before is not filtered, so an access outside
coherence synchronises as its mode says. The graph keeps its coherence order, total over the writes
to each location, so neither well-formedness nor a model that does not filter, such as SC, needs a
change. No filtered edge starts or ends at an access outside coherence. Yet a coherent read whose
source write is outside coherence keeps its filtered from-reads edges, to the coherent writes after
that source in the coherence order: the source's place in that order still counts.

*What a read may see.* Filtering alone lets a read outside coherence see too much. Two axioms over
the model's happens-before keep what such languages promise of a read that has a source write
({name}`FVM.Concurrency.Cat.visibilityAxioms`):

- a read does not read from a write that it happens before;
- a read does not read from a write hidden from it: one that happens before another write to the
  read's location, which happens before the read.

Each is needed. Without the first, a read could see a later write of its own thread; without the
second, a thread that writes `x := 1`, then `x := 2`, could read `1` outside coherence, since the
filter drops the from-reads edge that forbade it. Filtered without the visibility axioms, a toy
model allows both (`FVM.Tests.Concurrency.Model.Coherent`, `future_filterOnly`,
`hidden_filterOnly`).

*Example: two reads outside coherence.* The example shows the filter at work. Thread `1` writes
`x := 1`; thread `2` reads `x` twice, outside coherence, and sees `1`, then the initial `0`. A toy
model takes program order as happens-before, and its coherence axiom is `irrefl (hb ; eco?)`.
Unfiltered, it forbids the outcome: the second read is from-reads before `x := 1`, which the first
read reads from. Filtered, with the visibility axioms, it allows it; with every mode coherent, it
forbids it again (`corr_filtered`, `corr_plain`, `corr_default`).

*Why happens-before.* The second axiom could be stated with from-reads instead: no read outside
coherence is from-reads before a write that happens before it. That form forbids too much. Take a
thread that writes `x := 2`, then reads, outside coherence, a write `x := 1` of another thread that
the coherence order puts before `x := 2`. The read is from-reads before `x := 2`, which happens
before the read in program order, so the from-reads form forbids the outcome. But `x := 1` does not
happen before `x := 2`, so nothing hides it from the read, and the language lets the read see it
(`coWR_filtered`, `coWR_fromReads`).

With every mode coherent, as in every language that leaves the classifier at its default, the
filtered relations are the unfiltered ones on a well-formed graph
({name}`FVM.Concurrency.RE.den_ecoCoherent`). On a well-formed graph, a coherence axiom
`irrefl (hb ; eco?)`, as the toy model's, implies the visibility axioms. So a model with that
axiom, filtered and given the visibility axioms, judges every well-formed graph whose modes are all
coherent as the unfiltered model does.

*Bookkeeping accesses.* The section's other classifier marks accesses that coherence carries but
that the program does not make. A language may encode an order of its model as the coherence order
of a location that the program cannot name: with each sequentially consistent fence, say, it logs a
write to one reserved location, an event of its own beside the fence. The language marks such
writes as _bookkeeping accesses_, so that a race rule and a model's relations about the program's
accesses can leave them out ({name}`FVM.Concurrency.RE.programEvents`).

## Scopes, places and proxies
%%%
tag := "graphs-and-models-scopes-places-and-proxies"
%%%

A GPU runs its threads in nested thread groups. Two of its atomic accesses act together,
synchronising and not counted as a race, only when each one reaches the other's thread, and only
through one method of access. A model must keep other pairs from synchronising, without a change to
the models that other languages share.

*Places and scopes.* A thread's _place_ is its coordinates in the nested groups, outermost first.
An access's _scope_ is a number `s`: it includes the threads whose places agree with its own
thread's on their first `s` coordinates. Scope `0` includes every thread; with places of two
coordinates, an outer group and an inner group within it, scope `1` includes the threads of the same
outer group, and scope `2` those of the same inner group. Two modes are in each other's scope when
each one's scope includes the other's place: each access must reach the other, so the relation is
symmetric.

The scope, the issuing thread's place and the _proxy_ are classifiers of the mode. A proxy is a
method of access, by number: a GPU may reach one location as plain memory or through a texture
cache, say. The defaults, scope `0`, the empty place and proxy `0`, put every pair of accesses in
each other's scope, through one proxy.

*Folded into apartness.* A language with scopes obeys a law,
{name}`FVM.Concurrency.ModeClass.ScopedApart`: two modes out of each other's scope, or through
different proxies, are apart. A model that synchronises through synchronising reads-from, as RC11
does, already reads apartness ({ref "graphs-and-models-access-modes"}[Access modes]): under it, a
read does not synchronise with the write it reads from when that write's mode is apart from its own.
Every such model therefore lets no reads-from edge across scopes or proxies synchronise, with no
change to the model, though a release sequence, which says through which later writes a releasing
write still synchronises, or a fence that stands in for a release or an acquire, may still carry
synchronisation across them: RC11 and coherence-only check apartness only at each reads-from step of
synchronisation ({ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]). A binding
may count two apart accesses to one location as racing. A model that reads no mode, such as
SC, ignores scopes and proxies: they change none of its
verdicts, and it synchronises across them. A relation of scopes of its own would have to be read by
each model that a scoped language uses, each rewritten for it.

The wrapper {name}`FVM.Concurrency.Scoped` builds a mode type with the law from a language's own
modes: a base mode with a scope, a place and a proxy, classified as its base mode but for these
three, and apart from another when their base modes are, when they are out of each other's scope, or
when their proxies differ. A language whose own modes carry scopes proves the law instead.

*Why the place is in the mode.* A model could read a thread's place off its number, through a
geometry: a function from thread numbers to places. But when a program chooses its group sizes at
run time and spawns its threads flat, numbered one after another, no geometry fixed with the model
tells whether two threads share a group. So the language stamps each access's mode with its thread's
place. Where every mode of a graph carries its thread's place under some geometry, being in scope
read off the modes is being in scope read off the thread numbers through that geometry
({name}`FVM.Concurrency.RE.den_inScope_of_placesAgree`).

*Proxies.* Under the law, accesses through different proxies are apart, so reads-from between them
is not synchronising reads-from; a fence orders across proxies instead. Its mode says which pairs of
proxies it bridges, none by default, and a fence that bridges one proxy to another orders the
accesses through the first before it with those through the second after it. The library gives this
order as a relation, {name}`FVM.Concurrency.RE.bridgedBy`: an access through the first proxy, the
fence, then an access through the second, each step along an order that the model chooses, program
order or one of its own. The model orders accesses across proxies by it.

For instance, a thread writes `x := 1` through proxy `0`, runs a fence, then reads `x` through
proxy `1` and gets the old value `0`. A toy model whose one axiom forbids a read to see a value
overwritten by a write that the bridged order puts before it forbids the outcome when the fence
bridges `0` to `1`, and allows it when the fence bridges `1` to `0`
(`FVM.Tests.Concurrency.Model.Scope`, `bridge_stale`, `other_stale`).

*Example: message passing across groups.* The example shows a scope cutting synchronisation. Thread
`1` writes data, then sets a flag with a release write; thread `2`, in another inner group of the
same outer group, reads the flag with an acquire read, then reads the old data; all their accesses
have one scope. In a toy model, happens-before is the transitive closure of program order and of the
edges from a release write to an acquire read that reads from it when their modes are not apart; its
one axiom, `irrefl (hb ; eco?)`, forbids among others a read to see a value overwritten by a write
that happens before it.

With scope `1`, the two threads are in each other's scope, and the model forbids the outcome. With
scope `2` they are not: their modes are apart, the flag's reads-from does not synchronise, and the
model allows the outcome (`mp_cluster`, `mp_block`). Notice that the toy model reads no scope, only
apartness, which the wrapper computes from the scopes.

## Split models and truncation-exactness
%%%
tag := "graphs-and-models-split-models-and-truncation-exactness"
%%%

The construction checks a model on every graph that a run reaches
({ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
construction]), so it asks each condition to hold of a run's every prefix. Some conditions can be
checked only on the whole run. Take a programming language that lets a racing read return the
value of a racing write that may come later in the run. When the read is added, that write is not
in the graph yet, so the read gets no source write. A step-checked part accepts the sourceless
read with any value, and a whole-run part asks that some write of the complete graph wrote that
value. A prefix cut before that write fails the second part.

A _split model_ ({name}`FVM.Concurrency.SplitModel`) has these two parts: consistency is
`pre ∧ fin`, where `pre` is prefix-closed and checked at every step, and `fin`, any predicate, is
checked once, on the complete graph. With `pre` porf-acyclic:

- *`pre` over-approximates*: every well-formed consistent graph is built under `pre` alone, so a
  safety property of the graphs built under `pre` holds of every consistent graph
  ({name}`FVM.Concurrency.SplitModel.safety_of_pre`).
- *Consistent means built, then checked*: a well-formed graph is consistent exactly when it is built
  under `pre` and passes `fin`.

A split model is _truncation-exact_ when `pre` is porf-acyclic and `fin` is prefix-closed too. Then
checking `pre ∧ fin` at every step builds exactly the well-formed consistent graphs:

```lean
example (s : SplitModel Md X V O) (h : s.TruncExact) (G : Graph Md X V O) :
    Built s.toModel G ↔ G.Wf ∧ s.cons G :=
  h.built_iff G
```

Since `pre` is porf-acyclic, every well-formed graph that the step-checked part of a
truncation-exact model accepts has an order of its events that extends program order, reads-from
and the causal edges ({name}`FVM.Concurrency.SplitModel.TruncExact.porfc_acyclic`).

Truncation-exactness is the graph counterpart of the condition under which stopping a run at its
first undefined behaviour loses nothing, which the next chapter states for models of runs
({ref "pool-layer-truncation-and-arbitrary-continuation"}[Truncation and arbitrary continuation]);
no theorem connects the two.

*Why split.* The split is there for whole-run conditions such as the racing read's; step-checked
conditions, such as initial values and no tearing
({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location]), need
none: they join `pre`, keeping truncation-exactness. When `pre` is porf-acyclic, a whole-run
condition cannot admit the crossed reads' graph, whose program order and reads-from form a cycle;
it can admit only a variant in which a read has no source write, its value checked against the
writes once the run is complete.

No model of these libraries or of the library {ref "graph-models"}[Weak memory models] has a
whole-run part yet, and neither bundle admits one ({ref "graphs-and-models-how-the-parts-fit"}[How
the parts fit]). A model that accepts the crossed reads' graph itself is not porf-acyclic and is
judged on whole runs, `pre` included; the library Weak memory models has two such models,
coherence-only and RVWMO.

## The initial state
%%%
tag := "graphs-and-models-the-initial-state"
%%%

The flag program's read of `x` returns `0`, the initial value. A graph says where that value comes
from in one of two ways.

*An initialising thread.* Thread `0` writes the initial values before it spawns any thread. Its
writes then precede in program order the events of every thread it spawns with a synchronising
spawn, directly or through others, and a read of an initial value reads from one of them. A model
that reads the initial writes as ordinary writes, with their modes, needs this form, and the flag
program uses it.

A stronger form, {name}`FVM.Concurrency.Graph.InitFirst`, in which every event of thread `0`
precedes every other thread's, is assumed only by its one consequence, that a closed prefix keeping
another thread's event keeps thread `0` whole. The flag program, whose thread `0` ends with two
spawns, does not meet it.

*Initial values.* No thread writes them. Under the rule any value
({name}`FVM.Concurrency.Sourceless`), a read with no source write returns a value that the
programming language interprets. {name}`FVM.Concurrency.Graph.InitVal` narrows it to the initial
value, given by a function `init` from locations to values that the language supplies. It survives
closed prefixes, so adding it to `pre` keeps a model truncation-exact. A language whose sequential
memory starts every location at a value needs this form.

## Infinite graphs
%%%
tag := "graphs-and-models-infinite-graphs"
%%%

A run that does not end has an infinite graph, and a recursive program's meaning is a least
fixpoint, the supremum of a chain of its iterates. The supremum's graph must inherit consistency
from theirs.

A _possibly infinite graph_ has threads that may grow without end:

- each thread has a partial stream of event labels, which gives the label at each index or none
  yet ({ref "bases-events-histories-and-streams"}[Events, histories and streams]);
- an event is _known_ when its stream has its label, and reads-from and the coherence order relate
  known events only;
- one graph is _below_ another when each thread's stream extends and the relations among the
  events already known are unchanged;
- a chain's supremum, its limit, is the union of its graphs.

A possibly infinite graph is consistent ({name}`FVM.Concurrency.ConsistentInf`) when it is
well-formed and the model accepts each of its well-formed closed finite prefixes. Two facts make
this the right definition:

- it is _admissible_: if every graph of a chain is consistent, so is its supremum, for every model
  that accepts the graph with no event ({name}`FVM.Concurrency.adm_consistentInf`);
- on a well-formed finite graph it is the model itself, for a prefix-closed model that reads only
  event labels, reads-from and the coherence order ({name}`FVM.Concurrency.consistentInf_ofGraph`).

Every model of the relational language has both hypotheses. The prefixes checked are closed under
program order as well as reads-from, because prefix-closure promises consistency only for such
prefixes: one that kept a thread's events but dropped its synchronising spawn could fail the model
although the whole graph passes.

## Sequential consistency
%%%
tag := "graphs-and-models-sequential-consistency"
%%%

The conditions of this part need a model that meets them, and the weak models need one to be weak
against.
Sequential consistency is that model: the result of a run is that of one interleaving of the
threads' events, each thread's in program order.

SC ({name}`FVM.Concurrency.SC.cat`) has three axioms:

- `acyclic (po ∪ rf ∪ co ∪ fr)`: one order of all events agrees with program order and
  communication;
- update atomicity: no write comes between an update's source write and the update in the
  coherence order;
- the causal axiom: no read takes a write that every run makes after it
  ({ref "graphs-and-models-the-causal-order"}[The causal order]).

With one event per update the first axiom implies the second: the update is from-reads before such
a write, which is coherence-before it. SC keeps the second to match the usual statement of SC, which
writes an update as a read and a write; there acyclicity alone lets another thread's write come
between the two.

SC's happens-before is program order and reads-from, closed under transitivity. SC reads no mode, so
a programming language's modes change none of its verdicts. Program order and reads-from lie in its
one order, and the causal axiom keeps the causal edges acyclic with them, so SC is porf-acyclic,
and its split form, with no whole-run part, is truncation-exact
({name}`FVM.Concurrency.SC.truncExact`). With initial values, SC has the whole bundle that a
language judged in order needs ({name}`FVM.Concurrency.SC.fit`;
{ref "graphs-and-models-how-the-parts-fit"}[How the parts fit]).

SC rejects both running examples and the opening's two writers, whatever their modes:

- the flag outcome, by the cycle `x := 1`, `y := 1`, the read of `y`, the read of `x`, and
  from-reads back to `x := 1`;
- the crossed reads, by their cycle of program order and reads-from;
- the two writers, by the cycle `x := 1`, `y := 1`, `y := 2`, `x := 2` and back, of program order
  and coherence.

*Barriers.* The barrier edges are program order, so they lie in SC's one order with no rule in the
model: a read after a leave of a phase sees every write to its location made before a synchronising
arrival at the phase, or a synchronising drop the leave follows, that is, it reads from that write
or from a later one in the coherence order ({name}`FVM.Concurrency.SC.sees_across_bar`).

## The causal order
%%%
tag := "graphs-and-models-the-causal-order"
%%%

Some events have no program-order edge of their own, yet every run orders them against other
events: an unordered spawn comes before every event of the thread it starts
({ref "graphs-and-models-program-order-across-threads"}[Program order across threads]). A model
that sees no such order accepts graphs that no run produces.

*The agent.* Thread `0` reads `x`, then starts thread `1`, the agent, with an unordered spawn; the
agent writes `x := 1`. Every run puts the read before the spawn and the spawn before the write, so
no run reads `1`. Yet in the graph where the read takes `x := 1`, no program-order edge leaves the
spawn, so program order and the communication edges form no cycle, and SC's one order accepts it.

_Causal edges_ ({name}`FVM.Concurrency.Graph.cau`) record these orders, and the order they give
is the graph's _causal order_. Like program order's edges, each is read off the labels of its two
events ({name}`FVM.Concurrency.Lab.cauEdge`), and each holds because an operation succeeds only
after another:

- an unordered `spawn u` precedes every event of `u`: a thread acts only once it is started;
- an unordered `spawn u` precedes every `join u`, which waits for `u`'s end, even when `u` has no
  event;
- a join that found `u` absent, `early u`, precedes an unordered `spawn u`: it failed because `u`
  did not exist yet;
- a `spawn u` of either kind precedes every `detach u`: a detach succeeds only on a thread that
  exists;
- a `detach u` precedes every `rejoin u`, a join or detach that failed because `u` was joined or
  detached already: a detach succeeds only on a thread neither joined nor detached, and a join
  only on one not detached;
- an unsynchronised arrival at a phase precedes every leave of the phase, and an unsynchronised
  drop every leave of the first phase it counts in (a leave of phase `m` carrying `some k`, for a
  drop logged at `n` with `k ≤ n ≤ m`, as for a synchronising drop's barrier edge): in a pool run,
  an arrival is logged before its phase completes, a drop before the first phase it counts in
  completes, and a leave waits for its phase to complete.

The first three and the last are the unordered forms of program-order edges; the two edges of a
detach have no synchronising form. A detach has no causal edge to the events of the thread it
detaches, except a `rejoin u` of that thread itself; a run may put the others on either side of it.
Nor is there a causal edge from `u`'s events to a `rejoin u`: its label does not say whether the
failed request was a second join, which waited for `u`'s end, or a join of a detached `u` or a
second detach, which did not.

*No visibility.* The causal edges are not program order, so no happens-before contains them and a
closed prefix need not keep their sources. A write before an unordered spawn is not thereby seen by
the agent, which is what the unordered spawn is for. Take the graph where thread `0` writes
`x := 1` before the spawn and the agent reads `x = 0` with no source write: SC accepts it under the
rule any value, causal axiom included, as every model must.

*The causal axiom* ({name}`FVM.Concurrency.Cat.causalAx`) is how a model reads the causal edges:
`irrefl (cau ; (po ∪ rf ∪ cau)*)`, where `cau` is the causal edges as a static relation
({name}`FVM.Concurrency.RE.cau`), `;` is sequence and `*` zero or more steps. It forbids a cycle of
program order, reads-from and causal edges that passes through a causal edge, such as the agent's:
the read, the spawn, the write, and reads-from back to the read. It forbids no cycle of program
order and reads-from alone, so a model that accepts the crossed reads still does.

*Why an axiom of its own.* Adding the causal edges to SC's one order would give them visibility: in
the graph with no visibility above, `x := 1`, the spawn, the agent's read of `0`, and from-reads
back to `x := 1` would close a cycle, and SC would reject an outcome that the language allows. The
causal axiom follows reads-from, the edge by which a read takes its value, and no other
communication edge: it rejects a read that takes a write every run makes after it, not a read that
misses a write made before it.

*Verdicts unchanged.* A graph with no unordered spawn, no unsynchronised arrival or drop and no
detach has no causal edge ({name}`FVM.Concurrency.Graph.cau_eq_empty_of`), so the axiom holds there,
and appending it to a model changes none of the model's verdicts on such graphs
({name}`FVM.Concurrency.Cat.cons_append_causalAx_iff`). Every model of these libraries and of the
library {ref "graph-models"}[Weak memory models] carries the axiom, last among its axioms: SC, so
that it rejects the agent's graph, and the weak models, with their forms with joint sources.

*Thread ends.* A language may drop a thread that ends from its barriers with an unsynchronised
drop: the end only stops the phase waiting for the thread. Every complete run of such a language
then has causal labels. Its graph still has no causal edge when no event leaves a phase at which an
unsynchronised arrival is logged, nor the first phase an unsynchronised drop counts in, with no
unordered spawn and no detach
({name}`FVM.Concurrency.Graph.NoLeave` (provisional),
{name}`FVM.Concurrency.Graph.cau_empty_of_noLeave` (provisional)). A
thread that drops after its last phase meets it: its drop is logged at the phase after its last,
which no member leaves, nor any later one. A thread that ends while the others still have a phase
to leave does not: its drop precedes their leaves causally (`earlyEnd_cau` in
`FVM.Tests.Concurrency.Graph.NoLeave`).
Nor does any other unsynchronised arrival followed by a leave of its phase: a collective operation
whose members meet a rendezvous unsynchronised and then leave the meeting gives a causal edge on
every run that completes it. The condition holds for runs whose only unsynchronised events are
threads' ends after their last phase, not for every run with no early end.

*Porf-acyclic models.* In a model that also forbids cycles of program order and reads-from, the
axiom makes them and the causal edges acyclic together
({name}`FVM.Concurrency.Graph.acyclic_porfc_of`). A model is porf-acyclic when its well-formed
consistent graphs have no cycle of program order, reads-from and causal edges
({name}`FVM.Concurrency.GraphModel.PorfAcyclic`), so an order of their events extends all three at
once. A cat model with an axiom `acyclic r` whose relation contains program order and reads-from,
and with the causal axiom, is one ({name}`FVM.Concurrency.Cat.porfAcyclic_of`); SC and RC11 are.

*Instruction sets.* A model with the axiom forbids load buffering through an asynchronous agent:
a read, then an unordered spawn of an agent whose write the read takes. A processor that starts the
agent before the read completes can produce that outcome. Every model of the libraries carries the
axiom all the same, RVWMO included, so that no model lets a read take a write that every run of the
program makes after it; a model of an instruction set whose processors show that outcome would
leave the axiom out.

# Extending a consistent graph
%%%
tag := "graphs-and-models-extending-a-consistent-graph"
%%%

A programming language bound to a model ({ref "graphs-and-models-graph-models"}[Graph models]) runs
one step at a time: at each read it chooses a source write, and the graph grows by one event. The
construction theorem describes the set of graphs reached this way; it does not say that a given
consistent graph has a consistent next step, without which a run would be stuck by the model rather
than the program. This part gives a condition under which it has one.

## Extension by a sink
%%%
tag := "graphs-and-models-extension-by-a-sink"
%%%

The condition is a _sink_: an event that no edge of reads-from, the coherence order,
from-reads or program order leaves.

*Why a sink suffices.* An axiom `acyclic r` or `irrefl r` survives appending an event that no edge
of `r` leaves, provided `r` is unchanged between the other events: a cycle through the new event
would have to leave it, and a cycle that avoids it was in the old graph. The theorem reads both
conditions off the form of each expression.

*Bounds.* A _bound_ is one of three: _sink_, no edge leaves the new event; _loop_, only the edge
from the event to itself leaves it; or _none_. A sink also loops. The rules, for a new event that
is a sink of the dynamic relations, which are unchanged between the other events:

- the dynamic relations are sinks; a filter on event labels relates an event only to itself, so it
  loops; the order within a thread is a sink at a new last event of its thread, and so is program
  order when that event is no synchronising spawn, starts no failed-join or barrier edge, and no
  event joins its thread;
- any other static relation has the bound proved of it on the new graph, and same location and its
  complement have none; an inverse has bound none;
- a union has the weaker bound of its sides, an intersection the stronger;
- a sequence is a sink when one side is a sink and the other loops, loops when both loop, and has
  bound none when its left side has none and its right side loops; a closure keeps a sink or a loop.

Bound none still keeps the relation unchanged between the other events, so an intersection can
bound it again: `po ∩ loc` is a sink through program order. Where no rule applies, as for a
sequence whose right side has bound none, or the closure of a relation of bound none, the theorem
says nothing: a path through the new event could add an edge between two other events.

*The theorem.* An axiom _passes_ when its relation is a sink by these rules. For such a new event:
if every axiom passes, and the extended graph's values follow reads-from and its sourceless reads
obey the rule, it stays consistent ({name}`FVM.Concurrency.Cat.cons_of_sink`). The theorem is
proved once; each model shows only that its axioms pass. It does not cover `empty r`, which an edge
into the new event can make fail; and the inverse of reads-from, which leads from a new read to its
source write, is no sink.

SC's axioms pass ({name}`FVM.Concurrency.SC.axs_leaves`): its main axiom is over a union of sinks,
and update atomicity over a filter followed by from-reads and the coherence order, a loop then
sinks. Its causal axiom ({ref "graphs-and-models-the-causal-order"}[The causal order]) passes where
program order is a sink and no causal edge leaves the new event
({name}`FVM.Concurrency.Cat.causalAx_leaves`): at an access, a fence or an observable event; at an
unordered spawn, a detach, an `early u`, or an arrival or drop that orders nothing, only when no
event its causal edges lead to is already in the graph. The conditions under which program order is
a sink ({name}`FVM.Concurrency.PoSink`) ask for that too.

*The sinks.* Unlike the construction, the extension places a new write last in the coherence order.
Appended to a thread that nothing joins, each of these is then a sink:

- a read from the write last in the coherence order at its location, or of the initial value when
  the location has no write;
- a write;
- an update that reads that last write;
- a fence or an observable event.

The extended graph is then consistent under SC with initial values
({name}`FVM.Concurrency.snoc_pre`). The condition on joins is needed, since
a `join t` follows every event of `t`, the new one included. It costs a run nothing: a join waits
for its thread to end, so a joined thread has no next event.

An unordered spawn, a detach, and an arrival or a drop that orders nothing are not among them: a
causal edge may lead from such an event to one already in the graph, and the causal axiom follows
it. The extension excludes them outright, even when no such event is in the graph yet.

In the flag program, once thread `1` has written both locations, thread `2`'s read of `y` may read
from `y := 1`, the last write to `y`. Notice why the read is a sink: no write follows `y := 1` in
the coherence order, and it ends thread `2`, which nothing joins. The theorem gives one answer, not
every one: reading `y := 0` is consistent under SC too, since the read can come before thread `1`'s
writes in the one order.

An update must read the last write: SC rejects one that reads an earlier write, since the next
write comes between its source write and itself.

## One thread sees the latest write
%%%
tag := "graphs-and-models-one-thread-sees-the-latest-write"
%%%

A language bound to a model asks that, on one thread, the model agree with a sequential memory. On a
graph whose events are all in one thread, with values following reads-from and sourceless reads
returning the initial value, every read returns the latest earlier write to its location, or the
initial value when there is none ({name}`FVM.Concurrency.seesLatest_of_noPoCom`).

The one condition on the model is that no two events `a` and `b`, with `a` before `b` in program
order, have a communication edge from `b` to `a`. A read that misses the latest write gives such a
pair:

- its source write comes later in the thread;
- or a write between the source write and the read in the thread is after the source write in the
  coherence order (the read is from-reads before it) or before it (it is coherence-before the
  source write);
- or the read is sourceless after a write to its location.

SC meets the condition ({name}`FVM.Concurrency.SC.noPoCom`), so on one thread its reads see the
latest writes ({name}`FVM.Concurrency.seesLatest_of_graph`). Conversely, a list of reads and
writes whose reads see the latest writes has a graph consistent under SC.

## Accesses wider than a location
%%%
tag := "graphs-and-models-accesses-wider-than-a-location"
%%%

An access may cover several locations, as a multi-byte access covers bytes. The graph then has one
event per location, logged one after the other on the access's thread, and the events of one
access form an _access group_. The language names each event's group through its mode, with a
function that it supplies: the mode already carries what the language says about each access, so
the graph needs no field for groups. The group is not the instruction identifier
({ref "graphs-and-models-events-of-an-instruction-set"}[Events of an instruction set]), a classifier
through which a model leaves the events of one instruction unordered: a check or a model reads the
group to treat the events of one access as one.

Reads-from stays per location, and the models judge each event alone. For a language with such
accesses, two of their verdicts are wrong:

- SC accepts a _torn_ read, which takes one location from one write access and another from
  another;
- SC rejects an update when a write comes between it and its source write, even when that source
  is one that the update need not be atomic towards, such as a plain write.

*No tearing.* SC accepts a torn read because it orders events, not accesses: another write's events
can come between the read's. No tearing ({name}`FVM.Concurrency.Graph.NoTear`) forbids it for
_untorn_ modes: the events of one untorn access that read from untorn writes all read from one
_write access_.

For instance, one access writes `1` to `x` and `y`, a second, after it in the coherence order at
both, writes `2` to both, and an atomic read of both returns `x = 1` and `y = 2`: SC accepts the
graph, and SC with no tearing rejects it (`FVM.Tests.Concurrency.Model.NoTear`, `torn`).

No tearing tells one access from another by more than its group, on the reading side and on the
writing side alike. An event's _access_ ({name}`FVM.Concurrency.Lab.aacc`) is its untorn group, its
thread, and the index of the access's first event: the event's index in its thread less its
position in the access, which the language also gives through the mode. Comparing bare groups
would make any two untorn reads that share a group, on any thread, read from one write access, so
the language would owe each access a group that no other access shares in the whole run. With the
thread and the first event, it may number groups from zero on every thread, or name one group
again for a later access of a thread. The lift over accesses asks more of the groups: distinct ones
for the distinct accesses of a thread
({ref "graphs-and-models-whole-accesses-in-a-models-order"}[Whole accesses in a model's order]).

The position is the language's obligation: the event at position `k` comes `k` events after the
access's first, as logged. A position that splits an access lets torn reads pass: at position `0`
for every event, each event is an access of its own, and no tearing holds of every graph
(`FVM.Tests.Concurrency.Model.NoTear`, `noTear_pos_zero`). Where groups are unique and the positions
those of the log, no tearing agrees with the comparison of bare groups, in both directions
(`old_iff_new`, same tests).

Which modes are untorn is the language's, a classifier of its modes
({name}`FVM.Concurrency.ModeClass.untorn`, {ref "graphs-and-models-access-modes"}[Access modes]), by
default the atomic modes, which a language usually keeps indivisible. A language whose plain
accesses of some sizes and alignments are single-copy atomic, aligned plain accesses of at most four
bytes say, names their modes untorn too: the mode of such an access carries a mark, set where the
access is issued. No tearing reads the classifier through an argument that defaults to it, so that
one mode type may still be checked under another choice.

No tearing reads only labels and reads-from, so it holds of every prefix of a graph that has it.
It can thus join `pre`, the part of a split model checked at every step, keeping the model
truncation-exact ({ref "graphs-and-models-split-models-and-truncation-exactness"}[Split models and
truncation-exactness]).

*No tearing in coherence.* No tearing compares the accesses of a read's sources, so it leaves alone
a location read from a write of no untorn group, a plain write by default. _No tearing in coherence_
({name}`FVM.Concurrency.Graph.NoTearC`) serves a language whose untorn reads must not tear whatever
the modes of their sources. In plain words: once an untorn read takes one location from a write
access, at each other location that access writes, it takes that write or one after it in the
coherence order. Formally, for two events of one untorn access that read `s` and `s'`, no write of
the access that `s'` belongs to, whatever its mode, follows `s` in the coherence order at the first
event's location. A location read from no write is not constrained.

For instance, an atomic read of `x` and `y` takes `x` from a plain access to both and `y` from an
atomic access to both that follows it in the coherence order: no tearing in coherence rejects the
read (`FVM.Tests.Concurrency.Model.Extension.Group`, `tornInitP_notC`), while no tearing accepts
it, its source at `x` being plain, and so does the variant introduced next (`tornInitP_noTearJ`).
Conversely, after an atomic access to `x` and `y` and an atomic write to `x` alone that follows it
in the coherence order, an atomic read takes `x` from that write and `y` from the access: no
tearing in coherence accepts it (`shadowP_noTearC`), and no tearing, asking for one write access,
rejects it (`shadowP_not`). Neither check implies the other.

No tearing in coherence reads coherence too, which a prefix keeps, so like no tearing it joins
`pre` ({name}`FVM.Concurrency.SplitModel.withNoTearC`), keeping the model truncation-exact. On a
well-formed graph that has it, appending to a thread a new access whose sources are each the
write last in the coherence order at its location keeps no tearing in coherence, whatever
accesses the sources belong to ({name}`FVM.Concurrency.noTearC_snocs`), as for a read appended as a
sink ({ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink]). The access is new by its
first event, which comes no earlier than the thread's next one: no event of the graph belongs to
it, whatever group the language names for it. Keeping no tearing asks more of such an access
({name}`FVM.Concurrency.noTear_snocs`): its sources in untorn accesses must also be in one write
access, which the last writes need not be. In the second example, the read takes the last writes
at `x` and `y`, of two accesses.

A variant, no tearing among joint sources, checks only a read's joint sources, in the sense that
the next paragraph gives for an update's. It serves another kind of language, and the end of the
next section compares the three checks with a model over whole accesses
({ref "graphs-and-models-whole-accesses-in-a-models-order"}[Whole accesses in a model's order]).

*Joint sources.* An update _acts atomically with_ its source write when the language lets no other
write come between the two in the coherence order. Such a source is _joint_, by default an atomic
write whose mode is not apart from the update's ({ref "graphs-and-models-access-modes"}[Access
modes]); a plain write is then not joint, nor one of another extent that the language makes apart.
Towards another source, the update's read and write may be two points, and a binding must see such
a run, to report a race in it say.

For instance, thread `0` writes `x := 1` plainly, then `x := 2` atomically, then reads `x`; an
update of thread `1` reads `x := 1` and writes `3`, which thread `0`'s read returns. That read puts
the update after `x := 2` in the coherence order, or it would return a value its thread had
overwritten. So `x := 2` comes between the update and its source write, which is not joint: the
graph should be accepted, and SC rejects it (`FVM.Tests.Concurrency.Model.Extension.JointUpd`,
`GA`). Dropping update atomicity for such updates is not enough: the update is from-reads before
`x := 2`, which is coherence-before it, a cycle of SC's main axiom.

SC's variant {name}`FVM.Concurrency.SC.catJ` keeps update atomicity towards joint sources only,
and reads an update with no joint source in two parts, a read then a write. The graph keeps one
event, whose edges the variant's main axiom reads by part:

- into the read part: reads-from, and program order from outside the update's own access, whose
  read parts all come before its write parts; out of it, from-reads;
- into the write part: coherence, from-reads, and program order from the update's own access; out
  of it, program order, reads-from and coherence;
- the read part comes before the write part.

A path may thus enter at the read and leave at the write, but not enter at the write and leave at
the read, as the example's cycle does. With joint sources so defined, the variant accepts the
example; whatever their definition, it accepts every graph that SC accepts. Like SC, it is
porf-acyclic, since program order and reads-from lie in its order and it carries the causal
axiom, so a run checked at each step
reaches exactly its well-formed consistent graphs
({ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
construction]).

*Three readings.* Joint sources are decided in one of three ways:

- _event by event_, the default, as just defined;
- _per access_: moreover, the events of the update's access, from first to last, read
  _consecutive events_ of one write access, each the next in the writer's thread and in its
  access, each from a joint source;
- _every source joint_: every write that an update reads is joint, a plain write or one of another
  extent included.

The second serves a language that keeps an access atomic only when it reads all its locations from
one write access; otherwise every event of an update access is read in two parts (`tornU`). With
fewer joint sources, it accepts every graph that the first reading accepts.

With the second reading, the variant is not _extensible by a sink_, which asks that appending a
sink to a consistent graph keep it consistent
({ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink]). While an access is
incomplete, none of its sources is joint, so a write may come between an earlier event's source and
that event. The access's last event, a sink, can make that source joint, so that update atomicity
now forbids the write between them (`tornU0`, `tornU1`).
Since both bundles ask for it ({ref "graphs-and-models-how-the-parts-fit"}[How the parts fit]), the
variant has them only for the two other readings. Each decides whether a source is joint from the
labels of the source and the update alone, so an appended event changes no earlier verdict
({name}`FVM.Concurrency.JointRel.any_bounded` for the third).

The third ({name}`FVM.Concurrency.JointRel.any`) serves a language that keeps an update atomic
towards every write it reads, plain or of another extent. With the most joint sources, SC's variant
accepts the fewest graphs through it: every well-formed graph that it accepts through the third
reading, it accepts through the other two. It rejects the section's example `GA`, whose update
reads a plain write (`FVM.Tests.Concurrency.Model.Extension.JointUpd`, `scAny`).

An update that reads no write has no source to be atomic towards, and the third reading still reads
it in two parts. In `GC`, thread `0` writes `x := 2`, then reads `3`; an update of thread `1` reads
no write and writes `3`, after `x := 2` in the coherence order. SC rejects `GC`, with sourceless
reads allowed: a sourceless read is from-reads before every other write to its location, so the
update is from-reads before `x := 2`, which is coherence-before it. In two parts, the update's read
comes before `x := 2` and its write after, and SC's variant accepts `GC` through the third reading
(`scAny`).

The library {ref "graph-models"}[Weak memory models] gives the same variant, with any of the
readings, to RC11 and to coherence-only, RC11 without its axiom against cycles of program order and
reads-from. With the event-by-event reading or every source joint, RC11's variant has the bundle
for a language judged in order, and coherence-only's, which is not porf-acyclic, the one for whole
runs.

## Whole accesses in a model's order
%%%
tag := "graphs-and-models-whole-accesses-in-a-models-order"
%%%

No tearing is a check beside the model: it reads the events' labels and their sources, and nothing
else. An instruction set needs a treatment of another kind, in the model itself. Its accesses are
_single-copy atomic_, in the term of instruction-set manuals: each takes effect at one point of the
order of the model's main axiom, so no other access comes between two events of one access. The
model must then order whole accesses, and no check that reads only the accesses' labels, reads-from
and coherence, not program order or fences, can do that in its place. No tearing, one such check,
would even reject an outcome that an instruction set allows, as the end of the section shows.

*The fence example*, which the next paragraphs reuse. Two cells stand for the halves of a word,
both initially `0`. Thread `1` writes the high half, then a fence that orders its writes, then the
low half; thread `2` reads the whole word in one access, and gets the new low half and the initial
high half. Event by event, the read's low event comes after the low write and its high event before
the high write. A model such as RVWMO
({ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an ordering model]) leaves two reads of
different locations with no dependency, fence or annotation between them unordered, so judging each
event alone it accepts the graph. Over whole accesses the outcome is a cycle: the fence puts the
high write before the low write, the low write feeds the read, and the read misses the high write,
so comes before it.

Without the fence the same reads-from and coherence are consistent, since the two writes may take
effect in either order. No tearing accepts both graphs: one of the read's sources is the initial
value, written by no access, which it leaves unconstrained. Any check of the class that the
section's opening names gives both graphs one verdict, since they give it the same accesses,
reads-from and coherence.

*The lift.* Two events belong to _one access_ ({name}`FVM.Concurrency.RE.sameAccess`) when they are
in one thread and their modes name one access group, through the function that the language
supplies, as for no tearing. Unlike no tearing, the lift reads no position in the access, so it
cannot tell apart two accesses of one thread that share a group: a language whose model is lifted
gives the distinct accesses of a thread distinct groups, while groups may repeat across threads.
The _lift over accesses_ of an expression `r`
({name}`FVM.Concurrency.RE.liftAccess`) is `(r ∩ otherAccess) ; sameAccess?`, where `otherAccess`
relates the events of different accesses: an edge of `r` from one access to another, extended to
every event of the target access, and no edge inside an access. Extending the target is enough: a
path that enters an access at one event and leaves it at another passes through the extension. In
the fence example, reads-from enters the read at its low event and from-reads leaves it at its high
event; lifted, the read is one node, and the cycle closes.

A model lifts the relation of its main axiom
({ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language]) and
keeps its other axioms as they are, its coherence axioms among them: coherence orders the writes to
one location, and an instruction set states what a read returns location by location. SC lifts its
main axiom and keeps update atomicity, its coherence axiom (`FVM.Tests.Concurrency.Model.Lift`,
`scAcc`).

The lift is an expression of the relational language: its two relations of accesses are static,
and `?` is a union with the identity. So a lifted model is prefix-closed with no proof of its own. A
model that allows a cycle of program order and reads-from, as RVWMO does, is judged on whole runs,
lifted or not ({ref "graphs-and-models-graph-models"}[Graph models]). Judged in order or on whole
runs, a binding needs extension by a sink, which is not proved for a lifted model
({ref "graphs-and-models-what-the-layer-leaves-open"}[What the libraries leave open]).

*What the lift gives.*

- Its acyclicity is that of `r` on the graph whose nodes are accesses: no cycle of edges of `r`
  between accesses, whatever events they enter and leave by.
- With no groups, the lift is `r` on a well-formed graph, so a model lifted with no groups is the
  model.
- Single-copy atomicity as a read sees it, when `r` holds reads-from between threads and
  from-reads: a read access that takes one location from another thread's write access sees, at
  each other location it reads where that access writes, that access's write or a later one
  ({name}`FVM.Concurrency.Graph.Wf.sees_of_liftAccess`). A read may thus take part of a write, when
  a later write overwrote the rest, but never an older value.
- With coherence in `r` too, no tearing between write accesses that cover the read: when a read
  access takes two locations from write accesses of other threads, each of which also writes the
  location taken from the other, the two are the same access
  ({name}`FVM.Concurrency.Graph.Wf.untorn_of_liftAccess`).
- Finer groups accept every graph that coarser ones accept, when `r` relates no two events of one
  coarser access. An instruction set may let a misaligned access split into pieces; a group per
  piece then accepts every graph that the access gives whole or split more coarsely, as long as the
  model orders no two pieces of one access: its program order, say, leaves out the pairs of events
  of one instruction ({ref "graphs-and-models-events-of-an-instruction-set"}[Events of an
  instruction set]).

*Which to use.* No tearing is not for instruction sets: it would reject an outcome they allow, a
word read whose halves come from two half writes, which takes its sources from two untorn accesses.
Nor is the lift for a language whose accesses of different extents do not act atomically together,
their modes being apart ({ref "graphs-and-models-access-modes"}[Access modes]): a check beside a
per-location model lets such a language give a read among them a value of its own. _No tearing
among joint sources_ ({name}`FVM.Concurrency.Graph.NoTearJ`) is that check: it asks of a read access
what no tearing asks, but only of the sources whose modes are not apart from the read's. _No
tearing in coherence_ ({name}`FVM.Concurrency.Graph.NoTearC`) asks it of every source instead,
comparing them by coherence rather than by access. The four serve different languages:

:::table +header
*
  * what
  * where it acts
  * for
*
  * the lift over accesses
  * in the model's main axiom
  * an instruction set, whose accesses are single-copy atomic and whose model defines mixed-size
    outcomes
*
  * no tearing
  * beside a per-location model, in the part checked at each step
  * a language whose untorn accesses to overlapping memory all have one extent
*
  * no tearing among joint sources
  * beside a per-location model, in the part checked at each step
  * a language whose untorn accesses of different extents are apart, a read among them getting a
    value the language defines, an undefined one say
*
  * no tearing in coherence
  * beside a per-location model, in the part checked at each step
  * a language whose untorn read takes no location from a write older, in the coherence order, than
    the write access it reads another location from, whatever the sources' modes: plain writes and
    an initializer's included
:::

The library {ref "graph-models"}[Weak memory models] lifts RVWMO this way and compares it with
herd7's mixed-size model of Arm, an independent tool's, on programs where the two instruction sets
agree ({ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an ordering model]).

# How the parts fit
%%%
tag := "graphs-and-models-how-the-parts-fit"
%%%

Every model of the relational language has the first and last properties; the others are proved
model by model, and SC has them all:

:::table +header
*
  * property
  * every model of the relational language
  * SC
*
  * prefix-closed ({name}`FVM.Concurrency.GraphModel.PrefixClosed`)
  * yes
  * yes
*
  * keeps the causal axiom ({name}`FVM.Concurrency.Cat.causalAx`)
  * when the axiom is among its axioms, as in every model of the libraries
  * yes
*
  * porf-acyclic ({name}`FVM.Concurrency.GraphModel.PorfAcyclic`)
  * with an axiom `acyclic r` whose closure contains program order and reads-from, and the causal
    axiom ({name}`FVM.Concurrency.Cat.porfAcyclic_of`)
  * yes
*
  * truncation-exact ({name}`FVM.Concurrency.SplitModel.TruncExact`)
  * not in general
  * yes
*
  * extensible by a sink ({name}`FVM.Concurrency.Cat.cons_of_sink`)
  * when its axioms pass the bound
  * yes
*
  * one thread sees the latest write ({name}`FVM.Concurrency.seesLatest_of_noPoCom`)
  * when no communication edge goes against program order
  * yes
*
  * consistency of infinite graphs is admissible ({name}`FVM.Concurrency.Cat.adm_consistentInf`)
  * yes
  * yes
:::

A programming language bound to a model asks for one of two bundles
({ref "graphs-and-models-graph-models"}[Graph models]). Judged on whole runs, it needs
{name}`FVM.Concurrency.SplitModel.FitW`:

- a whole-run part that adds nothing to `pre`: every graph `pre` accepts is consistent, so the
  other conditions, stated on `pre`, hold of the whole model;
- the graph with no event accepted;
- extension by a sink, and one thread seeing the latest write.

A language whose memories reject some accesses outright asks these conditions only of graphs whose
labels it admits ({name}`FVM.Concurrency.SplitModel.FitWOn`, {ref "bindings"}[Bindings]). A model
fit on whole runs whose one-thread updates see the latest write has them for every such test
({name}`FVM.Concurrency.SplitModel.FitW.fitWOn`).

Judged in order, a language needs {name}`FVM.Concurrency.SplitModel.Fit`, which adds
truncation-exactness. SC with initial values has it ({name}`FVM.Concurrency.SC.fit`), and so does
its variant with joint sources decided event by event or with every source joint
({name}`FVM.Concurrency.SC.fitJ`). The library
{ref "graph-models"}[Weak memory models] places its weak models in the same table.

# What the libraries leave open
%%%
tag := "graphs-and-models-what-the-layer-leaves-open"
%%%

- Liveness conditions, such as a write becoming visible eventually.
- That the graphs of a language's runs have well-formed thread operations. Of the graph of a pool
  run, only acyclic program order is proved
  ({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]).
- Extensibility for a model in general: each model shows that its axioms pass the sink theorem's
  bound; SC does.
- Axioms `empty r` in the sink theorem.
- Extension by a sink for a model lifted over accesses: the sink theorem's bound is not checked on
  the lift.
- A binding for a model whose whole-run part adds to `pre`, such as the racing read's: both bundles
  ask that it add nothing.
- Extension by a spawn of either kind, a detach, a join, a failed join, a leave, or an arrival or
  drop of either kind.
- That some run of a language produces a graph in a given order of its events: the libraries give
  the order, not the run.
- Locations on system events, and the orders that would read them, such as an order of maintenance
  operations among the writes.
- Models that read the event kinds, the coherence classifier, scopes, proxies or instruction
  identifiers: the libraries give the relations that such models are written with, and the tests
  give toy models, but the libraries give no such model.
- Models that read context synchronisation or bookkeeping accesses: the libraries give the
  relations ({name}`FVM.Concurrency.RE.contextSynchronising`,
  {name}`FVM.Concurrency.RE.programEvents`), but no model reads them, not even a test's toy model.
- Sourceless reads in a model that filters coherence: the visibility axioms read a read's source
  write, and the filter drops the from-reads edge from a sourceless read to a write when either is
  outside coherence, so neither keeps the read from missing such a write that happens before it
  ({ref "graphs-and-models-accesses-outside-coherence"}[Accesses outside coherence]). So a model
  that filters coherence accepts outcomes in which such a read misses a write that happens before
  it, which a language that promises happens-before visibility forbids; a proof that no run reaches
  an outcome stays sound.
- That every mode carries its thread's place: the language stamps it, and the theorem that relates
  scopes to a geometry assumes it.

```lean -show
end GraphsChapter
```

# Reference
%%%
tag := "graphs-and-models-reference"
%%%

Modules `FVM.Libraries.Concurrency.Graph.*`, of the library `Concurrency.Graph`, and
`FVM.Libraries.Concurrency.Model.*`, of the library `Concurrency.Model` (the extension lemmas under
`FVM.Libraries.Concurrency.Model.Extension`), gathered by the umbrellas
`FVM.Libraries.Concurrency.Graph` and `FVM.Libraries.Concurrency.Model.Extension`, and both by the
models' root `FVM.Libraries.Concurrency.Model`, one section each. Every section says what
its module holds, lists its main declarations, then shows the docstrings of the most important ones.
Everything is in the namespace `FVM.Concurrency`, and the decision procedures of `Model.Check` and
`Model.Litmus` in `FVM.Concurrency.Check`.

The libraries' imports: `Graph.DropKind` imports no other module of FVM, and `Graph.Basic` only
`Graph.DropKind`; `Graph.Infinite` imports the trace layer's `FVM.Core.Trace.Classify`; every other
module imports only modules of the two libraries. The models import the graphs; the extension lemmas
import the models and each other; `Model.Barrier` imports `Model.SC`; `Model.Kinds`,
`Model.Coherent` and `Model.Scope` import `Model.Cat` alone; `Model.Check` imports `Model.Cat` and
`Model.Lift`, and `Model.Litmus` imports `Model.Check`. No module imports the pool or the pool
logic.

The tests are one module per module of the two libraries, under `FVM.Tests.Concurrency`, except
two: `Graph.DropKind` is tested in the pool's tests, and `Model.Extension.Fit` has no module of its
own. Two more modules support the tests: `FVM.Tests.Concurrency.Graph.Litmus` (small graphs
with unit modes) and `FVM.Tests.Concurrency.Model.Support` (the tests' modes and shared graphs).
The litmus verdicts that the models' tests use, whether an outcome of a small program is allowed,
are the library's own (`Model.Litmus`), decided with `Model.Check`.

## `FVM.Libraries.Concurrency.Graph.DropKind`
%%%
tag := "pool-layer-fvmconcurrencybarrierdropkind"
%%%

How a drop from a barrier, an arrival at one or a spawn synchronises, which a graph's drop, arrival
and spawn labels carry ({ref "graphs-and-models-program-order-across-threads"}[Program order
across threads]), and so do the pool's drop, arrival and spawn requests and events
({ref "pool-layer-the-barrier-object"}[The barrier object],
{ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]). A module of its own, with no
import, so that the graphs and the pool share one type.

- {name}`FVM.Concurrency.DropKind`, {name}`FVM.Concurrency.DropKind.sync`,
  {name}`FVM.Concurrency.DropKind.unsync`.

Tests: the pool's `FVM.Tests.Concurrency.Pool.Barrier.DropKind`, on the toy program with
barriers of `FVM.Tests.Concurrency.Pool.Barrier.Basic`: the two kinds differ; mapping a drop
request's controls keeps its kind; a child's drop of either kind releases the main thread at a
barrier that is not strict, in every interleaving; and the scheduler-driven runs with a drop of each
kind have the same run log but for the drop event's kind.

{docstring FVM.Concurrency.DropKind}

## `FVM.Libraries.Concurrency.Graph.Basic`
%%%
tag := "graphs-and-models-fvmconcurrencygraphbasic"
%%%

The graph: event labels, event names, the three fields, program order with its edges across threads,
well-formedness, and the conditions on thread operations and on thread `0`
({ref "graphs-and-models-events-and-graphs"}[Events and graphs],
{ref "graphs-and-models-program-order-across-threads"}[Program order across threads],
{ref "graphs-and-models-the-initial-state"}[The initial state]).

- Definitions: {name}`FVM.Concurrency.Lab`, {name}`FVM.Concurrency.Eid`,
  {name}`FVM.Concurrency.Graph`, {name}`FVM.Concurrency.Graph.po`,
  {name}`FVM.Concurrency.Lab.poEdge`, {name}`FVM.Concurrency.Graph.poStep`,
  {name}`FVM.Concurrency.Graph.sb`, {name}`FVM.Concurrency.Graph.spawnE`,
  {name}`FVM.Concurrency.Graph.joinE`, {name}`FVM.Concurrency.Graph.sjE`,
  {name}`FVM.Concurrency.Graph.badE`, {name}`FVM.Concurrency.Graph.barE`,
  {name}`FVM.Concurrency.Graph.Wf`, {name}`FVM.Concurrency.Graph.ValOk`,
  {name}`FVM.Concurrency.Graph.rfOf`,
  {name}`FVM.Concurrency.Graph.SyncWf`, {name}`FVM.Concurrency.Graph.InitFirst`,
  {name}`FVM.Concurrency.Graph.InitThread`, {name}`FVM.Concurrency.Graph.IsLin`,
  {name}`FVM.Concurrency.Graph.obsSeq`, {name}`FVM.Concurrency.Graph.obsThread`.
- Theorems: {name}`FVM.Concurrency.Graph.poStep_iff_poEdge`,
  {name}`FVM.Concurrency.Graph.poStep_iff_union`.
- The causal edges ({ref "graphs-and-models-the-causal-order"}[The causal order]):
  {name}`FVM.Concurrency.Lab.cauEdge`, {name}`FVM.Concurrency.Graph.cau`,
  {name}`FVM.Concurrency.Graph.porfc`, {name}`FVM.Concurrency.Graph.porfcStep`,
  {name}`FVM.Concurrency.Lab.isCausal`, {name}`FVM.Concurrency.Lab.cauSrc`;
  {name}`FVM.Concurrency.Graph.acyclic_porfc_iff`, {name}`FVM.Concurrency.Graph.cau_eq_empty_of`,
  {name}`FVM.Concurrency.Graph.not_cau_of_lab`, {name}`FVM.Concurrency.Graph.not_cau_of_loc`,
  {name}`FVM.Concurrency.Graph.not_cau_of_noCausal`, {name}`FVM.Concurrency.Graph.not_cau_of_check`.

Proofs take a finite graph's immediate program-order edges apart by kind, each a relation of its
own, from {name}`FVM.Concurrency.Graph.sb` (within a thread) to {name}`FVM.Concurrency.Graph.barE`
(the barrier edges), through {name}`FVM.Concurrency.Graph.poStep_iff_union`. A new kind of edge is
a case of {name}`FVM.Concurrency.Lab.poEdge`, and a relation and a case of that theorem.

Tests: `FVM.Tests.Concurrency.Graph.Basic`: event labels, events and program order on message
passing (`FVM.Tests.Concurrency.Graph.mpOk`, of `FVM.Tests.Concurrency.Graph.Litmus`): program
order crosses the thread-creation edges, the initialising thread comes first (`InitFirst`), and
threads are created well (`SyncWf`); graphs that `Wf` accepts but `SyncWf` rejects; and the kinds:
a spawn or an arrival of kind `unsync`, and a detach, have no
program-order edge of their own, so no program-order edge enters the first event of a thread started
by an unordered spawn, while a join of that thread still follows its events (`kinds`); the causal
edges, each of the six on its labels, those of `kinds` and of a chain of claims on one thread, none
from a detach to its target's events, and none on message passing; the barrier edge of a leave that
carries `none`, which no drop precedes, or `some k`, which a drop logged at `n` precedes when
`k ≤ n ≤ m` for the leave of phase `m`; and reads-from from its pairs.

{docstring FVM.Concurrency.Lab}

{docstring FVM.Concurrency.Eid}

{docstring FVM.Concurrency.Graph}

{docstring FVM.Concurrency.Lab.cauEdge}

{docstring FVM.Concurrency.Graph.cau}

## `FVM.Libraries.Concurrency.Graph.Prefix`
%%%
tag := "graphs-and-models-fvmconcurrencygraphprefix"
%%%

The restriction of a graph to an initial segment of each thread, closed prefixes, and what survives
them ({ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
construction]).

- Definitions: {name}`FVM.Concurrency.Graph.restrict`, {name}`FVM.Concurrency.Graph.PorfClosed`.
- Theorems: {name}`FVM.Concurrency.Graph.lab_restrict`, {name}`FVM.Concurrency.Graph.mem_restrict`,
  {name}`FVM.Concurrency.Graph.Wf.restrict`, {name}`FVM.Concurrency.Graph.rfClosed_of_wf_restrict`,
  {name}`FVM.Concurrency.Graph.ValOk.restrict`, {name}`FVM.Concurrency.Graph.SyncWf.restrict`,
  {name}`FVM.Concurrency.Graph.porfStep_restrict`, {name}`FVM.Concurrency.Graph.porfc_restrict`,
  {name}`FVM.Concurrency.Graph.size_dropLast`, {name}`FVM.Concurrency.Graph.InitFirst.whole`.

Tests: `FVM.Tests.Concurrency.Graph.Prefix`: prefixes of message passing
(`FVM.Tests.Concurrency.Graph.mpOk`): what remains, a well-formed prefix, and a closed prefix that
keeps an event of thread `2` keeps the whole initialising thread.

{docstring FVM.Concurrency.Graph.restrict}

{docstring FVM.Concurrency.Graph.PorfClosed}

{docstring FVM.Concurrency.Graph.Wf.restrict}

{docstring FVM.Concurrency.Graph.ValOk.restrict}

{docstring FVM.Concurrency.Graph.SyncWf.restrict}

## `FVM.Libraries.Concurrency.Graph.Construct`
%%%
tag := "graphs-and-models-fvmconcurrencygraphconstruct"
%%%

Graph models, their two properties, the construction of a graph one event at a time and its theorem
({ref "graphs-and-models-graph-models"}[Graph models],
{ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
construction]).

- Definitions: {name}`FVM.Concurrency.GraphModel`, {name}`FVM.Concurrency.GraphModel.PorfAcyclic`,
  {name}`FVM.Concurrency.GraphModel.PrefixClosed`, {name}`FVM.Concurrency.Built`.
- Theorems: {name}`FVM.Concurrency.GraphModel.PorfAcyclic.porf`,
  {name}`FVM.Concurrency.Built.wf_cons`, {name}`FVM.Concurrency.Built.porf_acyclic`,
  {name}`FVM.Concurrency.drop_maximal`, {name}`FVM.Concurrency.built_iff_porf`,
  {name}`FVM.Concurrency.built_iff`.

Tests: `FVM.Tests.Concurrency.Graph.Construct`: the construction theorem on litmus graphs, with
sequential consistency (`FVM.Tests.Concurrency.Graph.sc`).

{docstring FVM.Concurrency.GraphModel}

{docstring FVM.Concurrency.GraphModel.PorfAcyclic}

{docstring FVM.Concurrency.GraphModel.PrefixClosed}

{docstring FVM.Concurrency.drop_maximal}

{docstring FVM.Concurrency.built_iff_porf}

{docstring FVM.Concurrency.built_iff}

## `FVM.Libraries.Concurrency.Graph.Lin`
%%%
tag := "graphs-and-models-fvmconcurrencygraphlin"
%%%

Orders of a graph's events: every acyclic relation on them extends to a list of all of them
({ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
construction]).

- Theorems: {name}`FVM.Concurrency.topo_sort`, {name}`FVM.Concurrency.exists_lin`,
  {name}`FVM.Concurrency.Graph.IsLin.acyclic`.

Tests: `FVM.Tests.Concurrency.Graph.Lin`: a built graph has an interleaving that respects
`po ∪ rf` (`exists_lin`), and an order respecting a relation makes it acyclic (`IsLin.acyclic`).

{docstring FVM.Concurrency.exists_lin}

{docstring FVM.Concurrency.Graph.IsLin.acyclic}

## `FVM.Libraries.Concurrency.Graph.Ext`
%%%
tag := "graphs-and-models-fvmconcurrencygraphext"
%%%

Appending one event to the end of a thread, with its source write, last in the coherence order if it
writes ({ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink]).

- Definitions: {name}`FVM.Concurrency.Graph.snoc`, {name}`FVM.Concurrency.Graph.next`.
- Theorems: {name}`FVM.Concurrency.Graph.lab_snoc_ne`, {name}`FVM.Concurrency.Graph.loc_snoc_ne`,
  {name}`FVM.Concurrency.Graph.rf_snoc_ne`.

Tests: `FVM.Tests.Concurrency.Graph.Ext`: appending to thread `2` of a one-thread graph creates
thread `1` empty; the new event is `⟨2, 0⟩` and reads from the source given.

{docstring FVM.Concurrency.Graph.snoc}

{docstring FVM.Concurrency.Graph.next}

## `FVM.Libraries.Concurrency.Graph.NoLeave`
%%%
tag := "graphs-and-models-fvmconcurrencygraphnoleave"
%%%

Provisional: no language uses it yet. Thread ends and the causal edges: a graph whose
unsynchronised events are arrivals and drops at phases that no event leaves has no causal edge,
though it has causal labels.

- Definitions: {name}`FVM.Concurrency.Graph.NoLeave`, {name}`FVM.Concurrency.Graph.NoLeaveLabs`.
- Theorems: {name}`FVM.Concurrency.Graph.cau_empty_of_noLeave`,
  {name}`FVM.Concurrency.Graph.NoLeave.of_noCausal`, {name}`FVM.Concurrency.Graph.NoLeave.of_labs`.

Tests: `FVM.Tests.Concurrency.Graph.NoLeave`: two threads that end after the phase they meet at
have causal labels and no causal edge; one that ends before the other leaves the phase gives one.

{docstring FVM.Concurrency.Graph.NoLeave}

{docstring FVM.Concurrency.Graph.cau_empty_of_noLeave}

## `FVM.Libraries.Concurrency.Graph.Infinite`
%%%
tag := "graphs-and-models-fvmconcurrencygraphinfinite"
%%%

Possibly infinite graphs, their order and suprema, closed finite prefixes, and consistency read off
them ({ref "graphs-and-models-infinite-graphs"}[Infinite graphs]).

- Definitions: {name}`FVM.Concurrency.PG`, {name}`FVM.Concurrency.PG.GapFree`,
  {name}`FVM.Concurrency.PG.Closed`, {name}`FVM.Concurrency.Refs`, {name}`FVM.Concurrency.PG.ofStr`,
  {name}`FVM.Concurrency.IG`, {name}`FVM.Concurrency.IG.Le`, {name}`FVM.Concurrency.IG.porfStep`,
  {name}`FVM.Concurrency.IG.Wf`, {name}`FVM.Concurrency.IG.ofGraph`,
  {name}`FVM.Concurrency.PrefixOf`, {name}`FVM.Concurrency.Graph.junk`,
  {name}`FVM.Concurrency.ConsistentInf`.
- Theorems: {name}`FVM.Concurrency.PG.csup_apply`, {name}`FVM.Concurrency.PG.prefix_of_le`,
  {name}`FVM.Concurrency.PG.adm_gapFree`, {name}`FVM.Concurrency.PG.adm_closed`,
  {name}`FVM.Concurrency.IG.porfStep_mono`, {name}`FVM.Concurrency.IG.adm_wf`,
  {name}`FVM.Concurrency.IG.ofGraph_restrict_prefix`, {name}`FVM.Concurrency.PrefixOf.porfClosed`,
  {name}`FVM.Concurrency.compact`, {name}`FVM.Concurrency.adm_consistentInfWf`,
  {name}`FVM.Concurrency.adm_consistentInf`, {name}`FVM.Concurrency.consistentInf_ofGraph`,
  {name}`FVM.Concurrency.IG.ofGraph_junk_le`.

Tests: `FVM.Tests.Concurrency.Graph.Infinite`: finite graphs inside possibly infinite ones.

{docstring FVM.Concurrency.PG}

{docstring FVM.Concurrency.PG.GapFree}

{docstring FVM.Concurrency.PG.Closed}

{docstring FVM.Concurrency.PG.csup_apply}

{docstring FVM.Concurrency.PG.prefix_of_le}

{docstring FVM.Concurrency.IG.porfStep_mono}

## `FVM.Libraries.Concurrency.Model.Modes`
%%%
tag := "graphs-and-models-fvmconcurrencymodelmodes"
%%%

The type class of mode classifiers, with the event kinds and the places that its newer classifiers
take and the finer fence classes; the law that apartness is symmetric; maps between mode types; and
the predicates on event labels that the models use ({ref "graphs-and-models-access-modes"}[Access
modes], {ref "graphs-and-models-events-of-an-instruction-set"}[Events of an instruction set],
{ref "graphs-and-models-accesses-outside-coherence"}[Accesses outside coherence],
{ref "graphs-and-models-scopes-places-and-proxies"}[Scopes, places and proxies]).

- Definitions: {name}`FVM.Concurrency.ModeClass`, {name}`FVM.Concurrency.EventKind`,
  {name}`FVM.Concurrency.AccKind`, {name}`FVM.Concurrency.AccKind.isMemory`,
  {name}`FVM.Concurrency.Place`, {name}`FVM.Concurrency.ModeClass.ApartSymm`,
  {name}`FVM.Concurrency.DepKind`, {name}`FVM.Concurrency.Lab.mapMd`,
  {name}`FVM.Concurrency.ModeClass.UntornAtomic`, {name}`FVM.Concurrency.ModeClass.Preserves`,
  {name}`FVM.Concurrency.ModeClass.PreservesOrd`, {name}`FVM.Concurrency.Lab.isF`,
  {name}`FVM.Concurrency.Lab.isU`, {name}`FVM.Concurrency.Lab.isMem`,
  {name}`FVM.Concurrency.Lab.md`, {name}`FVM.Concurrency.Lab.kind?`,
  {name}`FVM.Concurrency.Lab.isExplicit`, {name}`FVM.Concurrency.Lab.isImplicit`,
  {name}`FVM.Concurrency.Lab.isSystem`, {name}`FVM.Concurrency.Lab.ofKind`,
  {name}`FVM.Concurrency.Lab.instruction?`, {name}`FVM.Concurrency.Lab.sameInstruction`,
  {name}`FVM.Concurrency.Lab.isCoherent`, {name}`FVM.Concurrency.Lab.isBookkeeping`.
- Theorems: {name}`FVM.Concurrency.ModeClass.ApartSymm.of_noApart`,
  {name}`FVM.Concurrency.ModeClass.untorn_default`, {name}`FVM.Concurrency.Lab.apart_comm`,
  {name}`FVM.Concurrency.Lab.ofKind_read_of_explicit`,
  {name}`FVM.Concurrency.Lab.ofKind_write_of_explicit`,
  {name}`FVM.Concurrency.Lab.sameInstruction_comm`,
  {name}`FVM.Concurrency.Lab.sameInstruction_trans`.

The dependencies and the pairing name earlier events by their position in the thread, so the
relations that read them are static. A model that uses them stays prefix-closed, and the graph needs
no dependency relation, which every prefix and every extension would have to keep.

Tests: `FVM.Tests.Concurrency.Model.Modes`: the mode filter on the tests' memory orders (the
`ModeClass Mo` instance of `FVM.Tests.Concurrency.Model.Support`), the newer classifiers at their
defaults, the untorn modes the atomic ones, the predicates on event labels, and the symmetry of
apartness, at modes with none apart; apartness on labels read in one direction, at modes whose
apartness is one-sided (`OM`).

{docstring FVM.Concurrency.ModeClass}

{docstring FVM.Concurrency.EventKind}

{docstring FVM.Concurrency.AccKind}

{docstring FVM.Concurrency.ModeClass.ApartSymm}

{docstring FVM.Concurrency.DepKind}

{docstring FVM.Concurrency.Lab.mapMd}

## `FVM.Libraries.Concurrency.Model.Cat`
%%%
tag := "graphs-and-models-fvmconcurrencymodelcat"
%%%

The relational language of models: expressions, axioms, flags, the rule for sourceless reads,
prefix-closure of every model, and changes of mode type
({ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language],
{ref "graphs-and-models-the-initial-state"}[The initial state]).

- Definitions: {name}`FVM.Concurrency.RE`, {name}`FVM.Concurrency.Graph.frNone`,
  {name}`FVM.Concurrency.Ax`, {name}`FVM.Concurrency.Cat`, {name}`FVM.Concurrency.Cat.toModel`,
  {name}`FVM.Concurrency.Cat.Raises`, {name}`FVM.Concurrency.RE.acc`,
  {name}`FVM.Concurrency.RE.fenced`,
  {name}`FVM.Concurrency.RE.dep`, {name}`FVM.Concurrency.RE.rmw`, {name}`FVM.Concurrency.RE.po`,
  {name}`FVM.Concurrency.RE.poStep`, {name}`FVM.Concurrency.RE.sb`,
  {name}`FVM.Concurrency.Sourceless`.
- Theorems: {name}`FVM.Concurrency.Cat.cons_flags`, {name}`FVM.Concurrency.Cat.Raises.of_restrict`,
  {name}`FVM.Concurrency.RE.den_po`, {name}`FVM.Concurrency.RE.den_restrict`.
- The causal axiom ({ref "graphs-and-models-the-causal-order"}[The causal order]):
  {name}`FVM.Concurrency.RE.cau`, {name}`FVM.Concurrency.Cat.causalAx`;
  {name}`FVM.Concurrency.RE.den_cau`, {name}`FVM.Concurrency.Graph.causalAx_iff`,
  {name}`FVM.Concurrency.Graph.acyclic_porfc_of`,
  {name}`FVM.Concurrency.Graph.acyclic_porfc_iff_causal`,
  {name}`FVM.Concurrency.Cat.causalAx_holds_of`,
  {name}`FVM.Concurrency.Cat.cons_append_causalAx_iff`,
  {name}`FVM.Concurrency.Cat.causalAx_comap`.

Tests: `FVM.Tests.Concurrency.Model.Cat`: program order as an expression, the rule for
sourceless reads (`frNone`), porf-acyclicity of a cat model, the evaluation of expressions on a
finite graph (`Model.Check`) against their denotation, synchronising
reads-from reading apartness with the write's mode first (`rfS_low_high`, `rfS_high_low`), and the
causal axiom: SC's other axioms (`scO`) accept the agent's and the detach's graphs of the support
module, which SC rejects by its causal axiom; SC accepts the agent that reads no write of its
spawner, a graph with no cycle of program order, reads-from and causal edges
(`PorfAcyclic.porfc`, `TruncExact.porfc_acyclic`); and on `G0` the axiom changes no verdict.

{docstring FVM.Concurrency.RE}

{docstring FVM.Concurrency.Graph.frNone}

{docstring FVM.Concurrency.Ax}

{docstring FVM.Concurrency.Cat.cons_flags}

{docstring FVM.Concurrency.Cat.Raises.of_restrict}

{docstring FVM.Concurrency.Cat.causalAx}

{docstring FVM.Concurrency.Graph.acyclic_porfc_of}

{docstring FVM.Concurrency.RE.den_po}

## `FVM.Libraries.Concurrency.Model.Kinds`
%%%
tag := "graphs-and-models-fvmconcurrencymodelkinds"
%%%

The relations that read an instruction set's event kinds: the events of a class counted by kind,
the fence order by kind, the explicit, implicit, system and context-synchronising events, and the
events of one instruction; and, on a graph whose accesses and fences all have the default kind,
the agreement of the counts by kind with the counts by direction
({ref "graphs-and-models-events-of-an-instruction-set"}[Events of an instruction set]).

- Definitions: {name}`FVM.Concurrency.Graph.AllExplicit`, {name}`FVM.Concurrency.RE.ofKind`,
  {name}`FVM.Concurrency.RE.fencedOfKind`, {name}`FVM.Concurrency.RE.explicit`,
  {name}`FVM.Concurrency.RE.implicit`, {name}`FVM.Concurrency.RE.system`,
  {name}`FVM.Concurrency.RE.contextSynchronising`, {name}`FVM.Concurrency.RE.sameInstructionB`,
  {name}`FVM.Concurrency.RE.sameInstruction`, {name}`FVM.Concurrency.RE.otherInstruction`.
- Theorems: {name}`FVM.Concurrency.Graph.allExplicit_of`, {name}`FVM.Concurrency.RE.ofKind_sub_acc`,
  {name}`FVM.Concurrency.RE.fencedOfKind_sub_fenced`, {name}`FVM.Concurrency.RE.den_ofKind_read`,
  {name}`FVM.Concurrency.RE.den_ofKind_write`, {name}`FVM.Concurrency.RE.den_ofKind_of_isMemory`,
  {name}`FVM.Concurrency.RE.den_fencedOfKind`, {name}`FVM.Concurrency.RE.not_den_ofKind`,
  {name}`FVM.Concurrency.RE.not_den_fencedOfKind`, {name}`FVM.Concurrency.RE.den_explicit`,
  {name}`FVM.Concurrency.RE.not_den_implicit`, {name}`FVM.Concurrency.RE.not_den_system`,
  {name}`FVM.Concurrency.RE.not_den_contextSynchronising`,
  {name}`FVM.Concurrency.RE.den_sameInstruction`,
  {name}`FVM.Concurrency.RE.tid_eq_of_sameInstruction`,
  {name}`FVM.Concurrency.RE.sameInstruction_symm`, {name}`FVM.Concurrency.RE.sameInstruction_trans`,
  {name}`FVM.Concurrency.RE.den_otherInstruction`,
  {name}`FVM.Concurrency.RE.not_den_sameInstruction`,
  {name}`FVM.Concurrency.RE.den_otherInstruction_of_noInstruction`.

Tests: `FVM.Tests.Concurrency.Model.Kinds`: a mode type of an instruction set (`IMd`), with the
event's kind, the classes that a fence orders, context synchronisation and the instruction: the
classes of events on labels; self-modifying code, forbidden with an instruction-fetch fence and
allowed with a fence of reads and writes or with none (`smc_fetchFence`, `smc_rwFence`,
`smc_noFence`); with a fence of writes before reads, a toy model written with the fence order by
direction forbids the old value of a fetch, and the same model written with the order by kind allows
it (`fenced_fetch`, `fencedOfKind_fetch`); the two pieces of one store, which a model that drops
the order within an instruction leaves unordered when they name one instruction (`piece_one`,
`piece_two`); and the theorems on graphs of the default kind, at the tests' memory orders.

{docstring FVM.Concurrency.RE.fencedOfKind}

{docstring FVM.Concurrency.RE.den_fencedOfKind}

{docstring FVM.Concurrency.RE.sameInstruction}

## `FVM.Libraries.Concurrency.Model.Coherent`
%%%
tag := "graphs-and-models-fvmconcurrencymodelcoherent"
%%%

Accesses outside coherence: the coherent events, the coherence relations filtered to them, the
visibility axioms over a model's happens-before, the theorems that relate them to the unfiltered
model when every mode is coherent; and the bookkeeping accesses
({ref "graphs-and-models-accesses-outside-coherence"}[Accesses outside coherence]).

- Definitions: {name}`FVM.Concurrency.Graph.AllCoherent`, {name}`FVM.Concurrency.RE.coherentEvents`,
  {name}`FVM.Concurrency.RE.coherentOn`, {name}`FVM.Concurrency.RE.ecoCoherent`,
  {name}`FVM.Concurrency.RE.atomicityCoherent`, {name}`FVM.Concurrency.RE.bookkeepingEvents`,
  {name}`FVM.Concurrency.RE.programEvents`, {name}`FVM.Concurrency.Cat.visibilityAxioms`.
- Theorems: {name}`FVM.Concurrency.Lab.mode?_isSome_of_isMem`,
  {name}`FVM.Concurrency.Graph.allCoherent_of`, {name}`FVM.Concurrency.Graph.AllCoherent.of_isMem`,
  {name}`FVM.Concurrency.RE.den_coherentOn`, {name}`FVM.Concurrency.RE.coherentOn_sub`,
  {name}`FVM.Concurrency.RE.den_coherentOn_of`, {name}`FVM.Concurrency.RE.den_coherentOn_rf`,
  {name}`FVM.Concurrency.RE.den_coherentOn_co`, {name}`FVM.Concurrency.RE.den_coherentOn_frAll`,
  {name}`FVM.Concurrency.RE.ecoCoherent_sub`, {name}`FVM.Concurrency.RE.den_ecoCoherent`,
  {name}`FVM.Concurrency.RE.den_atomicityCoherent`, {name}`FVM.Concurrency.RE.den_programEvents_of`,
  {name}`FVM.Concurrency.Cat.visibilityAxioms_holds`,
  {name}`FVM.Concurrency.Cat.cons_append_visibilityAxioms`.

Tests: `FVM.Tests.Concurrency.Model.Coherent`: modes with one order outside coherence (`Mu`), the
same orders with every mode coherent (`MuD`), and toy models with program order as
happens-before, unfiltered, filtered with the visibility axioms, filtered without them, and with the
hidden-write axiom stated with from-reads. Two reads outside coherence that see a write, then the
older value, allowed filtered and forbidden unfiltered or with every mode coherent (`corr_filtered`,
`corr_plain`, `corr_default`); a read outside coherence of a write that is coherence-before, but
does not happen before, a write of its own thread, allowed filtered and forbidden by the from-reads
form (`coWR_filtered`, `coWR_fromReads`); reads of a hidden write and of a later write, forbidden
filtered and allowed without the visibility axioms (`hidden_filterOnly`, `future_filterOnly`); and,
with every mode coherent, the filtered model is the unfiltered one on well-formed graphs.

{docstring FVM.Concurrency.RE.ecoCoherent}

{docstring FVM.Concurrency.Cat.visibilityAxioms}

{docstring FVM.Concurrency.RE.den_ecoCoherent}

{docstring FVM.Concurrency.Cat.cons_append_visibilityAxioms}

## `FVM.Libraries.Concurrency.Model.Scope`
%%%
tag := "graphs-and-models-fvmconcurrencymodelscope"
%%%

Places and scopes, the law of a scoped mode type and the wrapper that meets it, the agreement of
scopes read off the modes with scopes read off the thread numbers, and the order across proxies
along a bridging fence ({ref "graphs-and-models-scopes-places-and-proxies"}[Scopes, places and
proxies]).

- Definitions: {name}`FVM.Concurrency.Place.includes`, {name}`FVM.Concurrency.ModeClass.inScope`,
  {name}`FVM.Concurrency.ModeClass.ScopedApart`, {name}`FVM.Concurrency.Scoped`,
  {name}`FVM.Concurrency.Scoped.together`, {name}`FVM.Concurrency.Graph.PlacesAgree`,
  {name}`FVM.Concurrency.Lab.inScope`, {name}`FVM.Concurrency.Lab.inScopeAt`,
  {name}`FVM.Concurrency.RE.inScope`, {name}`FVM.Concurrency.RE.inScopeOf`,
  {name}`FVM.Concurrency.RE.viaProxy`, {name}`FVM.Concurrency.RE.bridgedBy`.
- Theorems: {name}`FVM.Concurrency.Place.includes_zero`,
  {name}`FVM.Concurrency.Place.includes_self`, {name}`FVM.Concurrency.Place.includes_comm`,
  {name}`FVM.Concurrency.ModeClass.inScope_comm`,
  {name}`FVM.Concurrency.ModeClass.inScope_of_place_eq`,
  {name}`FVM.Concurrency.ModeClass.inScope_of_scope_eq_zero`,
  {name}`FVM.Concurrency.Scoped.scopedApart`, {name}`FVM.Concurrency.Scoped.apart_def`,
  {name}`FVM.Concurrency.Scoped.inScope_eq`, {name}`FVM.Concurrency.Scoped.together_eq`,
  {name}`FVM.Concurrency.Scoped.apart_comm`, {name}`FVM.Concurrency.Scoped.apart_of_place_eq`,
  {name}`FVM.Concurrency.Scoped.apart_eq_of_noApart`,
  {name}`FVM.Concurrency.Lab.inScope_eq_inScopeAt`,
  {name}`FVM.Concurrency.RE.den_inScope_of_placesAgree`,
  {name}`FVM.Concurrency.RE.inScope_of_tid_eq`.

A scoped mode is classified as its base mode, through simp lemmas such as
{name}`FVM.Concurrency.Scoped.atomic_eq`, but for its scope, place and proxy, and for apartness.
Its apartness is symmetric, an instance of {name}`FVM.Concurrency.ModeClass.ApartSymm`, when that of
its base mode type is.

Tests: `FVM.Tests.Concurrency.Model.Scope`: scoped modes over the tests' memory orders, with places
of two coordinates, an outer and an inner group, and scopes `0`, `1` and `2`: apartness by scope and
by proxy, including a pair of different scopes; message passing across inner groups, forbidden at
scope `1` and allowed at scope `2`, where the flag's write and read are apart (`mp_cluster`,
`mp_block`); a fence that bridges proxy `0` to proxy `1` orders a write through `0` before a later
read through `1`, and one that bridges `1` to `0` does not (`bridge_stale`, `bridge_fresh`,
`other_stale`); and the agreement of both readings of scope on the message-passing graph.

{docstring FVM.Concurrency.Scoped}

{docstring FVM.Concurrency.ModeClass.ScopedApart}

{docstring FVM.Concurrency.RE.den_inScope_of_placesAgree}

{docstring FVM.Concurrency.RE.bridgedBy}

## `FVM.Libraries.Concurrency.Model.Split`
%%%
tag := "graphs-and-models-fvmconcurrencymodelsplit"
%%%

Split models, a step-checked part and a whole-run part, with over-approximation and
truncation-exactness ({ref "graphs-and-models-split-models-and-truncation-exactness"}[Split models
and truncation-exactness]).

- Definitions: {name}`FVM.Concurrency.SplitModel`, {name}`FVM.Concurrency.SplitModel.ofCat`,
  {name}`FVM.Concurrency.SplitModel.TruncExact`.
- Theorems: {name}`FVM.Concurrency.SplitModel.built_pre_of_cons`,
  {name}`FVM.Concurrency.SplitModel.safety_of_pre`,
  {name}`FVM.Concurrency.SplitModel.built_pre_of_cons_porf`,
  {name}`FVM.Concurrency.SplitModel.built_iff_of_fin`,
  {name}`FVM.Concurrency.SplitModel.TruncExact.built_iff`,
  {name}`FVM.Concurrency.SplitModel.TruncExact.porfc_acyclic`,
  {name}`FVM.Concurrency.SplitModel.cons_iff_built_pre`,
  {name}`FVM.Concurrency.SplitModel.Built.toPre`,
  {name}`FVM.Concurrency.SplitModel.truncExact_ofCat`.

Tests: `FVM.Tests.Concurrency.Model.Split`: `cons_iff_built_pre` on SC's split form; and a
split model whose whole-run part is not prefix-closed, where checking `pre ∧ fin` at every step
builds nothing although the graph is consistent, while building under `pre` and checking `fin` at
the end is exact.

{docstring FVM.Concurrency.SplitModel}

{docstring FVM.Concurrency.SplitModel.ofCat}

{docstring FVM.Concurrency.SplitModel.TruncExact}

{docstring FVM.Concurrency.SplitModel.built_pre_of_cons}

{docstring FVM.Concurrency.SplitModel.safety_of_pre}

{docstring FVM.Concurrency.SplitModel.built_pre_of_cons_porf}

## `FVM.Libraries.Concurrency.Model.SC`
%%%
tag := "graphs-and-models-fvmconcurrencymodelsc"
%%%

SC as a model of the language, its construction theorem, and the visibility of a write earlier in
program order ({ref "graphs-and-models-sequential-consistency"}[Sequential consistency]).

- Definitions: {name}`FVM.Concurrency.SC.cat`.
- Theorems: {name}`FVM.Concurrency.SC.built_iff`, {name}`FVM.Concurrency.SC.truncExact`,
  {name}`FVM.Concurrency.SC.sees_of_po`.

Tests: `FVM.Tests.Concurrency.Model.SC`: the construction theorem instantiated on a graph with
spawn, join and fences (`G0`), and the visibility of writes through thread creation and joins.

{docstring FVM.Concurrency.SC.cat}

{docstring FVM.Concurrency.SC.built_iff}

{docstring FVM.Concurrency.SC.sees_of_po}

## `FVM.Libraries.Concurrency.Model.Init`
%%%
tag := "graphs-and-models-fvmconcurrencymodelinit"
%%%

Initial values for sourceless reads as a step-checked condition, and SC over memories that start at
them ({ref "graphs-and-models-the-initial-state"}[The initial state]).

- Definitions: {name}`FVM.Concurrency.Graph.InitVal`, {name}`FVM.Concurrency.SplitModel.withInit`,
  {name}`FVM.Concurrency.SC.splitInit`.
- Theorems: {name}`FVM.Concurrency.Graph.InitVal.restrict`,
  {name}`FVM.Concurrency.SplitModel.TruncExact.withInit`.

Tests: `FVM.Tests.Concurrency.Model.Init`: a sourceless read of `x` that returns `0` satisfies
`InitVal (fun _ => 0)`; one that returns `1` does not, so SC over memories that start at `0` rejects
it while SC with any value for sourceless reads accepts it.

{docstring FVM.Concurrency.Graph.InitVal}

{docstring FVM.Concurrency.SplitModel.withInit}

{docstring FVM.Concurrency.SC.splitInit}

{docstring FVM.Concurrency.SplitModel.TruncExact.withInit}

## `FVM.Libraries.Concurrency.Model.Sink`
%%%
tag := "graphs-and-models-fvmconcurrencymodelsink"
%%%

The theorem that a new sink keeps a model of the language consistent, with the bound on the edges
that leave an event ({ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink]).

- Definitions: {name}`FVM.Concurrency.NewSink`, {name}`FVM.Concurrency.RE.Leaves`,
  {name}`FVM.Concurrency.Rel.SubOff`.
- Theorems: {name}`FVM.Concurrency.RE.leaves_filt`, {name}`FVM.Concurrency.RE.leaves_id`,
  {name}`FVM.Concurrency.RE.leaves_sb`, {name}`FVM.Concurrency.RE.leaves_po`,
  {name}`FVM.Concurrency.PoSink.po`, {name}`FVM.Concurrency.PoSink.sb`,
  {name}`FVM.Concurrency.Cat.cons_of_sink`, {name}`FVM.Concurrency.SC.axs_leaves`,
  {name}`FVM.Concurrency.RE.leaves_cau`, {name}`FVM.Concurrency.Cat.causalAx_leaves`.

Tests: `FVM.Tests.Concurrency.Model.Sink`: on `G0` (the model tests' graph with spawn, join and
fences: thread `0` initialises `x`, spawns threads `1` and `2`, joins both, and reads `x := 1`
written by thread `1` with release), thread `0` gets a new acquire read of `x` from the write
`x := 1`, last in the coherence order (`G1`).

{docstring FVM.Concurrency.NewSink}

{docstring FVM.Concurrency.RE.Leaves}

{docstring FVM.Concurrency.Rel.SubOff}

{docstring FVM.Concurrency.RE.leaves_sb}

{docstring FVM.Concurrency.RE.leaves_po}

{docstring FVM.Concurrency.Cat.cons_of_sink}

## `FVM.Libraries.Concurrency.Model.NoTear`
%%%
tag := "graphs-and-models-fvmconcurrencymodelnotear"
%%%

No tearing, no tearing among joint sources and no tearing in coherence, as step-checked conditions
({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location]).

- Definitions: {name}`FVM.Concurrency.Lab.agrp`, {name}`FVM.Concurrency.Lab.apos`,
  {name}`FVM.Concurrency.Lab.aacc`, {name}`FVM.Concurrency.Graph.aacc`,
  {name}`FVM.Concurrency.Graph.srcAcc`, {name}`FVM.Concurrency.Graph.NoTear`,
  {name}`FVM.Concurrency.Lab.jacc`, {name}`FVM.Concurrency.Graph.jsrc`,
  {name}`FVM.Concurrency.Graph.NoTearJ`, {name}`FVM.Concurrency.SplitModel.withNoTear`,
  {name}`FVM.Concurrency.SplitModel.withNoTearJ`, {name}`FVM.Concurrency.Graph.NoTearC`,
  {name}`FVM.Concurrency.SplitModel.withNoTearC`.
- Theorems: {name}`FVM.Concurrency.Graph.NoTear.noTearJ`,
  {name}`FVM.Concurrency.Graph.NoTear.restrict`,
  {name}`FVM.Concurrency.SplitModel.TruncExact.withNoTear`,
  {name}`FVM.Concurrency.Graph.NoTearJ.restrict`,
  {name}`FVM.Concurrency.SplitModel.TruncExact.withNoTearJ`,
  {name}`FVM.Concurrency.SplitModel.cons_restrict_withNoTear`,
  {name}`FVM.Concurrency.Graph.aacc_any_of_aacc`, {name}`FVM.Concurrency.Graph.NoTearC.restrict`,
  {name}`FVM.Concurrency.Graph.NoTearC.of_lab_rf_co`,
  {name}`FVM.Concurrency.SplitModel.TruncExact.withNoTearC`,
  {name}`FVM.Concurrency.SplitModel.cons_restrict_withNoTearC`.

Tests: `FVM.Tests.Concurrency.Model.NoTear`: event labels over two locations `x` (`0`) and `y`
(`1`), the modes the tests' memory orders paired with the group of the access and the event's
position in it (`GM`, `grp`, `gpos`): the events one access logs share its group. Two threads that
write the same group number are two accesses, so a read that takes `x` from one and `y` from the
other tears (`tornPer_not`, `tornPer_not'`). A plain torn read is kept at those modes, and rejected
at modes whose classifier names every mode untorn (`UM`). At modes whose apartness is one-sided
(`OM`), a source's joint access reads apartness with the write's mode first.

No tearing in coherence is tested with its extension, in
`FVM.Tests.Concurrency.Model.Extension.Group`.

{docstring FVM.Concurrency.Lab.agrp}

{docstring FVM.Concurrency.Lab.aacc}

{docstring FVM.Concurrency.Graph.NoTear}

{docstring FVM.Concurrency.Graph.NoTearJ}

{docstring FVM.Concurrency.Graph.NoTear.noTearJ}

{docstring FVM.Concurrency.Graph.NoTear.restrict}

{docstring FVM.Concurrency.SplitModel.TruncExact.withNoTear}

## `FVM.Libraries.Concurrency.Model.Lift`
%%%
tag := "graphs-and-models-fvmconcurrencymodellift"
%%%

A model's order over whole accesses: the lift of an expression over accesses, and single-copy
atomicity under it ({ref "graphs-and-models-whole-accesses-in-a-models-order"}[Whole accesses in a
model's order]).

- Definitions: {name}`FVM.Concurrency.Lab.group`, {name}`FVM.Concurrency.RE.sameAccess`,
  {name}`FVM.Concurrency.RE.otherAccess`, {name}`FVM.Concurrency.RE.liftAccess`.
- Theorems: {name}`FVM.Concurrency.RE.acyclic_liftAccess_iff`,
  {name}`FVM.Concurrency.RE.den_liftAccess_of_none`, {name}`FVM.Concurrency.RE.liftAccess_sub`,
  {name}`FVM.Concurrency.RE.comap_liftAccess`, {name}`FVM.Concurrency.RE.mem_of_den`,
  {name}`FVM.Concurrency.Graph.Wf.sees_of_liftAccess`,
  {name}`FVM.Concurrency.Graph.Wf.untorn_of_liftAccess`.

Tests: `FVM.Tests.Concurrency.Model.Lift`: cells for the halves of a word, modes that name the
access's group and the cell's position (`AM`, `grp`), and SC with its relation lifted (`scAcc`): per
cell SC accepts torn word reads, lifted it rejects them; the theorems applied on consistent graphs.

{docstring FVM.Concurrency.RE.liftAccess}

{docstring FVM.Concurrency.RE.acyclic_liftAccess_iff}

{docstring FVM.Concurrency.RE.den_liftAccess_of_none}

{docstring FVM.Concurrency.Graph.Wf.sees_of_liftAccess}

## `FVM.Libraries.Concurrency.Model.Check`
%%%
tag := "graphs-and-models-fvmconcurrencymodelcheck"
%%%

Whether a model of the relational language accepts a finite graph, decided by evaluation, in a proof
by `decide` or in a test ({ref "graphs-and-models-models-in-a-relational-language"}[Models in a
relational language]); and graphs written as lists: their threads, the pairs of their reads-from and
of their coherence. The decision covers all of consistency: values along reads-from, the rule for
sourceless reads and every axiom.

A relation on the graph's events is a list of rows of bits; a transitive closure is computed by
squaring and checked closed, and the rows of an expression whose closures pass the check are its
denotation. A closure that fails the check leaves the answer open (`okB` is false) rather than
wrong. `checkB` decides the closure checks and consistency at once: when it is true on a graph
from lists that `wfB` accepts, the graph is consistent (`cons_of_check`); once the closure checks
pass on a well-formed graph whose events are all listed, `consB` is exact both ways (`consB_iff`).
A name that ends in `B` computes with Booleans; where the name without it is a proposition or a
relation (`Wf`, `cons`, `holds`, `isR`), it is the Boolean that decides it.

- Definitions: {name}`FVM.Concurrency.Check.ev`, {name}`FVM.Concurrency.Check.evOk`,
  {name}`FVM.Concurrency.Check.evS`, {name}`FVM.Concurrency.Check.holdsB`,
  {name}`FVM.Concurrency.Check.okB`, {name}`FVM.Concurrency.Check.consB`,
  {name}`FVM.Concurrency.Check.checkB`, {name}`FVM.Concurrency.Check.mkG`,
  {name}`FVM.Concurrency.Check.coOf`, {name}`FVM.Concurrency.Check.wfB`.
- Theorems: {name}`FVM.Concurrency.Check.ev_spec`, {name}`FVM.Concurrency.Check.evS_eq`,
  {name}`FVM.Concurrency.Check.consB_iff`, {name}`FVM.Concurrency.Check.checkB_eq`,
  {name}`FVM.Concurrency.Check.wfB_iff`, {name}`FVM.Concurrency.Check.cons_of_check`; for a single
  axiom of a model, {name}`FVM.Concurrency.Check.holds_of_check` and
  {name}`FVM.Concurrency.Check.not_holds_of_check`.

Tests: `FVM.Tests.Concurrency.Model.Check`: each definition, on rows of bits or on small graphs,
among them message passing with the outcome that SC allows and one that it forbids, decided.

{docstring FVM.Concurrency.Check.ev}

{docstring FVM.Concurrency.Check.ev_spec}

{docstring FVM.Concurrency.Check.consB_iff}

{docstring FVM.Concurrency.Check.mkG}

{docstring FVM.Concurrency.Check.cons_of_check}

## `FVM.Libraries.Concurrency.Model.Litmus`
%%%
tag := "graphs-and-models-fvmconcurrencymodellitmus"
%%%

Whether a model allows an outcome of a small concurrent program, a litmus test, decided with
`Model.Check`. The outcome is given by the program's threads, whose labels fix the values read, and
by the coherence pairs that its final values require. The verdict lists every choice of reads-from
whose sources write the values read and every orientation of coherence between writes to one
location, which covers every well-formed graph with values along reads-from that the rule for
sourceless reads accepts ({name FVM.Concurrency.Check.Litmus.complete}`Litmus.complete`), and
judges each; a choice whose closure check fails leaves the verdict undecided. The enumeration is in
`FVM.Concurrency.Check.Litmus`, apart from the
names that opening `FVM.Concurrency.Check` brings into scope.

- Definitions: {name}`FVM.Concurrency.Check.Allowed`, {name}`FVM.Concurrency.Check.verdict`.
- Theorems: {name}`FVM.Concurrency.Check.allowed_of_verdict`,
  {name}`FVM.Concurrency.Check.not_allowed_of_verdict`,
  {name}`FVM.Concurrency.Check.Litmus.complete`.

Tests: `FVM.Tests.Concurrency.Model.Litmus`: verdicts on small programs; the tests of the models
decide their litmus outcomes with this module.

{docstring FVM.Concurrency.Check.verdict}

## `FVM.Libraries.Concurrency.Model.Infinite`
%%%
tag := "graphs-and-models-fvmconcurrencymodelinfinite"
%%%

Consistency of possibly infinite graphs for the models of the language and for split models
({ref "graphs-and-models-infinite-graphs"}[Infinite graphs]).

- Definitions: {name}`FVM.Concurrency.SplitModel.InfCons`.
- Theorems: {name}`FVM.Concurrency.Cat.cons_empty`, {name}`FVM.Concurrency.Cat.adm_consistentInf`,
  {name}`FVM.Concurrency.Cat.readsEvents`, {name}`FVM.Concurrency.Cat.consistentInf_ofGraph`,
  {name}`FVM.Concurrency.SplitModel.adm_ofCat`, {name}`FVM.Concurrency.SplitModel.infCons_ofGraph`,
  {name}`FVM.Concurrency.SC.adm`.

Tests: `FVM.Tests.Concurrency.Model.Infinite`: on a finite graph `ConsistentInf` of a cat model
is the model; consistency of possibly infinite graphs is admissible for SC.

{docstring FVM.Concurrency.SplitModel.InfCons}

{docstring FVM.Concurrency.Cat.cons_empty}

{docstring FVM.Concurrency.Cat.adm_consistentInf}

{docstring FVM.Concurrency.Cat.readsEvents}

## `FVM.Libraries.Concurrency.Model.Extension.Extend`
%%%
tag := "graphs-and-models-fvmconcurrencymodelextensionextend"
%%%

Extension by a read, an update, a write, a fence or an observable event, for SC with initial
values, and a source for a read of every location
({ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink]).

- Definitions: {name}`FVM.Concurrency.ExtOk`.
- Theorems: {name}`FVM.Concurrency.newSink_snoc`, {name}`FVM.Concurrency.poSink_snoc`,
  {name}`FVM.Concurrency.valOk_snoc`, {name}`FVM.Concurrency.initVal_snoc`,
  {name}`FVM.Concurrency.SC.snoc_pre_of_sink`, {name}`FVM.Concurrency.snoc_pre`,
  {name}`FVM.Concurrency.exists_readSrc`.

Tests: `FVM.Tests.Concurrency.Model.Extension.Extend`: on `G0` (the model tests' graph with
spawn, join and fences: thread `0` initialises `x`, spawns threads `1` and `2`, joins both, and
reads `x := 1` written by thread `1`), SC with initial values accepts the graph
(`pre_of_forbidden`), every location has a source (`exists_readSrc`), and a new read by thread `0`
from it, or a new write, keeps the graph consistent (`snoc_pre`).

{docstring FVM.Concurrency.ExtOk}

{docstring FVM.Concurrency.newSink_snoc}

{docstring FVM.Concurrency.poSink_snoc}

{docstring FVM.Concurrency.valOk_snoc}

## `FVM.Libraries.Concurrency.Model.Extension.OneThread`
%%%
tag := "graphs-and-models-fvmconcurrencymodelextensiononethread"
%%%

On one thread, every read sees the latest earlier write, under SC and under every model with no
two-event cycle of program order and communication
({ref "graphs-and-models-one-thread-sees-the-latest-write"}[One thread sees the latest write]).

- Definitions: {name}`FVM.Concurrency.SeesLatest`, {name}`FVM.Concurrency.regs`,
  {name}`FVM.Concurrency.Graph.NoPoCom`, {name}`FVM.Concurrency.oneThreadRf`.
- Theorems: {name}`FVM.Concurrency.seesLatest_of_graph`,
  {name}`FVM.Concurrency.seesLatest_of_noPoCom`, {name}`FVM.Concurrency.SC.noPoCom`,
  {name}`FVM.Concurrency.cons_oneThreadRf`, {name}`FVM.Concurrency.readSrc_last`,
  {name}`FVM.Concurrency.seesLatestR_of_noPoCom`, {name}`FVM.Concurrency.readSrc_last_of_noPoCom`,
  {name}`FVM.Concurrency.readSrc_value_unique`.

Tests: `FVM.Tests.Concurrency.Model.Extension.OneThread`: on one thread,
`x := 1; x := 2; r := x` is consistent under SC with initial values exactly when the read returns
`2` (`cons_oneThreadRf`, `seesLatest_of_graph`); a read with no earlier write returns the initial
value.

{docstring FVM.Concurrency.SeesLatest}

{docstring FVM.Concurrency.regs}

{docstring FVM.Concurrency.Graph.NoPoCom}

{docstring FVM.Concurrency.seesLatest_of_graph}

{docstring FVM.Concurrency.seesLatest_of_noPoCom}

{docstring FVM.Concurrency.SC.noPoCom}

## `FVM.Libraries.Concurrency.Model.Extension.Update`
%%%
tag := "graphs-and-models-fvmconcurrencymodelextensionupdate"
%%%

Extension by an update or a fence, the inconsistency under SC of an update appended reading from a
write that is not last in the coherence order, and keys for the coherence order
({ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink]).

- Definitions: {name}`FVM.Concurrency.DenseKeys`.
- Theorems: {name}`FVM.Concurrency.ExtOk.update`, {name}`FVM.Concurrency.ExtOk.fence`,
  {name}`FVM.Concurrency.ExtOk.obs`, {name}`FVM.Concurrency.not_pre_snoc_upd`,
  {name}`FVM.Concurrency.snoc_upd_atomicity`, {name}`FVM.Concurrency.snoc_upd_atomicity_none`,
  {name}`FVM.Concurrency.nat_not_denseKeys`.

Tests: `FVM.Tests.Concurrency.Model.Extension.Update`: an update that reads the coherence-last
write keeps a graph consistent under SC; one that reads an earlier write, or the initial value after
a write, breaks atomicity when appended coherence-last, and the same graphs with the update placed
between or below the writes are consistent, which a decoder can offer only with keys between and
below existing ones (`Rat` has them, `Nat` not).

{docstring FVM.Concurrency.DenseKeys}

{docstring FVM.Concurrency.ExtOk.update}

{docstring FVM.Concurrency.ExtOk.fence}

{docstring FVM.Concurrency.ExtOk.obs}

## `FVM.Libraries.Concurrency.Model.Extension.Group`
%%%
tag := "graphs-and-models-fvmconcurrencymodelextensiongroup"
%%%

Extension by the events of one access, one after the other, and no tearing kept by it
({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location]).

- Definitions: {name}`FVM.Concurrency.Graph.snocs`, {name}`FVM.Concurrency.ExtList`,
  {name}`FVM.Concurrency.SrcReads`, {name}`FVM.Concurrency.AccReads`.
- Theorems: {name}`FVM.Concurrency.ExtList.snocs_pre`, {name}`FVM.Concurrency.ExtList.preserve`,
  {name}`FVM.Concurrency.ExtList.take`, {name}`FVM.Concurrency.ExtList.of_distinct`,
  {name}`FVM.Concurrency.ExtOk.snoc_other`, {name}`FVM.Concurrency.noTear_snocs`,
  {name}`FVM.Concurrency.srcReads_of_next`, {name}`FVM.Concurrency.SrcReads.snoc`,
  {name}`FVM.Concurrency.noTear_snoc`, {name}`FVM.Concurrency.ExtList.snocs_pre_noTear`,
  {name}`FVM.Concurrency.accReads_of_next`, {name}`FVM.Concurrency.noTearJ_snocs`,
  {name}`FVM.Concurrency.noTearJ_snoc`, {name}`FVM.Concurrency.AccReads.snoc`,
  {name}`FVM.Concurrency.noTearC_snocs`, {name}`FVM.Concurrency.Graph.mem_snocs`,
  {name}`FVM.Concurrency.Graph.lab_rf_snocs_new`, {name}`FVM.Concurrency.Graph.rf_snocs_of_mem`,
  {name}`FVM.Concurrency.Graph.co_snocs_of_mem`.

Tests: `FVM.Tests.Concurrency.Model.Extension.Group`: event labels over `x` (`0`) and `y`
(`1`), modes paired with the group of the access and the position in it
(`FVM.Tests.Concurrency.Model.NoTear`, `GM`, `grp`, `gpos`).

No tearing in coherence: a read that takes `x` from a plain write and `y` from a later atomic access
tears (`tornInitP_notC`), though no tearing among joint sources accepts it (`tornInitP_noTearJ`); a
read whose source at `x` is no write meets it (`noSrcP_noTearC`), and so does one that takes `y`
from an access and `x` from a later write to `x` alone (`shadowP_noTearC`), which no tearing rejects
(`shadowP_not`); the read access of `GW`, whose sources no write follows in the coherence order,
extends it under SC with no tearing in coherence, through {name}`FVM.Concurrency.noTearC_snocs`.

{docstring FVM.Concurrency.Graph.snocs}

{docstring FVM.Concurrency.ExtList}

{docstring FVM.Concurrency.SrcReads}

{docstring FVM.Concurrency.ExtList.snocs_pre}

## `FVM.Libraries.Concurrency.Model.Extension.JointUpd`
%%%
tag := "graphs-and-models-fvmconcurrencymodelextensionjointupd"
%%%

SC's variant with update atomicity among joint sources, in three readings, and the joint-source
relations that a model's variant is built from
({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location]).

- Definitions: {name}`FVM.Concurrency.JointRel`, {name}`FVM.Concurrency.RE.frU`,
  {name}`FVM.Concurrency.RE.ordJ`, {name}`FVM.Concurrency.JointRel.event`,
  {name}`FVM.Concurrency.Lab.jointSrc`, {name}`FVM.Concurrency.JointRel.acc`,
  {name}`FVM.Concurrency.RE.wholeAcc`, {name}`FVM.Concurrency.RE.sameAccB`,
  {name}`FVM.Concurrency.JointRel.any`, {name}`FVM.Concurrency.SC.catJ`,
  {name}`FVM.Concurrency.RE.atomicityJ`, {name}`FVM.Concurrency.JointRel.Bounded`.
- Theorems: {name}`FVM.Concurrency.SC.cons_mono`, {name}`FVM.Concurrency.JointRel.acc_sub_event`,
  {name}`FVM.Concurrency.SC.cons_acc`, {name}`FVM.Concurrency.SC.cons_J`,
  {name}`FVM.Concurrency.SC.pre_J`, {name}`FVM.Concurrency.SC.noPoComJ`,
  {name}`FVM.Concurrency.SC.snoc_preJ`, {name}`FVM.Concurrency.ExtList.snocs_preJ`,
  {name}`FVM.Concurrency.JointRel.event_bounded`, {name}`FVM.Concurrency.JointRel.any_bounded`.

Tests: `FVM.Tests.Concurrency.Model.Extension.JointUpd`: at the tests' modes (`Mo`, no apart
modes: a source is joint when it is atomic); at modes whose apartness is one-sided (`OM`), joint
sources read apartness with the write's mode first, and at every mode type a joint source is an
atomic source of synchronising reads-from.

With every source joint (`scAny`), SC's variant rejects `GA`, whose update reads a plain write, and
accepts `GC`, whose update reads no write, with sourceless reads allowed; SC is fit in order, and so
is its variant event by event and with every source joint. RC11's and coherence-only's variants with
every source joint are tested in `FVM.Tests.Memory.WeakModels.Extension.JointUpd` (`rcAny`,
`cohAny`).

{docstring FVM.Concurrency.JointRel}

{docstring FVM.Concurrency.RE.frU}

{docstring FVM.Concurrency.RE.ordJ}

{docstring FVM.Concurrency.SC.cons_mono}

{docstring FVM.Concurrency.JointRel.acc_sub_event}

## `FVM.Libraries.Concurrency.Model.Extension.Fit`
%%%
tag := "graphs-and-models-fvmconcurrencymodelextensionfit"
%%%

The bundles that a language bound to a model asks for, also on the labels it admits, and SC's
fitness ({ref "graphs-and-models-how-the-parts-fit"}[How the parts fit]).

- Definitions: {name}`FVM.Concurrency.SplitModel.FitW`, {name}`FVM.Concurrency.SplitModel.Fit`,
  {name}`FVM.Concurrency.Lab.AdmBy`, {name}`FVM.Concurrency.Graph.AdmBy`,
  {name}`FVM.Concurrency.SeesLatestR`, {name}`FVM.Concurrency.SplitModel.FitWOn`,
  {name}`FVM.Concurrency.SplitModel.SnocPreOn`.
- Theorems: {name}`FVM.Concurrency.SC.fit`, {name}`FVM.Concurrency.SC.fitJ`,
  {name}`FVM.Concurrency.SplitModel.readsEvents_withNoTear`,
  {name}`FVM.Concurrency.SplitModel.readsEvents_withNoTearJ`,
  {name}`FVM.Concurrency.SplitModel.readsEvents_withNoTearC`,
  {name}`FVM.Concurrency.SplitModel.FitW.fitWOn`,
  {name}`FVM.Concurrency.SplitModel.FitWOn.snocPreOn`.

Tests: no module of its own; `FVM.Tests.Concurrency.Model.Extension.JointUpd` instantiates its
bundles, and `FVM.Tests.Memory.Binding.Request` its fitness for admitted labels.

{docstring FVM.Concurrency.SplitModel.FitW}

{docstring FVM.Concurrency.SplitModel.Fit}

{docstring FVM.Concurrency.SC.fit}

## `FVM.Libraries.Concurrency.Model.Barrier`
%%%
tag := "graphs-and-models-fvmconcurrencybarrierorder"
%%%

The barrier edges in program order and in SC's order
({ref "graphs-and-models-sequential-consistency"}[Sequential consistency]), and a rank criterion for
program order's acyclicity.

- Theorems: {name}`FVM.Concurrency.Graph.barE_of_drop`,
  {name}`FVM.Concurrency.Graph.not_barE_of_arrive_unsync`,
  {name}`FVM.Concurrency.Graph.not_barE_of_unsync`,
  {name}`FVM.Concurrency.SC.sees_across_bar`, {name}`FVM.Concurrency.bar_sub_ord`,
  {name}`FVM.Concurrency.Graph.po_acyclic_of_rank`.

Tests: `FVM.Tests.Concurrency.Model.Barrier`: message passing across a barrier forbids the weak
outcome under SC and allows it without the barrier; a synchronising drop orders like a synchronising
arrival, an unsynchronised one orders nothing; the graph is well formed, its program order acyclic
by a rank, and a leave before its thread's arrival is not, closing a cycle of program order, while
two arrivals of one thread at a phase, a leave of a phase its thread never arrived at and two
leaves of one phase keep a graph well formed; and no barrier edge leaves a leave, an unsynchronised
drop or an arrival whose phase no thread has left.

{docstring FVM.Concurrency.Graph.barE_of_drop}

{docstring FVM.Concurrency.SC.sees_across_bar}

## Using graphs and models
%%%
tag := "graphs-and-models-using-graphs-and-models"
%%%

What a language that builds on the two libraries has, what it gets, and the declarations that give
it;
{ref "graphs-and-models-how-the-parts-fit"}[How the parts fit] shows instead how the results
connect.

:::table +header
*
  * you have
  * you get
  * how
*
  * a language's access modes, locations, values and observable payloads
  * the type of its execution graphs, with program order across thread operations
  * {name}`FVM.Concurrency.Graph`, its event labels {name}`FVM.Concurrency.Lab`;
    {name}`FVM.Concurrency.Graph.po`, {name}`FVM.Concurrency.Graph.Wf`
*
  * the classifiers of the language's modes
  * every model that reads modes through them, apartness read with a write's mode first, in either
    order under the law that it is symmetric; with a map onto another mode type, a model over that
    type read on the language's graphs, its pull-back
  * an instance of {name}`FVM.Concurrency.ModeClass`, and, for either order, of
    {name}`FVM.Concurrency.ModeClass.ApartSymm`; {name}`FVM.Concurrency.Lab.mapMd`,
    {name}`FVM.Concurrency.Cat.cons_mapMd`
*
  * an instruction set's events beyond explicit accesses: implicit accesses, system events, finer
    fence classes, context synchronisation, the instruction of each event
  * relations that count events by kind, and a fence order by kind that is the fence order by
    direction on a graph whose accesses and fences all have the default kind
  * {name}`FVM.Concurrency.EventKind`, {name}`FVM.Concurrency.AccKind`;
    {name}`FVM.Concurrency.RE.ofKind`, {name}`FVM.Concurrency.RE.fencedOfKind`,
    {name}`FVM.Concurrency.RE.den_fencedOfKind`, {name}`FVM.Concurrency.RE.sameInstruction`
*
  * atomic accesses outside coherence
  * coherence axioms filtered to coherent events, and the visibility axioms over happens-before;
    with every mode coherent, the filtered relations are the unfiltered ones on a well-formed graph
  * {name}`FVM.Concurrency.RE.coherentOn`, {name}`FVM.Concurrency.RE.ecoCoherent`,
    {name}`FVM.Concurrency.Cat.visibilityAxioms`; {name}`FVM.Concurrency.RE.den_ecoCoherent`,
    {name}`FVM.Concurrency.Cat.cons_append_visibilityAxioms`
*
  * scopes, the places of the issuing threads, and proxies
  * a mode type whose apartness folds in scopes and proxies, so that every model that reads
    apartness respects them; scopes read off the modes, which agree with those read off the thread
    numbers through a geometry when every mode carries its thread's place
  * {name}`FVM.Concurrency.Scoped`, {name}`FVM.Concurrency.Scoped.scopedApart`;
    {name}`FVM.Concurrency.Graph.PlacesAgree`,
    {name}`FVM.Concurrency.RE.den_inScope_of_placesAgree`; {name}`FVM.Concurrency.RE.bridgedBy`
*
  * axioms on relations between events, and a rule for sourceless reads
  * a graph model, prefix-closed with no proof of its own
  * {name}`FVM.Concurrency.Cat`, {name}`FVM.Concurrency.Cat.toModel`;
    {name}`FVM.Concurrency.Cat.prefixClosed`
*
  * a model of the relational language, and a finite graph written as lists: its threads, its
    reads-from pairs and its coherence pairs
  * the graph's well-formedness and consistency, decided by evaluation, once the closure checks
    pass
  * {name}`FVM.Concurrency.Check.mkG`, {name}`FVM.Concurrency.Check.wfB`,
    {name}`FVM.Concurrency.Check.checkB`; {name}`FVM.Concurrency.Check.wfB_iff`,
    {name}`FVM.Concurrency.Check.cons_of_check`, {name}`FVM.Concurrency.Check.consB_iff`
*
  * spawns, arrivals or drops that synchronise with nothing, or detaches
  * the causal edges that every run puts on them, with no visibility, and the causal axiom, which
    keeps a read from taking a write that every run makes after it and changes no verdict on a
    graph without such events
  * {name}`FVM.Concurrency.Graph.cau`, {name}`FVM.Concurrency.Cat.causalAx`;
    {name}`FVM.Concurrency.Cat.cons_append_causalAx_iff`
*
  * a prefix-closed, porf-acyclic graph model
  * its well-formed consistent graphs, exactly those built one event at a time
  * {name}`FVM.Concurrency.Built`, {name}`FVM.Concurrency.built_iff`; for a model of the
    relational language with an axiom `acyclic r` whose closure contains program order and
    reads-from, and the causal axiom, porf-acyclicity, {name}`FVM.Concurrency.Cat.porfAcyclic_of`
*
  * conditions checked at every step, and conditions on whole runs
  * a split model: when its first part is porf-acyclic, what holds of every graph built under that
    part holds of every well-formed consistent graph; when it is truncation-exact, checking both
    parts at every step builds exactly the well-formed consistent graphs, whose program order,
    reads-from and causal edges are acyclic together
  * {name}`FVM.Concurrency.SplitModel`, {name}`FVM.Concurrency.SplitModel.safety_of_pre`,
    {name}`FVM.Concurrency.SplitModel.TruncExact.built_iff`,
    {name}`FVM.Concurrency.SplitModel.TruncExact.porfc_acyclic`; for a porf-acyclic model of the
    relational language with no whole-run part, {name}`FVM.Concurrency.SplitModel.ofCat`,
    {name}`FVM.Concurrency.SplitModel.truncExact_ofCat`
*
  * the initial value of each location
  * sourceless reads that return it, a step-checked condition that keeps truncation-exactness
  * {name}`FVM.Concurrency.Graph.InitVal`, {name}`FVM.Concurrency.SplitModel.withInit`,
    {name}`FVM.Concurrency.SplitModel.TruncExact.withInit`
*
  * accesses wider than a location: each event's access group and position in its access, and the
    untorn modes
  * no tearing, a step-checked condition that keeps truncation-exactness
  * {name}`FVM.Concurrency.Graph.NoTear`, {name}`FVM.Concurrency.SplitModel.withNoTear`,
    {name}`FVM.Concurrency.SplitModel.TruncExact.withNoTear`
*
  * untorn accesses wider than a location that must not tear across plain writes either: each
    event's access group and position in its access, and the untorn modes
  * no tearing in coherence, a step-checked condition that keeps truncation-exactness, kept by a
    new access whose sources no write follows in the coherence order
  * {name}`FVM.Concurrency.Graph.NoTearC`, {name}`FVM.Concurrency.SplitModel.withNoTearC`,
    {name}`FVM.Concurrency.SplitModel.TruncExact.withNoTearC`, {name}`FVM.Concurrency.noTearC_snocs`
*
  * a model of the relational language whose axioms pass the sink theorem's bound
  * a consistent graph stays consistent when a sink is appended, if its values follow reads-from
    and its sourceless reads obey the rule
  * {name}`FVM.Concurrency.RE.Leaves`, {name}`FVM.Concurrency.Cat.cons_of_sink`
*
  * a well-formed graph consistent under SC with initial values, and a thread that nothing joins
  * a next event that keeps it well formed and consistent: a read or an update of the last write
    in the coherence order at its location, or of the initial value when the location has no
    write; a write; a fence or an observable event
  * {name}`FVM.Concurrency.snoc_pre`, with the cases {name}`FVM.Concurrency.ExtOk.read`,
    {name}`FVM.Concurrency.ExtOk.update`, {name}`FVM.Concurrency.ExtOk.write`,
    {name}`FVM.Concurrency.ExtOk.fence`, {name}`FVM.Concurrency.ExtOk.obs`; a read's source at
    every location, {name}`FVM.Concurrency.exists_readSrc`
*
  * a well-formed one-thread graph with no communication edge against program order, whose values
    follow reads-from and whose sourceless reads return the initial value
  * every read returns the value of the latest earlier write to its location, or the initial value
  * {name}`FVM.Concurrency.Graph.NoPoCom`, {name}`FVM.Concurrency.seesLatest_of_noPoCom`; for SC,
    {name}`FVM.Concurrency.seesLatest_of_graph`
*
  * a model of the relational language, and a chain of possibly infinite graphs, each consistent
  * a consistent supremum; on a well-formed finite graph, consistency of possibly infinite graphs
    is the model itself
  * {name}`FVM.Concurrency.ConsistentInf`, {name}`FVM.Concurrency.Cat.adm_consistentInf`,
    {name}`FVM.Concurrency.Cat.consistentInf_ofGraph`
*
  * a language bound to a model, judged in order or on whole runs
  * the bundle of what it asks of the model, to take as a hypothesis; SC with initial values meets
    the in-order bundle, and so does SC's variant that keeps update atomicity only towards joint
    source writes, with joint sources decided event by event or with every source joint
  * {name}`FVM.Concurrency.SplitModel.Fit`, {name}`FVM.Concurrency.SplitModel.FitW`;
    {name}`FVM.Concurrency.SC.fit`; {name}`FVM.Concurrency.SC.catJ`, {name}`FVM.Concurrency.SC.fitJ`
    (for every source joint, with {name}`FVM.Concurrency.JointRel.any` and
    {name}`FVM.Concurrency.JointRel.any_bounded`)
*
  * checks that report instead of rejecting
  * flags, which a graph raises; a flag raised on a prefix stays raised on the graph
  * {name}`FVM.Concurrency.Cat.Raises`, {name}`FVM.Concurrency.Cat.Raises.of_restrict`
*
  * a well-formed graph consistent under SC, with barriers
  * a read after a leave of a phase sees every write to its location made before a synchronising
    arrival at the phase or a synchronising drop the leave follows: it reads from that write or from
    a later one in the coherence order
  * {name}`FVM.Concurrency.SC.sees_across_bar`
:::
