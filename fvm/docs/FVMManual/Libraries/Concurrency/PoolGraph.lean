import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.Model
import FVM.Libraries.Concurrency.PoolGraph

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The graph of a pool run" =>
%%%
tag := "pool-graph"
%%%

This library, `Concurrency.PoolGraph`, lets a graph model judge the pool's runs. The
{ref "pool-layer"}[pool] gives threads that share a memory a run: one run log of events, each tagged
with its thread, judged by a model of runs ({ref "pool-layer-models-of-runs"}[Models of runs]). A
graph model judges an execution graph instead: each thread's events in program order, the write that
each read takes its value from (reads-from), and the order of the writes to each location (the
coherence order) ({ref "graphs-and-models-events-and-graphs"}[Events and graphs]). So the library
reads the graph of a pool run off the run.

The library builds on the pool and on the execution graphs of
{ref "graphs-and-models"}[Graphs and models]. In the core, it builds on the trace layer, for its
maps of a run's events, and on the memory layer, over whose memory models it defines a memory that
records its accesses.

A language that uses a graph model may judge its runs in order, checking the graph at each step
rather than once at the end, so that a run stops at the step that goes wrong
({ref "graphs-and-models-graph-models"}[Graph models]). The library also proves part of what that
needs.

Two facts stand in the way. A request to the memory emits no event of its own: the pool emits only
what its hook reads off the memory, and a memory model need not record what an operation accessed,
so a run need not show which accesses its threads made
({ref "pool-layer-memory-events-in-the-run"}[Memory events in the run]). And a
run log's order does not say which write a read takes its value from.

The chapter has two parts:

:::table +header
*
  * part
  * what it gives
*
  * From a run to its graph
  * a memory that records its accesses; a run for a computation that may not end; the graph, read
    off keys that the accesses carry, whose program order and causal edges go forward in the run
*
  * Judging runs by a graph model
  * a graph model as a model of runs, and what judging in order needs
:::

The {ref "pool-graph-reference"}[reference] lists the modules. A pass that computes a
happens-before of its own and the races it finds, one event at a time along a run, is the library
{ref "races"}[Races along a run].

*The running example.* The pool's example recurs in every part of the chapter. Thread `root`
spawns a thread `c`, then writes `1` to a cell `x`, while `c` reads `x`. In the run of interest,
`c` reads `1` from `root`'s write before that write appears in the run log:
`root: spawn c · c: read x = 1 · root: write x 1`. The read can return `1` early because its value
comes from `c`'s oracle, the source of the answers to its choices
({ref "effects-layer-reading-an-oracle-by-index"}[Reading an oracle by index]), not from a cell.
Sequential consistency (SC), under which a run's result is that of one interleaving
({ref "graphs-and-models-sequential-consistency"}[Sequential consistency]), allows the outcome:
only the run log's order puts the read first.

```lean -show
namespace PoolGraphChapter
```

```lean
open FVM.Concurrency
```

# From a run to its graph
%%%
tag := "pool-graph-from-a-run-to-its-graph"
%%%

A pool run reaches its graph in three steps: the memory records its accesses, a run that may not
end becomes one that a model can judge, and the graph is read off the run.

## The logging memory
%%%
tag := "pool-graph-the-logging-memory"
%%%

A graph model judges accesses, but nothing in the memory model's type class says what an operation
read or wrote ({ref "memory-layer-memory-models"}[Memory models]). The pool reads memory events off
the memory through its hook, a function of the memory before and after a step
({ref "pool-layer-memory-events-in-the-run"}[Memory events in the run]), so the memory must keep its
accesses where the hook can read them.

An _access_ ({name}`FVM.Concurrency.Access`) is a read with the value read, a write with the value
written, an update (one access that reads a value and writes another), or a fence, each with the
language's access mode. The type class {name}`FVM.Concurrency.MemEvents` gives the accesses of an
operation, from the state before it, its answer and the state after.

Its laws, {name}`FVM.Concurrency.LawfulMemEvents`, keep each access inside the operation's
footprint, the cells it may read and write, and make the accesses depend only on what the operation
may read. The second keeps read determinism: the logging memory, defined next, adds the accesses to
the response, which may depend only on what the request reads. The accesses and their laws form type
classes apart from the memory model's, since a sequential language needs none of them.

The _logging memory_ {name}`FVM.Concurrency.Logged` wraps a memory model. Its state adds an _access
log_: the accesses performed so far, oldest first. An operation that succeeds appends its accesses
to it, and the hook is what a step added ({name}`FVM.Concurrency.Logged.delta`). In the example,
`root`'s write appends a write of `1` to `x`, which the hook emits as `root`'s memory event.

The wrapper is set up so that proofs about the memory carry over:

- *The memory's laws are kept.* The logging memory has the frame laws whenever the memory has
  them, and read determinism when the memory has it and its accesses obey their laws
  ({ref "memory-layer-the-laws"}[The laws]).
- *The access log is in the global part.* No cell or record owns it, so it lies in the global
  part, the state that no item of the memory owns ({ref "memory-layer-memory-models"}[Memory
  models]), and a request may only extend it. The cost: read determinism and transport, which
  compare states with the same global part ({ref "memory-layer-read-determinism-and-transport"}[Read
  determinism and transport]), then compare only states with the same history of accesses.
- *A failing operation logs nothing,* having no state to append to. A model that judges a failed
  request reads it from the language's failing step.

A model judges the accesses the memory logs, and nothing here relates them to what its cells hold.
Two facts would: that a logged value is the value its cell holds, and that every write is logged.
They are the language's to state and prove, since they depend on how it stores values in cells and
on which state changes it counts as accesses. The first holds only of a memory whose reads return
their cells' contents: in the example, `c`'s read logs the oracle's `1` before `root` writes it.

The graph is read off the run log, not off the access log, and one equation says that the run log
holds what the access log gained. Along any interleaving over the logging memory, with its hook as
the pool's, the access log is the starting access log followed by the run's memory events
({name}`FVM.Concurrency.Reach.log_eq`). No theorem of the library uses it. It assumes that each
step only appends to the access log, which a step that set the whole memory state through its lens
could break ({ref "memory-layer-a-lens-onto-the-memory"}[A lens onto the memory]).

## The run of a stream
%%%
tag := "pool-graph-the-run-of-a-stream"
%%%

A pool run that never halts diverges with its whole stream: its trace is a partial stream, in which
each index holds an event or is not known yet ({ref "bases-events-histories-and-streams"}[Events,
histories and streams]). A model of runs judges a {name}`FVM.Concurrency.Run`: a finite run log, or
an infinite stream known at every index. So a diverging computation's trace must be read as one.

A partial stream may have a _gap_, an unknown index before a known one, as a stream written by hand
may. The _known part_ of a stream ({name}`FVM.Str.known`) is the stream up to its first gap,
and the _run of a stream_ ({name}`FVM.Concurrency.Run.ofStr`) is its known part: a finite run when
the known part ends, an infinite one otherwise. Whether the known part ends cannot be decided, so
the definition is classical.

The pool's runs lose nothing to this reading. A loop whose every step emits a trace without gaps
has none ({ref "trace-layer-traces-without-gaps"}[Traces without gaps]), so a pool run has none,
and a stream without gaps is its own known part.

The finite prefixes of the run of a stream are exactly the stream's known prefixes, its first `n`
events when all of them are known ({name}`FVM.Concurrency.Run.ofStr_isPrefix`). So a safety
property, a model checked event by event, accepts the run of a stream exactly when it accepts each
known prefix ({name}`FVM.Concurrency.IsSafety.ofStr_iff`). A model that is not a safety property
still gets the whole run, such as one that accepts the crossed reads of
{ref "graphs-and-models"}[Graphs and models], where each of two threads reads the other's write:
every run log has a prefix that ends at a read before its source write
({ref "pool-layer-models-of-runs"}[Models of runs]).

## Reading the graph off the keys
%%%
tag := "pool-graph-reading-the-graph-off-the-keys"
%%%

The graph takes thread `t`'s events from the run log's projection on `t`, its events in run order
({ref "pool-layer-threads-in-a-run-log"}[Threads in a run log]); program order follows. Reads-from
and the coherence order cannot follow the run's order: they would exclude outcomes that some models
allow ({ref "pool-layer-events-and-runs"}[Events and runs]).

They come from keys instead. Each write carries a _coherence key_, and each read names a _source
key_, the coherence key of the write it reads from. Whoever chooses the keys thereby chooses the
coherence order, not the run's order: with keys from a dense order, a new write can take any place
among the writes already there.

The thread's oracle chooses the keys where the memory model leaves them open. A memory's handler is
deterministic, so such a choice is an argument of the request
({ref "memory-layer-operations-and-the-handler"}[Operations and the handler]), and the memory
records it in the access it logs. A memory that leaves no choice open gives the keys itself.

A key names a write without its place in its thread, which neither the oracle nor the memory knows.
The language puts the keys in its mode type and gives the library two
functions that read them off a mode: `rsrc`, a read's source key, and `wkey`, a write's coherence
key. A model reads a mode only through its classifiers
({ref "graphs-and-models-access-modes"}[Access modes]), so the keys need no field of their own in an
access or an event label, and the model never sees them.

This is how `c` reads `1` before `root`'s write is in the run log: its oracle answers the value `1`
and the key `7`, and the memory records the read without looking for a write with that key. The
graph then records the choice: there the read reads from `root`'s write, which carries key `7`,
whatever the run log's order. Well-formedness does not ask that a read return its source write's
value. Every model written in the relational language of `Concurrency.Model`
({ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language]) checks
that as part of consistency ({name}`FVM.Concurrency.Graph.ValOk`).

The graph of a pool run ({name}`FVM.Concurrency.poolRunGraph`) numbers each thread by the _code_
of its id, a number that differs for different ids ({name}`FVM.Concurrency.Tid.enc`), and names an
event `⟨t, i⟩`, the `i`-th event of thread `t`, counted from `0`. It is read in three steps:

- *Labels.* Each pool event gives at most one event label. An access gives a read, write, update or
  fence label, with its whole mode; a thread's own event, one that the language emits rather than
  the memory or the pool, gives an observable label or none. A spawn, a join, a detach, a barrier
  arrival, a leave, and a drop (a member's leaving the barrier for good,
  {ref "pool-layer-the-barrier-object"}[The barrier object]) give themselves, with the thread or
  barrier they name numbered by its code, and a spawn, an arrival and a drop keep their drop kind
  ({ref "graphs-and-models-program-order-across-threads"}[Program order across threads]); a leave
  keeps the drops it follows. A true test of a phase is labelled as the leave of the phase it found,
  with the same drops. A rendezvous's meeting ({ref "pool-layer-the-rendezvous-object"}[The
  rendezvous object]) is labelled as a barrier's phase, the rendezvous in the place of the barrier:
  an arrival at meeting `n` gives an arrival at phase `n`, with its drop kind, and the leave of the
  meeting a leave of that phase that follows the drops logged at `n`, which are none, since a
  rendezvous logs no drop. A failed join or detach gives a label that says why it failed: `early`
  when its thread did not exist yet, `rejoin` when it was joined or detached already. A barrier's or
  a rendezvous's creation, a fault at either and a thread's join of itself give none. Nor does a
  quit, of either kind, since its event names no meeting it counts in
  ({ref "pool-layer-rendezvous-in-the-pool"}[Rendezvous in
  the pool]). Nor does a join that failed because another join of its thread was pending: what made
  that join fail, another thread's wait, is no event of the run.

  So a pool event that orders nothing but gives a label, a detach, an unordered spawn
  ({ref "pool-layer-moves-and-pool-requests"}[Moves and pool requests]) or an arrival that
  synchronises with nothing, gives an event of the graph, as an unsynchronised drop does, but no
  program-order edge of its own: a model sees it in its thread and orders no visibility by it, and
  the events of a thread started by an unordered spawn still precede a join of that thread. The
  run's order on it is a causal edge, which carries no visibility
  ({ref "graphs-and-models-the-causal-order"}[The causal order]).
- *Coherence.* The writes at each location are ordered by their keys.
- *Reads-from.* A read that names no key is a sourceless read, one with no source write
  ({ref "graphs-and-models-events-and-graphs"}[Events and graphs]). A read that names a key reads
  from the write at its location that carries it. A read that names a key no such write carries gets
  the _missing source_, an event that the graph does not have, so the graph is not well formed and
  the read is not mistaken for a sourceless one.

The graph's arguments are `obs`, which gives a thread's own event its observable label or none;
`rsrc` and `wkey`; the run log; and `n`. The graph lists the threads of codes `0` to `n - 1`, so `n`
must exceed every code of the run, or a thread's events are left out; the missing source is
`⟨n, 0⟩`, outside the graph. In the code that follows, `x` is location `0`, and the three functions
are `some`: an own event is observable as it is, and each access's mode, `7`, is its key. An event
label lists the mode first.

```lean
/-- Thread `c`, the first child of `root`. -/
def c : Tid := Tid.child Tid.root 0

/-- The read first in the run log. -/
def readFirst : List (Ev Nat (Access Nat Nat Nat)) :=
  [(Tid.root, .spawn c), (c, .mem (.read 0 1 7)), (Tid.root, .mem (.write 0 1 7))]

/-- The write first in the run log. -/
def writeFirst : List (Ev Nat (Access Nat Nat Nat)) :=
  [(Tid.root, .spawn c), (Tid.root, .mem (.write 0 1 7)), (c, .mem (.read 0 1 7))]

/-- The graph of a run log over the codes of `root` (`0`) and `c` (`1`). -/
def graphOf (L : List (Ev Nat (Access Nat Nat Nat))) : Graph Nat Nat Nat Nat :=
  poolRunGraph some some some L 2

#guard (graphOf readFirst).thr == [[.spawn 1, .wr 7 0 1], [.rd 7 0 1]]
#guard (graphOf writeFirst).thr == (graphOf readFirst).thr
#guard (graphOf readFirst).rf ⟨1, 0⟩ == some ⟨0, 1⟩
#guard (graphOf writeFirst).rf ⟨1, 0⟩ == some ⟨0, 1⟩
#guard (graphOf (readFirst.take 2)).rf ⟨1, 0⟩ == some (missingSrc 2)
```

Notice that both interleavings give the same threads and the same source for `c`'s read, `⟨0, 1⟩`,
`root`'s write; a re-interleaving has the same whole graph
({name}`FVM.Concurrency.poolGraph_of_sameThreads`). Cut after the read, the run log has no write
with key `7`, and the read gets the missing source `⟨2, 0⟩`.

The graph is well formed when the keys are ({name}`FVM.Concurrency.poolGraph_wf`): among other
conditions, the order on keys is strict and total, a write at the reader's location carries each
named key, and no two writes at one location share a key. The library imposes none of them: the
language's key type gives the order, and its memory or its oracle's answers give the keys. An answer
that names a key no write at the read's location carries makes the graph ill formed, and a language
judged in order rejects the run at that step
({ref "pool-graph-judging-runs-by-a-graph-model"}[Judging runs by a graph model]).

A graph's thread operations are well formed only if program order has no cycle
({ref "graphs-and-models-program-order-across-threads"}[Program order across threads]), and the
graph of a pool run has none. Program order has no cycle when a _rank_, a number for each event,
grows along every immediate edge ({name}`FVM.Concurrency.Graph.po_acyclic_of_rank`), and the
position of each event in the run is one ({name}`FVM.Concurrency.poolRunGraph_poStep_lt`):

- *Within a thread*, the graph keeps the run's order.
- *Spawns, joins and failed joins or detaches.* Every event of a run log is what the run log before
  it allows ({ref "pool-layer-the-shape-of-a-run-log"}[The shape of a run log]): a thread moves only
  once it exists and never after its join, a spawn creates a thread that does not exist yet, a join
  names a thread that exists and is neither joined nor detached yet, and a failed join or detach
  fails for the reason its event gives. So a spawn precedes its thread's events and a join of it, a
  join follows its thread's events, a join or detach that failed because its thread did not exist
  precedes that thread's spawn, and a join of a thread precedes every failed join or detach of it
  that gives `rejoin`, since a thread joined or detached is never joined afterwards. A detach, an
  unordered spawn and an arrival that synchronises with nothing have no edge of their own to rank.
- *Barriers and meetings.* Program order's barrier edges go from every synchronising arrival at a
  barrier phase to every _leave_ of it, a member's going on once the phase completes, and from every
  synchronising drop (a drop that synchronises as such an arrival does) to the leaves of the first
  phase it counts in, which may be a later phase than the one it is logged at
  ({ref "pool-layer-the-barrier-object"}[The barrier object]); through the labels, a rendezvous's
  meeting orders its synchronising arrivals before its leaves in the same way. A run logs every
  arrival at a phase, and every drop logged at a phase, before the leaves of that phase and of every
  later one, and every arrival at a meeting before its leaves, and no barrier
  shares its id with a rendezvous, which the labels number alike: each creation takes its
  creator's next child's id and advances the count
  ({name}`FVM.Concurrency.SlotsFirst`, {name}`FVM.Concurrency.poolRunGraph_barE_lt`).

So the graph of every run of the pool from a start that agrees with the empty run log, one whose
thread ids form a spawn tree and whose joined threads have finished, and whose barriers and
rendezvous have ids of their own and whose rendezvous number their meetings soundly
({name}`FVM.Concurrency.Cfg.ObjsOk`), as the pool's initial configuration's do
({ref "pool-layer-the-shape-of-a-run-log"}[The shape of a run log]), has acyclic program order
({name}`FVM.Concurrency.Reach.poolRunGraph_po_acyclic`). The other conditions of
well-formed thread operations are not proved of it.

The causal edges go forward in a run too ({name}`FVM.Concurrency.poolRunGraph_cau_lt`), each for the
reason that makes it an edge: a thread moves only once it exists, a spawn creates a thread that does
not exist yet, a failed join fails for the reason its event gives, a log puts every arrival and drop
of a phase, and every arrival at a meeting, before its leaves, and a detach, like a join, names a
thread that exists and is neither joined nor detached yet, which the shape of a run log checks
({name}`FVM.Concurrency.LogShape.detachOk`). So program order and the causal edges of the graph are
acyclic together ({name}`FVM.Concurrency.Reach.poolRunGraph_po_cau_acyclic`), and a prefix of the
run keeps every causal edge into the events it keeps.

A run that does not end gives, the same way, a possibly infinite graph, whose threads are partial
streams ({ref "graphs-and-models-infinite-graphs"}[Infinite graphs]); on a run that ends, it is the
finite graph.

One order in the graph is a convention: the run log puts a step's own events before its memory
events, an order that the pool fixes ({ref "pool-layer-the-pool"}[The pool]), and program order
follows it. So a model must not read program order between an observable event and a memory event
of the same step.

# Judging runs by a graph model
%%%
tag := "pool-graph-judging-runs-by-a-graph-model"
%%%

A language bound to a graph model has its runs judged in order: each step's events are added to the
graph of the run so far, and the _step check_ asks that this graph be well formed and consistent
under the model. A run that fails the check is cut at that step, so the outcome the model rejects is
not produced by that run ({ref "graphs-and-models-graph-models"}[Graph models]). The library
{ref "bindings"}[Bindings] defines such bindings; this part proves part of what one needs and says
what it leaves open.

*The example judged in order.* The check rejects the read-first run log at `c`'s read, which gets
the missing source, so the graph is not well formed. The outcome is not lost. The write-first run
log has the same graph. Each of its prefixes keeps its reads' sources, so its graph is the whole
graph restricted to the prefix ({ref "pool-graph-the-graph-of-a-growing-log"}[The graph of a growing
log]). Each that holds `c`'s read also holds `root`'s spawn, so the restriction keeps the
program-order and reads-from predecessors of its events: it is a closed prefix
({ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
construction]). A prefix-closed model, under which every closed prefix of a well-formed
consistent graph is consistent, then accepts each prefix if it accepts the whole. The pool can
produce that run, since any thread may move at each step
({ref "pool-layer-scheduling-and-the-run"}[Scheduling and the run]) and `c`'s oracle answers the
read whatever `root` has done.

## Graph models as models of runs
%%%
tag := "pool-graph-graph-models-as-models-of-runs"
%%%

`Concurrency.Pool` states its judgements after undefined behaviour, which say what follows a
thread's fault, for every model of runs ({ref "pool-layer-after-undefined-behaviour"}[After
undefined behaviour]). A graph model becomes a model of runs by judging a run's graph.
{name}`FVM.Concurrency.GraphModel.runModel` accepts a run, finite or infinite, when:

- every read of the run that names a source key has a source write in the run's graph;
- the run's graph, as a possibly infinite graph, is consistent: well formed, with every well-formed
  closed finite prefix accepted by the model
  ({ref "graphs-and-models-infinite-graphs"}[Infinite graphs]).

The first condition is needed because a possibly infinite graph relates only known events: a read
whose key no known write carries would pass there for a sourceless read.

On a run that ends, the model of runs is the graph model itself: it accepts the run exactly when
the run's graph, over all its threads, is well formed and consistent
({name}`FVM.Concurrency.GraphModel.runModel_fin`). The theorem asks that the model be
prefix-closed and that it read only event labels, reads-from and the coherence order, not how
the graph lists its threads. A run's graph read as a possibly infinite graph has no fixed number of
threads, and may differ from the finite graph by threads with no event.

## Logs that a consistent graph fits
%%%
tag := "pool-graph-logs-that-a-consistent-graph-fits"
%%%

Judging whole runs does not suit the pool. Two ways of judging what follows a fault may then
disagree, and the condition this library proves to make them agree on a graph model,
prefix-reachability by re-interleaving, needs the pool's runs with undefined behaviour closed under
re-interleaving, which they are not as soon as one of them has an event of a spawned thread.

*Two judgements.* Truncation stops a run at its first fault. Arbitrary continuation, the
meaning of undefined behaviour, lets the faulting thread go on in any way. Truncation reports no
more undefined behaviour than arbitrary continuation, and as much on a model closed under prefixes
({ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour]): a continued run that the
model accepts begins with the run cut at the fault, which the model then accepts too.

*Judged on whole runs, a graph model need not be closed under prefixes of run logs.* It may accept
the read-first run log and reject its prefix that ends at `c`'s read
({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]).

*Prefix-reachability.* A weaker property suffices. A model is prefix-reachable by a relation
between run logs when each run log it accepts is related to one all of whose prefixes it accepts.
The two judgements then report the same if the runs with undefined behaviour are closed under the
relation ({ref "pool-layer-truncation-and-arbitrary-continuation"}[Truncation and arbitrary
continuation]).

*The log image.* A run log _fits_ a graph when each thread's labelled events in the run log, in
order, are that thread's events in the graph ({name}`FVM.Concurrency.Fits`). The _log image_ of a
graph model ({name}`FVM.Concurrency.LogCons`) is the set of run logs that some well-formed
consistent graph fits; the keys play no part. It holds every finite run log that the model of runs
accepts, under the hypotheses of {name}`FVM.Concurrency.GraphModel.runModel_fin`, since a run's
graph fits its run log, and it may hold more.

The log image is prefix-reachable by re-interleaving for a model that is prefix-closed and
porf-acyclic, with no cycle of program order, reads-from and the causal edges in a well-formed
consistent graph ({name}`FVM.Concurrency.logCons_prefixReachable`), by the construction theorem of
`Concurrency.Graph` ({ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes
and the construction]).

The theorem gives the model's part of the condition, for the log image and for run logs of any
events, not only the pool's. The pool's part fails: a re-interleaving may put a spawned thread's
event before its spawn, which no run emits
({ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings]), so the pool's runs with
undefined behaviour are not closed under re-interleaving as soon as one of them has an event of a
spawned thread. Common-thread re-orderings keep that order, as do facet re-orderings, which may move
a detach across its target's events, and `Concurrency.Pool` proves the runs with undefined behaviour
closed under both for blind programs that meet three more conditions, from a start, such as the
initial configuration, whose predicate waits are constant and where no thread waits to join itself
({ref "pool-layer-blind-programs"}[Blind programs]); that a graph model is prefix-reachable by them
holds only under conditions on the log, which the library
{ref "bindings"}[Bindings] states ({ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs
to runs in order]). A language bound to a graph model is therefore judged in order.

## Exactness of step checks
%%%
tag := "pool-graph-exactness-of-step-checks"
%%%

The step check must lose no consistent graph and admit no inconsistent one. The construction theorem
of `Concurrency.Graph` gives an order of a consistent graph's events, not a run that produces it
({ref "graphs-and-models-what-the-layer-leaves-open"}[What the libraries leave open]); this section
turns the order into a run of labels.

A _labelled run_ ({name}`FVM.Concurrency.LabRun`) is a list of event labels, each tagged with its
thread: what a run log gives the graph once its events are labelled. Given a reads-from and a
coherence order, a labelled run is:

- _accepted step by step_ when the graph of each of its prefixes, with reads-from and the coherence
  order restricted to the prefix's events, passes the step check;
- said to _respect_ a graph when its order is a linearization of the graph's program order and
  reads-from: each event comes after its thread's earlier events and after its source write.

Two theorems state the exactness:

- *Every order is a run* ({name}`FVM.Concurrency.linExact`). For a prefix-closed model, every
  linearization of program order and reads-from of a well-formed consistent graph is the order of a
  labelled run, accepted step by step, whose graph is that graph.
- *The correspondence* ({name}`FVM.Concurrency.corresponds`). For a prefix-closed porf-acyclic
  model, a well-formed graph is consistent exactly when it is the graph of a labelled run that is
  accepted step by step and respects it.

A labelled run's observable trace is its graph's _observable sequence_ along the run's order, the
graph's observable labels listed in that order ({name}`FVM.Concurrency.obsSeq_ids`); for a run of
the pool, it is the run's own observable events ({name}`FVM.Concurrency.Reach.obsSeq`). So the two
theorems also relate the traces of labelled runs accepted step by step to the observable sequences
of the linearizations of consistent graphs.

Well-formedness is a hypothesis because the step check sees the coherence order only between the
run's events, so an ill-formed graph with no event would pass on the empty run.

*Pool runs.* A pool run's graph is its labelled run's graph with the reads-from and coherence order
of its keys, so the theorems apply to it. Checking the graph read off the keys of each prefix of a
run log is acceptance step by step, for a check that asks well-formedness and a run log whose graph
is well formed and has all its threads ({name}`FVM.Concurrency.stepwise_iff_take`). The graph of
each prefix of the labelled run, with the whole graph's reads-from and coherence, is the
restriction of the whole graph to a prefix of the run log, and a prefix that drops the source of
one of its reads fails both checks.

With the rank of {ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys],
this gives, for the pool's own runs, the half of the correspondence that judges a given run. For a
prefix-closed porf-acyclic model, a run of the pool from a start that agrees with the empty run log
and whose pool objects are sound ({name}`FVM.Concurrency.Cfg.ObjsOk`) passes the step check at
every prefix of its run log exactly when its graph is well formed and consistent and the run's
order respects it ({name}`FVM.Concurrency.Reach.poolRunGraph_take_iff`). That no consistent graph
is lost is open: that, for the graph of one of its runs, the pool emits a run in some order that
respects it. Not every order that {name}`FVM.Concurrency.linExact` gives is a run's: the pool logs
the events of one move together, logs an unsynchronised arrival or drop before the leaves of its
phase or meeting and an unordered spawn before its thread's events although no program-order edge
joins them, and wakes a thread that waits for a condition on memory with no event
({ref "pool-graph-what-the-layer-leaves-open"}[What the library leaves open]).

## The graph of a growing log
%%%
tag := "pool-graph-the-graph-of-a-growing-log"
%%%

Judged in order, a run log grows one entry at a time. Two theorems carry the extension by one event
of graphs and models ({ref "graphs-and-models-extending-a-consistent-graph"}[Extending a consistent
graph]) and its closed prefixes over to the graph read off a run log.

*One entry more* ({name}`FVM.Concurrency.poolGraph_snoc`). Appending an entry of thread `t` with
label `l` to a run log appends `l` to thread `t` of its graph, the graph taken over the threads
that the run log uses, with the source that the entry names, when:

- the run log's graph is well formed, and the order on keys is strict;
- the entry names a source key only if it does not write, and the source is then a write of the
  graph at its location that carries that key; an entry that names no key has no source. An update,
  which reads and writes, has its own form, {name}`FVM.Concurrency.poolGraph_snoc'`;
- a new write carries a key greater than the key of every write at its location, or is the first
  write there, so that it comes last in the coherence order there.

The conditions make the new event the one that the extension of graphs and models adds. The step
check does not ask the last one: it judges whatever coherence order the keys give, a write placed
before earlier writes included, which is what write keys are for.

*A prefix* ({name}`FVM.Concurrency.poolGraph_take`). The graph of a run log's first `m` entries is
the run log's graph restricted, thread by thread, to the prefix's events, when the run log's graph
is well formed and the prefix keeps the source of each of its reads. The condition is needed: cut
after `c`'s read, the read-first run log's graph gives the read the missing source, while the
restriction still names `root`'s write.

# How the parts fit
%%%
tag := "pool-graph-how-the-parts-fit"
%%%

Each passage of the library is one theorem, under the hypotheses of its section:

:::table +header
*
  * from
  * to
  * theorem
  * asks
*
  * a pool run's memory events
  * its access log
  * {name}`FVM.Concurrency.Reach.log_eq`
  * each step only appends to the access log
*
  * a diverging run
  * its known prefixes
  * {name}`FVM.Concurrency.IsSafety.ofStr_iff`
  * a safety property
*
  * a run
  * its graph, whatever the interleaving
  * {name}`FVM.Concurrency.poolGraph_of_sameThreads`
  * nothing
*
  * a graph model
  * a model of runs
  * {name}`FVM.Concurrency.GraphModel.runModel_fin`
  * prefix-closed, reading only labels, reads-from and coherence
*
  * the log image
  * prefixes, after a re-interleaving
  * {name}`FVM.Concurrency.logCons_prefixReachable`
  * prefix-closed, porf-acyclic
*
  * a consistent graph's orders
  * labelled runs accepted step by step
  * {name}`FVM.Concurrency.linExact`, {name}`FVM.Concurrency.corresponds`
  * prefix-closed; porf-acyclic for the second
*
  * a run
  * its graph's program order, acyclic
  * {name}`FVM.Concurrency.Reach.poolRunGraph_po_acyclic`
  * a start that agrees with the empty run log, with sound pool objects
*
  * a run
  * its graph's program order and causal edges, acyclic together
  * {name}`FVM.Concurrency.Reach.poolRunGraph_po_cau_acyclic`
  * a start that agrees with the empty run log, with sound pool objects
*
  * a run log checked at every prefix
  * a consistent graph that the run's order respects
  * {name}`FVM.Concurrency.Reach.poolRunGraph_take_iff`
  * prefix-closed, porf-acyclic; a start that agrees with the empty run log, with sound pool
    objects
*
  * a run log one entry longer, or a prefix
  * its graph extended, or restricted
  * {name}`FVM.Concurrency.poolGraph_snoc`, {name}`FVM.Concurrency.poolGraph_take`
  * conditions on keys and sources
:::

# What the library leaves open
%%%
tag := "pool-graph-what-the-layer-leaves-open"
%%%

- _Lost graphs:_ that, for the graph of one of its runs, a language's pool emits a run whose order
  respects that graph, as graphs and models leave open for a language
  ({ref "graphs-and-models-what-the-layer-leaves-open"}[What the libraries leave open]). Keeping
  each move's events together does not make every order of {name}`FVM.Concurrency.linExact` a run's:
  a leave also waits for the unsynchronised arrivals and drops of its phase or meeting, a thread
  started by an unordered spawn starts after it, and a thread waiting for a condition on memory
  waits for the write that wakes it, and none of these need leave a program-order or reads-from
  edge. The first two leave a causal edge, which the orders of
  {name}`FVM.Concurrency.linExact` need not follow.
- _Prefix-reachability for the pool:_ that a graph model is prefix-reachable by a relation that the
  pool's runs with undefined behaviour are closed under. Common-thread re-ordering, under which
  `Concurrency.Pool` proves them closed for blind programs that meet its conditions, does not serve
  in general: every common-thread re-ordering keeps in their log order two threads' failed joins of
  one thread, which the graph need not order. The library {ref "bindings"}[Bindings] proves it under
  conditions on the log ({ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs
  in order]).
- _The logging memory against the plain memory_, as `Concurrency.Pool` leaves open for the memory
  that lists its requests ({ref "pool-layer-what-the-pool-layer-leaves-open"}[What the library
  leaves open]).
- _The rest of well-formed thread operations:_ the conditions of
  {name}`FVM.Concurrency.Graph.SyncWf` other than acyclic program order, for the graph of a pool
  run.
- _A quit has no label:_ the graph of a pool run gives a rendezvous quit no event, so under every
  model a graph in which a meeting completes without a member, because that member quit after
  reading a value that the meeting's outcome produced, is consistent. A language whose threads quit
  rendezvous may so get outcomes that no run has; a proof that no run reaches an outcome stays
  sound.

```lean -show
end PoolGraphChapter
```

# Reference
%%%
tag := "pool-graph-reference"
%%%

Modules `FVM.Libraries.Concurrency.PoolGraph.*`, gathered by the library's root
`FVM.Libraries.Concurrency.PoolGraph`, one section each. Every section says what its module holds,
lists its main declarations, then shows the docstrings of the most important ones. Everything is in
the namespace `FVM.Concurrency`.

The library's imports: `PoolGraph.Logged` imports only the memory layer's `FVM.Core.Memory.Model`;
`PoolGraph.OfTrace` imports the trace layer's `FVM.Core.Trace.Map` and the pool's
`FVM.Libraries.Concurrency.Pool.Events.Run`; `PoolGraph.OneThread` imports the graphs'
`FVM.Libraries.Concurrency.Graph.Basic`; `PoolGraph.Ann` imports `PoolGraph.OneThread` and the
pool's `FVM.Libraries.Concurrency.Pool.Events.Thread`; `PoolGraph.Basic` imports `PoolGraph.Ann`,
`PoolGraph.Logged` and the pool's `FVM.Libraries.Concurrency.Pool.Run` and
`FVM.Libraries.Concurrency.Pool.Shape.Rendezvous`. `PoolGraph.Run` imports the trace layer's
`FVM.Core.Trace.Map`, the pool's `FVM.Libraries.Concurrency.Pool.Events.Thread` and the graphs'
`FVM.Libraries.Concurrency.Graph.Infinite`. The other modules import `PoolGraph.Basic` and modules
of the graphs: `PoolGraph.Exact` imports `FVM.Libraries.Concurrency.Graph.Lin` and, in this library,
`PoolGraph.Take`; `PoolGraph.Infinite` `FVM.Libraries.Concurrency.Graph.Construct`,
`FVM.Libraries.Concurrency.Graph.Infinite` and `PoolGraph.OfTrace`; `PoolGraph.Reach`
`FVM.Libraries.Concurrency.Graph.Construct`; `PoolGraph.Snoc` `FVM.Libraries.Concurrency.Graph.Ext`;
`PoolGraph.Take` `FVM.Libraries.Concurrency.Graph.Prefix`. No module imports the pool logic or a
particular memory model: the logging memory is defined over any.

The tests are one module per module of the library, under `FVM.Tests.Concurrency.PoolGraph`, except
`PoolGraph.OneThread` and `PoolGraph.Ann`, which `FVM.Tests.Concurrency.PoolGraph.Basic` tests with
`PoolGraph.Basic`. They reuse the memory layer's toy memory (`FVM.Tests.Core.Memory.Toy`), the
pool's toy language (`FVM.Tests.Concurrency.Pool.Toy`) and the graphs' litmus graphs
(`FVM.Tests.Concurrency.Graph.Construct`).

## `FVM.Libraries.Concurrency.PoolGraph.Logged`
%%%
tag := "pool-graph-fvmconcurrencyeventslogged"
%%%

The logging memory: the accesses of a memory operation, their laws, and the memory model that
appends every operation's accesses to a log in its state
({ref "pool-graph-the-logging-memory"}[The logging memory]).

- Definitions: {name}`FVM.Concurrency.Access`, {name}`FVM.Concurrency.MemEvents`,
  {name}`FVM.Concurrency.LawfulMemEvents`, {name}`FVM.Concurrency.Logged`,
  {name}`FVM.Concurrency.Logged.run`, {name}`FVM.Concurrency.Logged.delta`.
- Instances: {name}`FVM.Concurrency.Logged.instMemModel`, {name}`FVM.Concurrency.Logged.lawful`,
  {name}`FVM.Concurrency.Logged.readDet`.
- Theorems: {name}`FVM.Concurrency.Logged.run_ok`, {name}`FVM.Concurrency.Logged.run_error`,
  {name}`FVM.Concurrency.Logged.delta_run`, {name}`FVM.Concurrency.Logged.log_prefix_of_run`,
  {name}`FVM.Concurrency.Logged.readDet_same_log`.

Tests: `FVM.Tests.Concurrency.PoolGraph.Logged`: the toy memory with its loads and stores
reported as accesses is lawful and read-deterministic under the logging memory, a few logged
operations build the log, and a report that reads data outside the footprint is not determined.

{docstring FVM.Concurrency.Access}

{docstring FVM.Concurrency.MemEvents}

{docstring FVM.Concurrency.LawfulMemEvents}

{docstring FVM.Concurrency.Logged}

{docstring FVM.Concurrency.Logged.delta}

{docstring FVM.Concurrency.Logged.delta_run}

{docstring FVM.Concurrency.Logged.readDet_same_log}

## `FVM.Libraries.Concurrency.PoolGraph.OfTrace`
%%%
tag := "pool-graph-fvmconcurrencyeventsoftrace"
%%%

The run of a computation of the trace base: the known part of its stream, its run, and the finite
prefixes of that run ({ref "pool-graph-the-run-of-a-stream"}[The run of a stream]).

- Definitions: {name}`FVM.Str.known`, {name}`FVM.Concurrency.Run.ofStr`,
  {name}`FVM.Concurrency.Run.ofT`, {name}`FVM.Concurrency.Run.toStr`,
  {name}`FVM.Concurrency.Run.IsPrefix`.
- Theorems: {name}`FVM.Concurrency.known_of_gapFree`, {name}`FVM.Concurrency.Run.ofStr_total`,
  {name}`FVM.Concurrency.Run.ofStr_ofList`, {name}`FVM.Concurrency.Run.ofT_div_ofList`,
  {name}`FVM.Concurrency.Run.ofT_div_total`, {name}`FVM.Concurrency.Run.ofStr_toStr`,
  {name}`FVM.Concurrency.Run.ofStr_isPrefix`, {name}`FVM.Concurrency.IsSafety.ofStr_iff`.

Tests: `FVM.Tests.Concurrency.PoolGraph.OfTrace`: a halting run, a silent divergence and a
divergence known everywhere as runs; a run is the run of its stream; a safety model accepts an
infinite run because it accepts each of its known prefixes.

{docstring FVM.Str.known}

{docstring FVM.Concurrency.Run.ofStr}

{docstring FVM.Concurrency.Run.ofT}

{docstring FVM.Concurrency.Run.ofStr_isPrefix}

{docstring FVM.Concurrency.IsSafety.ofStr_iff}

## `FVM.Libraries.Concurrency.PoolGraph.OneThread`
%%%
tag := "pool-graph-fvmconcurrencypoolgraphonethread"
%%%

The graph of one thread's labels, and of a trace of observable events
({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]).

- Definitions: {name}`FVM.Concurrency.oneThread`, {name}`FVM.Concurrency.Graph.ofTrace`,
  {name}`FVM.Concurrency.SyncEdgesForward`.
- Theorems: {name}`FVM.Concurrency.oneThread_po`,
  {name}`FVM.Concurrency.syncEdgesForward_of_forall`,
  {name}`FVM.Concurrency.Graph.ofTrace_syncEdgesForward`,
  {name}`FVM.Concurrency.Graph.ofTrace_isLin`.

The order of a list is the program order of its one-thread graph when the thread neither spawns nor
joins itself and the list's synchronisation edges go forward: a join after the spawn of its thread,
and the failed-join and barrier edges forward.

Tests: those of `PoolGraph.Basic`, whose one-thread run has the order of its events as program
order, and whose trace's graph has the trace as observable sequence.

{docstring FVM.Concurrency.oneThread}

## `FVM.Libraries.Concurrency.PoolGraph.Ann`
%%%
tag := "pool-graph-fvmconcurrencypoolgraphann"
%%%

Labelled runs, reads-from and coherence read off the keys the events carry, and the run order on
the graph's events ({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the
keys]).

- Definitions: {name}`FVM.Concurrency.LabRun`, {name}`FVM.Concurrency.LabRun.proj`,
  {name}`FVM.Concurrency.labelRun`, {name}`FVM.Concurrency.evAt`, {name}`FVM.Concurrency.keyAt`,
  {name}`FVM.Concurrency.missingSrc`, {name}`FVM.Concurrency.srcOf`,
  {name}`FVM.Concurrency.poolGraph`, {name}`FVM.Concurrency.LabRun.idAt`.
- Theorems: {name}`FVM.Concurrency.srcOf_spec`, {name}`FVM.Concurrency.not_wf_of_srcOf_missing`,
  {name}`FVM.Concurrency.poolGraph_of_sameThreads`, {name}`FVM.Concurrency.poolGraph_congr`,
  {name}`FVM.Concurrency.poolGraph_wf`, {name}`FVM.Concurrency.proj_single`,
  {name}`FVM.Concurrency.lab_idAt`, {name}`FVM.Concurrency.obsSeq_ids`,
  {name}`FVM.Concurrency.LabRun.idAt_eq`, {name}`FVM.Concurrency.LabRun.idAt_inj`,
  {name}`FVM.Concurrency.LabRun.exists_idAt`, {name}`FVM.Concurrency.LabRun.lt_of_idx_lt`.

Tests: those of `PoolGraph.Basic`: message passing in two interleavings has one graph;
well-formed keys give a well-formed graph and a missing source an ill-formed one.

{docstring FVM.Concurrency.LabRun}

{docstring FVM.Concurrency.srcOf}

{docstring FVM.Concurrency.poolGraph}

{docstring FVM.Concurrency.poolGraph_of_sameThreads}

{docstring FVM.Concurrency.poolGraph_wf}

## `FVM.Libraries.Concurrency.PoolGraph.Basic`
%%%
tag := "pool-graph-fvmconcurrencypoolgraph"
%%%

The graph of a pool run over the logging memory, and the statements that the exactness of step
checks proves ({ref "pool-graph-the-logging-memory"}[The logging memory],
{ref "pool-graph-exactness-of-step-checks"}[Exactness of step checks]).

- Definitions: {name}`FVM.Concurrency.LabRun.Respects`, {name}`FVM.Concurrency.LabRun.Stepwise`,
  {name}`FVM.Concurrency.Corresponds`, {name}`FVM.Concurrency.LinExact`,
  {name}`FVM.Concurrency.numLog`, {name}`FVM.Concurrency.PoolEv.lab`,
  {name}`FVM.Concurrency.poolRunGraph`, {name}`FVM.Concurrency.Cfg.width`,
  {name}`FVM.Concurrency.memEvents`.
- Theorems: {name}`FVM.Concurrency.obs_linearizes`,
  {name}`FVM.Concurrency.poolRunGraph_obsThread`, {name}`FVM.Concurrency.Reach.obsSeq`,
  {name}`FVM.Concurrency.Reach.log_eq`, {name}`FVM.Concurrency.poolRunGraph_barE_lt`,
  {name}`FVM.Concurrency.poolRunGraph_poStep_lt`, {name}`FVM.Concurrency.poolRunGraph_po_acyclic`,
  {name}`FVM.Concurrency.Reach.poolRunGraph_po_acyclic`; the causal edges forward in a run,
  {name}`FVM.Concurrency.poolRunGraph_cau_lt`,
  {name}`FVM.Concurrency.poolRunGraph_po_cau_acyclic`,
  {name}`FVM.Concurrency.Reach.poolRunGraph_po_cau_acyclic`.

Tests: `FVM.Tests.Concurrency.PoolGraph.Basic`: message passing in two interleavings has one graph;
one thread's program order is the order of its events; well-formed keys give a well-formed graph and
a missing source an ill-formed one; message passing through the pool over the logging memory, whose
graph has program order across the spawns and whose log is the run's memory events; a join of a
thread with no event; runs with a detach, a failed join of a detached thread and an unordered spawn,
and a log with an arrival that synchronises with nothing, whose graphs have each such event with its
label (and kind, for the spawn and the arrival) and no program order from it to another thread's
events; along every run of message passing, which uses no barrier, the hypotheses of
{name}`FVM.Concurrency.poolRunGraph_barE_lt` hold and the graph has acyclic program order; and on a
run that joins a thread with no event, the run's position ranks every immediate program-order edge;
on the runs with an unordered spawn, a detach and an arrival that synchronises with nothing, it
ranks every causal edge, and along every run program order and the causal edges are acyclic
together; and a log in which a writer arrives at a rendezvous's meeting that the reader then arrives
at, leaves and reads after: its graph has a program-order path from the write to the read exactly
when the writer's arrival synchronises, a rendezvous's creation and a quit give no label, and, the
log putting every arrival before the leaves of its phase or meeting, program order is acyclic.

{docstring FVM.Concurrency.poolRunGraph}

{docstring FVM.Concurrency.Corresponds}

{docstring FVM.Concurrency.LinExact}

{docstring FVM.Concurrency.Reach.log_eq}

{docstring FVM.Concurrency.poolRunGraph_barE_lt}

{docstring FVM.Concurrency.poolRunGraph_poStep_lt}

{docstring FVM.Concurrency.Reach.poolRunGraph_po_acyclic}

{docstring FVM.Concurrency.poolRunGraph_cau_lt}

## `FVM.Libraries.Concurrency.PoolGraph.Infinite`
%%%
tag := "pool-graph-fvmconcurrencypoolgraphinfinite"
%%%

The graph of a pool run that may not end, as a possibly infinite graph, and graph models as models
of runs ({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys],
{ref "pool-graph-graph-models-as-models-of-runs"}[Graph models as models of runs]).

- Definitions: {name}`FVM.Concurrency.Eid.LexLt`, {name}`FVM.Concurrency.lexLeast`,
  {name}`FVM.Concurrency.evStr`, {name}`FVM.Concurrency.srcStr`,
  {name}`FVM.Concurrency.streamIG`, {name}`FVM.Concurrency.SrcsFound`,
  {name}`FVM.Concurrency.poolRunIG`, {name}`FVM.Concurrency.GraphModel.runModel`.
- Theorems: {name}`FVM.Concurrency.find?_events`, {name}`FVM.Concurrency.wf_of_ofGraph`,
  {name}`FVM.Concurrency.evStr_ofList`, {name}`FVM.Concurrency.streamIG_ofList`,
  {name}`FVM.Concurrency.poolRunIG_ofList`, {name}`FVM.Concurrency.Reach.poolRunIG`,
  {name}`FVM.Concurrency.GraphModel.runModel_fin`.

Tests: `FVM.Tests.Concurrency.PoolGraph.Infinite`: the graph of a finite run read as a stream
is the finite graph; thread `0`'s events of an infinite stream; a porf-acyclic model judges a pool
run as on its graph.

{docstring FVM.Concurrency.streamIG}

{docstring FVM.Concurrency.poolRunIG}

{docstring FVM.Concurrency.GraphModel.runModel}

{docstring FVM.Concurrency.streamIG_ofList}

{docstring FVM.Concurrency.GraphModel.runModel_fin}

## `FVM.Libraries.Concurrency.PoolGraph.Reach`
%%%
tag := "pool-graph-fvmconcurrencypoolgraphreach"
%%%

The log image of a graph model, and its prefix-reachability for a prefix-closed porf-acyclic model
({ref "pool-graph-logs-that-a-consistent-graph-fits"}[Logs that a consistent graph fits]).

- Definitions: {name}`FVM.Concurrency.sigThr`, {name}`FVM.Concurrency.Fits`,
  {name}`FVM.Concurrency.LogCons`.
- Theorems: {name}`FVM.Concurrency.split_last`, {name}`FVM.Concurrency.built_reach`,
  {name}`FVM.Concurrency.logCons_prefixReachable`.

Tests: `FVM.Tests.Concurrency.PoolGraph.Reach`: a log of the spawn-and-join litmus graph that
lists a read before the write it reads from is in the log image of SC, and has a re-interleaving
every prefix of which is.

{docstring FVM.Concurrency.Fits}

{docstring FVM.Concurrency.LogCons}

{docstring FVM.Concurrency.built_reach}

{docstring FVM.Concurrency.logCons_prefixReachable}

## `FVM.Libraries.Concurrency.PoolGraph.Judged`
%%%
tag := "pool-graph-fvmconcurrencypoolgraphjudged"
%%%

Judged runs, which keep of a faulting move's events what a judge says: a faulting move emits plain
events only (its thread's own events, accesses, a failed join, a barrier or rendezvous fault), so a
judge that keeps a sublist of them leaves the run's shape as it was. Such a run is a run of
arbitrary continuation with plain events left out; every event of its log is what the log before it
allows, every arrival comes before the leaves of its slot, and its graph has acyclic program order
and causal edges together.

- Definitions, provisional: {name}`FVM.Concurrency.PoolEv.Plain`, {name}`FVM.Concurrency.Thin`
  with its lemmas.
- Theorems: {name}`FVM.Concurrency.RunJ.poolRunGraph_po_cau_acyclic`; provisional:
  {name}`FVM.Concurrency.Judge.ubAlways_sublist`, {name}`FVM.Concurrency.MoveFault.plain`,
  {name}`FVM.Concurrency.ReachJ.thin`, {name}`FVM.Concurrency.RunJ.logShape`,
  {name}`FVM.Concurrency.RunJ.slotsFirst`.

Tests: `FVM.Tests.Memory.Binding.Judged`: a log with an access and a failed join left out keeps its
spawn and its shape; the judged runs of a trapping toy have the shape and an acyclic graph.

{docstring FVM.Concurrency.RunJ.poolRunGraph_po_cau_acyclic}

## `FVM.Libraries.Concurrency.PoolGraph.Exact`
%%%
tag := "pool-graph-fvmconcurrencypoolgraphexact"
%%%

A memory that keeps the graph and checks the model at each step is exact for a prefix-closed model:
the runs of a linearization, the two exactness theorems, for labelled runs, and, for the pool's own
runs, that a run passes the check at every prefix exactly when its graph is well formed and
consistent and its order follows program order and reads-from; that the pool loses no consistent
graph is not proved. The correspondence, the second theorem, and the one for the pool's own runs
also need a porf-acyclic model ({ref "pool-graph-exactness-of-step-checks"}[Exactness of step
checks]).

- Definitions: {name}`FVM.Concurrency.tcount`, {name}`FVM.Concurrency.ThreadOrdered`,
  {name}`FVM.Concurrency.linRun`.
- Theorems: {name}`FVM.Concurrency.ThreadOrdered.filter_eq`,
  {name}`FVM.Concurrency.Graph.IsLin.porfClosed_take`, {name}`FVM.Concurrency.linRun_ids`,
  {name}`FVM.Concurrency.linRun_graph`, {name}`FVM.Concurrency.linRun_ids_self`,
  {name}`FVM.Concurrency.linRun_prefixGraph`, {name}`FVM.Concurrency.linExact`,
  {name}`FVM.Concurrency.corresponds`, {name}`FVM.Concurrency.poolRunGraph_take_iff`,
  {name}`FVM.Concurrency.Reach.poolRunGraph_take_iff`.

Tests: `FVM.Tests.Concurrency.PoolGraph.Exact`: under SC, the consistent spawn-and-join litmus
graph is the graph of a run the checking memory accepts step by step, and the stale read is the
graph of none; along every run of a pool from its start, under SC, the step check passes at every
prefix of the run log exactly when the run's graph is well formed and consistent and the run's order
respects it.

{docstring FVM.Concurrency.ThreadOrdered}

{docstring FVM.Concurrency.linRun}

{docstring FVM.Concurrency.linExact}

{docstring FVM.Concurrency.corresponds}

{docstring FVM.Concurrency.poolRunGraph_take_iff}

## `FVM.Libraries.Concurrency.PoolGraph.Snoc`
%%%
tag := "pool-graph-fvmconcurrencypoolgraphsnoc"
%%%

The graph of a log extended by one entry, and keys given to keyless writes
({ref "pool-graph-the-graph-of-a-growing-log"}[The graph of a growing log]).

- Definitions: {name}`FVM.Concurrency.numThr`.
- Theorems: {name}`FVM.Concurrency.nthr_congr`, {name}`FVM.Concurrency.evAt_snoc`,
  {name}`FVM.Concurrency.srcOf_of_wf`, {name}`FVM.Concurrency.key_inj_of_wf`,
  {name}`FVM.Concurrency.eq_of_keyless`, {name}`FVM.Concurrency.poolGraph_nil_wf`,
  {name}`FVM.Concurrency.poolGraph_snoc'`, {name}`FVM.Concurrency.poolGraph_snoc`,
  {name}`FVM.Concurrency.poolGraph_rekey`, {name}`FVM.Concurrency.evAt_append_of_mem`,
  {name}`FVM.Concurrency.keyAt_of_isW`.

Tests: `FVM.Tests.Concurrency.PoolGraph.Snoc`: a keyed write appended to the empty run is the
empty graph's write; a read naming its key reads from it, and a read naming a key no write has gets
the missing source.

{docstring FVM.Concurrency.numThr}

{docstring FVM.Concurrency.poolGraph_snoc'}

{docstring FVM.Concurrency.poolGraph_snoc}

{docstring FVM.Concurrency.poolGraph_rekey}

## `FVM.Libraries.Concurrency.PoolGraph.Take`
%%%
tag := "pool-graph-fvmconcurrencypoolgraphtake"
%%%

The graph of a prefix of a log, as the restriction of the log's graph, and checking the graph of
each prefix as acceptance step by step ({ref "pool-graph-the-graph-of-a-growing-log"}[The graph of
a growing log], {ref "pool-graph-exactness-of-step-checks"}[Exactness of step checks]).

- Definitions: {name}`FVM.Concurrency.labEvs`, {name}`FVM.Concurrency.labCount`.
- Theorems: {name}`FVM.Concurrency.events_restrict`, {name}`FVM.Concurrency.poolLabels_take`,
  {name}`FVM.Concurrency.poolGraph_take`, {name}`FVM.Concurrency.labelRun_take_prefix`,
  {name}`FVM.Concurrency.exists_labelRun_take`, {name}`FVM.Concurrency.labCount_eq_countP`,
  {name}`FVM.Concurrency.mem_of_lt_labCount`, {name}`FVM.Concurrency.prefixGraph_eq_restrict`,
  {name}`FVM.Concurrency.rfClosed_of_take_wf`, {name}`FVM.Concurrency.stepwise_iff_take`.

Tests: `FVM.Tests.Concurrency.PoolGraph.Take`: on a run log of message passing, the graph of a
prefix is the restriction of the run log's graph, with the run log's graph proved well formed and
the prefix proved to keep its read's source; on a run log that lists a read before the write it
reads from, the prefix of one entry keeps the read but not its source, and its graph gives the read
the missing source where the restriction gives it its source. With well-formedness as the check,
the labelled run of message passing is accepted step by step, every prefix of its run log having a
well-formed graph, and the labelled run of the other run log is not.

{docstring FVM.Concurrency.labCount}

{docstring FVM.Concurrency.poolLabels_take}

{docstring FVM.Concurrency.poolGraph_take}

{docstring FVM.Concurrency.stepwise_iff_take}

## `FVM.Libraries.Concurrency.PoolGraph.Run`
%%%
tag := "graphs-and-models-fvmconcurrencygraphrun"
%%%

A run's per-thread streams, taken from its trace by a continuous projection through the thread
selector of `FVM.Libraries.Concurrency.Pool.Events.Thread`, and the graph of a run of the trace base
({ref "graphs-and-models-infinite-graphs"}[Infinite graphs]).

- Definitions: {name}`FVM.Concurrency.PG.ofRun`, {name}`FVM.Concurrency.runGraph`.
- Theorems: {name}`FVM.Concurrency.PG.ofRun_csup`, {name}`FVM.Concurrency.PG.ofRun_gapFree`,
  {name}`FVM.Concurrency.runGraph_csup`, {name}`FVM.Concurrency.PG.ofRun_single`.

Tests: `FVM.Tests.Concurrency.PoolGraph.Run`: the per-thread view of an interleaved trace: on a
finite trace it is the list projection, and a one-thread trace is its own thread's stream (the
conservative extension).

{docstring FVM.Concurrency.PG.ofRun}

{docstring FVM.Concurrency.runGraph}

{docstring FVM.Concurrency.PG.ofRun_csup}

{docstring FVM.Concurrency.runGraph_csup}

{docstring FVM.Concurrency.PG.ofRun_single}

## Using the graph of a pool run
%%%
tag := "pool-graph-using-the-graph-of-a-pool-run"
%%%

What a language that builds on the library has, what it gets, and the declarations that give it;
{ref "pool-graph-how-the-parts-fit"}[How the parts fit] shows instead how the results connect.

:::table +header
*
  * you have
  * you get
  * how
*
  * a memory model, and the accesses that each of its operations performs
  * a memory that logs its accesses, with the memory's frame laws, and its read determinism when
    the accesses obey their laws; a hook for the pool that emits what each step logged
  * {name}`FVM.Concurrency.MemEvents`, {name}`FVM.Concurrency.LawfulMemEvents`;
    {name}`FVM.Concurrency.Logged`, {name}`FVM.Concurrency.Logged.lawful`,
    {name}`FVM.Concurrency.Logged.readDet`; the hook {name}`FVM.Concurrency.Logged.delta`
*
  * a run over the logging memory, with its hook as the pool's, each step only appending to the
    access log
  * the access log as the starting log followed by the run's memory events
  * {name}`FVM.Concurrency.Reach.log_eq`
*
  * a partial stream of events, such as a computation's trace, that may diverge
  * its run, for a model of runs; a safety property judges it by its known prefixes
  * {name}`FVM.Concurrency.Run.ofStr`, or {name}`FVM.Concurrency.Run.ofT` from the computation
    itself; {name}`FVM.Concurrency.IsSafety.ofStr_iff`
*
  * a run log; keys in the access modes, a read's source key and a write's coherence key; the
    observable label of a thread's own event; and a number `n` above every thread's code
  * the run's graph, the same for every re-interleaving, and well formed when the keys are
  * {name}`FVM.Concurrency.poolRunGraph`; {name}`FVM.Concurrency.poolGraph_of_sameThreads`,
    {name}`FVM.Concurrency.poolGraph_wf`
*
  * a run of the pool
  * a graph whose observable sequence along the run is the run's observable events; from a start
    that agrees with the empty run log, with sound pool objects, a graph whose program order is
    acyclic, and acyclic with the causal edges
  * {name}`FVM.Concurrency.Reach.obsSeq`; {name}`FVM.Concurrency.Reach.poolRunGraph_po_acyclic`,
    {name}`FVM.Concurrency.Reach.poolRunGraph_po_cau_acyclic`
*
  * a run that may not end
  * its possibly infinite graph; for a run of the pool that ends, the finite graph
  * {name}`FVM.Concurrency.poolRunIG`, {name}`FVM.Concurrency.Reach.poolRunIG`
*
  * a graph model
  * a model of runs; on a run that ends, the graph model itself over enough threads, when the model
    is prefix-closed and reads only labels, reads-from and coherence
  * {name}`FVM.Concurrency.GraphModel.runModel`, {name}`FVM.Concurrency.GraphModel.runModel_fin`
*
  * a language judged in order: the step check on the graph of each prefix of a run log, for a
    prefix-closed porf-acyclic graph model
  * for a run of the pool from a start that agrees with the empty run log, with sound pool
    objects, the check passes at every prefix exactly when the run's graph is well formed and
    consistent and the run's order respects it; when the run's graph is well formed, that check is
    acceptance step by step of the run's labels
  * {name}`FVM.Concurrency.Reach.poolRunGraph_take_iff`; {name}`FVM.Concurrency.stepwise_iff_take`
*
  * a prefix-closed graph model, porf-acyclic for the second theorem
  * step checks that lose no consistent graph, and admit no inconsistent one, on labelled runs
  * {name}`FVM.Concurrency.linExact`, {name}`FVM.Concurrency.corresponds`
*
  * a run log one entry longer, or a prefix of one
  * its graph, when well formed, extended by the entry's event when the entry's source is a write
    of the graph at its location with its key and a new write's key is above those at its
    location; restricted to the prefix's events when the prefix keeps the source of each of its
    reads
  * {name}`FVM.Concurrency.poolGraph_snoc`, {name}`FVM.Concurrency.poolGraph_snoc'` (an update);
    {name}`FVM.Concurrency.poolGraph_take`
*
  * a prefix-closed porf-acyclic graph model
  * its log image, the run logs that some well-formed consistent graph fits, prefix-reachable by
    re-interleaving
  * {name}`FVM.Concurrency.Fits`, {name}`FVM.Concurrency.LogCons`,
    {name}`FVM.Concurrency.logCons_prefixReachable`
:::
