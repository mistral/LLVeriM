import VersoManual
import FVM.Core
import FVM.Libraries.Concurrency.PoolGraph
import FVM.Libraries.Memory.WeakModels
import FVM.Libraries.Memory.Races
import FVM.Libraries.Memory.Binding.DRF.Rvwmo
import FVM.Tests.Concurrency.Model.Support

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Weak memory models" =>
%%%
tag := "graph-models"
%%%

Threads that share a memory can produce outcomes that no interleaving of their steps explains. The
models that allow some of them are known as _weak memory models_. The Concurrency libraries judge a
run by its execution graph and a graph model, and give one model, sequential consistency (SC),
which allows none ({ref "graphs-and-models-sequential-consistency"}[Sequential consistency]).

The atomic accesses of C and C++ allow some such outcomes, and so do the RISC-V and x86 instruction
sets, so a language with such accesses, or whose programs are one of these instruction sets' code,
needs a weak model. This library gives it a choice of four, built on the libraries
`Concurrency.Graph` and `Concurrency.Model`, which this chapter calls
{ref "graphs-and-models"}[graphs and models] after their chapter; it imports no layer of the core
itself. The models differ in the outcomes they allow, in how a language bound to one can be judged,
and in what the library proves for such a language.

The models' names are the literature's:

- *RC11*, for "repaired C11", is a model of the atomic accesses of C and C++, proposed in 2017 to
  repair the memory model of their 2011 standards, ISO C11 and C++11, which the literature calls C11
  together.
- *Coherence-only* is RC11 without its axiom against cycles of program order and reads-from. The
  name is this library's.
- *RVWMO*, for "RISC-V weak memory ordering", is the model of the RISC-V instruction set.
- *TSO*, for "total store order", is the model of x86 processors and of RISC-V processors with the
  Ztso extension.

Neither RC11 nor coherence-only is C++20's model: both lack C++20's rule that a sequentially
consistent access precedes a sequentially consistent fence in the order of sequentially consistent
operations when the access precedes, in the extended coherence order, an atomic access that happens
before the fence (\[atomics.order\] paragraph 4.2). So, with either release sequence, they accept
some runs that C++20 forbids ({ref "graph-models-known-wrong-answers"}[Known wrong answers of this
release]). RVWMO and TSO order the accesses on either side of a spawn, a join or a barrier only as
their own rules order two accesses, so they too accept some runs that a system does not show (in the
same section).

Their sources are in the {ref "credits-graph-models"}[credits].

Each model is a list of axioms, each `acyclic r`, `irrefl r` or `empty r` on relations between
events, in the relational language of graphs and models
({ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language]), and
reads a mode only through a type class that every language's modes implement. So one definition
serves every language, and the theorems of graphs and models about every model of the relational
language hold for each model with no proof of its own.

*Terms from graphs and models.* The first sections need five; the others are recalled where they are
used.

- An execution graph has a run's events, such as memory accesses, fences and thread operations,
  and three relations: program order, each thread's events in order with the edges that thread
  operations add; reads-from, from a read to the write it takes its value from, its source
  write; and the coherence order, a total order of the writes to each location, the order in
  which they take effect ({ref "graphs-and-models-events-and-graphs"}[Events and graphs]).
- An update is one event that reads a location and writes it, as a read-modify-write does
  ({ref "graphs-and-models-events-and-graphs"}[Events and graphs]).
- A model's happens-before is the order it puts between events
  ({ref "graphs-and-models-graph-models"}[Graph models]).
- Binding a language to a model judges its runs by the model: in order, the graph checked at
  each step, so that a run the model rejects stops at the step that goes wrong; or on whole runs,
  only the complete graph checked ({ref "graphs-and-models-graph-models"}[Graph models]).
- A bundle gathers what one way of judging asks of a model:
  {name}`FVM.Concurrency.SplitModel.FitW` for whole runs, {name}`FVM.Concurrency.SplitModel.Fit`
  for judging in order ({ref "graphs-and-models-graph-models"}[Graph models]; the bundles of this
  library's models are in {ref "graph-models-how-the-parts-fit"}[How the parts fit]).

:::table +header
*
  * part
  * what it gives
*
  * What a language supplies
  * its modes, C11's orderings, the models' parameters, and accesses wider than a location
*
  * What it offers
  * the definitions a binding uses, and what the binding does with them
*
  * What each model allows
  * the models' verdicts on the running examples, an example of use, and how to choose a model
*
  * What it guarantees
  * the bundle each model meets, and the tests against independent tools
*
  * Limits
  * no bundle for RVWMO or TSO, no rule for consume, and no race reported
*
  * Known wrong answers of this release
  * the runs that RC11 and coherence-only accept and C++20 forbids
*
  * How it works
  * RC11 and coherence-only, RVWMO, TSO, and how the first two meet what a binding needs
:::

# What a language supplies
%%%
tag := "graph-models-what-a-language-supplies"
%%%

A language bound to one of the models supplies its modes, and the parameters the model leaves to
it:

- *Its modes*: a type with an instance of the type class {name}`FVM.Concurrency.ModeClass` of graphs
  and models ({ref "graphs-and-models-access-modes"}[Access modes]), the only way a model reads a
  mode. The instance says whether an access is atomic, whether it releases or acquires, whether it
  is sequentially consistent, and whether two modes are _apart_: their accesses do not act
  atomically together, so reads-from between them does not synchronise.
- *Optionally, C11's orderings*, which the library gives already classified
  ({ref "graph-models-the-orderings-of-c11"}[The orderings of C11]).
- *For RC11 and coherence-only, a release sequence*, which says through which later writes a
  releasing write still synchronises: RC11's form of that of C11 and C++11, or that of C++20,
  whichever the language's standard follows ({ref "graph-models-rc11-and-coherence-only"}[RC11 and
  coherence-only]); the release sequence is all of C++20 that the choice brings, and neither model
  has C++20's fence rule ({ref "graph-models-known-wrong-answers"}[Known wrong answers of this
  release]).
- *The initial value of each location*, a function from locations to values, which a read with no
  source write returns ({ref "graphs-and-models-the-initial-state"}[The initial state]).
- *For RVWMO and TSO, four more classifiers* of the same type class, each with a default: what a
  fence orders, whether an access is half of a read-modify-write split in two, the access's
  dependencies, and the read such a write pairs with
  ({ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an ordering model]).
- *For accesses wider than a location, or updates atomic towards only some writes*, the access
  group and position of each event, and a reading of joint sources
  ({ref "graph-models-accesses-wider-than-a-location"}[Accesses wider than a location]).

## The orderings of C11
%%%
tag := "graph-models-the-orderings-of-c11"
%%%

Many languages take the orderings of their atomic accesses from C11. A wrong classification of them
would change verdicts with no error to show it, so the library classifies them once, and its tests
check each one.

The orderings are {name}`FVM.Memory.WeakModels.C11Ord`: relaxed, acquire, release, acquire-release
and sequentially consistent. Each is atomic, no two are apart, and the rest of the classification
is:

- *releasing*: release, acquire-release and sequentially consistent;
- *acquiring*: acquire, acquire-release and sequentially consistent;
- *sequentially consistent*: sequentially consistent alone.

A plain access has no ordering. A language with plain and atomic accesses takes `Option C11Ord` as
its modes, with the library's instance `ModeClass (Option C11Ord)`: `none` is a plain access, which
is not atomic and neither releases nor acquires, and `some o` is classified as `o`.

*Richer modes.* A language whose modes carry more than an ordering, such as a scope (the group of
threads an access synchronises with), maps the ordering onto these. RC11 gives the same verdict on a
graph and on its image under a map of modes that keeps the classification RC11 reads, apartness
included ({name}`FVM.Memory.WeakModels.RC11.cons11_mapMd`, from
{name}`FVM.Concurrency.Cat.cons_mapMd` of graphs and models). C11's sixth ordering, consume, has no
place here ({ref "graph-models-limits"}[Limits]).

## Accesses wider than a location
%%%
tag := "graph-models-accesses-wider-than-a-location"
%%%

A language needs this section when an access may cover several locations, or when its definition
keeps an update atomic only towards some of the writes it may read. Graphs and models set out the
terms ({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location]):
the graph has one event per location, and the events of one access form its access group, named
through their modes; an update's joint source writes are those it acts atomically with, by default
atomic and with a mode not apart from its own; and joint sources are decided event by event, the
default, per access, or with every source joint.

_Update atomicity_, one of RC11's axioms, asks that no write come between an update's source write
and the update in the coherence order. RC11 therefore rejects the example, from graphs and models,
of an update whose source is plain (`FVM.Tests.Memory.WeakModels.Extension.JointUpd`, `GA`): thread
`0` writes `x := 1` plainly, then `x := 2` relaxed; thread `1`'s update reads `x := 1` and comes
after `x := 2` in the coherence order.

The variants {name}`FVM.Memory.WeakModels.RC11.catJ` and {name}`FVM.Memory.WeakModels.Coh.catJ` read
an update with no joint source as two parts, a read then a write, and keep update atomicity only
towards joint source writes. Dropping the atomicity axiom alone would not do: the update read a
value that `x := 2` overwrites, and `x := 2` comes before it in the coherence order, a cycle that
RC11's axiom against an update preceding itself through communication edges forbids. The variants
accept every graph the base models accept ({name}`FVM.Memory.WeakModels.RC11.cons_J`). Event by
event they accept the example too; with every source joint, `x := 1` is joint and both reject it
(`rcAny`, `cohAny`). Their bundles are proved for the event-by-event reading and with every source
joint: per access, an access's last event can make its earlier events' sources joint, so a
consistent graph extended by it may fail.

On a graph whose updates all have a joint source write
({name}`FVM.Concurrency.JointRel.AllJoint`), no update is read in two parts, and the variants accept
exactly the graphs the base models accept, in every reading
({name}`FVM.Memory.WeakModels.RC11.cons_iff_catJ_of_joint`,
{name}`FVM.Memory.WeakModels.Coh.cons_iff_catJ_of_joint`). Event by event, at modes none of which
are apart, that asks every update to read an atomic write. Off such graphs the two may differ, by
design: an update whose source is not joint, as in the example, or that reads no write, is read in
two parts, and the equivalence says nothing of such a graph.

Graphs and models also add an optional condition, _no tearing_: the events of an untorn access (by
default an atomic one) that read untorn writes all read one write access. The library's extension
theorems keep it
({ref "graph-models-memorygraphmodelsextensiongroup"}[`WeakModels.Extension.Group`]).
An instruction set's accesses are single-copy atomic instead, which its model states by ordering
whole accesses ({ref "graphs-and-models-whole-accesses-in-a-models-order"}[Whole accesses in a
model's order]): the language supplies the access groups to RVWMO over whole accesses
({ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an ordering model]).

# What it offers
%%%
tag := "graph-models-what-the-library-offers"
%%%

The library {ref "bindings"}[Bindings] defines bindings; graphs and models state what one asks of a
model ({ref "graphs-and-models-graph-models"}[Graph models]), and the graph of a pool run what
judging a run in order needs ({ref "pool-graph-judging-runs-by-a-graph-model"}[Judging runs by a
graph model]). This library gives a binding its models ({name}`FVM.Concurrency.Cat`: axioms, a
happens-before, and flags, none in the library's models), RC11 and coherence-only also as
_split models_ ({name}`FVM.Concurrency.SplitModel`), checked partly at every step and partly on the
whole run
({ref "graphs-and-models-split-models-and-truncation-exactness"}[Split models and
truncation-exactness]), and the proofs of their bundles.

:::table +header
*
  * definition
  * takes
  * gives
*
  * {name}`FVM.Memory.WeakModels.RC11.cat`, {name}`FVM.Memory.WeakModels.Coh.cat`
  * a release sequence, {name}`FVM.Memory.WeakModels.RC11.rs11` or
    {name}`FVM.Memory.WeakModels.RC11.rs20`
  * RC11 or coherence-only, as a model of the relational language;
    {name}`FVM.Memory.WeakModels.RC11.cat11` is `RC11.cat RC11.rs11`
*
  * {name}`FVM.Memory.WeakModels.Rvwmo.cat`
  * nothing
  * RVWMO, as a model of the relational language
*
  * {name}`FVM.Memory.WeakModels.Rvwmo.catAcc`
  * the access group each mode names
  * RVWMO over whole accesses, for accesses wider than a location
*
  * {name}`FVM.Memory.WeakModels.Tso.cat`
  * nothing
  * TSO, as a model of the relational language
*
  * {name}`FVM.Memory.WeakModels.RC11.splitInit`, {name}`FVM.Memory.WeakModels.Coh.splitInit`
  * the initial values, a release sequence
  * the model as a split model whose step part also asks that a read with no source write return
    its location's initial value
*
  * {name}`FVM.Memory.WeakModels.RC11.fit`, {name}`FVM.Memory.WeakModels.Coh.fitW`
  * a release sequence that leaves a new event only back to itself
    ({name}`FVM.Memory.WeakModels.RC11.rs11_loops`, {name}`FVM.Memory.WeakModels.RC11.rs20_loops`)
  * {name}`FVM.Concurrency.SplitModel.Fit` for RC11, {name}`FVM.Concurrency.SplitModel.FitW` for
    coherence-only
*
  * {name}`FVM.Memory.WeakModels.RC11.catJ`, {name}`FVM.Memory.WeakModels.RC11.splitInitJ`,
    {name}`FVM.Memory.WeakModels.RC11.fitJ`, {name}`FVM.Memory.WeakModels.Coh.catJ`,
    {name}`FVM.Memory.WeakModels.Coh.splitInitJ`, {name}`FVM.Memory.WeakModels.Coh.fitWJ`
  * what their base takes, the group and position of each event, and a reading of joint sources
  * the same, with update atomicity only towards joint sources
:::

*What a binding provides.* To use one of these models, a binding:

- logs each step's events as labels with the language's modes, gives each read its source write,
  and orders the writes to each location ({ref "graphs-and-models-graph-models"}[Graph models]);
- checks the graph by the split model, at every step or on the complete graph;
- relies on the model's bundle for the rest ({ref "graphs-and-models-how-the-parts-fit"}[How the
  parts fit] in graphs and models, {ref "graph-models-what-a-binding-needs-of-the-models"}[What a
  binding needs of the models] here);
- finds races, if its language gives them a meaning
  ({ref "graph-models-choosing-a-model"}[Choosing a model]).

The {ref "graph-models-reference"}[Reference] gives the signatures.

# What each model allows
%%%
tag := "graph-models-what-each-model-allows"
%%%

*Running examples.* The two running examples of {ref "graphs-and-models"}[Graphs and models]
recur, with orderings on their accesses, through the rest of the chapter. In both, thread `0`
writes `0` to `x` and `y`, then spawns threads `1` and `2`:

- The flag program: thread `1` writes `x := 1`, then `y := 1`; thread
  `2` reads `y`, then `x`. The outcome asked about is `y = 1`, then `x = 0`.
- The crossed reads: thread `1` reads `x`, then writes `y := 1`; thread
  `2` reads `y`, then writes `x := 1`. The outcome asked about is that both reads return `1`, each
  from the other thread's write.

A verdict is about the outcome: some well-formed graph with these event labels is consistent.
Accesses that a row does not qualify are relaxed. Thread `0`'s writes release in the tests of RC11
and coherence-only and are plain in those of RVWMO, which changes no verdict: each later access to
those locations sees them through program order at the same location.

:::table +header
*
  * program
  * SC
  * RC11
  * coherence-only
*
  * flag program, relaxed
  * rejects
  * accepts
  * accepts
*
  * flag program, releasing flag write, acquiring read
  * rejects
  * rejects
  * rejects
*
  * crossed reads, relaxed
  * rejects
  * rejects
  * accepts
:::

With relaxed accesses nothing orders thread `1`'s writes before thread `2`'s reads, and RC11 lets
the read of `x` take the old value. With the release and the acquire, reading the flag orders
`x := 1` before the read of `x`, which then cannot take an overwritten value
({ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]).

RVWMO's modes are an instruction set's, and its tests run the examples with plain accesses: it
accepts both outcomes, and rejects the crossed reads' once each write depends on its thread's read
(`FVM.Tests.Memory.WeakModels.Rvwmo.Shapes0` and `Shapes1`: `mp`, `lb`, and `lb` with the
dependencies `lbD`). TSO rejects both outcomes with plain accesses
(`FVM.Tests.Memory.WeakModels.Tso`).

Notice that modes change only the weak models' verdicts.

*Example of use.* This example decides the first row, the relaxed flag program, under RC11 and SC,
as the library's tests do. The tests use a checker, not a binding, so the example mixes the
library's API with test helpers:

```lean -show
namespace WeakModelsExample
open FVM.Concurrency FVM.Tests.Concurrency.Model FVM.Memory.WeakModels
open FVM.Concurrency.Check
```

```lean
abbrev rc11 : Cat Mo Nat Nat Empty := RC11.cat11

def flag : List (List (Lab Mo Nat Nat Empty)) :=
  [init 2, [.wr .rlx 0 1, .wr .rlx 1 1], [.rd .rlx 1 1, .rd .rlx 0 0]]

example : Allowed .forbidden rc11 flag [] := allowed (by decide +kernel)
example : ¬ Allowed .forbidden sc flag [] := forbidden (by decide +kernel)
```

Each token:

- `Cat Mo Nat Nat Empty` is a model of the relational language over the language's four types
  ({ref "graphs-and-models-events-and-graphs"}[Events and graphs]): its modes
  {name FVM.Tests.Concurrency.Model.Mo}`Mo`, its locations and its values, both `Nat` (`x` is
  `0`, `y` is `1`), and the payloads of observable events, `Empty` since the program has none.
- {name}`FVM.Memory.WeakModels.RC11.cat11` is the library's RC11 with C11's release sequence.
- A thread is a list of labels ({name}`FVM.Concurrency.Lab`) in program order. A label takes its
  mode, its location and its value: `.wr .rlx 0 1` is a relaxed write of `1` to `x`, and
  `.rd .rlx 0 0` a relaxed read of `x` that returns `0`; a fence is `.fence m`, an update
  `.upd m x v v'`. The labels fix the values read, so the list states the outcome.
- {name FVM.Tests.Concurrency.Model.init}`init` `2` is thread `0`: releasing writes of `0` to
  `x` and `y`, then spawns of threads `1` and `2`.
- `Allowed .forbidden rc11 flag []` ({name}`FVM.Concurrency.Check.Allowed`) says that some
  well-formed graph with these threads is
  consistent under the model, accepted by it. Its first argument,
  {name}`FVM.Concurrency.Sourceless.forbidden`, asks every read to have a source write; the last,
  `[]`, lists coherence edges the graph must have, here none.
- {name FVM.Tests.Concurrency.Model.sc}`sc` is the SC of graphs and models,
  {name}`FVM.Concurrency.SC.cat`, at the same types.
- The checker of graphs and models, {name}`FVM.Concurrency.Check.verdict`, tries every choice
  of reads-from and coherence order; `decide +kernel` proves its answer by running it in the
  kernel, and the tests' {name FVM.Tests.Concurrency.Model.allowed}`allowed` and
  {name FVM.Tests.Concurrency.Model.forbidden}`forbidden` turn that answer into a theorem, through
  {name}`FVM.Concurrency.Check.allowed_of_verdict` and
  {name}`FVM.Concurrency.Check.not_allowed_of_verdict`.

Notice that RC11 allows the outcome and SC forbids it. Only
{name FVM.Memory.WeakModels.RC11.cat11}`RC11.cat11` is the library's, and
{name FVM.Concurrency.Cat}`Cat`, {name FVM.Concurrency.Lab}`Lab`,
{name FVM.Concurrency.Sourceless}`Sourceless`, {name FVM.Concurrency.SC.cat}`SC.cat` and the
checker are those of graphs and models; `rc11` and `flag` are the example's own, and the others,
{name FVM.Tests.Concurrency.Model.Mo}`Mo` included, are helpers of their tests
(`FVM.Tests.Concurrency.Model`), in whose place a language puts its own modes and its binding.

The tests write the initial values in thread `0` and forbid sourceless reads; a binding gives the
initial values to the model instead, and takes the model's bundle. Here RC11 with C11's release
sequence, on a memory whose locations all start at `0`, meets
{name FVM.Concurrency.SplitModel.Fit}`Fit`, and its happens-before is
{name}`FVM.Memory.WeakModels.RC11.hb` at that release sequence, an expression of the relational
language, which `.den G` reads as a relation on the graph `G`:

```lean
abbrev rc11Init : SplitModel Mo Nat Nat Empty := RC11.splitInit (fun _ => 0) RC11.rs11

example : rc11Init.Fit (fun _ => 0) := RC11.fit RC11.rs11_loops

example (G : Graph Mo Nat Nat Empty) : rc11Init.hb G = (RC11.hb RC11.rs11).den G := rfl
```

```lean -show
end WeakModelsExample
```

Notice that the initial values appear twice: the split model checks a read with no source write
against them, and the bundle holds for memories that start at them.

Every verdict of the table is proved in the tests, on the programs `mpRlx`, `mpRA` and `lbRlx`, one
per row, in `FVM.Tests.Memory.WeakModels.Litmus.MessagePassing0` and `LoadBuffering`: by the
checker, as the example of use proves the first row's SC and RC11 verdicts, or from another model's
verdict ({name}`FVM.Memory.WeakModels.Coh.rc11_iff`,
{name}`FVM.Memory.WeakModels.RC11.cons20_of_cons11`). The tests' modes map onto `Option C11Ord`
keeping what RC11 reads, so RC11 gives a language with C11's orderings the same verdicts
({name}`FVM.Memory.WeakModels.RC11.cons11_mapMd`).

## Choosing a model
%%%
tag := "graph-models-choosing-a-model"
%%%

Read as a choice, the table of verdicts asks one thing of the language's definition: whether it
permits the outcome of the relaxed crossed reads. RC11 accepts exactly the graphs that
coherence-only accepts and that have no cycle of program order and reads-from, and the crossed
reads' graph has one
({ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]).

That cycle also decides how a language can be judged. Judged in order, a graph grows one event at
a time, each after its program-order predecessors and its source write, so a graph with a cycle of
the two is never reached. A model that accepts one, as coherence-only and RVWMO do, would lose that
outcome step by step, and is judged on whole runs. A model with no well-formed consistent graph
of that kind, nor one with a cycle through the causal edges, which every model of the library
rejects ({ref "graphs-and-models-the-causal-order"}[The causal order]), is _porf-acyclic_
({ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
construction]).

What a language gets and loses with each:

- *RC11*, the default for a language whose definition forbids the crossed reads' outcome. It is
  judged in order: a run that the model rejects stops at the step that goes wrong, and the
  Concurrency libraries' theorem that step checks give exactly the consistent graphs applies, since
  it asks for a porf-acyclic model ({name}`FVM.Concurrency.corresponds`). It rejects a few graphs
  that RC11 as published accepts ({ref "graph-models-rc11-and-coherence-only"}[RC11 and
  coherence-only]).
- *Coherence-only*, for a language whose definition permits that outcome. Judged on whole runs, a
  rejected run is not stopped at the step that goes wrong, and that theorem does not apply. On the
  pool, judging whole runs leaves two ways of judging what follows undefined behaviour free to
  disagree, so a language bound to a graph model is judged in order
  ({ref "pool-graph-logs-that-a-consistent-graph-fits"}[Logs that a consistent graph fits]); bound
  to coherence-only, it then never reaches a graph with a cycle of program order and reads-from
  ({name}`FVM.Memory.WeakModels.Coh.built_iff_porf`). On a fragment of the graphs, coherence-only
  accepts exactly what RC11 accepts ({ref "graph-models-rc11-and-coherence-only"}[RC11 and
  coherence-only]).
- *RVWMO*, for a language whose programs are RISC-V code, judged on whole runs, with no bundle
  ({ref "graph-models-limits"}[Limits]).
- *TSO*, for a language whose programs are x86 code or RISC-V code under Ztso, judged on whole runs
  as RVWMO is, with no bundle. A well-formed graph it accepts has a cycle of program order and
  reads-from only if program order alone has one, which serves DRF-SC; but it accepts two threads
  that spawn each other, a cycle of program order, so it is not porf-acyclic
  ({ref "graph-models-tso-total-store-order"}[TSO, total store order]).

*Races.* RC11 and coherence-only have no axiom about races: like SC, they accept a plain read of a
racing plain write. A race's meaning is the language's, undefined behaviour for some, a defined
outcome for an instruction set, so the models leave races to the binding
({ref "graphs-and-models-graph-models"}[Graph models]). A language that makes races undefined
behaviour finds them in one of two ways:

- *From the model's happens-before*, its field `hb`: for RC11,
  {name}`FVM.Memory.WeakModels.RC11.hb`, program order and synchronisation, which coherence-only
  shares. It is a proposition about a graph, and a binding reads races from it: two conflicting
  accesses, not both atomic, that it leaves unordered, say.
- *From the clock pass* of the library {ref "races"}[Races along a run]
  ({name}`FVM.Memory.Races.hbAccs`), which computes a happens-before of its own along a run, one
  event at a time, and lists the racing pairs ({name}`FVM.Memory.Races.hbPairs`), so that a language
  judged in order can decide at each access whether it races. It reads each run as sequentially
  consistent, a read taking the latest overlapping write before it,
  so under these models its sources, and so its races, may differ from the graph's; no theorem
  relates it to a model's happens-before.

Under RVWMO and TSO a race has a defined outcome; their happens-before only names the order the
model keeps.

# What it guarantees
%%%
tag := "graph-models-what-the-library-guarantees"
%%%

A language relies on theorems, proved for every mode type and, where a model takes one, either
release sequence, and on the litmus suite, which only tests the models' verdicts against
independent tools on small programs. Their limits come right after them
({ref "graph-models-limits"}[Limits]). For accesses wider than a location, RVWMO over whole
accesses gives single-copy atomicity: a read access that reads another thread's write access sees,
at each other location it reads where that access writes, that access's write or a later one
({name}`FVM.Memory.WeakModels.Rvwmo.sees_of_catAcc`), and two write accesses of other threads that
it reads from, each with a write at a location it takes from the other, are one
({name}`FVM.Memory.WeakModels.Rvwmo.untorn_of_catAcc`).

## How the parts fit
%%%
tag := "graph-models-how-the-parts-fit"
%%%

Each row of the table is a property from graphs and models
({ref "graphs-and-models-how-the-parts-fit"}[How the parts fit]), which also gives SC's column.
Porf-acyclicity is defined in {ref "graph-models-choosing-a-model"}[Choosing a model]; the others
are:

- _truncation-exact_: its step part is porf-acyclic and its whole-run part survives closed
  prefixes, so checking every prefix of a run gives exactly the consistent graphs
  ({ref "graphs-and-models-split-models-and-truncation-exactness"}[Split models and
  truncation-exactness]);
- _extensible by a sink_: a consistent partial run has a consistent next step
  ({ref "graph-models-what-a-binding-needs-of-the-models"}[What a binding needs of the models]);
- _one thread sees the latest write_: on one thread, every read returns the latest earlier write to
  its location, or its initial value, as a sequential memory would
  ({ref "graphs-and-models-one-thread-sees-the-latest-write"}[One thread sees the latest write]);
- _consistency of infinite graphs is admissible_: a run that never ends has a consistent graph when
  its finite approximations have ({ref "graphs-and-models-infinite-graphs"}[Infinite graphs]).

:::table +header
*
  * property
  * RC11, either release sequence
  * coherence-only
  * RVWMO
  * TSO
*
  * porf-acyclic ({name}`FVM.Concurrency.GraphModel.PorfAcyclic`)
  * yes
  * no
  * no
  * no
*
  * truncation-exact ({name}`FVM.Concurrency.SplitModel.TruncExact`)
  * yes
  * no
  * no
  * no
*
  * extensible by a sink ({name}`FVM.Concurrency.Cat.cons_of_sink`)
  * yes
  * yes
  * not proved
  * not proved
*
  * one thread sees the latest write ({name}`FVM.Concurrency.seesLatest_of_noPoCom`)
  * yes
  * yes
  * not stated
  * not stated
*
  * consistency of infinite graphs is admissible ({name}`FVM.Concurrency.Cat.adm_consistentInf`)
  * yes
  * yes
  * yes
  * yes
*
  * bundle
  * {name}`FVM.Concurrency.SplitModel.Fit`
  * {name}`FVM.Concurrency.SplitModel.FitW`
  * none
  * none
:::

_Yes_ is proved, by the library or, for every model of the relational language, by graphs and
models. _No_ is disproved: the tests give a consistent graph with a cycle of program order and
reads-from, the crossed reads with relaxed or plain accesses, or for TSO two threads that spawn
each other, and a model that is not porf-acyclic is not truncation-exact either. _Not proved_: the
library has no proof. _Not stated_: the condition of graphs and models holds, but the library
states no theorem ({ref "graph-models-limits"}[Limits]). TSO's column is RVWMO's, though only a
graph whose program order alone has a cycle keeps TSO from being porf-acyclic
({ref "graph-models-tso-total-store-order"}[TSO, total store order]).

*The bundles.* Their contents are those of graphs and models
({ref "graphs-and-models-how-the-parts-fit"}[How the parts fit]):
{name FVM.Concurrency.SplitModel.FitW}`FitW` asks that the whole-run part add nothing to the step
part, that the graph with no event be accepted, extension by a sink and one thread seeing the latest
write; {name FVM.Concurrency.SplitModel.Fit}`Fit` adds truncation-exactness.

## How the models are checked
%%%
tag := "graph-models-how-the-models-are-checked"
%%%

A slip in transcribing an axiom changes verdicts without breaking any theorem, since the theorems of
graphs and models hold for every list of axioms. So the library compares its verdicts with those of
two independent tools, Dat3M and herd7 ({ref "credits-graph-models"}[credits]), on the same small
programs, its litmus suite ({ref "graph-models-the-litmus-suite"}[The litmus suite]). A _litmus
test_ is a small program with one outcome, and the question whether a model allows it. The
comparison is the library's validation, an experiment whose results are recorded: every build checks
the library's recorded verdicts again, and the tools run only when the experiment is rerun
({ref "maintaining-tests-and-validation"}[Tests and validation]).

- More than a thousand C litmus tests are translated into Lean, with one checked verdict per test
  and model, or, for two tests, a check that the outcome is unreachable.
- SC, from graphs and models, and the library's RC11 agree with both tools on every test that a tool
  answers. RC11 with C++20's release sequence ({name}`FVM.Memory.WeakModels.RC11.rs20`) is compared
  with one tool, Dat3M running RC11 with that release sequence, and agrees on every test; no tool
  runs C++20's own model, so the suite does not compare the library with C++20
  ({ref "graph-models-known-wrong-answers"}[Known wrong answers of this release]).
- RC11's variant with joint sources ({name}`FVM.Memory.WeakModels.RC11.catJ`) is not run on the
  suite: on a well-formed graph whose updates all read a joint source, it accepts exactly what RC11
  accepts ({ref "graph-models-accesses-wider-than-a-location"}[Accesses wider than a location]), so
  RC11's verdicts there are its verdicts. The suite writes initial values atomically, so event by
  event that covers every test whose updates access only locations written atomically. Four of
  Dat3M's tests let an acquire update read a plain write (`c_p`, `c_p_reorder`, `c_pq`,
  `c_pq_reorder`): event by event the equivalence says nothing of them; with every source joint
  ({name}`FVM.Concurrency.JointRel.any`), whose fragment asks only that every update read a write,
  it covers them too. Off the fragment, on an update that reads no write, which a language's own
  runs may have, the suite checks nothing of the variant.
- Coherence-only, which neither tool has, is compared with the tools' model of C11, which also
  lacks the axiom against cycles of program order and reads-from but differs elsewhere. Each of
  the 45 disagreements, all under coherence-only, is explained by a known difference between the
  two models, by a tool's artefact or limitation, or, in one test, by herd7 leaving an
  expression's operands unsequenced; none by a slip in the library's axioms.
- RVWMO is checked on 28 shapes: 23 tests of the RISC-V instruction set's own litmus suite,
  against their recorded herd and Flat verdicts, and five of the test modules' own variants, with
  verdicts derived by hand.
- TSO is checked on eight shapes against herd7's models of the two instruction sets it serves, Ztso
  and x86, whose verdicts and files the tests record; two graphs with spawns, which herd7's tests
  have no form for, are checked in Lean only.
- RVWMO over whole accesses is checked against herd7's model of Arm with mixed sizes, since herd7
  has none of RISC-V: on seven shapes over the halves of a word, where the two instruction sets do
  not differ, the states it allows are exactly herd7's; three of four tests of herd7's own
  mixed-size catalogue agree, and the fourth differs between the instruction sets
  ({ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an ordering model]); and it allows the three
  mixed-size variants that the RISC-V specification says its axiomatic models permit.

*The values a translated test reads* come from a finite domain: the initial values, the outcome's
constants and the values written. That is exact for SC and RC11, which accept no cycle of program
order and reads-from. Through such a cycle a coherence-only read may return a value _out of thin
air_, one that only the cycle produces: in the crossed reads with each thread writing the value it
read, both reads may return `42`. So four coherence-only verdicts of the suite that forbid an
outcome hold only within the domain; the model itself bounds no value.

# Limits
%%%
tag := "graph-models-limits"
%%%

*No bundle for RVWMO or TSO.* The library proves for RVWMO and TSO neither of the two checks that
both bundles ask for, so a language bound to one of them has no proof that the model never stops a
run the program could continue, nor that one thread behaves as a sequential memory:

- extension by a sink: their axiom that a read-modify-write of two events is atomic is an
  `empty r`, which the sink theorem of graphs and models does not cover, since an edge into the new
  event can make the relation non-empty;
- one thread seeing the latest write: their axiom that program order agrees with communication
  at each location meets the condition of graphs and models for it
  ({ref "graphs-and-models-one-thread-sees-the-latest-write"}[One thread sees the latest write]),
  but the library does not state it.

*Annotated plain accesses, as herd reads them.* The litmus tests check annotated plain loads and
stores as herd7's model reads them, release-consistent only; the specification's reading, Zalasr's
sequentially consistent instructions, is checked on two tests
({ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an ordering model]).

*The causal axiom.* Every model of the library carries the causal axiom of graphs and models
({ref "graphs-and-models-the-causal-order"}[The causal order]), RVWMO included: it rejects load
buffering through an asynchronous agent, a read, then a spawn that orders nothing of an agent whose
write the read takes, which a processor that starts the agent before the read completes can show
({ref "graphs-and-models-the-causal-order"}[The causal order] says why the axiom stays).

*Consume.* C11's sixth ordering, consume, orders only what depends on the value read, and the
library's models have no rule for it. A language that admits it maps it onto acquire, which orders
more: the bound language then allows no more outcomes than consume would, and fewer in some
programs, so a proof that no run reaches an outcome does not carry over to consume.

*Races.* The models report no race; a binding finds them through its race rule, which names its
own order ({ref "bindings-what-a-race-does"}[What a race does] in Bindings), and the clock pass of
{ref "races"}[Races along a run] finds them along one run
({ref "graph-models-choosing-a-model"}[Choosing a model]).

# Known wrong answers of this release
%%%
tag := "graph-models-known-wrong-answers"
%%%

In two cases the library's models answer otherwise than the standard or the system they follow. Both
add runs, so a report of undefined behaviour that rests on one can be false, while a proof that no
run reaches an outcome stays sound.

*C++20's fence rule.* RC11's order of sequentially consistent operations, which coherence-only
shares, and the order of the variants with joint sources do not contain all of
`esc ; eco ; [atomic] ; hb ; fsc`, C++20's rule (\[atomics.order\] paragraph 4.2) that orders a
sequentially consistent access before a sequentially consistent fence when the access precedes, in
the extended coherence order, an atomic access that happens before the fence. With either release
sequence, the models therefore accept some runs with sequentially consistent fences that C++20
forbids. The release sequence of C++20 ({name}`FVM.Memory.WeakModels.RC11.rs20`) is all of C++20
that the choice brings. The litmus suite does not show the gap, since no tool in it runs C++20's
own model ({ref "graph-models-the-litmus-suite"}[The litmus suite]).

*Thread operations under RVWMO and TSO.* The orders that a synchronising spawn, a join and a
barrier's phase put between threads are program order in the graph
({ref "graphs-and-models-program-order-across-threads"}[Program order across threads]). RVWMO's
preserved program order keeps only the pairs of memory accesses that its rules pick, and TSO's adds
only the orders from a read and to a write. So under RVWMO a write before a synchronising spawn need
not be seen before the new thread's write to another location, and under TSO a write before such an
operation need not be seen before a read after it. A system creates, joins and meets threads through
calls that order memory, so the two models accept some outcomes through these operations that a
system does not show.

# How it works
%%%
tag := "graph-models-how-the-models-work"
%%%

The rest of the explanation gives as much of the design as choosing a model and binding a language
to it need.

## RC11 and coherence-only
%%%
tag := "graph-models-rc11-and-coherence-only"
%%%

*Synchronisation.* A write with a releasing mode synchronises with an atomic read with an acquiring
mode that reads from it, or from a later write of its release sequence (*Two release sequences*). A
releasing fence before the write, or an acquiring fence after the read, can stand in for its mode.
Reads-from synchronises only between modes that are not apart, so two accesses that do not act
atomically together are left to race. RC11's happens-before is program order and synchronisation,
closed under sequence.

*Two release sequences.* A write's release sequence is the writes after it through which an
acquiring read still synchronises with it, a parameter of the model:

- {name}`FVM.Memory.WeakModels.RC11.rs11`, RC11's form of the release sequence of C11 and C++11:
  chains of updates, each reading the write before it, and also a later atomic write of the
  releasing thread to the same location, even when another thread's write comes between them in the
  coherence order;
- {name}`FVM.Memory.WeakModels.RC11.rs20`, that of C++20: only chains of updates.

The second synchronises less, so it forbids less
({name}`FVM.Memory.WeakModels.RC11.cons20_of_cons11`).

*Thread operations and barriers.* RC11's happens-before contains the whole program order, with its
edges across threads ({ref "graphs-and-models-program-order-across-threads"}[Program order across
threads]), so a barrier is release-acquire synchronisation among a phase's members, with no rule of
its own ({name}`FVM.Memory.WeakModels.RC11.hb_across_bar`).

*The axioms.* RC11 ({name}`FVM.Memory.WeakModels.RC11.cat`) has six, each given with an outcome it
forbids. They read the _communication_ edges: reads-from, the coherence order, and _from-reads_,
from a read to every write that overwrites the value it read: the writes after its source write in
the coherence order, or every write to its location when it has no source write
({ref "graphs-and-models-events-and-graphs"}[Events and graphs]).

- The _communication axiom_: no event happens before itself, or before an event that precedes it
  through communication edges. A read cannot take a write that a write happening before the read
  has overwritten: the old data of the flag program with a releasing flag write and an acquiring
  flag read.
- No update precedes itself through communication edges: an update reads neither from itself nor
  from a write after it in the coherence order, and two updates cannot both read the same write.
- Update atomicity ({ref "graph-models-accesses-wider-than-a-location"}[Accesses wider than a
  location]). With one event per update the previous axiom implies it; it is kept from the
  published model, whose updates are two events, a read and a write, as SC keeps its own.
- The _SC order_, which RC11 derives from happens-before and communication between sequentially
  consistent accesses and fences, has no cycle. With every access sequentially consistent, it
  forbids store buffering: each thread writes one location, then reads the old value of the other.
- No cycle of program order and reads-from: it forbids the outcome of the crossed reads.
- The causal axiom of graphs and models ({ref "graphs-and-models-the-causal-order"}[The causal
  order]): no read takes a write that every run makes after it, such as the write of an agent
  started after the read by a spawn that orders nothing.

*Program order, not the order within a thread.* As published, RC11's no-thin-air axiom forbids
cycles of reads-from and the order within each thread. The library's uses the whole program order,
since the construction of graphs and models reaches only graphs with no cycle of program order and
reads-from. With the causal axiom, RC11 is then porf-acyclic, its well-formed consistent graphs are
exactly those the construction builds ({name}`FVM.Memory.WeakModels.RC11.built_iff`), and a language
bound to it can be judged in order.

The cost is small: the axiom forbids in addition only cycles through an edge of program order
between threads, as in the crossed reads with thread `1`'s write moved into a thread it spawns after
its read (`FVM.Tests.Memory.WeakModels.LitmusSync.ThreadCreation2`, `lbSpawn`). RC11 as published
allows that outcome, which no implementation shows, since creating and joining a thread are opaque
and serialising.

*Coherence-only.* {name}`FVM.Memory.WeakModels.Coh.cat` is RC11 without the axiom against cycles of
program order and reads-from, the causal axiom kept: a graph is
consistent under RC11 exactly when it is consistent under coherence-only and has no cycle of program
order and reads-from ({name}`FVM.Memory.WeakModels.Coh.rc11_iff`).

Coherence-only accepts the relaxed crossed reads, so it is neither porf-acyclic nor
truncation-exact. With releasing writes and acquiring reads they stay forbidden: their cycle then
lies in happens-before, against the communication axiom.

*Where the two agree.* The choice between the two matters only outside a fragment of the
well-formed graphs ({name}`FVM.Concurrency.Graph.CohFrag`), on which coherence-only accepts exactly
the graphs RC11 accepts ({name}`FVM.Memory.WeakModels.Coh.rc11_iff_of_frag`). The fragment holds
every graph in which each read with a source write reads from a write that happens before it, such
as the flag program with a releasing flag write and an acquiring flag read. It excludes the relaxed
crossed reads, where after each read its thread writes what the other reads
(`FVM.Tests.Memory.WeakModels.CohFrag`), though they have no race.

## RVWMO, an ordering model
%%%
tag := "graph-models-rvwmo-an-ordering-model"
%%%

An instruction set's model keeps an order between some accesses of each thread, its _preserved
program order_, and asks that this order agree with communication between threads. RVWMO
({name}`FVM.Memory.WeakModels.Rvwmo.cat`) chooses the pairs it keeps from their annotations, the
fences between them, the later access's dependencies, and the pairing of a read-modify-write
performed as two events, all read through the classifiers. The specification states the preserved
program order as thirteen numbered rules, and this section cites them by number. RVWMO's axioms
are:

- the main axiom: preserved program order, with the coherence order, from-reads and reads-from
  between threads, has no cycle;
- program order agrees with communication at each location;
- read-modify-writes are atomic, both those of one event and those of two;
- the causal axiom of graphs and models ({ref "graphs-and-models-the-causal-order"}[The causal
  order]): no read takes a write that every run makes after it, such as the write of an agent
  started after the read by a spawn that orders nothing. The crossed reads, a cycle of program
  order and reads-from alone, stay allowed.

*Dependencies as positions.* An access's mode names the earlier events of its thread that it
depends on, and the language decides which, through the classifier of dependencies it supplies
({ref "graph-models-what-a-language-supplies"}[What a language supplies]). It names them by their
positions, an event's index among its thread's events counted from `0`. A
dependency is then a static relation, one read off the events' names and labels alone, so the model
stays in the relational language and is prefix-closed, with no proof of its own: every prefix of a
consistent graph that keeps each event's program-order and reads-from predecessors is consistent
({ref "graphs-and-models-closed-prefixes-and-the-construction"}[Closed prefixes and the
construction]).

*Example.* In the crossed reads with data dependencies (`lb` with `lbD`,
{ref "graph-models-what-each-model-allows"}[What each model allows]), each write's mode names
position `0` of its thread, the read whose value it writes. That dependency puts each thread's
program-order edge in the preserved program order, so the cycle lies in the main axiom's relation,
and RVWMO rejects the outcome though no access synchronises.

*Sequentially consistent annotations.* RISC-V's acquire and release annotations have two
strengths, named after two forms of release consistency: _RCpc_, whose synchronising accesses are
processor-consistent among themselves, and _RCsc_, whose synchronising accesses are sequentially
consistent among themselves. Rule 7 orders two accesses in program order when both carry RCsc
annotations, which the model reads through the classifier {name FVM.Concurrency.ModeClass.sc}`sc`.
The specification makes RCsc the annotations of its atomic memory operations (AMOs), single
instructions that read, modify and write, and of its exclusive accesses, the load-reserved and
store-conditional of a read-modify-write split in two. It makes RCsc the load-acquire and
store-release of its Zalasr extension too. herd7's model gives RCsc to the first two only, and
reads the litmus suite's annotated loads and stores, `lw.aq` and `sw.rl`, as RCpc.

The two readings differ on store buffering where each thread writes with a store-release, then
reads with a load-acquire (`SB+porlaqs`). herd7 allows the outcome, and so does Flat, an
operational model whose verdicts the RISC-V litmus suite records beside herd7's; the library allows
it under herd7's reading. Rule 7 forbids it for Zalasr's instructions, and so does the library once
the modes say they are RCsc (`FVM.Tests.Memory.WeakModels.RvwmoLitmus.Zalasr`).

*A rule left out.* One rule of the preserved program order orders two reads `r₁` then `r₂` of a
location in one thread that read from different writes, with no write to the location between them.
The relational language cannot state it: whether a write comes between depends on
other events, which no static relation sees, and "from different writes" is a difference of
dynamic relations, those read off reads-from and the coherence order, which the language does not
have.

The rule adds nothing, so the library leaves it out, and the model accepts the same graphs
({name}`FVM.Memory.WeakModels.Rvwmo.acyclic_rule2`). Let `r₁` read from `w₁` and `r₂` from `w₂`. The
per-location axiom puts `w₁` before `w₂` in the coherence order, so `r₁` is from-reads before `w₂`,
and keeps `w₂` out of the reads' thread: before `r₁` or after `r₂` it would close a cycle, and the
rule excludes the place between. So `r₁` to `w₂` to `r₂` is already a path of the main axiom. A read
with no source write is from-reads before every write to its location, and the argument is the
same.

*Mixed sizes.* An aligned access wider than a location is a group of events, one per location,
and RVWMO asks it to be single-copy atomic: its global memory order orders memory operations, and
an aligned access is one. {name}`FVM.Memory.WeakModels.Rvwmo.catAcc` lifts the main axiom over whole
accesses ({ref "graphs-and-models-whole-accesses-in-a-models-order"}[Whole accesses in a model's
order]) and keeps the per-location axiom, as the specification states its axiom on the values
loaded per byte. With no groups it is RVWMO
({name}`FVM.Memory.WeakModels.Rvwmo.cons_catAcc_of_none`). A misaligned access that the instruction
set lets split into pieces gets one group per piece: finer groups accept every graph that coarser
ones accept when the main relation orders no two pieces of one access
({name}`FVM.Concurrency.RE.liftAccess_sub`), which holds for accesses with no annotation.

The lift takes in the preserved program order, not only communication, since RVWMO orders memory
operations. In herd7's mixed-size test `MP+dmb.syb0b1+datab1b1-rfib1h0`, one thread writes a byte
of `x`, a fence, then a flag; another reads the flag, writes the other byte of `x` with a data
dependency on that read, then reads `x` as a half word, taking its own byte and the older value of
the first. The preserved program order orders the flag read before a read that takes a value from
a write depending on it, here the whole half-word read, which must then see the first byte's
write: RVWMO over accesses forbids the outcome. herd7's model of Arm orders the flag read only
before the byte that reads the write, and allows it. A model that lifts only the communication
edges agrees with herd7 on every test of the comparison.

*Races and DRF-SC.* Under RVWMO a race has a defined outcome, and the model's happens-before
`(ppo ∪ rfe)⁺`, the preserved program order and reads-from between threads closed under sequence,
is no measure of races for DRF-SC: it orders the crossed reads' accesses through reads-from between
plain accesses, so that racy code would count as race-free. The library measures RVWMO's races
with program order and synchronisation, a releasing write read by an acquiring read of another
thread. Two RCsc accesses act together, meeting without racing as two atomic accesses of C11 do
({ref "bindings-what-a-race-does"}[What a race does] in Bindings). Under that measure RVWMO
meets the five laws of {ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure] in
Bindings: a graph it accepts, with acyclic program order and no race, is SC
({name}`FVM.Memory.Binding.Rvwmo.sc_of_raceFree`).

A program gets the theorem when it has a race witness, a racy SC graph for each racy graph RVWMO
accepts. Under a binding whose modes do not name control dependencies some programs have none. In
a variant of the crossed reads where each thread writes only if its read returned `1`, a control
dependency that the modes do not name, the SC graphs are race-free, and RVWMO accepts the graph
where both reads read `1`, racy and not SC. No RISC-V program has that graph: every branch on a
loaded value is a syntactic control dependency, and rule 11 orders a store after every access it
has a control dependency on. Whether every program whose modes name their dependencies has a race
witness, the library does not prove.

## TSO, total store order
%%%
tag := "graph-models-tso-total-store-order"
%%%

TSO is RVWMO with more of program order preserved ({name}`FVM.Memory.WeakModels.Tso.cat`). It adds
two rules: every load is ordered before every later access of its thread, and every access before
every later store, as if every load acquired and every store released. One pair stays unordered,
unless a fence, an annotation or an update orders it: a store, then a load of the same thread. A
processor that keeps its stores in a buffer and lets later loads go ahead shows that reordering.
TSO's axioms are RVWMO's, the main axiom over the wider order.

*Verdicts.* Store buffering, each thread writing one location and then reading the old value of the
other, is allowed, also when each thread first reads back its own store, which the buffer forwards.
A fence that orders every pair (x86's `mfence`) between the store and the load forbids it, and so
does making each store an update (x86's `xchg`), though RVWMO allows that form. With no fence,
annotation or dependency, TSO forbids the outcomes of the flag program, of the crossed reads, and of
two readers that see two writes to different locations in opposite orders (independent reads of
independent writes); RVWMO allows all three. These verdicts are herd7's under its models of both
instruction sets, which the tests record with the files of those models and check in Lean
({ref "graph-models-how-the-models-are-checked"}[How the models are checked]).

Every graph TSO accepts, RVWMO accepts ({name}`FVM.Memory.WeakModels.Tso.cons_rvwmo`): the wider
preserved program order only adds edges to the main axiom's relation, so what the library proves of
RVWMO's graphs holds of TSO's.

*No cycle of program order and reads-from.* Unlike RVWMO, TSO accepts no well-formed graph with a
cycle of program order and reads-from unless program order alone has one
({name}`FVM.Memory.WeakModels.Tso.acyclic_porf`). Reads-from within a thread follows program order,
since the other direction breaks coherence. In a cycle through reads-from between threads, program
order then runs from a read to a write between two such edges, a pair the added rules preserve, so
the cycle is one of the main axiom.

The added rules order accesses through spawns too: the crossed reads with thread `1`'s write moved
into a thread it spawns after its read are forbidden, and RVWMO allows them, which a system does not
show ({ref "graph-models-known-wrong-answers"}[Known wrong answers of this release]). But a cycle of
spawns and joins alone, with no access on it, breaks no axiom, so the theorem needs its hypothesis:
two threads that spawn each other give a consistent graph whose program order is a cycle
(`FVM.Tests.Memory.WeakModels.Tso`, `spawnG_cycle`). The route through a first race of DRF-SC
assumes graphs with no such cycle ({ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved] in
Bindings), so the theorem serves it.

*Judged on whole runs.* Judging runs in order rests on a porf-acyclic model, one whose well-formed
consistent graphs have no cycle of program order and reads-from, whatever their program order
({ref "graph-models-choosing-a-model"}[Choosing a model]). The graph of two threads that spawn each
other keeps TSO from being one, so the theorem that step checks give exactly the consistent graphs
does not apply to it. Nor has TSO a bundle: as for RVWMO, the library proves neither extension by a
sink nor that one thread sees the latest write ({ref "graph-models-limits"}[Limits]). So a language
bound to TSO is judged on whole runs, and TSO's column in
{ref "graph-models-how-the-parts-fit"}[How the parts fit] is RVWMO's.

*Races and DRF-SC.* TSO orders every load as if it acquired, but that order decides only which
graphs TSO accepts; which accesses race is the measure's. DRF-SC for TSO takes RVWMO's measure,
which reads the modes: a write synchronises with a read of another thread only when the write's
mode releases and the read's acquires. So DRF-SC for TSO takes as its plain accesses those whose
modes do not acquire, unannotated loads among them, whatever TSO preserves after them. With that
measure, RVWMO's graph-level DRF-SC carries over to TSO's graphs through the inclusion above, and
the route through a first race gives the step from graphs to programs, which RVWMO lacks, for
graphs whose modes are in TSO's fragment (`Graph.TsoModes`: every acquiring access sequentially
consistent, every sequentially consistent read acquiring and write releasing)
({ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved] in Bindings states its conditions).

*x86.* x86-TSO, the published model of x86 processors ({ref "credits-graph-models"}[credits]),
orders each locked instruction with every access of its thread through implied barriers. TSO gets
the same order from its added rules, since a locked instruction is an update, an event that reads
and writes. On modes with no annotation, dependency or pairing, and with `mfence` as the fence that
orders every pair, TSO is meant to order the pairs that herd7's x86-TSO orders; the tests check
that on the eight shapes, and no theorem relates the two.

## What a binding needs of the models
%%%
tag := "graph-models-what-a-binding-needs-of-the-models"
%%%

A language bound to a model runs one step at a time: at each read it chooses a source write, and the
graph grows by one event. Graphs and models prove the theorems such a binding needs once, and leave
each model a check ({ref "graphs-and-models-extending-a-consistent-graph"}[Extending a consistent
graph]), which this section makes for RC11 and coherence-only.

*Extension by a sink.* Without a consistent next step, the model would stop a run that the program
could continue. Graphs and models append a _sink_, an event that no edge of reads-from, the
coherence order, from-reads or program order leaves. An axiom `acyclic r` or `irrefl r` survives it
when no edge of `r` leaves the new event either, since a cycle through the event would have to leave
it; the axiom then _passes_, which their rules check on the form of `r`
({ref "graphs-and-models-extension-by-a-sink"}[Extension by a sink]).

*RC11's axioms pass.* Synchronisation, happens-before and the SC order have no edge leaving the
new event when the release sequence leaves it only back to itself
({name}`FVM.Memory.WeakModels.RC11.RsLoops`), as both do, and the causal axiom passes since such a
sink starts no causal edge. So RC11 with initial values stays consistent
when one of these sinks, a read from the last write to its location, say, or a write placed
last, is appended to a thread that no event of the graph joins
({name}`FVM.Memory.WeakModels.RC11.snoc_pre`), since a join of that thread would follow the new
event. Coherence-only's axioms are RC11's but one, so it extends in the same way.

*One thread.* The condition of graphs and models for one thread seeing the latest write, no
communication edge against program order
({ref "graphs-and-models-one-thread-sees-the-latest-write"}[One thread sees the latest write]),
holds for RC11 and coherence-only by the communication axiom alone, since program order lies in
happens-before ({name}`FVM.Memory.WeakModels.RC11.noPoCom`).

*Updates.* An update must read the last write: RC11 rejects an update appended with a source write
that is not last in the coherence order, as SC does
({name}`FVM.Memory.WeakModels.not_pre_snoc_upd_rc11`).

*Joint sources.* Of the variants with joint sources
({ref "graph-models-accesses-wider-than-a-location"}[Accesses wider than a location]), RC11's stays
porf-acyclic with every reading, and both extend by a sink event by event and with every source
joint ({name}`FVM.Memory.WeakModels.RC11.snoc_preJ`,
{name}`FVM.Memory.WeakModels.Coh.snoc_preJ`).

# Reference
%%%
tag := "graph-models-reference"
%%%

Modules `FVM.Libraries.Memory.WeakModels.*`, gathered by the umbrella
`FVM.Libraries.Memory.WeakModels`, one section each;
`FVM.Libraries.Memory.WeakModels.Extension.RC11` gathers the two modules of RC11's extension. Every
section says what its module holds, lists its main declarations, then shows the docstrings of the
most important ones. Everything is in the namespace `FVM.Memory.WeakModels`, except the lemmas
that extend a type of graphs and models and are called with dot notation, which keep its namespace
`FVM.Concurrency`:
`Graph.CohFrag` and its lemmas, `Graph.UnreadFrom`, `Rel.acyclic_union_of_frag`, and the `ExtList`
lemmas.

The library's imports: modules of the library `Concurrency.Model`, under
`FVM.Libraries.Concurrency.Model`, and no module of the core; neither the core nor graphs and models
imports it. `C11Ord` imports only `Model.Modes`, `Rvwmo` only `Model.Cat`, and `RC11` only
`Model.Split`. Every other module imports earlier modules of the library, and most also the module
of `Concurrency.Model` of their subject: `Sink` imports `Model.Sink`, for instance.

The tests are mostly one module per library module, under `FVM.Tests.Memory.WeakModels`: the two
modules under `Extension.RC11` are tested together in the test module `Extension.RC11`,
`Extension.Fit` in `Extension.JointUpd`, and `Extension.Coh` has no test of its own. They build on
the tests of graphs and models, mainly `FVM.Tests.Concurrency.Model.Support` (the tests'
memory orders `Mo` and shared graphs), and on two modules of graphs and models: the decision
procedure for its models on finite graphs (`FVM.Libraries.Concurrency.Model.Check`) and the litmus
verdicts decided with it (`FVM.Libraries.Concurrency.Model.Litmus`).
`FVM.Tests.Memory.WeakModels.Support` gives the library's models at the tests' labels. The litmus
suite is the library's validation, `FVM.Validations.Memory.WeakModels`, over the same support, and
has a section of its own ({ref "graph-models-the-litmus-suite"}[The litmus suite]).

## `FVM.Libraries.Memory.WeakModels.C11Ord`
%%%
tag := "graph-models-memorygraphmodelsc11ord"
%%%

Five of C11's six orderings of atomic accesses, all but consume, and their classification, with
plain accesses at `none`
({ref "graph-models-the-orderings-of-c11"}[The orderings of C11]).

- Definitions: {name}`FVM.Memory.WeakModels.C11Ord`, {name}`FVM.Memory.WeakModels.C11Ord.rel`,
  {name}`FVM.Memory.WeakModels.C11Ord.acq`, {name}`FVM.Memory.WeakModels.C11Ord.sc`.

Tests: `FVM.Tests.Memory.WeakModels.C11Ord`: each ordering's classification and its laws; the map
from the tests' modes (`Mo`) to `Option C11Ord` preserves the classification RC11 reads
({name}`FVM.Concurrency.ModeClass.Preserves`), so RC11 gives the same verdicts on both.

{docstring FVM.Memory.WeakModels.C11Ord}

{docstring FVM.Memory.WeakModels.C11Ord.rel}

{docstring FVM.Memory.WeakModels.C11Ord.acq}

## `FVM.Libraries.Memory.WeakModels.RC11`
%%%
tag := "graph-models-memorygraphmodelsrc11"
%%%

RC11 over a release sequence, the two release sequences compared, and RC11's verdicts kept by maps
of modes ({ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]). The cat file's
sequenced-before is transcribed in two ways: as program order in the SC order, which must respect
thread creation and joins, and as the order within a thread in synchronisation.

- Definitions: {name}`FVM.Memory.WeakModels.RC11.cat`, {name}`FVM.Memory.WeakModels.RC11.rs11`,
  {name}`FVM.Memory.WeakModels.RC11.rs20`, {name}`FVM.Memory.WeakModels.RC11.cat11`,
  {name}`FVM.Memory.WeakModels.RC11.cat20`, {name}`FVM.Memory.WeakModels.RC11.sw`,
  {name}`FVM.Memory.WeakModels.RC11.hb`, {name}`FVM.Memory.WeakModels.RC11.scb`,
  {name}`FVM.Memory.WeakModels.RC11.psc`, {name}`FVM.Memory.WeakModels.RC11.pol`.
- Theorems: {name}`FVM.Memory.WeakModels.RC11.cons20_of_cons11`,
  {name}`FVM.Memory.WeakModels.RC11.cons_iff_of_noRel`,
  {name}`FVM.Memory.WeakModels.RC11.cons_iff_of_noWWLoc`,
  {name}`FVM.Memory.WeakModels.RC11.po_sub_hb`, {name}`FVM.Memory.WeakModels.RC11.built_iff`,
  {name}`FVM.Memory.WeakModels.RC11.truncExact`, {name}`FVM.Memory.WeakModels.RC11.sees_of_hb`,
  {name}`FVM.Memory.WeakModels.RC11.cons11_mapMd`, {name}`FVM.Memory.WeakModels.RC11.cons20_mapMd`.

Tests: `FVM.Tests.Memory.WeakModels.RC11`: the construction theorem on a graph with spawn, join and
fences (`G0`), under both release sequences; visibility through thread creation and joins; the
release sequence `rs11` against `rs20`.

{docstring FVM.Memory.WeakModels.RC11.cat}

{docstring FVM.Memory.WeakModels.RC11.rs11}

{docstring FVM.Memory.WeakModels.RC11.rs20}

{docstring FVM.Memory.WeakModels.RC11.cons20_of_cons11}

{docstring FVM.Memory.WeakModels.RC11.cons_iff_of_noRel}

{docstring FVM.Memory.WeakModels.RC11.cons_iff_of_noWWLoc}

## `FVM.Libraries.Memory.WeakModels.Coh`
%%%
tag := "graph-models-memorygraphmodelscoh"
%%%

Coherence-only in two formulations: RC11 without its axiom against cycles of program order and
reads-from, and SC per location, which reads no mode; both carry the causal axiom of graphs and
models ({ref "graphs-and-models-the-causal-order"}[The causal order];
{ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]).

- Definitions: {name}`FVM.Memory.WeakModels.Coh.cat`, {name}`FVM.Memory.WeakModels.Coh.locCat`.
- Theorems: {name}`FVM.Memory.WeakModels.Coh.rc11_iff`, {name}`FVM.Memory.WeakModels.Coh.rf_irrefl`,
  {name}`FVM.Memory.WeakModels.Coh.built_iff_porf`,
  {name}`FVM.Memory.WeakModels.Coh.built_iff_porf_loc`,
  {name}`FVM.Memory.WeakModels.Coh.sees_of_hb`, {name}`FVM.Memory.WeakModels.Coh.sees_of_po_loc`.

Tests: `FVM.Tests.Memory.WeakModels.Coh`: load buffering is consistent under both formulations, has
a cycle of program order and reads-from, and so is never built: neither model is porf-acyclic, and
neither split form is truncation-exact; both formulations and RC11 reject the graphs with a cycle
through a causal edge of the model tests' support module, and accept its agent that reads no write
of its spawner.

{docstring FVM.Memory.WeakModels.Coh.cat}

{docstring FVM.Memory.WeakModels.Coh.locCat}

{docstring FVM.Memory.WeakModels.Coh.rc11_iff}

{docstring FVM.Memory.WeakModels.Coh.rf_irrefl}

{docstring FVM.Memory.WeakModels.Coh.built_iff_porf}

## `FVM.Libraries.Memory.WeakModels.CohFrag`
%%%
tag := "graph-models-memorygraphmodelscohfrag"
%%%

A fragment of graphs on which coherence-only and RC11 agree
({ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]). The condition is
sufficient, not necessary.

- Definitions: {name}`FVM.Concurrency.Graph.CohFrag`, {name}`FVM.Concurrency.Graph.UnreadFrom`.
- Theorems: {name}`FVM.Concurrency.Graph.CohFrag.porf_acyclic`,
  {name}`FVM.Memory.WeakModels.Coh.porf_acyclic_of_frag`,
  {name}`FVM.Memory.WeakModels.Coh.rc11_of_frag`,
  {name}`FVM.Memory.WeakModels.Coh.rc11_iff_of_frag`,
  {name}`FVM.Memory.WeakModels.Coh.rc11_iff_of_rf_hb`,
  {name}`FVM.Concurrency.Graph.CohFrag.of_rf_hb`, {name}`FVM.Concurrency.Rel.acyclic_union_of_frag`.

Tests: `FVM.Tests.Memory.WeakModels.CohFrag`: the fragment, decided on graphs from lists, at the
tests' modes (`Mo`): `G0`, releasing writes read by acquiring reads across spawns and joins, lies in
it, and `GLB`, the relaxed crossed reads, outside it.

{docstring FVM.Concurrency.Graph.CohFrag}

{docstring FVM.Concurrency.Graph.CohFrag.porf_acyclic}

{docstring FVM.Memory.WeakModels.Coh.rc11_iff_of_frag}

## `FVM.Libraries.Memory.WeakModels.Rvwmo`
%%%
tag := "graph-models-memorygraphmodelsrvwmo"
%%%

RVWMO as a model of the relational language, the rule it leaves out, its verdicts kept by maps
of modes, and RVWMO over whole accesses ({ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an
ordering model]).

- Definitions: {name}`FVM.Memory.WeakModels.Rvwmo.ppo`, {name}`FVM.Memory.WeakModels.Rvwmo.cat`,
  {name}`FVM.Memory.WeakModels.Rvwmo.rule2`, {name}`FVM.Memory.WeakModels.Rvwmo.catAcc`.
- Theorems: {name}`FVM.Memory.WeakModels.Rvwmo.rule2_sub`,
  {name}`FVM.Memory.WeakModels.Rvwmo.acyclic_rule2`,
  {name}`FVM.Memory.WeakModels.Rvwmo.cons_mapMd`,
  {name}`FVM.Memory.WeakModels.Rvwmo.cons_catAcc_of_none`,
  {name}`FVM.Memory.WeakModels.Rvwmo.hb_catAcc_of_none`,
  {name}`FVM.Memory.WeakModels.Rvwmo.sees_of_catAcc`,
  {name}`FVM.Memory.WeakModels.Rvwmo.untorn_of_catAcc`.

The classifiers RVWMO reads beyond the others default to: a fence ordering by whether it releases,
acquires or is sequentially consistent, and no access split, dependent or paired
({name}`FVM.Concurrency.ModeClass`).

Tests: `FVM.Tests.Memory.WeakModels.RvwmoSupport`: the tests' access and fence kinds as modes, with
dependencies as a kind (address, data or control) and a position, and the paired read's position
(`RvMd`), and litmus shapes. `FVM.Tests.Memory.WeakModels.Rvwmo`, in parts: verdicts on the shapes;
RVWMO is not porf-acyclic (`PorfAcyclic`, `not_porfAcyclic`) and rejects load buffering through an
asynchronous agent by the causal axiom (`agG_not_causal`), and a test with a read from its own
thread's later write in `ppo ∪ rfe` has a consistent graph that no order along `ppo ∪ rfe` builds
(`Construction`, `lbRfi_no_lin`); mixed sizes (`MixedSize`): accesses over the halves of a word,
torn reads that RVWMO per location accepts, no tearing failing both ways, and single-copy atomicity
applied. `FVM.Tests.Memory.WeakModels.RvwmoLitmus`, in parts: the rest of the instruction set's
suite.

{docstring FVM.Memory.WeakModels.Rvwmo.ppo}

{docstring FVM.Memory.WeakModels.Rvwmo.cat}

{docstring FVM.Memory.WeakModels.Rvwmo.acyclic_rule2}

{docstring FVM.Memory.WeakModels.Rvwmo.catAcc}

## `FVM.Libraries.Memory.WeakModels.Tso`
%%%
tag := "graph-models-memoryweakmodelstso"
%%%

TSO as RVWMO with a wider preserved program order, its inclusion in RVWMO, and no cycle of program
order and reads-from ({ref "graph-models-tso-total-store-order"}[TSO, total store order]).

- Definitions: {name}`FVM.Memory.WeakModels.Tso.ppo`, {name}`FVM.Memory.WeakModels.Tso.cat`.
- Theorems: {name}`FVM.Memory.WeakModels.Tso.cons_rvwmo`,
  {name}`FVM.Memory.WeakModels.Tso.po_of_rf_int`, {name}`FVM.Memory.WeakModels.Tso.acyclic_porf`.

Tests: `FVM.Tests.Memory.WeakModels.Tso`: verdicts on the classic shapes, the store-buffering graph
under both models, and two threads that spawn each other (`spawnG_cycle`).

{docstring FVM.Memory.WeakModels.Tso.cat}

## `FVM.Libraries.Memory.WeakModels.Sink`
%%%
tag := "graph-models-memorygraphmodelssink"
%%%

Every relation of RC11 is a sink at a new event when the release sequence only loops there, so the
axioms of RC11 and coherence-only pass the sink theorem of graphs and models
({ref "graph-models-what-a-binding-needs-of-the-models"}[What a binding needs of the models]).

- Theorems: {name}`FVM.Memory.WeakModels.RC11.sw_leaves`,
  {name}`FVM.Memory.WeakModels.RC11.hb_leaves`, {name}`FVM.Memory.WeakModels.RC11.scb_leaves`,
  {name}`FVM.Memory.WeakModels.RC11.psc_leaves`, {name}`FVM.Memory.WeakModels.RC11.rs11_leaves`,
  {name}`FVM.Memory.WeakModels.RC11.rs20_leaves`, {name}`FVM.Memory.WeakModels.RC11.axs_leaves`,
  {name}`FVM.Memory.WeakModels.Coh.axs_leaves`.

Tests: `FVM.Tests.Memory.WeakModels.Sink`: on the extension of `G0` by an acquire read in the tests
of graphs and models, the new event is a sink of RC11's happens-before and SC order, and the
extended graph stays consistent.

{docstring FVM.Memory.WeakModels.RC11.axs_leaves}

## `FVM.Libraries.Memory.WeakModels.Infinite`
%%%
tag := "graph-models-memorygraphmodelsinfinite"
%%%

Consistency of possibly infinite graphs under RC11 and coherence-only is admissible, from the
theorem of graphs and models for every model of the relational language: if every graph of a chain
is consistent, so is the chain's supremum ({ref "graphs-and-models-infinite-graphs"}[Infinite
graphs]).

- Theorems: {name}`FVM.Memory.WeakModels.RC11.adm`, {name}`FVM.Memory.WeakModels.Coh.adm`,
  {name}`FVM.Memory.WeakModels.Coh.adm_loc`.

Tests: `FVM.Tests.Memory.WeakModels.Infinite`.

## `FVM.Libraries.Memory.WeakModels.Barrier`
%%%
tag := "graph-models-memorygraphmodelsbarrier"
%%%

A barrier's edges in RC11's happens-before, and what a read after a leave sees
({ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]).

- Theorems: {name}`FVM.Memory.WeakModels.RC11.bar_sub_hb`,
  {name}`FVM.Memory.WeakModels.RC11.hb_across_bar`,
  {name}`FVM.Memory.WeakModels.RC11.sees_across_bar`,
  {name}`FVM.Memory.WeakModels.Coh.sees_across_bar`.

Tests: `FVM.Tests.Memory.WeakModels.Barrier`: message passing across a barrier, and across a
synchronising drop, has only the strong outcome under RC11 and coherence-only; without the barrier,
or with an unsynchronised drop, the weak outcome is allowed.

{docstring FVM.Memory.WeakModels.RC11.bar_sub_hb}

{docstring FVM.Memory.WeakModels.RC11.hb_across_bar}

## `FVM.Libraries.Memory.WeakModels.Extension.RC11.Extend`
%%%
tag := "graph-models-memorygraphmodelsextensionrc11extend"
%%%

Extension by a sink for RC11 with initial values, for a release sequence that only loops at the new
event ({ref "graph-models-what-a-binding-needs-of-the-models"}[What a binding needs of the models]).

- Definitions: {name}`FVM.Memory.WeakModels.RC11.splitInit`,
  {name}`FVM.Memory.WeakModels.RC11.RsLoops`.
- Theorems: {name}`FVM.Memory.WeakModels.RC11.snoc_pre`,
  {name}`FVM.Memory.WeakModels.RC11.rs11_loops`, {name}`FVM.Memory.WeakModels.RC11.rs20_loops`,
  {name}`FVM.Memory.WeakModels.RC11.truncExact_init`.

Tests: `FVM.Tests.Memory.WeakModels.Extension.RC11`: a read and a release write extend `G0` under
RC11 with initial values, over either release sequence.

{docstring FVM.Memory.WeakModels.RC11.RsLoops}

{docstring FVM.Memory.WeakModels.RC11.snoc_pre}

## `FVM.Libraries.Memory.WeakModels.Extension.RC11.OneThread`
%%%
tag := "graph-models-memorygraphmodelsextensionrc11onethread"
%%%

One-thread agreement for RC11, by its communication axiom alone
({ref "graph-models-what-a-binding-needs-of-the-models"}[What a binding needs of the models]).

- Theorems: {name}`FVM.Memory.WeakModels.RC11.noPoCom`,
  {name}`FVM.Memory.WeakModels.RC11.seesLatest_of_graph`.

Tests: `FVM.Tests.Memory.WeakModels.Extension.RC11`.

{docstring FVM.Memory.WeakModels.RC11.noPoCom}

{docstring FVM.Memory.WeakModels.RC11.seesLatest_of_graph}

## `FVM.Libraries.Memory.WeakModels.Extension.Coh`
%%%
tag := "graph-models-memorygraphmodelsextensioncoh"
%%%

What binding a language to coherence-only needs: extension, one-thread agreement and the infinite
form ({ref "graph-models-what-a-binding-needs-of-the-models"}[What a binding needs of the models]).

- Definitions: {name}`FVM.Memory.WeakModels.Coh.splitInit`.
- Theorems: {name}`FVM.Memory.WeakModels.Coh.snoc_pre`,
  {name}`FVM.Memory.WeakModels.Coh.seesLatest_of_graph`,
  {name}`FVM.Memory.WeakModels.Coh.seesLatestR_of_graph`,
  {name}`FVM.Memory.WeakModels.Coh.cons_restrict`, {name}`FVM.Memory.WeakModels.Coh.readsEvents`.

Tests: no module of its own; it is exercised by a language bound to coherence-only.

{docstring FVM.Memory.WeakModels.Coh.splitInit}

{docstring FVM.Memory.WeakModels.Coh.snoc_pre}

## `FVM.Libraries.Memory.WeakModels.Extension.Update`
%%%
tag := "graph-models-memorygraphmodelsextensionupdate"
%%%

RC11 rejects an update appended after a write that is not last in the coherence order
({ref "graph-models-what-a-binding-needs-of-the-models"}[What a binding needs of the models]).

- Theorems: {name}`FVM.Memory.WeakModels.not_pre_snoc_upd_rc11`.

Tests: `FVM.Tests.Memory.WeakModels.Extension.Update`: an update after the last write keeps RC11
under either release sequence, and one after an earlier write does not.

{docstring FVM.Memory.WeakModels.not_pre_snoc_upd_rc11}

## `FVM.Libraries.Memory.WeakModels.Extension.Group`
%%%
tag := "graph-models-memorygraphmodelsextensiongroup"
%%%

Extension by the events of one access, one after the other, for RC11 and coherence-only, with no
tearing kept ({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a
location]).

- Theorems: {name}`FVM.Concurrency.ExtList.snocs_pre_rc11`,
  {name}`FVM.Concurrency.ExtList.snocs_pre_coh`,
  {name}`FVM.Concurrency.ExtList.snocs_pre_noTear_rc11`,
  {name}`FVM.Concurrency.ExtList.snocs_pre_noTear_coh`,
  {name}`FVM.Concurrency.ExtList.snocs_pre_noTearJ_rc11`,
  {name}`FVM.Concurrency.ExtList.snocs_pre_noTearJ_coh`.

Tests: `FVM.Tests.Memory.WeakModels.Extension.Group`: a read group and an update group over two
locations extend a graph of the tests of graphs and models under RC11 with no tearing; RC11 with no
tearing in coherence is truncation-exact.

{docstring FVM.Concurrency.ExtList.snocs_pre_rc11}

{docstring FVM.Concurrency.ExtList.snocs_pre_coh}

## `FVM.Libraries.Memory.WeakModels.Extension.JointUpd`
%%%
tag := "graph-models-memorygraphmodelsextensionjointupd"
%%%

RC11 and coherence-only with update atomicity among joint sources, in every reading of joint
sources ({ref "graph-models-what-a-binding-needs-of-the-models"}[What a binding needs of the
models]).

- Definitions: {name}`FVM.Memory.WeakModels.RC11.comK`, {name}`FVM.Memory.WeakModels.RC11.ecoJ`,
  {name}`FVM.Memory.WeakModels.RC11.pscJ`, {name}`FVM.Memory.WeakModels.RC11.catJ`,
  {name}`FVM.Memory.WeakModels.Coh.catJ`, {name}`FVM.Concurrency.JointRel.AllJoint`.
- Theorems: {name}`FVM.Memory.WeakModels.RC11.cons_J`, {name}`FVM.Memory.WeakModels.RC11.pre_J`,
  {name}`FVM.Memory.WeakModels.RC11.cons_mono`, {name}`FVM.Memory.WeakModels.RC11.cons_acc`,
  {name}`FVM.Memory.WeakModels.RC11.noPoComJ`, {name}`FVM.Memory.WeakModels.RC11.snoc_preJ`,
  {name}`FVM.Memory.WeakModels.Coh.cons_J`, {name}`FVM.Memory.WeakModels.Coh.rc11J_iff`,
  {name}`FVM.Memory.WeakModels.Coh.noPoComJ`, {name}`FVM.Memory.WeakModels.Coh.snoc_preJ`,
  {name}`FVM.Memory.WeakModels.Coh.rc11J_iff_of_frag`,
  {name}`FVM.Concurrency.ExtList.snocs_preJ_rc11`, {name}`FVM.Concurrency.ExtList.snocs_preJ_coh`,
  {name}`FVM.Memory.WeakModels.RC11.cons_iff_catJ_of_joint`,
  {name}`FVM.Memory.WeakModels.Coh.cons_iff_catJ_of_joint`.

Tests: `FVM.Tests.Memory.WeakModels.Extension.JointUpd`: RC11 rejects an update whose source is
plain, and its variant accepts it while keeping atomicity among joint sources; with every source
joint, RC11's and coherence-only's variants reject it (`rcAny`, `cohAny`), RC11's accepts `GC`,
whose update reads no write, and both have their bundles; where every update has a joint source
the variants agree with the base models (`GB`), and off it they differ on `GA`.

{docstring FVM.Memory.WeakModels.RC11.catJ}

{docstring FVM.Memory.WeakModels.RC11.cons_J}

{docstring FVM.Memory.WeakModels.RC11.cons_mono}

## `FVM.Libraries.Memory.WeakModels.Extension.Fit`
%%%
tag := "graph-models-memorygraphmodelsextensionfit"
%%%

RC11 and coherence-only in the two bundles of graphs and models
({ref "graph-models-how-the-parts-fit"}[How the parts fit]).

- Theorems: {name}`FVM.Memory.WeakModels.RC11.fit`, {name}`FVM.Memory.WeakModels.Coh.fitW`,
  {name}`FVM.Memory.WeakModels.RC11.fitJ`, {name}`FVM.Memory.WeakModels.Coh.fitWJ`.

Tests: `FVM.Tests.Memory.WeakModels.Extension.JointUpd` instantiates the bundles.

{docstring FVM.Memory.WeakModels.RC11.fit}

{docstring FVM.Memory.WeakModels.Coh.fitW}

## The litmus suite
%%%
tag := "graph-models-the-litmus-suite"
%%%

SC, from graphs and models, and the library's RC11 and coherence-only against C11 litmus tests and
two independent tools, and RVWMO against an instruction set's tests
({ref "graph-models-how-the-models-are-checked"}[How the models are checked]). The C11 suites are
the library's validation: the modules under `FVM.Validations.Memory.WeakModels.LitmusSuite` are
generated by `FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py` from the tools'
recorded verdicts (in the same folder, `results/`); its `README.md` gives the tools' pins and says
how to regenerate the suite and run the tools again. Each test is named by its file stem, one
`#guard` per test and model pins the library's verdict, and each test's docstring has Dat3M's and
herd7's verdicts on the same test. A build checks the recorded verdicts and runs neither tool.

- Tools: Dat3M, on its own cat files for RC11, SC and the C11 model, and on RC11 with the release
  sequence `rs20`; herd7 (herdtools7 7.58), on its library's cat files; diycross7, which generates
  the families of small tests.
- Suites: 1,129 tests, 1,125 translated, 1,123 with a way, 4,492 verdicts.
- Agreement: SC and RC11 with Dat3M and herd7 on every test either answers (herd7 fails to parse
  one); RC11 with `rs20` with Dat3M on every test; coherence-only against the C11 model, 45
  disagreeing test and model pairs, each explained in the suite's module doc and none a library
  error.
- Written by hand, among the tests: `FVM.Tests.Memory.WeakModels.Litmus`, `LitmusBase`, `LitmusCo`
  and `LitmusSync`, each in parts named by their group of tests (message passing, store and load
  buffering, the SC order, release sequences, thread creation and joins), with Dat3M's verdicts or,
  where it has no run, verdicts derived by hand, and the mutants of RC11 that the suite tells apart
  from it.
- RVWMO, among the tests: a selection of the tests of `litmus-tests-riscv`, each with its recorded
  herd and Flat verdict, and five variants with verdicts derived by hand
  (`FVM.Tests.Memory.WeakModels.Rvwmo`, `FVM.Tests.Memory.WeakModels.RvwmoLitmus`); two suite
  tests, whose decision takes 7.5–11.9 GB, are left out.
- RVWMO over whole accesses, in the validation: `FVM.Validations.Memory.WeakModels.MixedSize`, in
  parts, against herd7's mixed-size model of Arm (herdtools7 7.58+1); the litmus tests, the runner
  with its pins and herd7's recorded output are in
  `FVM/Validations/Memory/WeakModels/scripts/mixed/`.
