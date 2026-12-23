import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding
import FVM.Libraries.Concurrency.Pool.Barrier.Indep
import FVMManual.Libraries.Memory.Binding.Receptive
import FVMManual.Libraries.Memory.Binding.Measure
import FVMManual.Libraries.Memory.Binding.Stamped
import FVMManual.Libraries.Memory.Binding.Reference.DRF.Receptive
import FVMManual.Libraries.Memory.Binding.Reference.DRF.Laws
import FVMManual.Libraries.Memory.Binding.Reference.DRF.Lift
import FVMManual.Libraries.Memory.Binding.Reference.DRF.Rvwmo
import FVMManual.Libraries.Memory.Binding.Reference.DRF.Stamped
import FVMManual.Libraries.Memory.Binding.Reference.DRF.Stamped.Graph
import FVMManual.Libraries.Memory.Binding.Reference.DRF.Stamped.Interleave
import FVMManual.Libraries.Memory.Binding.Reference.DRF.Stamped.Accept
import FVMManual.Libraries.Memory.Binding.Reference.DRF.Stamped.Whole
import FVM.Tests.Memory.Binding.Coh

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Bindings" =>
%%%
tag := "bindings"
%%%

A language whose threads share a memory gets its meaning from two parts of the Concurrency
libraries: the {ref "pool-layer"}[pool] runs the threads' steps in some interleaving, and a graph
model judges the values that reads return, on the graph read off the run
({ref "pool-graph"}[The graph of a pool run]). Neither says, for one language, which memory answers
a read while the run goes on, which runs the model's verdict keeps, what a race leads to, or how a
proof about the language's own sequential memory carries over to its concurrent runs. This library
ties the two parts for one language at a time, and proves what a language needs to reason about its
concurrent programs as if their memory were sequentially consistent.

The central idea is to let the model choose the values. The program runs over a memory that guesses
each read's value and the write it comes from, and logs every access; the model then judges the
graph of the log, and a run whose guesses it rejects is no behaviour of the program. The language
chooses what a race does, from undefined behaviour to no effect at all. On top of this the library
proves three things a language needs to reason about its programs as if they ran one step at a
time: race-free programs whose synchronising accesses are sequentially consistent have, under
RC11, no executions beyond those of a sequentially consistent memory; a proof in the
{ref "pool-logic"}[pool logic] that follows the guard discipline, at the ghost states that
{ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC] names, leaves no
data race in the graphs of a program's runs as an SC memory gives them; and a proof of the program
over the language's own sequential memory, with a few named hypotheses, makes it safe under the
weak model.

Every language bound to a graph model needs it: a language with atomic accesses bound to RC11, the
repaired model of the atomics of the C and C++ 2011 standards, or to coherence-only, both models of
{ref "graph-models"}[Weak memory models]; an instruction set bound to a model under which races are
no error; a language whose racing reads read an undefined value. The library builds on the core up
to the
{ref "memory-layer"}[memory layer], on the five {ref "concurrency-libraries"}[Concurrency
libraries], and on {ref "graph-models"}[Weak memory models], whose RC11 and coherence-only it binds;
neither the core nor those libraries import it. It judges a language through type classes and
parameters only: no module names a language.

:::table +header
*
  * part
  * what it gives
*
  * {ref "bindings-what-a-language-supplies"}[What a language supplies]
  * the binding: two memories, a model, a decoder, what an error and a race lead to; its
    obligations; programs over requests; the race rule
*
  * {ref "bindings-what-it-offers"}[What it offers]
  * behaviours, the judgements of a run, the safety judgement, rules for races, the theorems that
    race-free programs are sequentially consistent, race freedom from the pool logic, the byte
    binding, the request binding
*
  * {ref "bindings-load-buffering-in-a-toy-language"}[Load buffering in a toy language]
  * the example of use: a small language bound to coherence-only, and one run judged three ways
*
  * {ref "bindings-what-it-guarantees"}[What it guarantees]
  * which guarantees apply to which language; runs judged as the model says; race-free programs
    sequentially consistent; which reads of a program may return any value; DRF-SC for any race
    measure, and over time-stamped executions; race freedom from the pool logic; safety from a proof
    of the sequential program; the exact safety judgement; where coherence-only and RC11 agree; what
    is only tested
*
  * {ref "bindings-limits"}[Limits]
  * what needs a model that judges each prefix exactly, what the language must prove itself, what
    the theorems on race-free programs do not cover
*
  * {ref "bindings-how-it-works"}[How it works]
  * behaviours, the whole-run judgement, the race rule, from whole runs to runs in order, how the
    theorems on race-free programs are proved, block liveness, byte bindings, request bindings
:::

*Terms from other chapters.* Six recur; the others are recalled where they are used.

- The _graph of a run_ is the graph of the pool's events in the run log, with reads-from and the
  coherence order read off the keys that accesses carry
  ({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]).
- The _causal edges_ of a graph are orders every run puts on two events that carry no visibility
  and lie outside program order, such as an unordered spawn before the spawned thread's events; the
  _causal axiom_,
  which every model of the libraries carries, forbids a cycle of program order, reads-from and
  causal edges through a causal edge, such as a read that takes a write every run makes after it
  ({ref "graphs-and-models-the-causal-order"}[The causal order]).
- A _split model_ has a part checked at every step and a part checked on the whole run; it is
  _truncation-exact_ when checking every prefix of a run gives exactly the consistent graphs
  ({ref "graphs-and-models-split-models-and-truncation-exactness"}[Split models and
  truncation-exactness]).
- A language bound to a model is _judged in order_, each prefix of a run checked, or _judged on
  whole runs_, only the whole graph checked ({ref "graphs-and-models-graph-models"}[Graph models]).
- After a fault of kind `ub`, undefined behaviour, the pool's _post-UB rule_ either stops the run
  there (_truncation_) or lets the faulting thread go on in any way (_arbitrary continuation_);
  _letter-first_ stops only the faulting thread, which is then _silenced_
  ({ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour]).
- Two access modes are _apart_ when their accesses do not act atomically together, even when both
  are atomic, as two accesses of different extents, the memory each covers
  ({ref "graphs-and-models-access-modes"}[Access modes]).

# What a language supplies
%%%
tag := "bindings-what-a-language-supplies"
%%%

A language that uses the library supplies:

- *its binding*: how its memory answers requests during a concurrent run, which model judges the
  runs, and what an error and a race lead to ({ref "bindings-what-a-binding-is"}[What a binding
  is]);
- *a proof that the binding is lawful*: the memory it runs programs over agrees with the language's
  own on one thread, and its model loses no run the language has;
- *its programs*, as programs over requests that the library runs over the binding's memory, or as
  pool programs of its own whose steps log the binding's accesses
  ({ref "bindings-programs-over-requests"}[Programs over requests]);
- *what a race does*, one parameter of the binding ({ref "bindings-what-a-race-does"}[What a race
  does]);
- for each theorem it relies on, the hypotheses the theorem states about its programs, which
  {ref "bindings-what-it-guarantees"}[What it guarantees] lists with the theorem.

A language picks the granularity at which its binding judges accesses. At the granularity of
accesses, each of the language's own requests logs one event at the access's whole location,
which fits a language whose accesses to a location always cover it whole: two accesses then share
their location or touch disjoint memory. The library's request binding
({ref "bindings-request-bindings"}[Request bindings]) gives a binding of that granularity, for any
model fit for the accesses the language admits. At the granularity of bytes, the library's byte
binding ({ref "bindings-byte-bindings"}[Byte bindings]), whose requests are
{name}`FVM.Memory.Binding.BReq`, logs one event per byte, so that each byte has its own coherence
order: a language whose accesses of different sizes overlap needs it, for what a model says of torn
reads and of mixed-size accesses
({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location]). The two
stay apart rather than one request type over both: a whole-access location loses the per-byte
coherence that the byte binding's laws rest on, and a language that needs no bytes keeps its
events, models and proofs free of access groups and torn reads.

## What a binding is
%%%
tag := "bindings-what-a-binding-is"
%%%

*Need.* The pool runs a program over one memory, and a graph model judges a graph. To judge a run by
the model, the memory must leave each read's value to the model instead of deciding it, and yet, on
one thread, behave as the language's own memory does.

*A memory that guesses.* A binding ({name}`FVM.Memory.Binding.Binding`) runs the program over a
_guessing memory_, whose operations are the language's requests with their _oracle choices_ made
({name}`FVM.Memory.Binding.Decode`): a read's value and the write it reads from, and a write's place
in the coherence order of its location. A write's place is its coherence key, keys being strictly
ordered, and a read names the write it reads from by that write's key
({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]). The guessing
memory answers a read with the value its choice gives, and logs every access with its keys. The
graph of the log is the graph of the run ({name}`FVM.Memory.Binding.Binding.graph`), and the model
decides which guesses a run may keep: judged in order, a log is _consistent_ when the graph of each
of its prefixes is well formed and accepted by the model ({name}`FVM.Memory.Binding.Binding.Cons`).

*The toy language*, a running example. The tests bind a small language whose requests read a
register or write a value to one, each with an access mode: plain, relaxed, release, acquire or
sequentially consistent ({name}`FVM.Tests.Memory.Binding.ToyLang.Req`). The table below gives its
choices, and {ref "bindings-load-buffering-in-a-toy-language"}[Load buffering in a toy language]
follows one of its programs.

*What a binding holds.* Its parts, each with what it is for and the toy language's choice:

:::table +header
*
  * part
  * what it is for
  * in the toy language
*
  * the guessing memory: its operations, {name FVM.Memory.Binding.Binding.run}`run`, and the
    accesses each logs, {name FVM.Memory.Binding.Binding.acc}`acc`
  * running the program while the model, not the memory, decides each read
  * no state; a read returns its chosen value and names its chosen source, or none for the initial
    `0`; a write takes its chosen key; each operation logs its one access
*
  * the model, {name FVM.Memory.Binding.Binding.model}`model`, a split model over the language's
    labels
  * judging each run's graph
  * sequential consistency (SC), RC11 or coherence-only, over registers that start at `0`
*
  * the sequential memory, {name FVM.Memory.Binding.Binding.runSeq}`runSeq`, and the labels of a
    request, {name FVM.Memory.Binding.Binding.qlab}`qlab`
  * the language's own single-threaded memory, which the guessing memory must match on one thread,
    and the labels its accesses must carry for a request and its answer
  * registers, all `0` at first; a read answered `v` is labelled a read of `v`
*
  * the decoder, {name FVM.Memory.Binding.Binding.choose}`choose`
  * the choices that keep a run consistent with the model's step-checked part, given the log so far
    and the requesting thread
  * exactly those choices ({name}`FVM.Tests.Memory.Binding.ToyLang.keeps`)
*
  * the threads, {name FVM.Memory.Binding.Binding.thr}`thr`, default the code of a thread's id
  * the model's thread of each pool thread; a constant reads the pool as one thread
  * the default
*
  * the error kind, {name FVM.Memory.Binding.Binding.kind}`kind`, default `ub`
  * the kind of each error of the memory: undefined behaviour, a trap, an exhausted resource or
    unsupported
  * none: no request fails
*
  * the kinds of the pool's own faults, {name FVM.Memory.Binding.Binding.poolKinds}`poolKinds`,
    default the pool's: a bad join `ub`, a breach of exit order `unsupported`, every other fault
    `ub`
  * the kinds of a bad join and of a barrier's or rendezvous's fault, which the pool decides, not
    the memory
    ({ref "pool-layer-errors-and-their-kinds"}[Errors and their kinds])
  * the default
*
  * the post-UB rule, {name FVM.Memory.Binding.Binding.postUB}`postUB`, default arbitrary
    continuation
  * what follows undefined behaviour; judged in order, both rules report the same
  * truncation
*
  * its race rule, {name FVM.Memory.Binding.Binding.rule}`rule`, with no default
  * what a race does ({ref "bindings-what-a-race-does"}[What a race does])
  * bound to RC11 or coherence-only, every race an error of kind `ub`; bound to SC, no races
*
  * the flag map, {name FVM.Memory.Binding.Binding.flagErr}`flagErr`, default none
  * the error a run ends in when the model raises a flag, a check it reports instead of filtering
    ({ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational language])
  * none
*
  * the admissible accesses, {name FVM.Memory.Binding.Binding.adm}`adm`, default every list
  * the lists of accesses the memory can log for one request, for a memory that ties the keys of
    one request's accesses together
  * every list
*
  * the wake-up test, {name FVM.Memory.Binding.Binding.wake}`wake`, default always
  * for a thread waiting until the memory may answer a request as it needs, whether it may wake
  * the default
:::

*The decoder plays no part in a run.* A program's runs take their choices from their own oracle,
through a function given with the program ({ref "bindings-programs-over-requests"}[Programs over
requests]), and may take any choice: one that no consistent run makes gives a run the judgement
rejects, not a behaviour. The decoder names the choices that keep a run consistent, so that the
obligations can say that one always exists, and that the binding's logs reach every graph the
model accepts step by step, among the accesses its memory can log.

*The obligations.* {name}`FVM.Memory.Binding.Binding.Lawful`, a type class, asks six things, each
for a reason:

- *One-thread agreement*: on the start thread alone, the sequential memory answers a sequence of
  requests, or fails one with an error, exactly when the guessing memory does with a consistent log.
  Without it, a one-thread program would not mean under the binding what the language's definition
  says.
- *Errors that do not depend on the choices*: after a log consistent with the step-checked part, a
  request that fails for one choice fails for every choice, with the same error. A failing request
  logs nothing, so no model judges the choice behind it, and a fault from a choice no consistent run
  makes would be reported.
- *A sound, nonempty decoder*: its choices keep the log consistent with the step-checked part, and
  every request of a thread that no event has joined has one; a joined thread has finished, and
  makes no request. Without the second, the model would stop a thread that the program could run.
- *Faithful labels and a complete decoder*: the accesses of an operation carry the language's labels
  of its request, and every answer whose labels extend the log consistently, with accesses the
  memory can log, is matched by a chosen answer with the same labels. So the binding judges every
  run the model accepts among those the language's memory can log.
- *A truncation-exact model*, so that judging in order loses no consistent graph.
- *A wake-up test* that holds whenever a chosen answer is one the waiting thread waits for; the
  default test meets it by `rfl`.

A model that is not truncation-exact, such as coherence-only, which accepts load buffering, is
judged on whole runs ({ref "bindings-the-whole-run-judgement"}[The whole-run judgement]). Its
binding meets {name}`FVM.Memory.Binding.Binding.LawfulW`: the same obligations without
truncation-exactness, one-thread agreement read with the whole-run judgement.

## Programs over requests
%%%
tag := "bindings-programs-over-requests"
%%%

A program written against one memory cannot run over another, so the library gives a language's
programs a form that runs over both of a binding's memories. A _program over requests_
({name}`FVM.Memory.Binding.RProg`) gives each thread, at each _control_, the language's record of
where the thread stands and what it holds, one step ({name}`FVM.Memory.Binding.Act`): ask the memory
one request and go on at a control computed from the answer, finish with a result, spawn a thread,
join one, or wait until the memory may answer a request as the thread needs, as a spin on a lock
does. One request per step is the pool's own discipline, since a pool step is atomic
({ref "pool-layer-atomic-steps"}[Atomic steps]), so the form loses nothing that a step could say
about shared memory; local computation folds into the control.

{name}`FVM.Memory.Binding.Binding.prog` runs such a program in the pool over the guessing memory. A
request takes its choices from the thread's own oracle, decoded by a function the language gives
with the program (`pick`), runs the guessing memory's operation and appends its accesses to the
log, which the pool sees as the step's memory events. Every log of such a run is one the guessing
memory reaches, which is what the obligations quantify over.

A language may instead run a pool program of its own, over its heap, whose steps report the
binding's accesses as their memory events ({ref "pool-layer-memory-events-in-the-run"}[Memory events
in the run]). The safety judgement, the chain that proves it and the theorems from the pool logic
take any such program. The behaviours are stated for programs over requests only. The theorems that
relate the two judgements take programs over requests, under conditions on their operations, and
pool programs that request no barrier and no rendezvous and whose runs the language shows closed
under re-orderings that keep in order the events about each facet of each thread
({ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings]), started with one
thread, under a truncation-exact model that reads only events, with the model's threads the pool's;
such a model keeps program order, reads-from and the causal edges acyclic
({name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_of`;
{ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]).

## What a race does
%%%
tag := "bindings-what-a-race-does"
%%%

Two accesses _race_ when they touch one location, at least one of them writes, they do not _act
together_, and the order races are measured with orders neither of them. Acting together is what two
atomic accesses do in C11, the memory model of the C and C++ 2011 standards: they may touch one
location at once without racing. Two atomic accesses whose modes are apart
({ref "graphs-and-models-access-modes"}[Access modes]), as two of different extents are, do not act
together. Languages disagree on the last two conditions and on what follows. One language measures
races with the synchronisation its atomics make and gives a racing read an undefined value; another
makes every race undefined behaviour; an instruction set has no races at all, its model deciding
every read; a language with scoped atomics lets two atomic accesses act together only when their
scopes include each other's thread. (The clock pass of {ref "races"}[Races along a run] finds races
of its own kind, along one run.)

*A running example.* Thread 1 writes `x := 1` plainly and thread 2 reads `x`, initially `0`,
plainly, neither ordered before the other. In a variant, the main thread joins two such writers, of
`x := 1` and `x := 2`, and then reads `x`. This section returns to both programs to show what each
choice changes; the library's tests check them (`FVM.Tests.Memory.Binding.RaceRule`).

A binding that fixed one reading could serve no other. So what a race does is one parameter of a
binding, a _race rule_ ({name}`FVM.Memory.Binding.RaceRule`), whose four fields say which accesses
race, what a racing read reads and what error a race ends in:

:::table +header
*
  * field
  * what it says
  * why it is the language's
*
  * {name FVM.Memory.Binding.RaceRule.hb}`hb`
  * the order races are measured with, on the graph
  * the model's own order may hide races: under the `(po ∪ rf)⁺` of SC a read is ordered after
    the racing write it reads from
*
  * {name FVM.Memory.Binding.RaceRule.together}`together`
  * which two accesses act together, read off both events' threads and labels
  * atomicity, extents and scopes differ, and a scope may depend on where the two threads are
*
  * {name FVM.Memory.Binding.RaceRule.read}`read`
  * what a racing read reads: the model's value, as any read, or a value the language gives it,
    checked by a predicate that may read the graph
  * an undefined value is the language's; a value the model allows is the model's
*
  * {name FVM.Memory.Binding.RaceRule.err}`err`
  * the error a race between two accesses ends the run in, or none
  * a race may be undefined behaviour, outside what the model describes, or no error at all
:::

A _racing read_ is a read such that two among it and the writes it may see race. The writes a read
_may see_ are those to its location that it does not happen before, under the rule's order, and that
no other write to the location hides by coming between them and the read. A race between two of
those writes counts: the read could take its value from either, so its value is as undetermined as
if it raced itself. Under a rule of C11's shape the read of thread 2 in this section's running
example is racing; in the variant the joins order both writes before the read, and the read is
racing all the same, since the two writes race with each other.

For a rule whose racing reads get the model's value, the model is left as it is. For one whose
racing reads get the language's value, the model is judged with each racing read revalued
({name}`FVM.Concurrency.SplitModel.underRule`): every racing read _names no source_, that is, reads
from no write, and its label passes the language's check (it reads poison, say); and the model must
accept a _revaluation_ of the graph, the graph with each racing read given some value and some
source. In the run, the racing read keeps the language's value and no source; the revaluation is
only what the model is asked to accept. The language's value need not be one the model knows, and a
read that reads from no write synchronises with nothing, so the model is asked only that the rest of
the run is consistent with some value at that read. Whether a read races can depend on a write
logged after it, so such a rule is judged on whole runs
({ref "bindings-the-whole-run-judgement"}[The whole-run judgement]).

The field {name FVM.Memory.Binding.RaceRule.read}`read` acts through the model. A binding is put
under a rule by {name}`FVM.Memory.Binding.Binding.ofRule`, which sets both its model, revalued under
the rule, and its rule, so that its racing reads get the value that the rule's
{name FVM.Memory.Binding.RaceRule.read}`read` says. The two stay separate fields so that a model can
be given on its own, before any rule; a binding that sets its rule alone keeps its model, and its
racing reads get the model's value whatever {name FVM.Memory.Binding.RaceRule.read}`read` says.

A race the rule makes an error ends its run in that error, of a kind such as `ub`, undefined
behaviour, or `unsupported`, outside what the model describes. A model in the relational language
may also raise flags ({ref "graphs-and-models-models-in-a-relational-language"}[Models in a
relational language]), and the binding maps each raised flag to an error kind or to none
({name}`FVM.Memory.Binding.Binding.flagErr`, through {name}`FVM.Concurrency.Cat.FlagErr` for such a
model).
A check that two writes are separated by a given sequence of operations is a condition on a path,
not on two unordered accesses, so it is a flag rather than a race. Both errors are read on the graph
of the whole run, and both are behaviours ({ref "bindings-behaviours-and-data-races"}[Behaviours and
data races]).

Symmetry is what the library's rules have: {name FVM.Memory.Binding.RaceRule.together}`together` and
{name FVM.Memory.Binding.RaceRule.err}`err` do not depend on the order of the two accesses
({name}`FVM.Memory.Binding.RaceRule.Symm`), for C11's shape when the given error is symmetric and so
is the apartness of modes, a law of the mode type ({name}`FVM.Concurrency.ModeClass.ApartSymm`,
{name}`FVM.Memory.Binding.RaceRule.C11.symm`). No property is required of a rule, though, symmetry
included: a theorem that needs one, such as no race inside one thread, takes it as a hypothesis. No
more is asked because the orders languages measure with differ too much: a model's ordering relation
need not be transitive, and an instruction set's goes through coherence. A rule whose races are only
errors, and not the measure of the theorems on race-free programs, may still use such an order.

The rule of C11's shape whose racing read gets the language's value, checked on its label, and that
makes no race an error is _the race rule_ ({ref "bindings-the-race-rule"}[The race rule]). With the
definite article, the race rule names that one rule; a binding's race rule is whichever rule it
holds.

:::table +header
*
  * rule
  * `hb`
  * `together`
  * racing read
  * error
  * this section's example
*
  * no races ({name}`FVM.Memory.Binding.RaceRule.none`)
  * program order, which never decides
  * always
  * the model's
  * none
  * nothing races; the read reads `0` or `1`, as the model allows
*
  * C11's shape ({name}`FVM.Memory.Binding.RaceRule.c11`), given what a racing read reads and the
    error
  * RC11's happens-before over a release sequence
  * both atomic, modes not apart
  * as given
  * as given
  * the plain read and write race; with every race an error of kind `ub`, the run ends in that error
*
  * the race rule ({name}`FVM.Memory.Binding.RaceRule.raceVal`)
  * RC11's happens-before over a release sequence
  * both atomic, modes not apart
  * the language's, checked on its label
  * none
  * the read names no source and reads the language's value; the run goes on
:::

*No default rule.* A binding names its rule, as it names its model, because no rule suits every
language and a wrong one goes unnoticed. Under no races, a language whose data races are undefined
behaviour would have a program whose only undefined behaviour is a race judged safe, with no report
to show it; under races as errors, a language whose races are no error, as an instruction set's,
would have its programs reported. A default would give one of these readings to every language that
did not choose, so the binding has none, and a language whose races are no error names
{name}`FVM.Memory.Binding.RaceRule.none`.

The DRF-SC theorems, by which race-free programs behave as under sequential consistency
({ref "bindings-drf-sc"}[DRF-SC]), keep their own notion of race as their hypothesis: a _data race_,
two accesses to one location, at least one a write, not both atomic, or an _apart race_, two
accesses to one location, at least one a write, atomic or not, whose modes are apart; in both,
RC11's happens-before orders neither of the two ({name}`FVM.Concurrency.Graph.Race`,
{name}`FVM.Concurrency.Graph.ApartRace`). A rule is of C11's shape
({name}`FVM.Memory.Binding.RaceRule.C11`) when its order is RC11's happens-before and two accesses
act together exactly when both are atomic and not apart; its races are then exactly those, so the
theorems apply to it. The two notions stay apart because a rule need not be of that shape: measured
with a rule under which nothing races, every program would be race-free and DRF-SC false.
{ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure] makes DRF-SC's notion of
race a parameter, a race measure, for languages whose races are not C11's.

A language with scopes lets two atomic accesses act together only when each one's scope includes the
other's thread. Measured with RC11's happens-before, its rule keeps C11's shape when each access's
mode records where its thread stands among the threads, so that apart modes decide which scopes
include the other thread. Thread numbers can carry that place only when the language's thread ids
follow its grouping of threads, or the rule fixes the grouping in advance; a rule that reads them is
not of C11's shape. A rule measured with an order that is not transitive shares only C11's
{name FVM.Memory.Binding.RaceRule.together}`together`, and none of RC11's DRF-SC theorems;
{ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure] says what such an order
needs.

A language whose binding emits accesses for its own bookkeeping, such as writes to a pseudo-location
that encodes an order of fences, exempts them from racing with one another
({name}`FVM.Memory.Binding.RaceRule.exempt`): two such writes of different threads are unordered by
design, and would otherwise race, though the language's own accesses never touch them. The exempted
rule is no longer of C11's shape, so the DRF-SC theorems do not cover it as they stand.

# What it offers
%%%
tag := "bindings-what-it-offers"
%%%

The library gives judgements of a language's programs and theorems about them. The main entry
points, each in its module's section of the {ref "bindings-reference"}[Reference]:

:::table +header
*
  * name
  * takes
  * gives
*
  * {name}`FVM.Memory.Binding.Binding.prog`
  * a binding, a program over requests, a function from oracle answers to choices
  * the pool program over the guessing memory
*
  * {name}`FVM.Memory.Binding.Binding.Behaves`, {name}`FVM.Memory.Binding.Binding.BehavesW`,
    {name}`FVM.Memory.Binding.Binding.BehavesT`
  * the same, oracles and a start control
  * the program's behaviours judged in order, on whole runs, and letter-first: runs, undefined
    behaviour, defined ends, and the errors of races and raised flags
*
  * {name}`FVM.Memory.Binding.Binding.Safe`
  * a pool program whose events are the binding's accesses, a start
  * the safety judgement: no undefined behaviour, nothing unsupported, no race or flag error that is
    not allowed
*
  * {name}`FVM.Memory.Binding.Binding.SafeExact`
  * the same
  * the exact safety judgement: no undefined behaviour under any reading of what a faulting move
    keeps, the rest as in the safety judgement
*
  * {name}`FVM.Memory.Binding.Binding.safe_of_chain`
  * the links of the chain from a sequential program
  * the safety judgement
*
  * {name}`FVM.Memory.Binding.RaceRule.none`, {name}`FVM.Memory.Binding.RaceRule.c11`,
    {name}`FVM.Memory.Binding.RaceRule.raceVal`
  * for C11's shape, a release sequence, what a racing read reads and the error; for the race rule,
    a release sequence and the check on a racing read's label
  * race rules: no races, C11's shape, the race rule
*
  * {name}`FVM.Memory.Binding.Binding.ofRule`, {name}`FVM.Memory.Binding.Binding.raceVal`
  * a binding and a rule
  * the binding judged under the rule, its model revalued accordingly
*
  * {name}`FVM.Memory.Binding.drf_scA`, {name}`FVM.Memory.Binding.Binding.drf_sc_ruleAOf`
  * a program given by the labels of its graphs, or a binding's logs, whose sequentially
    consistent executions are race-free; under the race rule, those that SC accepts but for the
    causal axiom, which the execution keeps, and that the rule's model accepts
  * that its executions under RC11 with SC modes, or under the race rule with SC or lock modes,
    are race-free and sequentially consistent but at their gate reads
*
  * {name}`FVM.Memory.Binding.GraphProg.drf_sc_of_witness`, with {name}`FVM.Memory.Binding.DrfLaws`
    and {name}`FVM.Memory.Binding.graphDrfSc_of_laws`
  * a program given by its label functions, a race measure, the model's graph-level theorem (from
    the five laws on each graph) and a race witness
  * that if its SC executions are race-free under the measure, so are those the model accepts, and
    they are sequentially consistent
*
  * {name}`FVM.Memory.Binding.StampedExec.read_tot_latest`,
    {name}`FVM.Memory.Binding.StampedExec.drf_sc_except`
  * a valid time-stamped execution; for the second, exempt locations, where all its races lie
  * that a read not racing at a location takes the latest write to that location before it in
    time-stamp order; that every other location is sequentially consistent
*
  * {name}`FVM.Memory.Binding.StampedExec.OnGraph.drf_sc_except`,
    {name}`FVM.Memory.Binding.StampedExec.RunBy.drf_sc_except`
  * a valid time-stamped execution on a graph, under a rule whose order lies inside happens-before
    at the locations not exempt; for the second, its run by a program, under a rule over SC that
    gives racing reads any value and whose order grows with the sources
  * that every location not exempt is sequentially consistent when every race of the graph, for
    the second of every whole run of the program the binding accepts, is at an exempt location
*
  * {name}`FVM.Concurrency.PSpec.race_free`, {name}`FVM.Concurrency.PSpec.race_free_graph_modes`
  * a proof in the pool logic with the ownership condition, or the guard discipline
  * race freedom of the configurations that meet the pool invariant, or of the graphs of the
    runs
*
  * {name}`FVM.Concurrency.Prog.withLog`, {name}`FVM.Concurrency.PSpec.withLog`
  * a pool program, and the accesses the language says each step makes
  * the program logging them step by step, with its proof carried over
*
  * {name}`FVM.Memory.Binding.byteBind`
  * an index of a model (SC, RC11 or coherence-only, with a reading of updates and of reads over
    several bytes) and what a race does
  * a binding of a byte-addressed memory, lawful on whole runs for a fit index, also with a
    condition beside the race rule when one-thread graphs meet it, and in order with SC or RC11, not
    under the race rule
*
  * {name}`FVM.Memory.Binding.Request.binding`
  * a split model, a test of which modes and locations a language admits, the initial values, the
    error of a request it does not admit, and its settings: the observable labels and the race
    rule, which have no default, and the error kinds, the kinds of the pool's faults, the post-UB
    rule and the flag map, with the binding's defaults
  * a binding of reads, writes, updates and fences, generic in locations, values and modes, lawful
    on whole runs when the model is fit for the admitted labels, and in order when it is also
    truncation-exact; under the race rule ({name}`FVM.Memory.Binding.Request.bindingRule`), given a
    release sequence and the check on a racing read's label, lawful on whole runs when the model
    also reads only events
*
  * {name}`FVM.Memory.Binding.Binding.addrOk`
  * the labels that record the blocks' liveness, and a rule for the blocks a runtime reuses
  * address reuse judged on the graph of every prefix of a run
:::

# Load buffering in a toy language
%%%
tag := "bindings-load-buffering-in-a-toy-language"
%%%

*The example of use.* This section follows one program of the toy language, the running example
of {ref "bindings-what-a-binding-is"}[What a binding is], from the parts the language supplies to
the library's verdicts on one of its runs. Here the toy is bound to coherence-only, with every race
an error of kind `ub`. The tests prove this binding lawful on whole runs
({name}`FVM.Tests.Memory.Binding.ToyCoh.toy_lawfulW`), and the toy bound to SC or RC11 lawful in
order.

*The program.* Load buffering: the main thread spawns a child, reads `x` (register `0`), then
writes `y := 1` (register `1`); the child reads `y`, then writes `x := 1`; every access is relaxed,
and each thread returns the value it read. Here it is as the test module defines it, over the
test's controls:

```lean -show
namespace BindingsChapter
open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM.Tests.Memory.Binding.ToyLang (Req)
open FVM.Tests.Memory.Binding.ToyRC11 (mpPick B)
open FVM.Tests.Memory.Binding.ToyCoh (T LCtl lbOrc logLB lb_behaviour lb_not_cons lb_not_rc11)

/-- The toy's access modes. -/
abbrev Mode := FVM.Tests.Memory.Binding.ToyRC11.Mode
```

```lean
/-- Load buffering, over requests. -/
def lb : RProg (Req Mode) LCtl Nat where
  step _ c := match c with
    | .m0 => .spawn .c0 fun _ => .m1
    | .m1 => .req (.read .rlx 0) fun a => .m2 a
    | .m2 a => .req (.write .rlx 1 1) fun _ => .mfin a
    | .mfin a => .done a
    | .c0 => .req (.read .rlx 1) fun b => .c1 b
    | .c1 b => .req (.write .rlx 0 1) fun _ => .c2 b
    | .c2 b => .done b
```

```lean -show
example : lb = FVM.Tests.Memory.Binding.ToyCoh.lb := rfl
```

Each control names where a thread stands and what it has read: `.m2 a` is the main thread after
reading `a`, `.c0` the child before its read. A step is a request and the control to go on at from
its answer, a spawn, or the end with a result.

*The run.* The language decodes each oracle answer into a read's value and source, or a write's
key, with {name}`FVM.Tests.Memory.Binding.ToyRC11.mpPick`. Under the oracles
{name}`FVM.Tests.Memory.Binding.ToyCoh.lbOrc`, the main thread runs to its write, then the child to
its end; each read takes `1` from the write of key `1`, and each write takes key `1`, keys ordering
the writes of each location apart. The pool computes that run
({name}`FVM.Tests.Memory.Binding.ToyCoh.run_lb`, by `decide`), and its log
{name}`FVM.Tests.Memory.Binding.ToyCoh.logLB` holds the spawn, the main thread's read of `x`
returning `1`, its write of `y`, the child's read of `y` returning `1`, and the child's write of
`x`. The main thread's read takes its value from a write that comes later in the log.

*The verdicts.* {name}`FVM.Tests.Memory.Binding.ToyCoh.T` is the toy bound to coherence-only, and
`B RC11.rs11` the toy bound to RC11 with C11's release sequence:

```lean
example : T.BehavesW lb mpPick lbOrc .m0 logLB .run := lb_behaviour
example : ¬ T.Cons logLB := lb_not_cons
example : ¬ (B RC11.rs11).WCons logLB := lb_not_rc11
```

```lean -show
end BindingsChapter
```

- Judged on whole runs, the run is a behaviour of the program: coherence-only accepts the graph of
  the whole log.
- Judged in order, it is not: the prefix that ends at the main thread's read names key `1`, which no
  write of the prefix has, so the graph of that prefix is not well formed.
- RC11 rejects the whole graph: it has a cycle of program order and reads-from, through both reads
  and both writes.

Notice that the same run of the same program is a behaviour under one model and judgement and not
under the others. Coherence-only is not truncation-exact, so the toy bound to it is lawful on whole
runs only ({name}`FVM.Tests.Memory.Binding.ToyCoh.not_lawful`). Notice too that the decoder plays no
part: the program's own choices give the read a later write's value, and only the judgement decides
whether that run counts. Every access is relaxed, so none races, and the rule that makes races
undefined behaviour has nothing to judge.

# What it guarantees
%%%
tag := "bindings-what-it-guarantees"
%%%

What follows are theorems, for every binding, model and mode type that meet their hypotheses,
except the first subsection, which says which of them apply to which language, and the last, which
lists what only the tests prove. The limits come right after
({ref "bindings-limits"}[Limits]).

## Which guarantees apply
%%%
tag := "bindings-which-guarantees-apply"
%%%

Which judgement a language uses, and which theorems it gets, follow from its model, from what a
race does in it and from the order it measures races with:

:::table +header
*
  * the language
  * judged
  * what it gets
  * what it still proves
*
  * a truncation-exact model, with no load buffering (SC, RC11), races given the model's value or
    made errors
  * in order, lawful
  * runs judged as the model says; over RC11, DRF-SC; safety through the chain
  * the obligations; the hypotheses of the chain, among them a simulation and the race freedom of
    the SC executions, which a proof in the pool logic under the guard discipline gives, when the
    program's runs realize those executions, for a program that reaches no barrier and no
    rendezvous, or that synchronises at barriers and rendezvous
*
  * a model with load buffering (coherence-only)
  * on whole runs, lawful on whole runs
  * whole-run and letter-first behaviours; DRF-SC only under the race rule
  * the obligations on whole runs; for DRF-SC, the next row
*
  * racing reads given the language's undefined value (the race rule), over RC11 or
    coherence-only
  * on whole runs
  * DRF-SC under the rule, for a binding's logs over RC11 or over coherence-only
    ({name}`FVM.Memory.Binding.Binding.drf_sc_ruleAOf_coh`); over RC11, safety through the chain
    under the rule; where the two models agree
  * the race freedom of the rule's SC executions that the binding's model accepts (the causal axiom
    asked of the execution, not of its revaluation) and the conditions on each judged log of
    {name}`FVM.Memory.Binding.drf_sc_ruleA` ({ref "bindings-drf-sc"}[DRF-SC]), SC or lock modes
    among them; for safety, also the proof of the sequential program, the simulation,
    and flags mapped to allowed kinds
*
  * no races, under an ordering model that is not RC11's (an instruction set's)
  * in order if its model is truncation-exact, else on whole runs
  * the behaviours and the judgements; race freedom from the pool logic, under RC11's or SC's
    order; safety through the chain, with DRF-SC for its model as a hypothesis
  * the obligations, with no bundle to draw on: a bundle gathers the proved facts a way of judging
    asks of a model ({ref "graphs-and-models-graph-models"}[Graph models];
    {name}`FVM.Concurrency.SplitModel.Fit` in order, {name}`FVM.Concurrency.SplitModel.FitW` on
    whole runs), and Weak memory models proves one for RC11 and for coherence-only but none for
    RVWMO, RISC-V's weak memory model ({ref "graph-models-limits"}[Limits] in Weak memory models);
    for DRF-SC, a race measure apart from its rule (under which nothing races), and what the next
    row asks
*
  * races measured with an order other than RC11's happens-before (one of program order and
    synchronisation chosen for an instruction set, or an order that is not transitive)
  * in order if its model is truncation-exact, else on whole runs
  * DRF-SC for programs under its measure ({name}`FVM.Memory.Binding.GraphProg.drf_sc_of_witness`)
  * the two hypotheses of {ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race
    measure]: H1, the model's graph-level theorem, which the five laws give with SC's conditions
    on a graph; and H2, the race witness, which carries race freedom from the SC executions to the
    model's, and which the prefix route may give
*
  * a semantics given by a time-stamped model, its runs judged under SC
  * in order, or on whole runs if a race rule revalues its racing reads
  * for each valid time-stamped execution, that a read not racing at a location takes the latest
    write to that location before it in time-stamp order, and DRF-SC with exempt locations
    ({name}`FVM.Memory.Binding.StampedExec.drf_sc_except`), through a graph of its run
    ({name}`FVM.Memory.Binding.StampedExec.OnGraph.drf_sc_except`) and over the program's whole runs
    ({name}`FVM.Memory.Binding.StampedExec.RunBy.drf_sc_except`)
  * that its model's executions are valid, and, for each, a rank that orders its run as the time
    stamps do, the rule's order inside happens-before once the execution's non-racing reads take
    their sources, and the run by its program, each read naming the source the execution gives it
    or none ({name}`FVM.Memory.Binding.StampedExec.RunBy`;
    {ref "bindings-time-stamped-executions"}[Time-stamped executions])
:::

## Runs judged as the model says
%%%
tag := "bindings-runs-judged-as-the-model-says"
%%%

- *Judged in order, nothing is lost.* For a lawful binding, the well-formed graphs the model accepts
  are exactly the graphs built one event at a time, each event after the events before it in
  program order and reads-from, with each step accepted
  ({name}`FVM.Memory.Binding.Binding.corresponds`). The binding's logs, those its guessing memory
  reaches, have every such graph whose steps the language's requests label, among the accesses its
  memory can log, which its decoder's completeness gives; that each such order is the order of a
  pool run is the language's to show,
  since a pool step runs its accesses together.
- *Judged in order, one report.* Under every binding, truncation reports the undefined behaviour
  that arbitrary continuation reports, since judging in order checks each prefix
  ({name}`FVM.Memory.Binding.Binding.rules_coincide`); a program's undefined behaviours are exactly
  what its post-UB rule reports ({name}`FVM.Memory.Binding.Binding.reports_iff`).
- *Whole runs keep the runs in order.* Every behaviour judged in order is a behaviour judged on
  whole runs ({name}`FVM.Memory.Binding.Binding.Behaves.whole`), and a lawful binding is lawful on
  whole runs ({name}`FVM.Memory.Binding.Binding.Lawful.lawfulW`). When arbitrary continuation
  reports no undefined behaviour on whole runs, replacing each step that ends in undefined behaviour
  by any other ending, as a compiler may, adds no run consistent as a whole
  ({name}`FVM.Memory.Binding.Binding.arb_sound_whole`).
- *The two judgements agree under truncation*, under a truncation-exact model that reads only the
  graph's events, with the model's threads the pool's: for a program over requests on a guessing
  memory with no state whose operations log at most one access each, under a binding whose bad
  joins are undefined behaviour ({name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff`), and for
  a pool program started with one thread that requests no barrier and no rendezvous and whose runs
  with undefined behaviour are closed under re-orderings that keep each facet's order
  ({name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_of`;
  {ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]). A model
  _reads only events_ when its verdict depends on the graph's labels, reads-from and coherence, not
  on how the graph lists its threads.

## DRF-SC
%%%
tag := "bindings-drf-sc"
%%%

_DRF-SC_, for "data-race freedom gives sequential consistency", is the guarantee that lets a
language reason about its programs as if their memory were sequentially consistent: under the
conditions below, a program whose sequentially consistent executions have no race has no other
executions under RC11, nor, under the race rule, under coherence-only. What the language proves of
such a program under SC, in the pool logic over its sequential memory for instance, then holds of
every execution the weak model allows.

The theorems measure races with RC11's happens-before, program order and synchronisation, whatever
the binding's model, since SC's own order would order a read after the racing write it reads from
({ref "bindings-what-a-race-does"}[What a race does]). They count races of either kind, data races
and apart races ({name}`FVM.Concurrency.Graph.RaceFreeA`).

Besides race freedom, they ask for _SC modes_: every event whose mode is atomic, releasing or
acquiring is sequentially consistent, and every other access is plain
({name}`FVM.Concurrency.Graph.ScModes`). Without it the theorems fail: relaxed atomic accesses
never race and allow store buffering, and one acquire read among SC accesses already gives a
race-free graph that RC11 accepts and SC forbids (`FVM.Tests.Memory.Binding.DRF.Graph`, `sbRlx` and
`counter`). The language's modes
must say that a sequentially consistent mode is atomic, releasing and acquiring
({name}`FVM.Memory.Binding.ScLaws`).

*Locks.* A lock's take and release are an acquiring and a releasing update, not SC accesses. The
lock words are _ordered locations_: locations whose accesses may have any mode, because
happens-before must order every two of them, one a write. SC modes widen to _SC or lock modes_:
every event whose mode is atomic, releasing or acquiring is SC or accesses an ordered location
({name}`FVM.Concurrency.Graph.LockModes`). A failed attempt to take a lock reads the word only to
decide that its thread retries, and may read a stale value that no SC order explains. Such _gate
reads_ are named by the language, by the labels of its runs. They are exempt from the order that
ordered locations ask and from the SC part of the conclusion, though they count in its race
freedom ({ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]).

*Free reads.* A _free read_ writes nothing, and its thread ignores its value, such as the read of a
`trylock` that fails when it may fail spuriously. Like a gate read, it may read an ordered location
without being ordered with its writes; unlike one, it stays in the SC part of the conclusion, with
another value. The theorem for one graph counts it as a gate read, then revalues it: each free
read reads the last write before it in an order extending program order and SC's order between
the other events, and the revalued graph is SC but at its gate reads
({name}`FVM.Memory.Binding.drf_sc_lock_freeA`, in the table that follows).

*Every source joint.* A language may keep an update atomic towards whatever write it reads; its
models then take _every source joint_
({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location] in Graphs
and models). An update that reads no write, taking the initial value, has no source to be atomic
towards and is still read as a read and a later write. So in the _lost update_, two threads' SC
updates of `x` both read no write, one coherence-before the other: coherence-only with every source
joint accepts it, though it is race-free with SC modes, and SC rejects it (`lostU` in
`FVM.Tests.Memory.Binding.UpdNone`, `lostU_not_sc` in `FVM.Tests.Memory.Binding.DRF.GraphAny`).

*The rule for updates that read no write.* Had such an update read a write, it would have read its
_coherence-immediate predecessor_, the write just before its own in coherence, since it reads and
writes at once. The rule ({name}`FVM.Concurrency.Graph.UpdNoneOk`) lets it read no write only if
that reading would put no other write before it: in the graph where each such update reads its
predecessor ({name}`FVM.Concurrency.Graph.readPred`), no other write to its location happens before
it. Updates first in coherence, with no predecessor, and racing reads, which get the race rule's
value anyway, are left alone. The rule rejects the lost update, whose second update would
synchronise with the first, and accepts two relaxed updates that read no write (`lostUMono`).

Which updates race and what happens before them depend on the whole run, so the rule is judged on
whole runs. It is not closed under prefixes: a closed prefix keeps program-order and reads-from
predecessors but not coherence ones, so cutting a write can change an update's predecessor and the
verdict (`not_prefixClosed`).

Under DRF-SC's hypotheses the rule says exactly that every update that reads no write is first in
coherence ({name}`FVM.Memory.Binding.updNoneOk_iff_first`). With it, DRF-SC holds on one graph with
every source joint, and concludes SC with every update atomic (the table that follows). It asks
nothing of how accesses lie in program order, unlike the one-graph theorem for any reading of joint
sources, which concludes SC among the same joint sources and asks that an event program order puts
between two events of one access belong to that access ({name}`FVM.Memory.Binding.sc_of_cohJA`).

*Programs.* At the program level a program is given by the _label functions_ of its graphs, the
labels of each thread's events in program order ({name}`FVM.Memory.Binding.GraphProg`). Two
properties, stated in {ref "bindings-receptive-reads"}[Receptive reads], make such a set a
program's: the labels of each {ref "graphs-and-models-closed-prefixes-and-the-construction"}[closed
prefix] of one of its graphs, such as a run stopped earlier gives, are again the program's, and some
reads that end a thread no event joins, the plain ones among them, may return any value. The
theorems:

:::table +header
*
  * theorem
  * of
  * if
  * then
*
  * {name}`FVM.Memory.Binding.sc_of_rc11_raceFreeA`
  * a graph RC11 accepts, with SC modes
  * it has no race of either kind
  * SC accepts it
*
  * {name}`FVM.Memory.Binding.sc_of_cohAny`
  * a graph that coherence-only with every source joint accepts, with SC modes, under the rule for
    updates that read no write
  * it has no race of either kind
  * SC accepts it, every update atomic
*
  * {name}`FVM.Memory.Binding.drf_sc_lock_freeA`
  * a graph RC11 accepts, with SC or lock modes and its ordered locations ordered, its free reads
    counted as gate reads, none of them reaching the source of a causal edge
  * it has no data race, and no reads-from edge of it is an apart race
  * a revaluation of its free reads is SC but at its gate reads
*
  * {name}`FVM.Memory.Binding.drf_scA`
  * a program given by its label functions
  * no graph of it that SC accepts has a race of either kind
  * every graph of it that RC11 accepts, with SC modes, has none, and SC accepts it
*
  * {name}`FVM.Memory.Binding.drf_sc_lockProg`
  * a program whose last read that does not acquire may return any value
    ({name}`FVM.Memory.Binding.LockProg`), with ordered locations and no gate read
  * no SC execution has a data race or two unordered accesses, one a write, to an ordered
    location
  * no RC11 execution with SC or lock modes and no two atomic accesses to one location apart has
    one, and SC accepts it
*
  * {name}`FVM.Memory.Binding.drf_sc_ruleA`
  * an execution that RC11 accepts under the race rule, with SC or lock modes, its atomic accesses
    to ordered locations ordered by happens-before, and, when the model forbids reads with no source
    write, a write happening before each racing read, so that the proof finds it a source
  * the program's executions under the rule that RC11 accepts, with some coherence order, and that
    are SC but at their gate reads (the causal axiom asked of the execution, not of its
    revaluation) have no race of either kind
  * it has none, so no read gets the rule's value; RC11 accepts it, and it is SC but at its gate
    reads
*
  * {name}`FVM.Memory.Binding.drf_sc_ruleA_coh`
  * the same, with coherence-only in place of RC11
  * the same, with coherence-only in place of RC11
  * the same, coherence-only accepting it
*
  * {name}`FVM.Memory.Binding.Binding.drf_sc_ruleAOf`
  * a log of a binding to RC11 under the race rule, consistent as a whole, its graph under the same
    conditions
  * the same, over the label functions of a set of the binding's logs
  * the same, of the log's graph
*
  * {name}`FVM.Memory.Binding.Binding.drf_sc_ruleAOf_coh`
  * a log of a binding, under the race rule, whose model accepts only graphs coherence-only
    accepts, consistent as a whole, its graph under the same conditions
  * the same, with coherence-only in place of RC11
  * the same, coherence-only accepting the log's graph
:::

RC11's two release sequences, C11's and C++20's, have what each theorem asks of its release
sequence. A lock built from updates needs no hypothesis of order: RC11 orders it in every execution
with SC or lock modes and no two atomic accesses to one location apart
({name}`FVM.Concurrency.Graph.OrdUpd.ordFree_rc11`).

*Under the race rule, the hypothesis ranges over the rule's executions*: the program's SC executions
judged with the same rule, not its plain SC executions. Ranging over those, the theorem would be
false, since a racing read can _justify itself_. Let each of two threads read one location plainly
and write the other's when it read `1`. The plain SC executions read `0`, write nothing and are
race-free. In an execution under the rule where both threads write, both reads race and get the
language's value; if the language may take it as `1`, both writes happen and make the races that
justify them, a racy SC execution under the rule (`FVM.Tests.Memory.Binding.DRF.Program`,
`selfJust`).

*Which logs.* For a binding, the hypothesis ranges over the label functions of a set of its logs,
such as those of its runs judged letter-first, or continued arbitrarily after undefined behaviour
({name}`FVM.Memory.Binding.Binding.RunLabsT`, {name}`FVM.Memory.Binding.Binding.RunLabs`). The
second set makes the hypothesis fail for some race-free programs. Take _the two readers_: two
threads read one location, unordered by happens-before, and use the value where the rule's value is
undefined behaviour, a division by it, say. Continued arbitrarily, each thread may write the
location after its fault, and then each read races with the other thread's write; letter-first, no
run writes the location (`FVM.Tests.Memory.Binding.DRF.Binding`, `twoReaders_rejected`).

*Thread ends.* Race freedom of the SC executions gives the hypothesis of the theorems under the
race rule when the program's graphs have no causal edge
({name}`FVM.Memory.Binding.ScRuleFreeA.scOnO_of_sc`;
{ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]). A language that drops a thread from
its barriers when it ends, with an unsynchronised drop, gives every complete run a label that
orders only causally. A drop logged at phase `n` counts as its thread's arrival from `n` on, but
not at a phase whose count an arrival named, so the first phase it counts in may come after `n`;
each leave names the drops it follows, `some k` for those logged at phases `k` to its own, `none`
at a phase whose count was named
({ref "graphs-and-models-program-order-across-threads"}[Program order across threads] in Graphs and
models). Such a drop gives no causal edge, and the hypothesis still follows from the SC executions
({name}`FVM.Memory.Binding.ScRuleFreeA.scOnO_of_sc_noLeave`), when no event leaves the first phase
it counts in: no leave of a phase `m ≥ n` carries `some k` with `k ≤ n`.

The condition ({name}`FVM.Concurrency.Graph.NoLeave`) also asks for no unsynchronised spawn, no
detach, and no leave of a phase at which an event arrives unsynchronised; a log's graph meets it
when the log's labels do ({name}`FVM.Memory.Binding.Binding.graph_noLeave`;
{ref "graphs-and-models-the-causal-order"}[The causal order] in Graphs and models). Any
unsynchronised arrival followed by a leave of its phase or meeting breaks it, such as a collective
operation whose members meet unsynchronised: the hypothesis then needs the lift that DRF-SC with
causal edges would give, which the library does not have. The two theorems and the condition are
provisional ({ref "bindings-limits"}[Limits]).

Four sections follow: which reads a program lets return any value; DRF-SC for any order races are
measured with, from five laws on one graph and a step from one graph to a program; DRF-SC for
executions ordered by time stamps rather than by a coherence order; and DRF-SC for programs whose
conflicting accesses are ordered by program order, with one source per read.

{include 2 FVMManual.Libraries.Memory.Binding.Receptive}

{include 2 FVMManual.Libraries.Memory.Binding.Measure}

{include 2 FVMManual.Libraries.Memory.Binding.Stamped}

## Race freedom by program order
%%%
tag := "bindings-race-freedom-by-program-order"
%%%

A program whose threads synchronise only by creating, joining and waiting at barriers for one
another, and whose conflicting accesses are all ordered by that, needs more than DRF-SC: to reason
about one run as about any other, it needs each read to read one write whatever run the model
picks. That holds when the event set is fixed by the inputs (no access's location or kind depends on
a value read) and the model keeps communication along program order. What this section gives is
provisional ({ref "bindings-limits"}[Limits]).

A graph is _race-free by program order_ ({name}`FVM.Concurrency.Graph.PoOrdered`) when every two
distinct accesses to one location, one a write, are related by program order, which carries the
edges of thread creation, joins and barriers. It reads kinds, locations and program order only, so
two graphs of one shape ({name}`FVM.Concurrency.Graph.SameShape`: the same program order, writes and
locations) are race-free together ({name}`FVM.Concurrency.Graph.PoOrdered.of_shape`); it is race
freedom under the measure of program order, in which no two accesses act together
({name}`FVM.Memory.Binding.RaceRule.po`, {name}`FVM.Memory.Binding.raceFreeR_po_iff`). So the race
witness of {ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure] holds under
that measure for every program whose accepted graphs have the shapes of its SC graphs
({name}`FVM.Memory.Binding.GraphProg.raceWitness_of_shape`). Without the shapes it may fail: in load
buffering whose writes depend on the values read, a model without no-thin-air accepts a graph where
both reads see the other's write and both writes race, while, with each read that reads no write
returning `0`, no SC graph writes at all.

What the model gives is one obligation, _communication along program order_
({name}`FVM.Concurrency.Graph.CommPo`): on a well-formed graph it accepts that is race-free by
program order, reads-from, coherence and from-reads, of reads with no source too, run along program
order. A language proves it once for its model. Every model with SC per location gives it, since a
communication edge against program order between two accesses to one location closes a cycle of
`po|loc ∪ rf ∪ co ∪ fr` ({name}`FVM.Concurrency.Graph.CommPo.of_back`): coherence-only in its
SC-per-location formulation ({name}`FVM.Concurrency.Graph.CommPo.of_locCat`) and SC
({name}`FVM.Concurrency.Graph.CommPo.of_sc`) do. So does every model whose happens-before contains
program order and that keeps RC11's coherence axiom `irrefl (hb ; eco?)`, since such an edge closes
`hb ; eco` ({name}`FVM.Concurrency.Graph.CommPo.of_hb`): RC11
({name}`FVM.Concurrency.Graph.CommPo.of_rc11`) and coherence-only in its happens-before formulation
({name}`FVM.Concurrency.Graph.CommPo.of_cohHb`).

With it, SC accepts the graph exactly when the graph takes its sources' values, meets the rule for
sourceless reads, has acyclic program order and meets the causal axiom
({name}`FVM.Concurrency.Graph.CommPo.sc_cons_iff`); acyclic `po ∪ cau` gives the last two
({name}`FVM.Concurrency.Graph.CommPo.causalAx_holds`), so a graph that any model accepts with
acyclic `po ∪ cau` is SC ({name}`FVM.Concurrency.Graph.CommPo.sc_of_cons`). A read reads the latest
write to its location before it in program order, or no write when there is none
({name}`FVM.Concurrency.Graph.CommPo.rf_latest`,
{name}`FVM.Concurrency.Graph.CommPo.rf_none_latest`), so two graphs of one shape with the same reads
give every read the same source ({name}`FVM.Concurrency.Graph.rf_eq_of_shape`). Over a binding's
logs, the `hdrf` link of the chain
({ref "bindings-safety-from-a-proof-of-the-sequential-program"}[Safety from a proof of the
sequential program]) follows when every judged log's graph has the shape of an SC graph of the logs'
label functions ({name}`FVM.Memory.Binding.Binding.drfSc_of_shape`).

Race freedom by program order is needed: with two unordered writes to `x` before a read of `x`,
coherence-only accepts two graphs of one shape whose read has different sources
(`FVM.Tests.Memory.Binding.DRF.PoOrdered`, `GWW_sources`). Writes that agree on their value give one
value per read without one source, a case this section does not cover.
A proof in the pool's logic gives race freedom by program order to a program that makes no atomic
access ({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]).

## From the pool logic to DRF-SC
%%%
tag := "bindings-from-the-pool-logic-to-drf-sc"
%%%

The hypothesis of RC11's DRF-SC theorems ({ref "bindings-drf-sc"}[DRF-SC]), race freedom of the SC
executions under RC11's happens-before, comes from a proof in the pool logic; the theorems for
another race measure and over time-stamped executions ask race freedom under their own order, which
this section does not give. A program proved there whose steps access only what their thread owns,
or the shared resource atomically, is race-free in two senses:

- *On configurations* ({name}`FVM.Concurrency.PSpec.race_free`): no configuration that meets the
  pool invariant has two running threads whose next steps make conflicting accesses, to one cell,
  at least one a write, not both atomic. The _ownership condition_
  ({name}`FVM.Concurrency.PSpec.Owns`) asks that each access a step logs be allowed by the thread's
  part with the shared resource, and by the thread's part alone when it is not atomic, in full for a
  write.
- *On graphs* ({name}`FVM.Concurrency.PSpec.race_free_graph_modes`): no graph of a run, with the
  run's events and each update reading the last write before it, as an SC memory gives, has a data
  race, under RC11's happens-before or SC's. This sense holds over the default ghost state, the
  {ref "pool-logic-join-permissions"}[join permissions], under which no step makes a barrier or
  rendezvous request, and, with barriers, at a {ref "pool-logic-ghost-components"}[ghost component]
  whose held resources split into holders, the barriers' and rendezvous' component included
  (*Barriers*, further on). The first sense holds at any component.

The graphs need more than ownership, because the logic is sequentially consistent: a step may take
from the shared resource whatever the memory says it holds, while under RC11 it sees another
thread's write only through synchronisation. The _guard discipline_
({name}`FVM.Concurrency.PSpec.Guarded`), with the last two conditions below as hypotheses beside
it, supplies that synchronisation:

- *Shared cells are accessed only atomically*, and every other cell only by a thread that owns it.
- *A cell moves through the shared resource only at its guard location.* A _guard location_ is one
  every write of which is an update; a thread takes the cell with an acquiring update of it and
  deposits the cell with a releasing one. Otherwise, once the cell is deposited, another thread may
  store to the guard with an access that is not an update, and a thread that takes the cell by
  reading that store synchronises with it only, not with the deposit
  (`FVM.Tests.Memory.Binding.LogicRace`, `Repub.local_not_enough`).
- *A wake-up moves no resource*: a wake-up emits no event, so a fact learned by waiting orders
  nothing, and a cell passed on the strength of it could race.
- *No step creates a cell that an earlier access touched* ({name}`FVM.Memory.Binding.NoReuse`):
  nothing orders a freed cell's last accesses before its reuse by another thread.
- *The writes to the guard locations act together*, their modes not apart
  ({name}`FVM.Concurrency.PSpec.GuardModes`), since reads-from between apart modes synchronises
  nothing.

A lock word is a guard location. This route's DRF-SC theorems ask SC modes, so its take and release
are SC updates, not the merely acquiring and releasing ones of DRF-SC's ordered locations
({ref "bindings-drf-sc"}[DRF-SC]).

*Barriers.* At a barrier, a member hands resources in when it arrives at a phase and another
takes them out when it leaves the phase, so the run-level order gains the barrier edges: a
synchronising arrival at a phase before every leave of it, a synchronising drop logged at phase `n`
before the leaves of the first phase it counts in (a leave of a phase `m` that names the drops
logged from phase `k` on, `some k`, with `k ≤ n ≤ m`), and a synchronising meeting before every
gathering of its round ({name}`FVM.Memory.Binding.RunHBS`, into the graph's program order:
{name}`FVM.Memory.Binding.hb_of_runHBS`). The component's held resource is split into _holders_, a
barrier's slots, each tagged with the phase whose arrivals it waits on
({name}`FVM.Memory.Binding.HoldSplit`); a phase knows an access once a synchronising arrival at it
happens after the access, and a thread that leaves the phase then knows it
({name}`FVM.Memory.Binding.knowsS_of_leave`); only arrivals and meetings make a phase know, since
the component's drops hand in nothing ({name}`FVM.Concurrency.PoolEv.SyncOf`). A phase's holders,
not the barrier as a whole, are the unit: a member may still owe a phase's take-out while another
has handed in at the next. This route to race freedom at barriers and rendezvous is provisional
({ref "bindings-limits"}[Limits]).

The component's moves hand in to one phase's holders, take out of them, regroup what the holders
of some phases hold among themselves, phase by phase, keeping the moving thread's part, or move
nothing ({name}`FVM.Memory.Binding.Flow`). With the guard discipline at the component
({name}`FVM.Concurrency.PSpec.GuardedK`), the graphs of the runs have no race
({name}`FVM.Concurrency.PSpec.race_free_graph_modesK`), and the SC executions the runs realize
none, the chain's race-freedom link ({name}`FVM.Concurrency.PSpec.scRaceFreeA_modesK`).

At the barriers' and rendezvous' component the holders are a barrier's member slots and the
completion rights of its open phase, and a rendezvous's member slots
({name}`FVM.Memory.Binding.syncHoldSplitAll`); every request is accounted for. A member's arrival,
waiting or not, hands in to its slot, a completion to its right, and the move that completes the
phase hands in to all the phase's holders at once, redistributing its pieces among the slots,
which then take them out at their leaves; a test that finds its phase completed is a pending
slot's leave, in the holders' moves as in the run's graph, and one that finds it open moves nothing
(this is race freedom of the graphs; the bridge to runs in order takes the first test but leaves
out a run with the second before its fault,
{ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]). At a
rendezvous, a member's meeting hands in to its slot, the meeting that completes it hands in to its
attending members at once, redistributing their pieces by the meeting rule, each member takes its
own out when it gathers, and a quit, which may complete several meetings at once, regroups each of
them within its members ({name}`FVM.Concurrency.SyncPSpec.race_free_graph_modes'`,
{name}`FVM.Concurrency.SyncPSpec.scRaceFreeA_modes'`; the holders of every request but a
rendezvous's, {name}`FVM.Memory.Binding.syncHoldSplit`, give the unprimed forms, which ask that no
thread be blocked on a rendezvous request).

Three tests apply it. In `FVM.Tests.Memory.Binding.SyncHandoff`, a member writes a cell and hands
it in at its arrival, and the other member takes it out at its leave and writes it. In
`FVM.Tests.Memory.Binding.SyncComplete`, a thread that is not a member writes the cell and
completes the phase with its completion right, handing the cell in, and the member takes it out at
its leave. In `FVM.Tests.Memory.Binding.SyncExchange`, a member writes the cell and meets a
rendezvous handing it in, and the other takes it out when it gathers. In each, the graphs of the
program's runs have no race.

*Drops in the hold logic.* The hold logic uses no drop's order, even at a barrier whose arrivals
name no count, where a drop orders the leaves of the phase it is logged at: a synchronising drop
establishes no knowledge of its phase and hands in no resource. This is coarser than the graph, and
sound. It is needed because a drop orders the leaves of the first phase it counts in, which may come
after the phase it is logged at, and a leave carrying `none`, which names no drop since an arrival
named its phase's count, has no edge from it. A language that needs a drop's order would add a drop
witness that reads the drops a leave names.

*By program order.* A program whose steps make no atomic access to a cell orders its conflicting
accesses by the run-level order alone, and with no update to synchronise at, that order is program
order in the run's graph ({name}`FVM.Memory.Binding.po_of_runHBS`). Its graphs are then race-free
by program order ({ref "bindings-race-freedom-by-program-order"}[Race freedom by program order];
{name}`FVM.Concurrency.SyncPSpec.poOrdered_graph`, at any component
{name}`FVM.Concurrency.PSpec.poOrdered_graphK`), which on a graph is no data race under program
order with the pairs of two atomic accesses ordered too
({name}`FVM.Concurrency.Graph.poOrdered_iff_not_racy`). So are the SC graphs the runs realize
({name}`FVM.Concurrency.SyncPSpec.scPoOrdered`), which is the race-freedom hypothesis of DRF-SC by
program order: with the logs' shapes, and each log's graph accepted by some model, with acyclic
`po ∪ cau` and with communication along program order once race-free by it, every log consistent
as a whole is SC and each read reads the latest write to its location before it in program order
({name}`FVM.Concurrency.SyncPSpec.drfSc_of_shape`). This route is provisional too
({ref "bindings-limits"}[Limits]).

The test `FVM.Tests.Memory.Binding.LogicRacePo` gets one source per read this way: in the handoff
of `FVM.Tests.Memory.Binding.SyncHandoff`, logging a read of the cell before each write, the
second member's read has the first member's write as its source in every well-formed graph of a
run that coherence-only accepts. A program with atomic accesses is outside: the logic orders no
pair of two atomic accesses, and an update synchronises through reads-from, not program order.

*Steps that log.* Both theorems read a run's memory events, and a program whose memory keeps no
record of its accesses logs none. {name}`FVM.Concurrency.Prog.withLog` runs the same steps with a
log beside the memory, and appends what the language says each step accessed; the proof carries
over unchanged ({name}`FVM.Concurrency.PSpec.withLog`). That the logged accesses are the step's own
is the language's to show.

*From the run to the SC graphs.* In any order of an SC graph's events that extends SC's order,
every read reads the last write to its location before it. So the graph theorem applies to an SC
graph when a run _realizes_ it: the run's events are the graph's, its accesses in such an order
({name}`FVM.Memory.Binding.Realizes`). The graph theorem rules out data races only, and DRF-SC
counts apart races too. A guarded proof whose atomic accesses to each cell have modes of one class,
no two of them apart ({name}`FVM.Concurrency.PSpec.AtomIn`), rules those out as well
({name}`FVM.Concurrency.PSpec.race_free_graph_atom`), and so gives DRF-SC for a program whose SC
graphs its runs realize ({name}`FVM.Concurrency.PSpec.drf_scA_modes`).

That a language's runs over the guessing memory are realized by runs over its sequential memory is
a simulation the language proves: re-order a guessing run into such an order, in which every read
reads the last write, so that the sequential memory answers as the guessing one did. The library
does not prove it.

*Under the race rule this route stops.* The logic reasons over a sequentially consistent memory,
where a read takes a value that an earlier write wrote. A racing read that justifies itself
({ref "bindings-drf-sc"}[DRF-SC]) takes a value no earlier write wrote, so the logic proves the
branch it would take dead, and the program race-free, though it has a racy SC execution under the
rule. A guarded proof gives the hypothesis of DRF-SC under the rule only through a simulation of the
rule's SC executions by the program's runs ({name}`FVM.Concurrency.PSpec.scRuleFree`), which such a
program lacks; a program proved with the logic gets the plain DRF-SC theorem.

## Safety from a proof of the sequential program
%%%
tag := "bindings-safety-from-a-proof-of-the-sequential-program"
%%%

The _safety judgement_ ({name}`FVM.Memory.Binding.Binding.Safe`) says that a program is safe under
its binding. It looks at the program's runs consistent as a whole, at every oracle, each thread
stopped at its fault of kind `ub`, and asks that none of them have a fault of kind `ub`, or
`unsupported`, a construct the semantics makes no claim about, and that no such run's graph raise an
error of either kind through a race or a flag. Only a trap and an exhausted resource are allowed.

The writes of a faulting move are optional in those runs, and so are the accesses of a move that has
undefined behaviour whatever its oracle: a write that the language's definition never executes then
cannot make the run inconsistent and hide its fault
({ref "pool-layer-the-events-of-a-faulting-move"}[The events of a faulting move]). A safe program
reports no undefined behaviour letter-first, nor under the judgement with each faulting operation
unexecuted ({name}`FVM.Memory.Binding.Binding.Safe.not_reports_letterFirst`,
{name}`FVM.Memory.Binding.Binding.Safe.no_reportsUnexec`); arbitrary continuation is not among the
judgements it covers.

The chain ({name}`FVM.Memory.Binding.Binding.safe_of_chain`) proves it for a program `q` over the
guessing memory from four links, each a hypothesis:

1. a program `p`, in the intended use the same program over the sequential memory, logging its
   accesses, reports no undefined behaviour and has no consistent run that ends `unsupported`: what
   a proof of `p` in the pool logic gives ({name}`FVM.Memory.Binding.Binding.safe_of_chain_pspec`);
2. `p`'s runs realize the SC executions of the logs the judgement judges, and those executions are
   race-free, which a proof with the guard discipline gives from the realizability
   ({name}`FVM.Memory.Binding.Binding.safe_of_chain_guarded`);
3. DRF-SC for the binding's model over those logs: their race freedom makes every log consistent as
   a whole race-free and SC;
4. a simulation: every consistent, race-free run of `q` that reports undefined behaviour, or ends
   `unsupported`, is matched by such a run of `p`.

The errors a graph raises are one more hypothesis ({name}`FVM.Memory.Binding.Binding.NoGraphErr`),
since no simulation carries them over: `p`'s runs have no graph of the binding's. A rule that makes
no race an error and a binding that maps no flag to one give it. For a binding to RC11 under the
race rule ({name}`FVM.Memory.Binding.Binding.safe_of_chain_rule`), DRF-SC under the rule, from the
race freedom of the rule's SC executions and its conditions on each judged log, takes the place of
links 2 and 3, and no realizability is asked.

*DRF-SC along a compilation mapping.* Link 3 needs DRF-SC for the binding's model, and a language's
own model may have none. It may get one from a model that has, as a compiled language gets its
guarantees from its source's: the language's model is the _target_, the model with DRF-SC the
_source_, and a _mapping_ relates each target execution to a source execution
({name}`FVM.Memory.Binding.ProgDrfSc.transfer`). The mapping's soundness obligations
({name}`FVM.Memory.Binding.DrfMap`) are proved once for the language: every target execution the
target model accepts has a source execution the source model accepts; the source's conclusion on it,
race freedom and SC, gives the target's; and every source SC execution comes from a target SC
execution whose race freedom gives its own, so the target's race freedom feeds the source's DRF-SC.
When the mapping keeps every event and maps only the modes, the last two hold by reading the
target's race freedom and conclusion through the map, and only the soundness is left
({name}`FVM.Memory.Binding.ProgDrfSc.of_mapMd_image`): well-formedness and SC read no mode. The
result over graphs gives link 3 over the judged logs
({name}`FVM.Memory.Binding.Binding.drfSc_of_prog`). The transfer is provisional
({ref "bindings-limits"}[Limits]).

The transfer reads no axiom of either model, but the soundness obligation does: the source model
must accept the image of every execution the target model accepts. The source of this shape that
the library has, RC11 with SC modes, forbids cycles of program order and reads-from, so a target
model that allows load buffering cannot meet that obligation with it under a relabelling of modes,
which keeps program order and reads-from; such a target needs a source whose DRF-SC holds with
those cycles, such as coherence-only under the race rule, whose theorem is stated over the rule's
executions, not in this shape. In `FVM.Tests.Memory.Binding.Transfer` a toy language gets RC11's DRF-SC along the
map of its modes to C11's orderings, RC11 on both sides: the test shows the plumbing, not a
transfer between two different models.

*Postconditions.* The chain concludes safety; a functional claim asks that what `p`'s runs that end
satisfy, `q`'s consistent runs that end satisfy too. Links 2 and 3 make every consistent run of `q`
race-free and SC, and a simulation of the runs that end ({name}`FVM.Memory.Binding.SimEnd`) takes
the place of link 4: each such run of `q` is matched by a run of `p` that ends, the two ends related
as the language chooses (the same observations, the same results). Then what `p`'s runs that end
satisfy, which the pool logic gives for each finished thread, carries along that relation to `q`'s
({name}`FVM.Memory.Binding.Binding.post_of_chain`, {name}`FVM.Memory.Binding.post_of_sim`). The
chain to postconditions, the first of the two, is provisional ({ref "bindings-limits"}[Limits]).

## Writes that agree
%%%
tag := "bindings-writes-that-agree"
%%%

Link 3 of the chain asks that every consistent run be race-free and SC. A program in which several
threads write one value to one location, none waiting for the others, has races between those
writes, yet whichever of them a later read takes, it returns that value; so has a program in which a
read races with a write of the value the read's source writes. Its runs need not even be SC: two
threads that write `1` to `x` and to `y` in opposite orders give a graph that RC11 accepts and SC
does not, coherence putting each location's first write in program order last. What a proof of such
a program needs is not that the run's own graph be SC, but an SC graph with the run's events in
which every read returns what it returned in the run. Agreement, the re-choice and their forms
over a binding's runs are provisional ({ref "bindings-limits"}[Limits]).

Take a rank of the events, one position per event, in which program order and the causal edges go
forward, such as a log's order. The _re-choice_ along the rank
({name}`FVM.Concurrency.Graph.rechoose`) keeps the graph's events and labels, lets each read read
from the latest write to its location before it in the rank, and takes the rank as coherence. A
read _reads the latest write_ ({name}`FVM.Concurrency.Graph.ReadsLatest`) when that write writes
what its source writes, none for none. When every read does, the re-choice is well formed and
SC-consistent, and each read's new source writes what its old one wrote
({name}`FVM.Concurrency.Graph.sc_rechoose_of_readsLatest`). This is the exact condition: the
re-choice keeps the value of every read's source exactly when every read reads the latest write
({name}`FVM.Concurrency.Graph.rechoose_wval_iff`).

An order gives a sufficient condition, checked pair by pair. Two writes _agree_
({name}`FVM.Concurrency.Graph.AgreedW`) when they are writes, neither an update, to one location, of
one value; their modes may differ. A pure read agrees with a write
({name}`FVM.Concurrency.Graph.AgreedR`) when its source writes what the write writes; two accesses
agree ({name}`FVM.Concurrency.Graph.Agreed`) in either case. An order `ord` orders a graph's
conflicts _but between accesses that agree_ ({name}`FVM.Concurrency.Graph.OrderedBut`) when, of
every two events at one location, one of them a write, `ord` orders one before the other or they
agree. The graph's reads are _coherent with_ `ord` ({name}`FVM.Concurrency.Graph.CohWith`) when a
read's source comes before it, no write to its location comes between the source and the read, and
a read with no source has no write to its location before it. In the intended use `ord` is program
order with the causal edges, once a proof has shown that every other conflict follows it.

Given such an order, holding program order and the causal edges and going forward in the rank,
every read reads the latest write, so the re-choice is SC
({name}`FVM.Concurrency.Graph.sc_rechoose_agreed`). The old source and the latest write both come
before the read in the rank, and `ord` does not order the latest write first, or the rank would too.
Either the read and the latest write agree, and that write writes what the source writes; or `ord`
orders the latest write before the read, and then it does not order the old source before the
latest write either, since that would put a write between a read's source and the read: the two
are writes that agree. Some re-choice is SC whenever the order is acyclic
({name}`FVM.Concurrency.Graph.exists_sc_agreed`).

The order is coarser than the exact condition, a deviation the module names. It puts each read's
source before the read, so load buffering of one value after a thread wrote `1` to both locations,
two threads each reading `1` from the write the other makes after its read, which a model without
RC11's no-thin-air axiom accepts, has no such order, though along the sequential run every read
reads the latest write, the first thread's. And a race other than between accesses that agree, one
involving an update for instance, must be ordered, though the latest write may still write what the
read's source writes.

For the chain, {name}`FVM.Memory.Binding.Binding.consRF_of_readsLatest` makes this a property of
the consistent runs ({name}`FVM.Memory.Binding.Binding.AgreedSC`), which the transfer
({name}`FVM.Memory.Binding.Binding.safe_of_sim`) takes in place of race freedom and SC; the
hypothesis on each judged log is the graph's values, the rule for its sourceless reads, and a rank
along which every read reads the latest write. FVM gives no rank of a log's events: the language
supplies it. {name}`FVM.Memory.Binding.Binding.consRF_of_agreed` asks such an order instead
({name}`FVM.Concurrency.Graph.AgreedOrder`).

Agreement may itself depend on the run: two threads write a value each computed from what it read.
The log form ({name}`FVM.Concurrency.Graph.valLast_of_agreed`) asks the conflicts at a read's
location to be ordered, but between accesses that agree, only up to a read whose earlier reads all
read the latest write before them, and concludes, by induction along the rank, that every read
reads the latest write before it: what a sequential run gives it. The re-choice is then SC
({name}`FVM.Concurrency.Graph.sc_rechoose_of_valLast`).

The route needs a race rule whose racing reads take the model's value
({name}`FVM.Memory.Binding.RaceRead`, `.model`). Under one whose racing reads take the language's
value, a read after two racing writes that agree is a racing read with no source: no order makes it
coherent, the latest write before it does not write what its source writes, and the rule that
forbids sourceless reads rejects the graph.

The tests (`FVM.Tests.Memory.Binding.DRF.Agreed`) check two writes that agree, plain or one of them
relaxed, and a reader after joining both; two threads that write `1` to `x` and to `y` in opposite
orders, with program order as the order; a read racing with a write of its source's value; a log
with two reads; a log in which two threads copy a value they read into one location, for every
value, where the copies agree because the earlier reads read the latest write; load buffering of
one value after a thread wrote `1` to both locations, which no order serves and the exact form
accepts; and that, at program order, the hypothesis fails when the values differ.

## The exact safety judgement
%%%
tag := "bindings-the-exact-safety-judgement"
%%%

The safety judgement's three conditions are its parts; the first, on undefined behaviour, is the
judgement of the pool's judge
{name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways`, with the filters
{name}`FVM.Memory.Binding.Binding.notWrite` and {name}`FVM.Memory.Binding.Binding.notAccess`: for
each faulting move apart, it keeps or drops the writes, and, for a move that has undefined behaviour
whatever its oracle, the accesses. When a language's definition leaves these questions open, a
judgement exact to it takes every reading into account, a reading being one answer to both for every
faulting move: undefined behaviour where every reading reports it, no claim where the readings
differ, none where no reading reports it
({ref "pool-layer-readings-and-the-exact-verdict"}[Readings and the exact verdict] in The pool).

The _exact safety judgement_ ({name}`FVM.Memory.Binding.Binding.SafeExact`) asks that no reading
report undefined behaviour, at any oracle: the verdict is no undefined behaviour, so a program whose
readings differ is not exactly safe. Only this first part is exact. Its two other parts are the
safety judgement's, judged as there over the runs of
{name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways`: no consistent run ends
{name FVM.Memory.ErrKind.unsupported}`unsupported`, and none raises a graph error that is not
allowed. That is a stronger claim than one under each reading,
kept so that a proof of safety gives them unchanged.

- *Every proof of safety proves the exact judgement*
  ({name}`FVM.Memory.Binding.Binding.Safe.exact`), the chain's included: the judgement of
  {name FVM.Concurrency.Judge.ubAlways}`Judge.ubAlways` reports at least what each reading reports,
  so when it reports nothing, no reading does.
- *Like the safety judgement, it rules out undefined behaviour letter-first and with each faulting
  operation unexecuted*: these are its readings that keep every event and that keep neither writes
  nor accesses ({name}`FVM.Concurrency.reportsJ_reading_whole_iff`,
  {name}`FVM.Concurrency.reportsJ_reading_unexec_iff`). So it rules undefined behaviour out in
  order too, since every undefined behaviour reported in order is reported letter-first
  ({ref "bindings-the-whole-run-judgement"}[The whole-run judgement]).
- *The two are one when no move that faults, from any configuration and at any oracle, logs a memory
  event* ({name}`FVM.Memory.Binding.Binding.safe_iff_exact_of_fixed`): the filters then remove
  nothing, and every reading, like the first part of the safety judgement, is letter-first.

## Where coherence-only and RC11 agree
%%%
tag := "bindings-where-coherence-only-and-rc11-agree"
%%%

A language whose definition permits load buffering binds coherence-only and is judged on whole
runs; one that forbids it binds RC11 ({ref "graph-models-choosing-a-model"}[Choosing a model] in
Weak memory models). Under the race rule the choice matters less than it seems: on many logs the
rule over each model gives the same verdict.

The rule judges a log through a revaluation, its graph with each racing read given some value and
some source: the rule asks that the model accept one ({ref "bindings-what-a-race-does"}[What a race
does]). RC11 is coherence-only with no cycle of program order and reads-from, so the rule over RC11
accepts a log exactly when the rule over coherence-only accepts it through an _acyclic_
revaluation, one with no such cycle ({name}`FVM.Memory.Binding.Binding.raceVal_wcons_iff_acyclic`).
The question is when one exists.

*The plain-races theorem* ({name}`FVM.Concurrency.Graph.RaceValOk.acyclicReval_of_plainRaces`,
named after the condition {name}`FVM.Concurrency.Graph.PlainRaces` that it asks): a log that the
rule over coherence-only accepts has an acyclic accepted revaluation when it meets three conditions:

1. its graph has no cycle of program order and reads-from;
2. every racing read is a plain read: not atomic, not sequentially consistent, not an update;
3. no sequentially consistent fence happens before a racing read.

So on such a log the two rules agree
({name}`FVM.Memory.Binding.Binding.raceVal_wcons_iff_of_plainRaces`). The conditions read labels,
reads-from and RC11's happens-before, never coherence, so a language can check them on a run. The
theorem is stated for variants of the two models:

- with update atomicity only towards an update's joint sources, the writes it acts atomically with,
  and no tearing among them
  ({ref "graph-models-accesses-wider-than-a-location"}[Accesses wider than a location] in Weak
  memory models), or no tearing in coherence
  ({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location] in
  Graphs and models; {name}`FVM.Memory.Binding.Binding.raceVal_wcons_iff_of_plainRaces_noTearC`);
- over either of RC11's release sequences, on memories that start at their initial values;
- under a reading of joint sources that classifies the updates other than the racing reads alike in
  every revaluation, as the default reading, event by event, and the reading with every source
  joint always do ({name}`FVM.Concurrency.JointRel.updLocal_any`);
- for a language whose untorn modes are atomic, as by default
  ({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location] in
  Graphs and models): a plain racing read is then no untorn access, and no tearing leaves the
  values the construction gives its bytes alone. A language that keeps the default meets the
  condition by `rfl`, which the theorems take as their default proof of it.

*Which conditions are needed.* A log with a cycle of program order and reads-from shows the first
needed (`GLB`), and another shows that the second must exclude updates (`GRmwS`): the rule over
coherence-only accepts it and the rule over RC11 rejects it, though every atomic write releases and
every atomic read acquires. Both are in `FVM.Tests.Memory.WeakModels.Extension.JointUpd`. Whether
the third is needed is open: the construction needs it, but on the one log the tests give where it
fails without the third, store buffering with SC fences and plain accesses, an acyclic accepted
revaluation still exists (`GSBf0`, `GSBf1` in `FVM.Tests.Memory.Binding.CohRC11.ALit`).

## What is only tested
%%%
tag := "bindings-what-is-only-tested"
%%%

The tests prove facts that no theorem of the library states, one about RC11 in general and the
others about particular languages, programs and graphs:

- RC11 meets the five laws of a race measure
  ({ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure]) on every graph it
  accepts whose synchronising accesses are SC, with no data race and no reads-from edge that is an
  apart race, so that its graph-level theorem follows from the laws
  (`FVM.Tests.Memory.Binding.DRF.Laws`);
- on RVWMO's store buffering and load buffering, both consistent and not SC, a measure whose order
  contains coherence and the rule under which nothing races leave store buffering race-free, and
  RVWMO's own order leaves load buffering race-free, so graph-level DRF-SC fails under each; load
  buffering is racy under program order, and every closed prefix that keeps an event of its cycle
  keeps the whole cycle (`FVM.Tests.Memory.Binding.DRF.Lift`);
- the toy language of the example is lawful bound to SC and to RC11 with either release sequence,
  and lawful on whole runs bound to coherence-only; message passing, relaxed, is a behaviour under
  RC11, and with a release and an acquire its weak outcome is not
  (`FVM.Tests.Memory.Binding.RC11`);
- the chain to the safety judgement, carried through on a toy program of one thread whose first
  step traps, so that its simulation and DRF-SC links are not exercised
  (`FVM.Tests.Memory.Binding.Safe`);
- for many hypotheses of the theorems, a graph or a program shows the theorem false without it,
  among them those named in this chapter;
- a program on which the race rules over coherence-only and over RC11 report different undefined
  behaviour: its graphs are checked by enumeration (`FVM.Tests.Memory.Binding.CohRC11`), and the
  step from the program's runs to those graphs is argued on paper, not formalised;
- the byte binding on a toy instance (`FVM.Tests.Memory.Binding.Bytes.Toy`);
- the request binding on the toy's modes over coherence-only, under the race rule too, and in order
  over SC, and on a model fit only for the accesses a language admits, and a wait for a flag whose
  mode depends on the value it reads, on message-passing graphs checked against RC11
  (`FVM.Tests.Memory.Binding.Request`).

# Limits
%%%
tag := "bindings-limits"
%%%

- *Some guarantees are provisional*: no language relies on them yet, so a release may change or
  remove them without an alias
  ({ref "building-a-language-keeping-in-step-with-fvm"}[Keeping in step with FVM]). They are race
  freedom by program order and DRF-SC by it, from the pool logic too; race freedom from the pool
  logic at a component that holds resources, such as the barriers' and rendezvous'; writes that
  agree; DRF-SC along a compilation mapping; the chain to postconditions; DRF-SC with thread ends
  and the condition it reads; and the bridge's conditions on open tests and frees
  ({name}`FVM.Memory.Binding.NoOpenTest`, {name}`FVM.Memory.Binding.NoFree`).
- *Judging in order needs a truncation-exact model.* A model with load buffering, such as
  coherence-only, is judged on whole runs, where a rejected run is not stopped at the step that goes
  wrong. The request binding is proved lawful in order for a truncation-exact model, and under the
  race rule on whole runs only.
- *The two judgements are proved to agree only under truncation*, for programs whose runs re-order
  well (closed under re-orderings that keep each facet's order; one access per operation, or steps
  that read before they write) and that request no barrier and no rendezvous
  ({ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]), under a
  truncation-exact model that reads only events, with the model's threads the pool's. From a report
  on whole runs under arbitrary continuation to one under truncation is open: the log may use the
  events after the fault. A binding under the race rule is outside these results, since its model is
  not truncation-exact.
- *For programs with barriers or rendezvous, the two judgements are not proved to agree.* The
  library re-orders each run that ends at its first fault into one consistent in order when, among
  hypotheses on the run, an order read off its log closes no cycle with the graph's, and proves that
  from conditions on the log, not all of which the pool's runs are proved to meet: the pool may log
  a thread's leave of a phase after another thread's arrival at the next, and that a waiting
  thread's next event is its leave is not proved of its runs. A rendezvous that serves several
  groups at once may fail the conditions, and the acyclicity of its runs is left to the language
  ({ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]). The
  re-ordering for the pool's runs also leaves out a run that, before its fault, quits a rendezvous,
  makes a test that finds its phase open or frees a barrier: each such entry has no event and is
  about an object that already exists. A test that finds its phase completed has an event, its
  leave of the phase, and is not left out.
- *An arrival that synchronises with nothing is covered only when the language proves the
  acyclicity itself.* Such an arrival only counts toward its phase
  ({ref "pool-layer-the-barrier-object"}[The barrier object]); logged after another arrival at its
  phase, it may close a cycle, so the conditions exclude it. Leaving such pairs out of the order the
  re-ordering keeps is not proved: whether two arrivals commute depends on the counts they name,
  which the graph's labels drop. A producer that signals every phase without waiting would stay
  outside even then ({ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in
  order]).
- *The simulation is the language's.* That its runs over the guessing memory are realized by runs
  over its sequential memory, and every link of the chain to the safety judgement, are hypotheses.
- *The errors a graph raises are not carried over* from the sequential program; the language proves
  them absent, or uses a rule and flags that raise none.
- *The safety judgement does not cover arbitrary continuation*: a safe program reports no undefined
  behaviour letter-first or with each faulting operation unexecuted
  ({ref "bindings-safety-from-a-proof-of-the-sequential-program"}[Safety from a proof of the
  sequential program]).
- *DRF-SC along a compilation mapping has one source in the library, RC11 with SC modes*, so a
  target model that allows load buffering cannot use it along a mapping that keeps program order and
  reads-from
  ({ref "bindings-safety-from-a-proof-of-the-sequential-program"}[Safety from a proof of the
  sequential program]).
- *Writes that agree need racing reads to take the model's value*: under a rule that gives them the
  language's value, a read after two racing writes that agree has no source
  ({ref "bindings-writes-that-agree"}[Writes that agree]).
- *RC11's DRF-SC theorems cover rules of C11's shape*: races measured with RC11's happens-before,
  with SC or lock modes, over RC11, on one graph over any model no weaker than coherence-only, and
  under the race rule for programs over any such model
  ({name}`FVM.Memory.Binding.drf_sc_ruleA_coh`). They do not cover release and acquire accesses
  outside the locks, where store buffering is race-free and not SC; a rule with exempt bookkeeping
  accesses; an order that is not RC11's, which the theorem for any race measure takes instead;
  without the race rule, gate reads, whose race freedom {name}`FVM.Memory.Binding.drf_sc_lock_prog`
  assumes, and models with load buffering, since the route through a first race needs graphs with no
  cycle of program order and reads-from, while the race rule's route re-chooses the coherence order
  and needs none ({ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]); and, under the race
  rule, runs that never end.
- *Under the race rule, DRF-SC's hypothesis asks the causal axiom of each execution, not of its
  revaluation*, so for a program with causal edges it may range over more executions than the SC
  ones ({ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]). That the race freedom of the
  SC executions alone suffices is not shown, and on the labels of one racy execution taken alone it
  does not: no revaluation of them is SC with the axiom, so that hypothesis holds there with
  nothing to check (`cauR` in `FVM.Tests.Memory.Binding.DRF.Cau`).
- *DRF-SC with free reads leaves out those that reach the source of a causal edge*
  ({ref "bindings-drf-sc"}[DRF-SC]). When a free read reaches the source of a causal edge (a spawn,
  an early join, an unordered arrival or drop, or a detach) along program order and reads-from,
  then, revalued along SC's order, it may have no write to read but one the causal edge orders after
  it ({ref "bindings-memorybindingdrffreeread"}[Free reads in the Reference]).
- *Beyond them, DRF-SC rests on what the language proves.* Which reads of a program are receptive
  is the language's to show ({ref "bindings-receptive-reads"}[Receptive reads]). The theorem for
  any race measure has two hypotheses, which the library proves for some models only, under the
  conditions of the table after this list.
- *Over time-stamped executions, DRF-SC reaches a binding's whole runs only through the run of each
  execution*, which the language supplies and the library gives for no language
  ({ref "bindings-time-stamped-executions"}[Time-stamped executions]).
- *DRF-SC with every source joint holds one graph at a time*, with no step to a program
  ({ref "bindings-drf-sc"}[DRF-SC]).
- *Under the race rule, a proof in the pool logic gives DRF-SC's hypothesis only through a
  simulation* of the rule's SC executions by the program's runs, which a program whose racing read
  justifies itself lacks ({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to
  DRF-SC]).
- *The pool logic's route to DRF-SC asks SC modes*, so a lock's take and release are SC updates
  there, not merely acquiring and releasing ones
  ({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]).
- *Race freedom by program order from the pool logic asks that no step make an atomic access to a
  cell*: the logic orders no pair of two atomic accesses
  ({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]).
- *Race freedom of a run's graph from the pool logic needs the component's holders*: the
  barriers' and rendezvous' component has them for every request
  ({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]); another
  component that holds resources has race freedom of the configurations only, until its own
  holders are given. A barrier test that finds its phase completed leaves it as a leave does, in
  the run's graph and in the holders' moves; the re-ordering to runs in order has its own
  conditions on tests ({ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in
  order]).
- *A race rule's laws are not enforced.* Symmetry, no race inside one thread and the like are
  hypotheses of the theorems that need them, and a binding that sets its rule without revaluing its
  model keeps its model's values ({ref "bindings-what-a-race-does"}[What a race does]).
- *The byte binding judges fewer runs than its models accept*: one coherence key per untorn request,
  so two untorn requests are ordered alike at every byte they share. A model with no tearing on
  groups is not fit for it ({ref "bindings-byte-bindings"}[Byte bindings]).
- *Address reuse is judged on the prefixes of a run.* On a run that never ends, it may accept an
  overlap that an order of the whole run rejects, though no report of undefined behaviour is
  affected, since reports judge the finite log of a run with a fault. That the judgement keeps every
  run whose whole graph has such an order is not proved.
- *A program over requests spawns only synchronising threads.* Its spawn step
  ({name}`FVM.Memory.Binding.Act`) carries no drop kind, so every spawn is of kind
  {name FVM.Concurrency.DropKind.sync}`sync`, and theorems on such programs rest on it. A language
  whose threads may start unordered with their creator, such as an asynchronous agent, writes a
  pool program of its own, whose spawns take their kind.

*DRF-SC for any race measure, model by model.* The theorem for any race measure
({ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure]) has two hypotheses on
the model and the measure: H1, graph-level DRF-SC, and H2, the race witness, which carries race
freedom from a program's SC graphs to the model's. Where the prefix route gives H2, it gives it
for the programs whose receptive reads include those the route may give another value. The library
proves them as follows:

:::table +header
*
  * model, measure
  * H1
  * H2
  * on the graphs
*
  * RC11, C11's measure
  * proved; that RC11 meets the five laws, only in the tests
  * proved, through the prefix route
  * whose synchronising accesses are SC
*
  * RVWMO, a measure of its own
  * proved, from the five laws
  * open; on a program whose writes depend on its reads through control dependencies, it fails
    when the modes do not cite them, a graph no RISC-V program has, and holds when they do; the
    prefix route fails on load buffering
  * with acyclic program order
*
  * TSO, RVWMO's measure
  * RVWMO's, since every graph TSO accepts RVWMO accepts
  * proved, through the prefix route
  * with acyclic program order, whose acquiring accesses are SC, SC reads acquire and SC writes
    release
*
  * a model whose measure is not transitive
  * not from the five laws, which ask for a transitive order; the language's to prove
  * the language's to prove
  * none proved
:::

# How it works
%%%
tag := "bindings-how-it-works"
%%%

The rest of the explanation gives as much of the design as choosing a judgement, a rule and the
theorems needs.

## Behaviours and data races
%%%
tag := "bindings-behaviours-and-data-races"
%%%

Under a binding, a run of a program over requests is a behaviour when the binding's judgement
accepts its log ({name}`FVM.Memory.Binding.Binding.Behaves`). Each behaviour is one of five kinds:

- the run goes on, or ends without a fault;
- a thread has undefined behaviour: a fault of kind `ub`, under the binding's post-UB rule;
- the run ends in a fault of another kind: a trap, an exhausted resource, or `unsupported`;
- the run ends in the error of a race that the binding's rule makes one;
- the run ends in the error that the binding maps a raised flag to.

A fault's error kind is the binding's, and it decides whether the fault is undefined behaviour or
ends the run. An error of the memory has the kind the binding's error kind gives it. A bad join is
the pool's own fault, not the memory's, so it has the kind the binding gives the pool's faults
({name}`FVM.Memory.Binding.Binding.poolKinds`), which the pool program of a program over requests
carries, as every pool program carries its own ({ref "pool-layer-errors-and-their-kinds"}[Errors
and their kinds]). A binding that gives none has the pool's defaults, under which a bad join is
undefined behaviour. A language whose definition makes a bad join a defined error gives it the kind
`trap`, and a run that joins badly then ends there (`FVM.Tests.Memory.Binding.Pool`, `badJ_ends`).

The behaviours range over the program's choices and oracles. Races are the rule's
({name}`FVM.Concurrency.Graph.RaceR`), and a rule that makes no race an error gives no race
behaviour ({name}`FVM.Memory.Binding.Binding.no_race_of_err`): a racing read gets the model's value,
or the language's under a rule that revalues it, and the run goes on.

## The whole-run judgement
%%%
tag := "bindings-the-whole-run-judgement"
%%%

A model whose outcomes depend on a write logged later in the run, as with load buffering, or a race
rule that reads a racing write logged after the read, cannot be judged in order: the prefix that
ends at the read does not hold that write. Such a binding judges the whole log: the graph of the log
is well formed and consistent ({name}`FVM.Memory.Binding.Binding.WCons`). A run that never ends is
judged through the closed finite prefixes of its graph ({name}`FVM.Memory.Binding.Binding.InfCons`),
which is exact for a model whose whole-run part survives closed prefixes.

What follows undefined behaviour is then arbitrary continuation, by definition
({name}`FVM.Memory.Binding.Binding.BehavesW`): the judgement does not survive prefixes, so
truncation would miss undefined behaviour that only a continuation makes consistent
({ref "pool-layer-truncation-and-arbitrary-continuation"}[Truncation and arbitrary continuation]).
Judged letter-first ({name}`FVM.Memory.Binding.Binding.BehavesT`), a faulting thread makes no move
after its fault and the others go on. That judgement lies between the two rules. Every undefined
behaviour reported in order is reported letter-first. Every letter-first behaviour is a whole-run
behaviour, and the two judgements differ only in the undefined behaviour they report: what the
whole-run judgement reports beyond letter-first needs a move after a fault
({name}`FVM.Memory.Binding.Binding.ubW_needs_move`).

## The race rule
%%%
tag := "bindings-the-race-rule"
%%%

The race rule ({name}`FVM.Memory.Binding.RaceRule.raceVal`) suits a language whose racing read gets
an undefined value of its own and whose races are no error. Over a split model it gives the model
under the rule ({name}`FVM.Concurrency.SplitModel.raceVal`), all of it checked on the whole run, and
over a binding the binding judged under the rule ({name}`FVM.Memory.Binding.Binding.raceVal`), races
measured with RC11's happens-before whatever the base model.

In a log consistent as a whole under the rule, every racing read names no source and carries a label
the language allows ({name}`FVM.Memory.Binding.Binding.WCons.racy_ok`). That is all the rule
changes: on a log with no race and no apart race, for a model that reads only events, the rule's
judgement is the model's ({name}`FVM.Memory.Binding.Binding.raceVal_wcons_iff`). A read that no
write happens before, and that does not race, gets no value from the rule: the model's rule for
reads with no source, or the initial values, say what it reads.

Judged letter-first, a write that a thread would make after its undefined behaviour is in no run,
so it makes no read racing: the two readers of {ref "bindings-drf-sc"}[DRF-SC] have no undefined
behaviour letter-first (`FVM.Tests.Memory.Binding.RaceVal`, `twoReaders_no_ub_letter`).

## From whole runs to runs in order
%%%
tag := "bindings-from-whole-runs-to-runs-in-order"
%%%

The whole-run judgement and the judgement in order report the same undefined behaviour when every
log with undefined behaviour that is consistent as a whole has a re-ordering consistent in order
that is again such a run's log. The library looks for one among the pool's common-thread
re-orderings ({ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings]), which keep
the common-thread order: for each thread and barrier, the entries about it, those it emitted and
those that name it, stay in log order. They give a run's log again when the program's runs are
closed under them, as those of a program over requests whose operations log at most one access are
under a binding whose bad joins are undefined behaviour.
Not every log has one consistent in order. A failed join
({ref "graphs-and-models-program-order-across-threads"}[Program order across threads]) is a fault;
when two threads fail to join one thread for the same reason, the graph need not order either
failure before the other, since no edge joins them, while every common-thread re-ordering keeps both
in their log order, since both are about the joined thread. So a read before the first may read a
write logged after the second, and no such re-ordering is consistent in order
(`FVM.Tests.Memory.Binding.Whole`, `not_prefixReachable`).

The library proves a re-ordering exists, under a truncation-exact model that reads only events and
whose threads are the pool's, for a log whose entries with an event in the graph are in the graph's
program order, in their log order, wherever they are about a common thread, and whose entries with
no event are about their own thread only ({name}`FVM.Memory.Binding.Binding.prefixReachable_whole`).
The proof moves last an entry that no later entry depends on and whose event has no successor in
program order and reads-from; without it, the graph is the graph with that event dropped, which
truncation-exactness keeps consistent, and the rest re-orders by induction.

Program order alone is too little for the pool's runs. A detach and an unordered spawn name a
thread, so every common-thread re-ordering keeps them in log order with that thread's events, while
they have no program-order edge to them, since they synchronise nothing. A thread reads a variable,
then starts an agent with an unordered spawn, then faults if it read the value the agent writes. No
run makes that read, since the agent does not exist yet; but in the graph where the read takes the
agent's write no program-order edge leaves the spawn, so without its causal axiom even sequential
consistency would accept it, and the whole-run judgement would report a fault the judgement in
order does not ({ref "graphs-and-models-the-causal-order"}[The causal order]).

The proof therefore follows a larger order and keeps a smaller one. It follows program order,
reads-from and the graph's causal edges, which put the agent's spawn before its write; a
truncation-exact model keeps these three acyclic on its consistent graphs
({name}`FVM.Concurrency.SplitModel.TruncExact.porfc_acyclic`). It keeps, instead of the
common-thread order, each facet's ({ref "pool-layer-common-thread-re-orderings"}[Common-thread
re-orderings]): a detach of a thread by another one is about that thread's claim only, so it may
move past the thread's own events, which no edge orders with it. In a run with no barrier or
rendezvous event that ends at its first fault, which has at most one failed join, two entries about
a common facet are then joined along the three orders, but in one case.

That case is a failed join of a detached thread, beside an event of the joined thread. The failed
join is about the thread's own facet, as every join of it is, since a join reads whether the thread
has ended; yet no causal edge can run from the thread's events to it, since its label does not say
whether the failed request waited for that end. Under truncation such a failed join is the
run's last entry, and its event has no successor along the three orders, so the proof adds an
edge from every event to it, which closes no cycle.

A failed join while another join of its thread waits has no event and is about every thread, since
it reads every thread's wait. It is a fault, so it ends such a run, and the re-ordering keeps it
last; having no event, it leaves the graph unchanged
({name}`FVM.Memory.Binding.Binding.prefixReachable_whole_dep_last`). So under truncation the two
judgements agree for every program started with one thread that requests no barrier and no
rendezvous, detaches and unordered spawns included, whose runs with undefined behaviour are closed
under re-orderings that keep each facet's order, under a truncation-exact model that reads only
events, with the model's threads the pool's
({name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_of`). A program over requests whose
operations log at most one access, on a guessing memory with no state, under a binding whose bad
joins are undefined behaviour, meets the conditions on the program, and its graphs have no causal
edge ({name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff`). A bad join of another kind ends
the run, and a re-ordering could move it before events that no run logs after it.

A step that logs several accesses emits them together, so the re-ordering must move whole steps,
keeping each facet's order of the steps that touch it. It exists when the steps are acyclic along
the three orders; the edges into the failed join add no cycle of steps, since a failed join of
another thread is alone in its move, the one in which the joining thread wakes
({name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_blocks_of`). For a program over requests,
whose graphs have no causal edge, acyclicity along program order and reads-from is enough
({name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_blocks`). Steps that make their reads
before their writes are acyclic in a graph with no cycle of the three orders, a label at which a
causal edge may start counted as a write and one at which it may end as a read
({name}`FVM.Memory.Binding.Binding.blockAcyclicC_of_readsFirst`); with at most one update group
between them, acyclicity up to those groups is enough
({name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_grpReadsFirst`). Steps that write and then
read, the shape of store buffering, need not be acyclic, and a run of such steps may have no such
re-ordering (`FVM.Tests.Memory.Binding.Bridge`, `msSB`).

*Runs with barriers.* With barrier or rendezvous events, the re-ordering must keep an order that the
graph does not give. The proof builds the re-ordering along program order and reads-from, so that
each event comes after those it depends on. A common-thread re-ordering also keeps the log order of
the entries about one barrier, and the graph leaves some of those pairs unordered: no edge joins two
arrivals at one phase, nor a leave of a phase and another thread's arrival at the next. So the
library asks of a run that the graph's orders and these log pairs close no cycle together. It keeps
them in the _kept log order_ and, for runs that create their barriers, a second order, the _order
across a creation_, and proves the acyclicity of both from conditions on the log, not all of which
the pool's runs are proved to meet: for programs with barriers or rendezvous, the two judgements
are not proved to agree.

Three forms of the re-ordering theorem say this, each defined in what follows: the _kept-log form_
keeps the kept log order, the _form along facets_, whose re-ordering keeps only each facet's order,
follows the causal edges too and so keeps fewer pairs of the log, and a form for runs that create
their barriers keeps the order across a creation as well. With the results for runs without
barriers, they are the library's _bridge_ from whole runs to runs in order. For the pool's runs,
{name}`FVM.Memory.Binding.Binding.stopMoves_prefixReachable_bar` joins the first and the third, and
its form along facets, {name}`FVM.Memory.Binding.Binding.stopMoves_prefixReachable_barF`, the second
and the third. Take a run from the initial configuration or a start like it, one that agrees with
the empty run log and whose pool objects are sound ({name}`FVM.Concurrency.Cfg.ObjsOk`), that ends
at its first fault, in which no thread tries to join a barrier or a rendezvous and, before the
fault, none quits a rendezvous, makes a test that finds its phase open or frees a barrier (*Fresh
creations*, further on). It has a re-ordering consistent in order when its log is consistent as a
whole under a truncation-exact model that reads only events, with the model's threads the pool's,
the orders close no cycle, its moves none along them, and no move follows the faulting one there. A
test that finds its phase completed is the leave of that phase: the run may make one, and the
conditions on the orders treat it as a leave.

*Terms recalled.* This part of the section uses these terms of the pool and the graph:

- a thread's facets are its own entry and the claim to join or detach it; keeping each facet's
  order, rather than each thread's, lets a detach of a thread by another one move past the thread's
  own events ({ref "pool-layer-common-thread-re-orderings"}[Common-thread re-orderings]);
- a barrier or a rendezvous takes its id as a spawned thread does, its creator's next child's, and a
  request names it by that id; a barrier counts its members' arrivals in phases, and an arrival that
  waits keeps its thread until the phase completes, when the thread leaves it, an event of its own,
  while one that does not wait lets it go on at once, with no leave; a thread may also test whether
  a phase has completed, never waiting, and free a barrier, after which every later arrival, drop,
  test or free of it faults ({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]);
- the graph's barrier edges run from every synchronising arrival at a phase to every leave of it,
  and from every synchronising drop to the leaves of the first phase it counts in
  ({ref "graphs-and-models-program-order-across-threads"}[Program order across threads]);
- an arrival that _synchronises with nothing_ only counts toward its phase, passing on nothing its
  thread wrote, as for a language whose arrivals leave the ordering to fences: no barrier edge, only
  a causal edge to every leave of its phase ({ref "graphs-and-models-the-causal-order"}[The causal
  order]). Whether a barrier arrival waits is a separate option, while a rendezvous's always does;
  the conditions further on put a leave only right after a synchronising arrival, so under them a
  synchronising arrival waits and one that synchronises with nothing does not;
- an arrival may name its phase's count, the number of arrivals that completes it
  ({ref "pool-layer-the-barrier-object"}[The barrier object]); two arrivals at one phase commute in
  the pool, either order giving the same events and ending alike, when they name one count, but one
  naming `1` at a barrier of two members completes the phase alone if it comes first
  ({ref "pool-layer-barrier-operations-that-commute"}[Barrier operations that commute]);
- a rendezvous holds meetings, each formed by the arrivals with one key and one member list and
  numbered along the run, and a thread goes from a rendezvous for good by quitting it
  ({ref "pool-layer-the-rendezvous-object"}[The rendezvous object]).

*Meetings count as phases.* The graph labels a meeting's arrival and leave as an arrival at and a
leave of a phase, the rendezvous in the place of the barrier and meeting `n` as phase `n`
({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]). Since no
barrier shares a rendezvous's id, a barrier event here may be a rendezvous's and a phase a meeting,
and each condition on barriers is asked of rendezvous too. A quit has no event, since it names no
meeting and orders nothing, yet it is about its rendezvous. The forms ask an entry with no event to
be about its own thread or a fresh creation, defined further on; a quit of a rendezvous created
earlier is neither, so the forms for the pool's runs ask that no thread quit a rendezvous before
the fault.

*The kept log order.* The graph may also leave unordered a pair with a detach, a failed join or
failed detach, or an unordered spawn. The _kept log order_
({name}`FVM.Memory.Binding.Binding.KeptLog`) is the log order of the pairs about a common thread or
barrier that the graph may leave unordered: two barrier events, or a pair with one of those entries.
The kept-log form follows it with program order and reads-from, and so covers detaches, unordered
spawns and arrivals that synchronise with nothing.

Along facets fewer pairs need keeping. A kept pair with a detach, a failed join or failed detach, or
an unordered spawn is then a causal edge, or about no common facet, or an edge into the run's last
entry, a failed join or failed detach, which the proof orders after every event as for runs without
barriers. So the form along facets keeps the _barrier pairs_ alone
({name}`FVM.Memory.Binding.Binding.KeptBar`), the kept pairs of two barrier events.

*Example: a leave logged late.* This log is consistent as a whole under SC, and its kept log order
closes a cycle that the graph does not have. The main thread creates a barrier of two members and
spawns `t1` and `t2`, which both arrive at phase `0`; the log then goes on from left to right, one
row per thread:

```
t1   arrive 0                                       leave 0 → write x := 1
t2   arrive 0 → leave 0 → read x = 1 → arrive 1

cycle:  t2 arrive 1 ─kept→ t1 leave 0 ─po→ t1 write x := 1 ─rf→ t2 read x = 1 ─po→ t2 arrive 1
```

Notice that every step of the cycle but the first is an edge of the graph, and that the graph itself
is consistent: SC accepts it, with `t1`'s write placed before `t2`'s read. The first step is a kept
pair, a leave of phase `0` and another thread's arrival at phase `1`, which no edge joins. The log
put the arrival first, and every common-thread re-ordering keeps it first, so in each of them `t2`
reads a write that comes later. The pool may log a leave that late, since a thread may leave a phase
after another has arrived at the next. Logged with `t1`'s leave before `t2`'s arrival at phase `1`,
the same moves close no cycle.

*When the kept log order has no cycle.* On a log whose graph is well formed with no cycle of program
order and reads-from, the kept log order closes none under four conditions
({name}`FVM.Memory.Binding.Binding.acyclic_keptLog`), each with the reason it is asked and, where
the tests have one, a log that breaks it and closes a cycle:

- The barrier events _follow the phases_ ({name}`FVM.Concurrency.Graph.BarChain`), in three parts:
  - No member drops out and no arrival synchronises with nothing. A drop, and such an arrival that
    does not wait, let the thread go on with no leave, so a kept step into it from an earlier
    arrival at its phase reaches nothing the thread does next; and such an arrival precedes no leave
    by a barrier edge. A thread reads `x` as `1` and arrives, another drops out and writes `x := 1`:
    the kept step from the arrival to the drop closes a cycle with the graph's edges.
  - In each thread's order, a leave comes right after the thread's arrival at the phase, and an
    arrival right before its leave unless it ends a thread that no event joins, so whatever follows
    an arrival follows its leave. A test that finds its phase completed is a leave here too, so it
    must come right after its thread's arrival at that phase: an observer's test, or a second test
    of one phase, breaks this part. Without such tests, the pool's moves give it when every arrival
    waits and no thread waits for a phase by a request that does not arrive
    ({ref "pool-layer-barriers-in-the-pool"}[Barriers in the pool]), since a waiting thread's next
    move is its leave and a join waits for its thread to end; it is not proved of the runs.
  - A thread arrives at a phase after the first only once it has left the one before, so that the
    earlier phase's arrivals precede it: one with no part in phase `0` that arrives at phase `1` and
    writes what a thread of phase `0` read before arriving there closes a cycle.
- No barrier or rendezvous has a thread's id, and only barrier events name one
  ({name}`FVM.Memory.Binding.BarApart`), besides a failed join while another join of its thread
  waits, which is about every object, so that a kept pair between two threads is one of events of
  one barrier. The pool's runs meet this when no thread tries to join a barrier or a rendezvous:
  such a join fails, and its failure is about the barrier, though the graph orders it with no
  arrival.
- The barrier events are logged in _phase order_ ({name}`FVM.Memory.Binding.PhaseSorted`): at each
  barrier, a phase's arrivals, then its leaves, then the next phase's arrivals. A kept step that
  goes back in phases, as in the example, follows no barrier edge.
- No entry with an event is a detach, a failed join or failed detach, or an unordered spawn
  ({name}`FVM.Concurrency.PoolEv.logKept`), so only pairs of barrier events are kept: a thread that
  reads `x`, then starts with an unordered spawn a thread that writes it, closes a cycle through the
  kept step from the spawn to the write. The causal axiom rejects that graph, so the form along
  facets needs no such condition.

Under them, program order _absorbs_ each kept step between two threads: through the barrier edges,
it runs from the step's start to its end, or reaches whatever follows the step's end from the step's
start, or the step's end from whatever precedes its start. Phase order leaves four kinds of step:

- an arrival before a leave of its phase precedes it by a barrier edge;
- an arrival before an event of a later phase precedes it too, since that event's thread left the
  arrival's phase first;
- two arrivals at one phase lead to the same leaves, so whatever follows the later follows the
  earlier;
- a leave before another leave, or before an arrival at a later phase, is entered only from its
  thread's arrival at the phase and the events before it, and from the phase's other arrivals, all
  of which precede the later event too.

So a cycle through kept steps gives one of program order and reads-from. Along facets the fourth
condition goes, and the barrier pairs close no cycle with the three orders under the other three
({name}`FVM.Memory.Binding.Binding.acyclic_keptBar`): the one causal edge that may enter a leave
from outside its phase comes from an unordered spawn of the leaving thread, and it reaches that
thread's arrival at the phase too, which precedes every leave of it.

*Arrivals that synchronise with nothing.* The first condition excludes them, so the bridge covers a
run with one only when the language proves the acyclicity itself. Kept after another arrival at its
phase, such an arrival is not absorbed even along facets: the earlier arrival reaches the phase's
leaves, where the later one's causal edge leads, but not the later one's next event, since its
thread goes on without waiting. In the test, that thread then writes what the earlier arrival's
thread read, and the cycle closes as the drop's did.

Without these pairs ({name}`FVM.Memory.Binding.Binding.KeptBarU`), the barrier pairs close no cycle
with the three orders under the other conditions
({name}`FVM.Memory.Binding.Binding.acyclic_keptBarU`, with
{name}`FVM.Concurrency.Graph.BarChainUnsync`), when such an arrival at a phase after the first
follows its thread's leave of the phase before; otherwise the arrival that completed the phase
before precedes it in every run and in no edge of the graph. A producer that signals every phase
without waiting fails that condition. No bridge leaves the pairs out, though: its re-ordering would
swap two arrivals that need not commute unless they name one count, and the graph's labels drop the
count, so it would need the log to say that each such arrival names its phase's count.

*Fresh creations.* The kept-log form still asks, as for runs without barriers, that every entry with
no event be about its own thread, so it misses every run from the initial configuration that uses an
object: a barrier's or a rendezvous's creation has no event and is about its creator and its object.
Three other entries have no event and are about an object that already exists: a rendezvous quit
(*Meetings count as phases*), a test that finds its phase open, that is, selects no completed phase,
whatever its answer, and a barrier's free. Such an entry is in general neither about its own thread
only nor a fresh creation, so the forms for the pool's runs ask that the run make none before its
fault ({name}`FVM.Memory.Binding.NoQuit`, {name}`FVM.Memory.Binding.NoOpenTest`,
{name}`FVM.Memory.Binding.NoFree`; the last two are provisional,
{ref "bindings-limits"}[Limits]). A test that finds its phase completed has an event, the leave of
that phase, and needs no such condition. Without these three, creations are the only entries before
a fault with no event about another thread
({name}`FVM.Memory.Binding.Binding.stepCase_unlab_foreign`).

The form for such runs asks instead that each such entry be a _fresh creation_
({name}`FVM.Memory.Binding.Binding.FreshUnlab`): alone in its _move_, the pool's atomic action on
one thread, and about an id under which no thread moves and that no earlier entry names, nor any
later one with no event. The re-ordering can then place it by its creator's entries and its object's
alone. The pool gives an object its creator's next child's id, which no thread or object of the
configuration has, and counts it as a child, so no later spawn takes it. So in a run that ends at
its first fault, from such a start, every creation before the fault is fresh when no thread tries to
join a barrier or a rendezvous and, before the fault, none quits a rendezvous, makes a test that
finds its phase open or frees a barrier ({name}`FVM.Memory.Binding.Binding.stopMoves_freshUnlab`).

*The order across a creation.* A creation kept in place keeps its creator's earlier entries before
its object's later ones, which the graph need not order: a thread may name a barrier by its id with
no path of program order and reads-from from the creation. In the test, a thread spawned before the
creation names the barrier, arrives at it and writes what its creator read before creating it: kept
after that read, its arrival closes a cycle. So the re-ordering also keeps the _order across a
creation_ ({name}`FVM.Memory.Binding.Binding.UnlabLog`): the log order of two entries with an event,
when an entry with no event between them is about a thread or barrier of each. It adds no cycle to
the other orders when each of its steps is a path of them, as when the creator spawns the object's
users after creating it.

*A rendezvous serving several groups.* Such a rendezvous numbers the groups' meetings in one
sequence, so each member skips the numbers of the other groups' meetings, and its events need not
follow the phases. For such a run the kept log order's acyclicity is a hypothesis the language
proves itself; the library does not give it.

## How DRF-SC is proved
%%%
tag := "bindings-how-drf-sc-is-proved"
%%%

*One graph.* RC11's graph-level theorem ({name}`FVM.Memory.Binding.sc_of_rc11A`, whose case with no
race of either kind is {name}`FVM.Memory.Binding.sc_of_rc11_raceFreeA` in the table of
{ref "bindings-drf-sc"}[DRF-SC]) is the argument of the
five laws ({ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure]), with
happens-before as the measure, the SC events as `sync` and RC11's partial SC order as `so`. What is
RC11's own is why the laws hold in a graph with SC modes in which nothing races: reads-from is
happens-before ({name}`FVM.Memory.Binding.rf_sub_hbA`), since a pair that does not synchronise would
race; every other edge of communication is happens-before or lies between two SC events, where the
partial SC order covers it; happens-before between two SC events is a path of that order; and RC11
forbids cycles of both orders.

*From a graph to the program.* This is the prefix route of
{ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure], proved once for any model
and race measure that meet its thirteen laws ({name}`FVM.Memory.Binding.PrefixLaws`, listed in
{ref "bindings-memorybindingdrfprefix"}[the Reference]), which give the route's property of the
model ({name}`FVM.Memory.Binding.PrefixLaws.prefixWitness`). Among them, the laws ask of the model
that it accept the closed prefixes of its graphs and forbid cycles of program order and reads-from;
of the measure, that it order two events of a closed prefix as the whole graph does; and of both,
that a graph of the model be SC when its only races are between two last events, neither of them
_movable_: an access the route may move, of a kind the laws name. RC11 under a rule of C11's shape
meets them among the graphs whose synchronising accesses are SC, with the accesses that are not
atomic as the movable ones ({name}`FVM.Memory.Binding.RaceRule.C11.prefixLaws`), and its theorems
are the route's instance; the tests check that SC meets them too.

The route goes through a minimal racy closed prefix: drop events with no successor in program order
and reads-from while a race survives ({name}`FVM.Memory.Binding.exists_minRacyA` for RC11). Its
proper closed prefixes are race-free, hence SC, and every race involves each of its last events.
When one of them is a movable access, appending it again at the end of its thread, last in coherence
if it writes and, if it reads, reading from the coherence-last write to its location, gives an SC
graph with the same race; when none is movable, the prefix itself is SC
({name}`FVM.Memory.Binding.PrefixLaws.witness`, for RC11
{name}`FVM.Memory.Binding.MinRacyA.witness`). The program has that SC graph, as a closed prefix of
its graph whose moved read may return another value, which contradicts the hypothesis. The route
needs graphs with no cycle of program order and reads-from, one of its laws: to find a last event at
all and, when there is only one, to place every other event before it in program order and
reads-from.

*TSO.* TSO ({ref "graph-models-tso-total-store-order"}[TSO, total store order] in Weak memory
models) forbids those cycles on graphs with acyclic program order, so the route serves it, under
RVWMO's measure ({name}`FVM.Memory.Binding.Tso.prefixLaws`). The movable accesses are those that do
not acquire, since synchronisation ends at an acquiring access. The graphs are those whose acquiring
accesses are SC and whose SC reads acquire and SC writes release
({name}`FVM.Concurrency.Graph.TsoModes`): two accesses that are not movable then act together, and
reads-from between two SC accesses synchronises. Graph-level DRF-SC is RVWMO's, since every graph
TSO accepts RVWMO accepts. With the route's race witness, a program whose movable last reads are
receptive and whose SC executions are race-free has only SC executions under TSO
({name}`FVM.Memory.Binding.Tso.drf_sc`), as the tests show on load buffering through control
dependencies its modes do not cite, the program for which RVWMO has no race witness.

*Under the race rule* the witness is the execution itself with its coherence order re-chosen
({name}`FVM.Concurrency.Graph.RaceValOk.scOn_setCo_lock`). Along an order that extends
happens-before and the partial SC order, each racing read is given, in a revaluation, the last write
before it as its source. SC accepts that revaluation but for the causal axiom, so it accepts the
witness under the rule but for the axiom, which the witness keeps, as the execution does. The
witness has the execution's races, since happens-before reads no coherence; the hypothesis makes it
race-free, and with no race the rule is the model. Of the model, the witness and the graph-level
step with locks need coherence and no read from itself, not the absence of cycles of program order
and reads-from, so the theorem holds over coherence-only too
({name}`FVM.Memory.Binding.drf_sc_ruleA_coh`).

*Why the hypothesis asks the causal axiom of the execution.* The revaluation may break the axiom:
after an unordered spawn, SC's order may force a racing read before the spawn to read the spawned
thread's write, which closes a cycle through the causal edge, and then no revaluation of the racing
reads is SC with the axiom. In the execution under the rule that read takes no write, and the
execution keeps the axiom. So the hypothesis ({name}`FVM.Memory.Binding.ScRuleGateFreeA`) asks the
axiom of the execution and only SC's other axioms of its revaluation; for a program with no causal
edge and no gate read, it is the hypothesis over SC executions.

*Why it asks that the model accept the execution.* The hypothesis also asks that the rule's model
accept the execution with some coherence order; the witness meets it with its original coherence
order, which gives back the execution the model accepts. SC but for the causal axiom explains
executions the model rejects: an agent that writes plainly only after an SC read that the model's
partial SC order forbids gives a racy one, though the program is race-free, so without the premise
the hypothesis would fail on it. With the premise it holds of every program the model makes
race-free ({name}`FVM.Memory.Binding.ScRuleGateFreeA.of_model`): what DRF-SC adds is that only the
executions SC also explains need checking.

*Locks.* Happens-before orders every two accesses to a lock word, one a write and neither a gate
read, as an ordered location asks ({name}`FVM.Concurrency.Graph.OrdFree`), because each successful
take reads the release that freed the lock and synchronises with it, and each release follows its
take in program order. The conclusion is SC, with its causal axiom, on the events other than gate
reads ({name}`FVM.Concurrency.Graph.ScOn`).

Two theorems with near names carry locks to programs. With no gate read,
{name}`FVM.Memory.Binding.drf_sc_lockProg` (the table of {ref "bindings-drf-sc"}[DRF-SC]) follows
the route through a first race, counting as a race also two accesses to an ordered location, one a
write, that happens-before does not order. With gate reads,
{name}`FVM.Memory.Binding.drf_sc_lock_prog` takes the race freedom and the order of an RC11
execution as hypotheses, rather than deriving them from the SC executions, and gives, for a program
whose executions stay executions once their gate reads are removed, an SC execution of the program
with the same other events. Under the race rule, {name}`FVM.Memory.Binding.drf_sc_ruleA` covers gate
reads with its hypothesis over the program's executions that are SC but at their gate reads.

*Every source joint.* Two lemmas reduce DRF-SC with every source joint to coherence-only's
({name}`FVM.Memory.Binding.sc_of_coh_raceFreeA`). First, with SC modes, the rule puts every update
that reads no write and does not race first in coherence
({name}`FVM.Concurrency.Graph.UpdNoneOk.not_co`): happens-before orders it with its predecessor in
neither direction, so the predecessor is a write it may see and, the update not racing, the two act
together and are SC; reading the predecessor would then synchronise, which the rule forbids.

Second, once every update that reads no write is first in coherence, its from-reads are coherence
edges, so the graph is consistent under coherence-only itself
({name}`FVM.Memory.Binding.Coh.cons_of_catJ_any`).

## Block liveness
%%%
tag := "bindings-block-liveness"
%%%

A language whose blocks are allocated, ended and reused must report a block reused while another
holds its addresses. A step that reads memory only through requests cannot see which blocks are
alive, so the library judges reuse on the graph of the binding's log, beside the model's judgement:
the language logs each block's liveness as ordinary accesses, of a lifetime byte and an end byte,
and marks each allocation by an event ({name}`FVM.Memory.Binding.LiveView`). The graph must then
have an order of these events, as an interleaving of the run would, along which no block becomes
alive while another alive block overlaps it. The order follows happens-before, and coherence and
from-reads between accesses of the liveness bytes, everywhere, and program order and reads-from
wherever they form no cycle
({name}`FVM.Concurrency.Graph.AddrOk`). A runtime that reuses storage under its own protocol, an
allocator, names the blocks it manages and judges their reuse itself
({name}`FVM.Memory.Binding.ReuseRule`).

The order is not monotone in the log, since removing an end can break it, so it is checked on the
graph of every prefix of a run ({name}`FVM.Memory.Binding.Binding.addrOk`). That judgement survives
prefixes by definition, so truncation and arbitrary continuation still report the same undefined
behaviour when a binding's judgement in order is combined with it.

## Byte bindings
%%%
tag := "bindings-byte-bindings"
%%%

A language whose memory is an array of bytes per block reads and writes it byte by byte, so its
binding judges an access as one event per byte, at a byte location, with that byte's value
({name}`FVM.Memory.Binding.ILab.expand`). A byte's mode keeps what the per-byte models would
otherwise lose: the access's mode, its group (the access the byte belongs to), its whole location
and the byte's index ({name}`FVM.Memory.Binding.ByteMode`). Two byte modes are apart when their
access modes are or their extents differ, so two atomic accesses of different extents race unless
happens-before orders them. Every other classifier of a byte is its access mode's, how its fences
order included, but for those of dependencies and split read-modify-writes, which name accesses by
their position in the thread, not bytes.

The library's byte binding is generic in the access modes, the blocks and the bytes. Its requests
read, write or update one access, or fence ({name}`FVM.Memory.Binding.BReq`), and none fails. Its
guessing memory has no state, and gives every byte of an untorn request the request's one coherence
key ({name}`FVM.Memory.Binding.OneKey`), so that two untorn requests are ordered alike at every byte
they share. Which requests are untorn is the language's, by its classifier of modes
({name}`FVM.Concurrency.ModeClass.untorn`, by default the atomic ones), the one its tearing rules
read: where a language makes its aligned plain accesses untorn, such a plain write is ordered alike
at its bytes too, without which a read of the bytes latest in coherence could tear.

The byte binding's models are indexed by a base (SC, or RC11 or coherence-only over a release
sequence), an update atomicity and a tearing rule, the ways a model may read updates and reads over
several locations ({ref "graph-models-accesses-wider-than-a-location"}[Accesses wider than a
location]), and what a race does is nothing beyond the model, or the race rule, whose racing read
reads the initial byte, alone or with a condition on the whole run beside it
({name}`FVM.Memory.Binding.byteBind`).

An index is _fit_ ({name}`FVM.Memory.Binding.BIx.Ok`) when its release sequence and its reading of
joint sources behave at a new last event as the models' extension theorems need, by which a
consistent graph stays consistent when such an event is appended
({ref "graph-models-what-a-binding-needs-of-the-models"}[What a binding needs of the models] in Weak
memory models), and its tearing rule is not no tearing among untorn sources. For an index that is
fit, the binding is lawful on whole runs, under each reading of a race, coherence-only included
({name}`FVM.Memory.Binding.byteBind_lawfulW`), with a condition beside the rule when one-thread
graphs meet it, as the paragraph after next says; with SC or RC11 as the base, not under the race
rule, it is lawful in order ({name}`FVM.Memory.Binding.byteBind_lawful`). No tearing among untorn
sources, under which the bytes an untorn read takes from untorn writes come from one write access,
is not fit: after two untorn writes of different extents that both happen before an untorn read
spanning them, the decoder has no answer. Race freedom from the pool logic and DRF-SC carry over to
bytes when the atomic accesses to each byte belong to accesses of one extent
({name}`FVM.Memory.Binding.race_free_bytes`, {name}`FVM.Memory.Binding.drf_sc_bytesA`).

*No tearing in coherence.* A tearing rule may also be _no tearing in coherence_: of two bytes of one
untorn read, the first is not read from a write that a write of the second byte's source access
follows in coherence at the first byte
({ref "graphs-and-models-accesses-wider-than-a-location"}[Accesses wider than a location] in Graphs
and models). It keeps an untorn read from mixing an earlier write, of any mode or the initial one,
with a later one. Fitness
allows it, and reading each byte from its coherence-latest write meets it, even after two atomic
writes of different extents ({name}`FVM.Memory.Binding.byteNTC_okW`).

*A condition beside the rule.* The race rule may also take a condition on the whole run
({name}`FVM.Concurrency.SplitModel.withFin`). Whether an access races can depend on a later write,
so a condition that reads races belongs there rather than in the model, which stays
truncation-exact. For a fit index the binding stays lawful on whole runs when every well-formed
one-thread graph the model accepts meets the condition ({name}`FVM.Memory.Binding.BRace.Ok`), since
on one thread nothing races and the rule is the model.

The rule for updates that read no write ({ref "bindings-drf-sc"}[DRF-SC]) can be such a condition:
on one thread it asks nothing in the well-formed graphs that SC, RC11 and coherence-only accept
({name}`FVM.Concurrency.Graph.UpdNoneOk.of_oneThread`).

## Request bindings
%%%
tag := "bindings-request-bindings"
%%%

A language that judges accesses at their whole locations
({ref "bindings-what-a-language-supplies"}[What a language supplies]) would otherwise write its
binding and its decoder itself, and prove the binding lawful
({ref "bindings-what-a-binding-is"}[What a binding is]). The _request binding_ does these once,
generic in locations, values, modes and the model ({name}`FVM.Memory.Binding.Request.binding`). The
model's fitness, defined in this section, stays the language's to prove.

Its requests read, write, update or fence. An update reads a value `a` and takes a function `f` from
values to optional values: it is one access that writes `f a` when that is a value, and is labelled
a read otherwise, so a compare-and-swap that fails is labelled a read. A fence may carry a
bookkeeping write, logged after it in the same step, at a location the language reserves for it, so
that the coherence order of these writes orders the fences that make one. The binding does not stop
a program from naming that location; the language exempts these writes in its race rule
({ref "bindings-what-a-race-does"}[What a race does]).

An update's mode may depend on the value it reads. Some operations synchronise only when they see a
given value: a wait for a flag acquires when it reads the flag set and is a relaxed read otherwise,
and a compare-and-swap may take one mode when it succeeds and another when it fails. A mode fixed
before the read would make every attempt of such a wait acquire, which orders more than the
operation does. So an update takes a test on the value read and two modes: its label, an update or a
read alone, carries the first mode when the value passes the test and the second otherwise. The byte
binding's update is the case of the test that passes exactly the values its function writes for
({name}`FVM.Memory.Binding.BReq`), a simpler form it keeps, since a test there would change every
byte language's updates.

The guessing memory has no state: a read or an update returns the value its choice gives and names
the key of the write it reads from, and a write takes its chosen key. The sequential memory is
registers. Beside the model, the language gives a test of the modes and locations it admits, the
initial values, the error of a request it does not admit, and settings. Two have no default: its
race rule, and its _observable labels_, the label that each event a thread emits of its own, rather
than the memory or the pool, takes in the graph, if any
({ref "pool-graph-reading-the-graph-off-the-keys"}[Reading the graph off the keys]). The others are
every binding's, with its defaults ({ref "bindings-what-a-binding-is"}[What a binding is]): the
error kinds, the kinds of the pool's faults, the post-UB rule and the flag map.

*Admitted labels.* One-thread agreement asks that on one thread the runs the model accepts be the
registers' runs, every read and update seeing the latest write
({ref "graphs-and-models-one-thread-sees-the-latest-write"}[One thread sees the latest write] in
Graphs and models). Some models leave one thread nondeterministic: a read through a second proxy, a
second path to memory such as a read-only cache
({ref "graphs-and-models-scopes-places-and-proxies"}[Scopes, places and proxies]), may see an older
write of its own thread until a fence orders the two paths. No deterministic sequential memory
agrees with such a model, so the model is not fit on whole runs, whose one-thread clause ranges over
every one-thread graph. The binding therefore takes the language's test, and both of its memories
end a request the test rejects in the language's error, of the kind its settings give it: undefined
behaviour by default. A test that admits no access through the second proxy then makes such a model
usable.

An update passes the test when both of its modes do, whatever it reads. Its admissibility cannot
wait for the value that picks its mode: the guessing memory may choose any value, and the model
judges no choice behind a request that fails, so a request that fails must fail for every choice
({ref "bindings-what-a-binding-is"}[What a binding is]), which a test of the value read would break.

No log then holds a label the test rejects, so the model need only be _fit for the labels the
language admits_ ({name}`FVM.Concurrency.SplitModel.FitWOn`): fit on whole runs
({ref "graphs-and-models-how-the-parts-fit"}[How the parts fit] in Graphs and models), its four
clauses asked of admitted graphs and labels only. Each clause serves the binding's lawfulness:

- the whole-run part of consistency adds nothing to the part asked of every prefix,
  {name FVM.Concurrency.SplitModel.pre}`pre`, so that what the other clauses say of `pre` holds of
  consistency. The library's models with load buffering, such as coherence-only, meet it, with all
  their axioms in `pre`: what keeps them from being truncation-exact is that `pre` accepts a cycle
  of program order and reads-from;
- that part accepts the graph with no event, where every log starts;
- it survives extension by a sink ({ref "graphs-and-models-extension-by-a-sink"}[Extension by a
  sink]): a graph it accepts stays accepted when a thread that nothing joins appends a sink, an
  event that no edge leaves: a read or an update of the last write at its location, a write placed
  last in its coherence order, a fence or an observable event. So every admitted request has a
  choice that keeps the log consistent, and the decoder is never empty;
- on one thread every read and update sees the latest write, updates included since the binding has
  them. With the extension, this makes one thread's runs the registers' runs.

A model fit on whole runs whose one-thread updates see the latest write is fit for every test. For
every model fit for the labels a language admits, the binding is lawful on whole runs
({name}`FVM.Memory.Binding.Request.binding_lawfulW`), so it takes models with load buffering; its
type of locations must be nonempty, since the extension clause names a location even for a fence.
For a truncation-exact model, SC among them, it is lawful in order too
({name}`FVM.Memory.Binding.Request.binding_lawful`), since on one thread the two judgements then
agree. Decoder completeness covers the access lists the binding's memory can log
({name FVM.Memory.Binding.Binding.adm}`adm`), here the canonical ones: a read names no key of its
own, a write and an update name one.

*Under the race rule.* The settings' race rule decides which accesses race and the error a race ends
the run in, but the binding leaves the model as it is, so a racing read gets the model's value
whatever the rule's {name FVM.Memory.Binding.RaceRule.read}`read` says
({ref "bindings-what-a-race-does"}[What a race does]). A language whose racing reads take a value of
their own binds the model under the race rule instead
({name}`FVM.Memory.Binding.Request.bindingRule`). A racing read, measured with RC11's
happens-before, then names no source and carries a label the language allows, such as one that reads
a fixed value, poison for a language whose values have it. That rule replaces the settings' race
rule, so an exemption of bookkeeping writes does not carry over to it.

The model under the rule is in general not fit for the admitted labels. The rule checks all of it on
the whole run ({ref "bindings-the-race-rule"}[The race rule]), so its
{name FVM.Concurrency.SplitModel.pre}`pre` accepts every graph, a one-thread read that misses the
latest write included. The binding is still lawful on whole runs when the model itself is fit for
them and reads only events ({name}`FVM.Memory.Binding.Request.bindingRule_lawfulW`): on one thread
nothing races, so the rule judges as the model, and extension, which gives the decoder its choices,
asks nothing of a `pre` that accepts every graph.

# Reference
%%%
tag := "bindings-reference"
%%%

The library `Memory.Binding`, in the group of the {ref "memory-libraries"}[Memory libraries]:
modules `FVM.Libraries.Memory.Binding.*`, gathered by the umbrella `FVM.Libraries.Memory.Binding`;
`FVM.Libraries.Memory.Binding.DRF`, `FVM.Libraries.Memory.Binding.Bytes` and
`FVM.Libraries.Memory.Binding.Request` gather their folders.
Everything is in the namespace `FVM.Memory.Binding`, except the declarations that extend a type of
the Concurrency libraries or of the core and are called with dot notation, which keep that type's
namespace: {name}`FVM.Concurrency.Graph.RaceValOk`, {name}`FVM.Concurrency.PSpec.race_free` and the
like. What the request binding asks of a model ({name}`FVM.Concurrency.SplitModel.FitWOn`) is the
models' own, in `FVM.Libraries.Concurrency.Model.Extension.Fit`.
The library imports the core up to the memory layer, the five Concurrency libraries and Weak
memory models.

The modules, by subject, in the order of their sections below:

- *bindings and their runs*: `RaceRule`, `Basic`, `Pool`, `Check`, `Behave`, `Reorder`,
  `ArbMoves`, `Whole`, `RaceVal`, `UpdNone`;
- *from whole runs to runs in order*: `Bridge`, `GroupBridge`, `BarShape`, `RunPo`, `BarAcyclic`;
- *block liveness*: `Liveness`;
- *safety and the chain from the pool logic*: `Sim`, `Safe`, `Chain`, `Transfer`, `Judged`, `Post`;
- *where coherence-only and RC11 agree*: `CohFrag`, `PlainRaces`;
- *race freedom from the pool logic*: `LogicRace`, `LogicRaceSync`, `LogicRaceK`, `LogicRaceHold`,
  `LogicRaceAt`, `SyncHold`, `LogicRacePo`, `LogSteps`;
- *DRF-SC*, under `DRF`: `DRF.Basic`, `DRF.SCsubRC11`, `DRF.Graph`, `DRF.GraphJ`, `DRF.Prefix`,
  `DRF.Program`, `DRF.Binding`, `DRF.Rule`, `DRF.Lock`, `DRF.LockProg`, `DRF.LockRule`,
  `DRF.LockChain`, `DRF.LockRv`, `DRF.LockErase`, `DRF.FreeRead`, `DRF.Receptive`, `DRF.Laws`,
  `DRF.Lift`, `DRF.Rvwmo`, `DRF.Tso`, `DRF.Stamped`, `DRF.GraphAny`, `DRF.Check`, `DRF.Agreed`,
  `DRF.PoOrdered`, `DRF.PoOrderedLogs`; a new module of DRF-SC joins this list, with its section
  after the last of them;
- *byte bindings*, under `Bytes`: `Bytes.Lab`, `Bytes.Req`, `Bytes.Onto`, `Bytes.Extend`,
  `Bytes.OneThread`, `Bytes.Lawful`, `Bytes.Rule`, `Bytes.Race`;
- *request bindings*, under `Request`: `Request.Basic`, `Request.Lawful`.

The tests, under `FVM.Tests.Memory.Binding`, follow the library's modules, though not one for one:
they work on the toy language of the example, generic in its modes and model
(`FVM.Tests.Memory.Binding.ToyLang`), bound to SC (`Toy`), RC11 (`RC11`) and coherence-only
(`Coh`), and on graphs built by hand. The enumerations of
`CohRC11`, which check the graphs of a program on which the race rules over coherence-only and over
RC11 differ, are split into parts by the source of a racing update, so that each part builds in
well under a minute.

## `FVM.Libraries.Memory.Binding.RaceRule`
%%%
tag := "bindings-memorybindingracerule"
%%%

What a race does: race rules, races and racing reads under a rule, race errors, the model under a
rule, no races, C11's shape and the race rule, bookkeeping accesses, and the errors a model's raised
flags end a run in ({ref "bindings-what-a-race-does"}[What a race does]).

- Definitions: {name}`FVM.Memory.Binding.RaceRule`, {name}`FVM.Memory.Binding.RaceRead`,
  {name}`FVM.Memory.Binding.RaceRule.Symm`, {name}`FVM.Memory.Binding.RaceRule.none`,
  {name}`FVM.Memory.Binding.RaceRule.C11`, {name}`FVM.Memory.Binding.RaceRule.c11`,
  {name}`FVM.Memory.Binding.RaceRule.raceVal`, {name}`FVM.Memory.Binding.RaceRule.exempt`,
  {name}`FVM.Concurrency.Graph.MaySee`, {name}`FVM.Concurrency.Graph.RaceR`,
  {name}`FVM.Concurrency.Graph.RacyReadR`, {name}`FVM.Concurrency.Graph.RaceErr`,
  {name}`FVM.Concurrency.Graph.RevalAt`, {name}`FVM.Concurrency.SplitModel.underRule`,
  {name}`FVM.Concurrency.Cat.FlagErr`.
- Theorems: {name}`FVM.Memory.Binding.RaceRule.C11.symm` (a rule of C11's shape is symmetric when
  the mode type's apartness and the rule's error are).

Tests: `FVM.Tests.Memory.Binding.RaceRule`: the running example of What a race does under each rule,
anti-monotonicity in the order, thread numbers in a scoped rule, bookkeeping accesses, flags.

{docstring FVM.Memory.Binding.RaceRule}

## `FVM.Libraries.Memory.Binding.Basic`
%%%
tag := "bindings-memorybindingbasic"
%%%

Bindings, their judgement of a run through the graph of the run, in order, and their obligations
({ref "bindings-what-a-binding-is"}[What a binding is]).

- Definitions: {name}`FVM.Memory.Binding.Decode`, {name}`FVM.Memory.Binding.Binding`,
  {name}`FVM.Memory.Binding.Binding.ofRule`, {name}`FVM.Memory.Binding.Binding.graph`,
  {name}`FVM.Memory.Binding.Binding.Cons`, {name}`FVM.Memory.Binding.Binding.Pre`,
  {name}`FVM.Memory.Binding.Binding.runModel`, {name}`FVM.Memory.Binding.Binding.GReaches`,
  {name}`FVM.Memory.Binding.Binding.Lawful`.
- Theorems: {name}`FVM.Memory.Binding.Binding.corresponds`,
  {name}`FVM.Memory.Binding.Binding.rules_coincide`,
  {name}`FVM.Memory.Binding.Binding.safety_of_pre`.

Tests: `FVM.Tests.Memory.Binding.Basic`.

{docstring FVM.Memory.Binding.Binding}

{docstring FVM.Memory.Binding.Binding.Lawful}

## `FVM.Libraries.Memory.Binding.Pool`
%%%
tag := "bindings-memorybindingpool"
%%%

Programs over requests, run by the pool over a binding's guessing memory; the logs of their runs
are logs the guessing memory reaches, and a lawful decoder answers every request of a running thread
({ref "bindings-programs-over-requests"}[Programs over requests]).

- Definitions: {name}`FVM.Memory.Binding.Act`, {name}`FVM.Memory.Binding.RProg`,
  {name}`FVM.Memory.Binding.Binding.prog`, {name}`FVM.Memory.Binding.Binding.initCfg`.
- Theorems: {name}`FVM.Memory.Binding.Binding.prog_kind` and
  {name}`FVM.Memory.Binding.Binding.prog_poolKinds` (the pool program has the binding's kinds),
  {name}`FVM.Memory.Binding.Binding.reaches_of_reach`,
  {name}`FVM.Memory.Binding.Binding.answer_of_reach`,
  {name}`FVM.Memory.Binding.Binding.pre_append_group`.

Tests: `FVM.Tests.Memory.Binding.Pool`: a toy program run by the pool, its log computed; a bad
join, undefined behaviour under the default kinds and a defined end under kinds that make it a trap.

{docstring FVM.Memory.Binding.RProg}

## `FVM.Libraries.Memory.Binding.Check`
%%%
tag := "bindings-memorybindingcheck"
%%%

The consistency of the graph of a pool run, decided. The graph read off the keys a run's events
carry ({name}`FVM.Concurrency.poolGraph`, the graph a binding judges), for natural-number keys, is
the graph of three lists computed from the run: its threads, its reads-from pairs and its coherence
pairs. So the decision
procedure of graphs and models ({ref "graphs-and-models-fvmconcurrencymodelcheck"}[`Model.Check`])
decides whether a model accepts the graph of a run. For memories whose locations start at the value
`0`, {name}`FVM.Memory.Binding.initB` decides that every sourceless read returns it, and
{name}`FVM.Memory.Binding.sc_of_checks` reads the checks as SC with these initial values.

- Definitions: {name}`FVM.Memory.Binding.rfList`, {name}`FVM.Memory.Binding.coList`,
  {name}`FVM.Memory.Binding.initB`.
- Theorems: {name}`FVM.Memory.Binding.poolGraph_eq_mkG`,
  {name}`FVM.Memory.Binding.initVal_of_initB`, {name}`FVM.Memory.Binding.sc_of_checks`.

Tests: `FVM.Tests.Memory.Binding.Check`: a run of two threads whose events carry their labels and
keys: its pairs, its graph as the graph of its lists, and SC over memories that start at `0`
accepting it, decided. The toy language's tests decide the graphs of its runs through this module.

Two more checks read a graph from lists, or a log, for the hypotheses of the race rule and of the
pool logic's race freedom, so that a language's tests prove them on a litmus graph by evaluation:
whether a listed event is a racing read, with RC11's happens-before as rows
({name}`FVM.Memory.Binding.RaceVal.racyRead_of_check`,
{name}`FVM.Memory.Binding.RaceVal.not_racyRead_of_check`,
{name}`FVM.Memory.Binding.RaceVal.racyOk_of_check`), for a mode type of which no two modes are
apart ({name}`FVM.Concurrency.ModeClass.apart`, as by default), and whether every update of a graph
reads the last write before it in the log
({name}`FVM.Memory.Binding.LogicRace.rfLast_of_check`).

{docstring FVM.Memory.Binding.poolGraph_eq_mkG}

{docstring FVM.Memory.Binding.sc_of_checks}

## `FVM.Libraries.Memory.Binding.Behave`
%%%
tag := "bindings-memorybindingbehave"
%%%

What a program does under a binding, judged in order: runs, faults, races and raised flags; and the
race notions of DRF-SC ({ref "bindings-behaviours-and-data-races"}[Behaviours and data races]).

- Definitions: {name}`FVM.Memory.Binding.Behaviour`, {name}`FVM.Memory.Binding.Binding.Behaves`,
  {name}`FVM.Memory.Binding.Binding.Racy`, {name}`FVM.Concurrency.Graph.Race`,
  {name}`FVM.Concurrency.Graph.ApartRace`.
- Theorems: {name}`FVM.Memory.Binding.Binding.reports_iff`,
  {name}`FVM.Memory.Binding.Binding.faults_stop_iff_arb`,
  {name}`FVM.Memory.Binding.Binding.no_race_of_err`.

Tests: `FVM.Tests.Memory.Binding.Behave`.

{docstring FVM.Memory.Binding.Binding.Behaves}

## `FVM.Libraries.Memory.Binding.Reorder`
%%%
tag := "bindings-memorybindingreorder"
%%%

A program over requests on a guessing memory with no state is blind to the pool's memory and
requests no barrier and no rendezvous, so, under a binding whose join faults are of error kind `ub`,
as by default, and when its operations log at most one access each, its runs with a fault of kind
`ub` are closed under common-thread re-orderings ({ref "pool-layer-blind-programs"}[Blind
programs]).

- Theorems: {name}`FVM.Memory.Binding.Binding.prog_blind`,
  {name}`FVM.Memory.Binding.Binding.prog_noBarReq`,
  {name}`FVM.Memory.Binding.Binding.reinterleaveClosed`.

Tests: `FVM.Tests.Memory.Binding.Reorder`.

## `FVM.Libraries.Memory.Binding.ArbMoves`
%%%
tag := "bindings-memorybindingarbmoves"
%%%

Arbitrary continuation with no arbitrary move is letter-first; what it reports beyond needs an
arbitrary move after a fault.

- Definitions: {name}`FVM.Memory.Binding.ArbRunN`, {name}`FVM.Memory.Binding.NoArbMoveUB`.
- Theorems: {name}`FVM.Memory.Binding.noArbMoveUB_iff`,
  {name}`FVM.Memory.Binding.arb_extra_needs_move`.

Tests: `FVM.Tests.Memory.Binding.ArbMoves`.

## `FVM.Libraries.Memory.Binding.Whole`
%%%
tag := "bindings-memorybindingwhole"
%%%

The whole-run judgement of a binding, its behaviours with arbitrary continuation and letter-first,
the faulting moves' events judged optionally, and the obligations without truncation-exactness
({ref "bindings-the-whole-run-judgement"}[The whole-run judgement]).

- Definitions: {name}`FVM.Memory.Binding.Binding.WCons`, {name}`FVM.Memory.Binding.Binding.InfCons`,
  {name}`FVM.Memory.Binding.Binding.wholeModel`, {name}`FVM.Memory.Binding.Binding.BehavesW`,
  {name}`FVM.Memory.Binding.Binding.BehavesT`, {name}`FVM.Memory.Binding.Binding.LawfulW`.
- Theorems: {name}`FVM.Memory.Binding.Binding.Behaves.whole`,
  {name}`FVM.Memory.Binding.Binding.arb_sound_whole`,
  {name}`FVM.Memory.Binding.Binding.behavesW_iff_T`,
  {name}`FVM.Memory.Binding.Binding.ubW_needs_move`,
  {name}`FVM.Memory.Binding.Binding.reports_ubAlways_whole`,
  {name}`FVM.Memory.Binding.Binding.Lawful.lawfulW`.

Tests: `FVM.Tests.Memory.Binding.Whole`: logs consistent as a whole with no re-ordering consistent
in order.

{docstring FVM.Memory.Binding.Binding.WCons}

## `FVM.Libraries.Memory.Binding.RaceVal`
%%%
tag := "bindings-memorybindingraceval"
%%%

A racing read gets the language's value, on whole runs ({ref "bindings-the-race-rule"}[The race
rule]), and the bridge from rules of C11's shape to the race notion of DRF-SC
({ref "bindings-what-a-race-does"}[What a race does]).

- Definitions: {name}`FVM.Concurrency.Graph.RacyRead`, {name}`FVM.Concurrency.Graph.RaceValOk`,
  {name}`FVM.Concurrency.Lab.ReadsVal`, {name}`FVM.Concurrency.SplitModel.raceVal`,
  {name}`FVM.Memory.Binding.Binding.raceVal`.
- Theorems: {name}`FVM.Memory.Binding.RaceRule.C11.raceR_iff`,
  {name}`FVM.Memory.Binding.Binding.WCons.racy_ok`,
  {name}`FVM.Memory.Binding.Binding.raceVal_wcons_iff`,
  {name}`FVM.Memory.Binding.Binding.raceVal_no_race`.

Tests: `FVM.Tests.Memory.Binding.RaceVal`: the two readers, letter-first and continued arbitrarily.

## `FVM.Libraries.Memory.Binding.UpdNone`
%%%
tag := "bindings-memorybindingupdnone"
%%%

The rule for updates that read no write, under update atomicity with every source joint: an update
that reads no write and does not race sees its coherence-immediate predecessor; judged on whole
runs, and not closed under prefixes ({ref "bindings-drf-sc"}[DRF-SC]).

- Definitions: {name}`FVM.Concurrency.Graph.CoImm`, {name}`FVM.Concurrency.Graph.UpdNone`,
  {name}`FVM.Concurrency.Graph.readPred`, {name}`FVM.Concurrency.Graph.UpdNoneOk`,
  {name}`FVM.Concurrency.Graph.racyOf`.
- Theorems: {name}`FVM.Concurrency.Graph.CoImm.unique`, {name}`FVM.Concurrency.Graph.exists_coImm`,
  {name}`FVM.Concurrency.Graph.readsEvents_updNoneOk`,
  {name}`FVM.Concurrency.Graph.readsEvents_updNoneOk_rc11`,
  {name}`FVM.Concurrency.Graph.UpdNoneOk.of_first`,
  {name}`FVM.Concurrency.Graph.UpdNoneOk.of_oneThread`.

Tests: `FVM.Tests.Memory.Binding.UpdNone`: the lost update of two SC updates that read no write,
rejected; two relaxed ones, accepted; one thread; and a graph the rule accepts whose closed prefix
it rejects.

## `FVM.Libraries.Memory.Binding.Bridge`
%%%
tag := "bindings-memorybindingbridge"
%%%

A log consistent as a whole has a common-thread re-ordering consistent in order, under a
truncation-exact model, for logs whose entries about a common thread are in program order; and over
whole steps whose blocks are acyclic, also when the entries with no event about another thread are
fresh creations ({ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in
order]). Each holds along any relation that contains program order and reads-from and has no cycle
on the graph's events, and for any indices each entry is about, its thread's own among them, such as
the pool's facets: the re-ordering then keeps each index's order.

- Definitions: {name}`FVM.Memory.Binding.Binding.CommonPo`,
  {name}`FVM.Memory.Binding.Binding.UnlabOwn`, {name}`FVM.Memory.Binding.Binding.BlockAcyclic`,
  {name}`FVM.Concurrency.Lab.ReadsFirst`, {name}`FVM.Memory.Binding.Binding.FreshUnlab`,
  {name}`FVM.Memory.Binding.Binding.CommonPoViaU`, {name}`FVM.Memory.Binding.Binding.CommonPoDep`,
  {name}`FVM.Memory.Binding.Binding.FreshUnlabBy`.
- Theorems: {name}`FVM.Memory.Binding.Binding.prefixReachable_whole`,
  {name}`FVM.Memory.Binding.Binding.prefixReachable_wholeB`,
  {name}`FVM.Memory.Binding.Binding.reorder_wholeB_via`,
  {name}`FVM.Memory.Binding.Binding.reorder_wholeB_fresh`,
  {name}`FVM.Memory.Binding.Binding.prefixReachable_whole_dep`,
  {name}`FVM.Memory.Binding.Binding.prefixReachable_wholeB_dep`,
  {name}`FVM.Memory.Binding.Binding.blockAcyclicC_of_readsFirst`.

Tests: `FVM.Tests.Memory.Binding.Bridge`: steps that write then read, with no whole-step
re-ordering.

## `FVM.Libraries.Memory.Binding.GroupBridge`
%%%
tag := "bindings-memorybindinggroupbridge"
%%%

The bridge over steps that read before they write but for one update group, when the graph is
acyclic up to the groups.

- Definitions: {name}`FVM.Concurrency.Lab.GrpReadsFirst`, {name}`FVM.Concurrency.Graph.GrpAcyclic`.
- Theorems: {name}`FVM.Memory.Binding.Binding.blockAcyclic_of_grpReadsFirst`.

Tests: `FVM.Tests.Memory.Binding.GroupBridge`: two groups each convex, convex nowhere together.

## `FVM.Libraries.Memory.Binding.BarShape`
%%%
tag := "bindings-memorybindingbarshape"
%%%

Barriers and rendezvous are no thread: each is named like its creator's next child, so in the runs
of the pool that end at their first fault, with no thread trying to join one, their events keep
apart from the threads' entries. A move that does not fault makes a creation alone, of an id that no
thread, no barrier and no rendezvous of its configuration has, so the creations of a run are fresh.
The conditions on a log that the bridges for the pool's runs ask exclude the other entries with no
event about an object: a rendezvous quit, a test that finds its phase open and a barrier's free.

- Definitions: {name}`FVM.Concurrency.PoolEv.objOk?`,
  {name}`FVM.Memory.Binding.BarApart`,
  {name}`FVM.Memory.Binding.NoBarJoin`, {name}`FVM.Memory.Binding.NoRdv`,
  {name}`FVM.Memory.Binding.MeetsOnly`, {name}`FVM.Memory.Binding.NoQuit`,
  {name}`FVM.Memory.Binding.NoTest`, {name}`FVM.Memory.Binding.NoOpenTest`,
  {name}`FVM.Memory.Binding.NoFree`.
- Theorems: {name}`FVM.Concurrency.StepCase.evs_cases`, {name}`FVM.Concurrency.Cfg.next_fresh`,
  {name}`FVM.Concurrency.StepCase.rdv_new`, {name}`FVM.Concurrency.Cfg.next_fresh_rdv`,
  {name}`FVM.Memory.Binding.NoTest.noOpenTest`.
- From the pool: {name}`FVM.Concurrency.Cfg.ObjsOk`.

Tests: `FVM.Tests.Memory.Binding.BarShape`.

## `FVM.Libraries.Memory.Binding.RunPo`
%%%
tag := "bindings-memorybindingrunpo"
%%%

The program order of a run's graph between events about a common thread, read off the shape of the
pool's logs, and the bridge on the pool's runs under truncation, along facets and the causal edges,
with the edges into the run's last failed join and a global failed join kept last; the log order the
barrier bridge keeps for the pairs the graph does not order, and what the pool's shape gives of its
hypotheses; the bridge for runs that create barriers, which keeps the order across each creation,
and its form for the runs that end at their first fault, whose creations are fresh when, before the
fault, they quit no rendezvous, make no test that finds its phase open and free no barrier, keeping
each thread's order or each facet's.

- Definitions: {name}`FVM.Memory.Binding.Binding.KeptLog`,
  {name}`FVM.Memory.Binding.Binding.CommonPoNK`, {name}`FVM.Concurrency.PoolEv.logKept`,
  {name}`FVM.Memory.Binding.Binding.UnlabLog`, {name}`FVM.Memory.Binding.Binding.IntoFail`,
  {name}`FVM.Memory.Binding.Binding.FailsAlone`, {name}`FVM.Memory.Binding.Binding.KeptBar`.
- Theorems: {name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff`,
  {name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_of`,
  {name}`FVM.Memory.Binding.Binding.prefixReachable_whole_dep_last`,
  {name}`FVM.Memory.Binding.Binding.stop_commonPoF_of`,
  {name}`FVM.Memory.Binding.Binding.reinterleaveClosedF`,
  {name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_blocks`,
  {name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_blocks_of`,
  {name}`FVM.Memory.Binding.Binding.hM_of_faultSink`,
  {name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_grpReadsFirst`,
  {name}`FVM.Memory.Binding.Binding.prefixReachable_wholeB_bar`,
  {name}`FVM.Memory.Binding.Binding.stopMoves_commonPoNK`,
  {name}`FVM.Memory.Binding.Binding.stopMoves_unlabOwn`,
  {name}`FVM.Memory.Binding.Binding.prefixReachable_wholeB_bar_fresh`,
  {name}`FVM.Memory.Binding.Binding.stepCase_unlab_foreign`,
  {name}`FVM.Memory.Binding.Binding.reachMoves_freshUnlab`,
  {name}`FVM.Memory.Binding.Binding.stopMoves_freshUnlab`,
  {name}`FVM.Memory.Binding.Binding.stopMoves_prefixReachable_bar`,
  {name}`FVM.Memory.Binding.Binding.stopMoves_prefixReachable_barF`.

Tests: `FVM.Tests.Memory.Binding.RunPo`: hypotheses that no run with a reachable fault meets under
arbitrary continuation; a log with a detach, an unordered spawn, an arrival that synchronises with
nothing and a failed join of a detached thread, every entry of which is labelled, so that it has
{name}`FVM.Memory.Binding.Binding.UnlabOwn`; a thread that reads a value, then starts with an
unordered spawn the thread that writes it, a log whose graph has no cycle of program order and
reads-from, not consistent in order, on which {name}`FVM.Memory.Binding.Binding.CommonPo` fails and
the kept log order closes a cycle, while along facets the spawn is kept on no pair and the causal
axiom rejects the graph, so that the log is not consistent as a whole either; a detach, last in its
thread, that the graph orders with no later event of the thread it detaches, so that
{name}`FVM.Memory.Binding.Binding.CommonPo` fails; a barrier's creation, on which
{name}`FVM.Memory.Binding.Binding.UnlabOwn` fails; `logJB`, a join of a barrier's id, whose failure
is about the barrier and breaks {name}`FVM.Memory.Binding.BarApart`; and logs at a barrier,
consistent as a whole, on which the kept log order closes a cycle: a synchronising drop after an
arrival, and an arrival by a thread with no part in the phase before.

## `FVM.Libraries.Memory.Binding.BarAcyclic`
%%%
tag := "bindings-memorybindingbaracyclic"
%%%

When the kept log order closes no cycle with program order and reads-from: the barrier events
follow the phases and are logged in phase order, the barriers and rendezvous are no thread, and no
entry with an
event is kept in log order for another reason; along facets, when the barrier pairs close no cycle
with program order, reads-from and the causal edges, with no condition on the other entries; and
when the order across each creation closes none either: each of its steps is moreover a path of the
other orders ({ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order]).

- Definitions: {name}`FVM.Concurrency.Graph.BarChain`,
  {name}`FVM.Concurrency.Graph.BarChainUnsync`, {name}`FVM.Memory.Binding.PhaseSorted`,
  {name}`FVM.Concurrency.Lab.UnsyncPair`, {name}`FVM.Memory.Binding.Binding.KeptBarU`.
- Theorems: {name}`FVM.Memory.Binding.Binding.acyclic_keptLog`,
  {name}`FVM.Memory.Binding.Binding.acyclic_keptBar`,
  {name}`FVM.Memory.Binding.Binding.acyclic_keptBarU`,
  {name}`FVM.Concurrency.Graph.BarChainUnsync.absorbsU`,
  {name}`FVM.Memory.Binding.Binding.acyclic_keptLog_unlabLog`,
  {name}`FVM.Memory.Binding.acyclic_union_absorb`.
- From the pool: {name}`FVM.Concurrency.PoolEv.BarIndep`.

Tests: `FVM.Tests.Memory.Binding.BarAcyclic`: `logLA`, a leave logged after another thread's
arrival at the next phase, with no drop, on which the kept log order closes a cycle; `logLB`, the
same moves in phase order, on which it closes none; `logNG`, a barrier used with no path from its
creation, on which the order across the creation closes a cycle; `msLB_reordered`, the bridge
for runs that create barriers applied to the moves of `logLB`; `logLBg`, `logLB` with an unordered
spawn, whose barrier pairs close no cycle with the three orders; `logUA`, an arrival that
synchronises with nothing logged after another at its phase, on which they close one, and which
the barrier pairs without such pairs leave acyclic; `logUAc`, the same with the unsynchronised
arrival naming a count, whose pair left out does not commute; `logUA1`, an unsynchronised arrival at
the next phase by a thread that took no part in the phase before, which fails only the chain
condition and on which they close one even so, through the arrival that completed the phase before;
and `logP`, a producer that signals two phases without waiting, which fails the chain condition.

## `FVM.Libraries.Memory.Binding.Liveness`
%%%
tag := "bindings-memorybindingliveness"
%%%

Block liveness judged on the graph: a view of liveness in the labels, the order of liveness events,
a rule for the blocks a runtime manages, and the judgement of every prefix, decidable on finite logs
({ref "bindings-block-liveness"}[Block liveness]).

- Definitions: {name}`FVM.Memory.Binding.LiveView`, {name}`FVM.Memory.Binding.ReuseRule`,
  {name}`FVM.Memory.Binding.ReuseRule.accept`, {name}`FVM.Concurrency.Graph.AddrOk`,
  {name}`FVM.Concurrency.Graph.LiveOk`, {name}`FVM.Memory.Binding.Binding.everyPrefix`,
  {name}`FVM.Memory.Binding.Binding.addrOk`.
- Theorems: {name}`FVM.Memory.Binding.Binding.everyPrefix_prefixClosed`,
  {name}`FVM.Concurrency.Graph.decAddrOk`.

Tests: `FVM.Tests.Memory.Binding.Liveness`.

## `FVM.Libraries.Memory.Binding.Sim`
%%%
tag := "bindings-memorybindingsim"
%%%

From the pool logic to DRF-SC: in an order of an SC graph's events that extends SC's order, every
read reads the last write; runs that realize the SC graphs; DRF-SC for a guarded proof
({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]).

- Definitions: {name}`FVM.Memory.Binding.AccOrd`, {name}`FVM.Memory.Binding.Realizes`.
- Theorems: {name}`FVM.Memory.Binding.lin_rf_last`, {name}`FVM.Concurrency.PSpec.scRaceFreeA_modes`,
  {name}`FVM.Concurrency.PSpec.drf_scA_modes`, {name}`FVM.Concurrency.PSpec.drf_sc`,
  {name}`FVM.Concurrency.PSpec.scRuleFree`.

Tests: `FVM.Tests.Memory.Binding.Sim`.

## `FVM.Libraries.Memory.Binding.Safe`
%%%
tag := "bindings-memorybindingsafe"
%%%

The safety judgement of a binding, and its transfer from another program by a simulation
({ref "bindings-safety-from-a-proof-of-the-sequential-program"}[Safety from a proof of the
sequential program]).

- Definitions: {name}`FVM.Memory.Binding.SimFault`, {name}`FVM.Memory.Binding.NoFault`,
  {name}`FVM.Memory.Binding.ConsRF`, {name}`FVM.Memory.Binding.Binding.GraphErr`,
  {name}`FVM.Memory.Binding.Binding.NoGraphErr`, {name}`FVM.Memory.Binding.Binding.Safe`,
  {name}`FVM.Memory.Binding.Binding.SafeExact`.
- Theorems: {name}`FVM.Memory.Binding.Binding.Safe.not_reports_letterFirst`,
  {name}`FVM.Memory.Binding.Binding.Safe.no_reportsUnexec`,
  {name}`FVM.Memory.Binding.Binding.Safe.sound`, {name}`FVM.Memory.Binding.Binding.safe_of_sim`; the
  exact judgement ({ref "bindings-the-exact-safety-judgement"}[The exact safety judgement]):
  {name}`FVM.Memory.Binding.Binding.safeExact_iff`, {name}`FVM.Memory.Binding.Binding.Safe.exact`,
  {name}`FVM.Memory.Binding.Binding.safe_iff_exact_of_fixed`.

The exact judgement's readings judge a faulting move's writes and the accesses of a move that has
undefined behaviour whatever its oracle with the filters of the safety judgement,
{name}`FVM.Memory.Binding.Binding.notWrite` and {name}`FVM.Memory.Binding.Binding.notAccess`. The
module imports the readings from the pool (`FVM.Libraries.Concurrency.Pool.Readings`).

Tests: `FVM.Tests.Memory.Binding.Safe`; its program of one thread that traps is safe through the
chain, and so meets the exact judgement too.

{docstring FVM.Memory.Binding.Binding.Safe}

{docstring FVM.Memory.Binding.Binding.SafeExact}

## `FVM.Libraries.Memory.Binding.Chain`
%%%
tag := "bindings-memorybindingchain"
%%%

The chain from a proof of a sequential program to the safety judgement, its links named hypotheses
({ref "bindings-safety-from-a-proof-of-the-sequential-program"}[Safety from a proof of the
sequential program]).

- Definitions: {name}`FVM.Memory.Binding.ScRealized`, {name}`FVM.Memory.Binding.ScFree`,
  {name}`FVM.Memory.Binding.Binding.SafeLogs`, {name}`FVM.Memory.Binding.Binding.DrfSc`.
- Theorems: {name}`FVM.Memory.Binding.Binding.safe_of_chain`,
  {name}`FVM.Memory.Binding.Binding.safe_of_chain_pspec`,
  {name}`FVM.Memory.Binding.Binding.safe_of_chain_guarded`,
  {name}`FVM.Memory.Binding.Binding.safe_of_chain_rule`.

{docstring FVM.Memory.Binding.Binding.safe_of_chain}

## `FVM.Libraries.Memory.Binding.Transfer`
%%%
tag := "bindings-memorybindingtransfer"
%%%

DRF-SC carried along a compilation mapping from a source model that has it to a target model that
does not, with the mapping's soundness obligations
({ref "bindings-safety-from-a-proof-of-the-sequential-program"}[Safety from a proof of the
sequential program]).

- Definitions: {name}`FVM.Memory.Binding.ProgDrfSc`, {name}`FVM.Memory.Binding.DrfMap`,
  {name}`FVM.Memory.Binding.MapLabs`.
- Theorems: {name}`FVM.Memory.Binding.ProgDrfSc.transfer`,
  {name}`FVM.Memory.Binding.ProgDrfSc.of_mapMd`,
  {name}`FVM.Memory.Binding.ProgDrfSc.of_mapMd_image`,
  {name}`FVM.Memory.Binding.GraphProg.progDrfSc`,
  {name}`FVM.Memory.Binding.Binding.drfSc_of_prog`; reading no mode:
  {name}`FVM.Concurrency.Graph.wf_mapMd_iff`, {name}`FVM.Concurrency.SC.cons_mapMd_iff`,
  {name}`FVM.Concurrency.Graph.exists_mapMd_eq`.

Tests: `FVM.Tests.Memory.Binding.Transfer`: a toy language with a plain and a sequentially
consistent mode, under RC11 over its own modes, gets RC11's DRF-SC over C11's orderings along the
map of its modes.

{docstring FVM.Memory.Binding.DrfMap}

{docstring FVM.Memory.Binding.ProgDrfSc.transfer}

## `FVM.Libraries.Memory.Binding.Judged`
%%%
tag := "bindings-memorybindingjudged"
%%%

The graph of a log of a binding whose threads are the codes has the pool's graph's labels with the
modes mapped, so the same program order and causal edges, which read no mode; for a judged run of a
launch they are acyclic together.

- Theorems: {name}`FVM.Concurrency.Graph.po_mapMd`, {name}`FVM.Concurrency.Graph.cau_mapMd`,
  {name}`FVM.Memory.Binding.Binding.graph_thr_eq_mapMd`,
  {name}`FVM.Memory.Binding.Binding.graph_po_eq`, {name}`FVM.Memory.Binding.Binding.graph_cau_eq`,
  {name}`FVM.Concurrency.RunJ.graph_po_cau_acyclic`.

Tests: `FVM.Tests.Memory.Binding.Judged`.

{docstring FVM.Concurrency.RunJ.graph_po_cau_acyclic}

## `FVM.Libraries.Memory.Binding.Post`
%%%
tag := "bindings-memorybindingpost"
%%%

The postcondition chain: what the sequential program's runs that end satisfy carries to the
consistent runs that end of the program the binding judges
({ref "bindings-safety-from-a-proof-of-the-sequential-program"}[Safety from a proof of the
sequential program]).

- Definitions: {name}`FVM.Memory.Binding.SimEnd`.
- Theorems: {name}`FVM.Memory.Binding.post_of_sim`,
  {name}`FVM.Memory.Binding.Binding.post_of_chain`, {name}`FVM.Memory.Binding.SimEnd.refl`,
  {name}`FVM.Concurrency.Reach.reachJ`.

Tests: `FVM.Tests.Memory.Binding.Post`: the trapping toy of `FVM.Tests.Memory.Binding.Safe`, whose
runs that end have an empty log, as its sequential program's have.

{docstring FVM.Memory.Binding.Binding.post_of_chain}

## `FVM.Libraries.Memory.Binding.CohFrag`
%%%
tag := "bindings-memorybindingcohfrag"
%%%

Where the race rules over coherence-only and over RC11 agree: through acyclic revaluations, and on
the fragment of graphs where the two models coincide
({ref "bindings-where-coherence-only-and-rc11-agree"}[Where coherence-only and RC11 agree]).

- Definitions: {name}`FVM.Concurrency.Graph.AcyclicReval`, {name}`FVM.Concurrency.Graph.RelAcq`.
- Theorems: {name}`FVM.Concurrency.Graph.raceValOk_iff_acyclic`,
  {name}`FVM.Memory.Binding.Binding.raceVal_wcons_iff_acyclic`,
  {name}`FVM.Memory.Binding.Binding.raceVal_wcons_iff_of_frag`,
  {name}`FVM.Concurrency.SplitModel.withNoTearC_cons_iff`.

Tests: `FVM.Tests.Memory.Binding.CohRC11`: a log the rule over coherence-only accepts and the rule
over RC11 rejects, and the enumerations of a program's graphs.

## `FVM.Libraries.Memory.Binding.PlainRaces`
%%%
tag := "bindings-memorybindingplainraces"
%%%

The plain-races theorem, which the module's documentation calls Theorem B and whose conditions it
labels (H1) to (H3): a log with no cycle of program order and reads-from, whose racing reads are
plain and follow no SC fence, has an acyclic accepted revaluation, with no tearing among joint
sources or in coherence
({ref "bindings-where-coherence-only-and-rc11-agree"}[Where coherence-only and RC11 agree]).

- Definitions: {name}`FVM.Concurrency.Graph.PlainRaces`, {name}`FVM.Concurrency.Graph.plainReval`,
  {name}`FVM.Concurrency.JointRel.UpdLocal`.
- Theorems: {name}`FVM.Concurrency.Graph.RaceValOk.acyclicReval_of_plainRaces`,
  {name}`FVM.Memory.Binding.Binding.raceVal_wcons_iff_of_plainRaces`,
  {name}`FVM.Concurrency.Graph.RaceValOk.acyclicReval_of_plainRaces_noTearC`,
  {name}`FVM.Memory.Binding.Binding.raceVal_wcons_iff_of_plainRaces_noTearC`,
  {name}`FVM.Concurrency.JointRel.updLocal_any`.

Tests: `FVM.Tests.Memory.Binding.PlainRaces`: plain load buffering, also with every source joint and
no tearing in coherence.

{docstring FVM.Concurrency.Graph.RaceValOk.acyclicReval_of_plainRaces}

## `FVM.Libraries.Memory.Binding.LogicRace`
%%%
tag := "bindings-memorybindinglogicrace"
%%%

Ownership gives race freedom, on configurations and, with the guard discipline, on the graphs of
runs ({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]).

- Definitions: {name}`FVM.Memory.Binding.RacyCfg`, {name}`FVM.Concurrency.PSpec.Owns`,
  {name}`FVM.Concurrency.PSpec.Guarded`, {name}`FVM.Concurrency.PSpec.GuardModes`,
  {name}`FVM.Concurrency.PSpec.AtomIn`, {name}`FVM.Memory.Binding.NoReuse`,
  {name}`FVM.Memory.Binding.RfLast`.
- Theorems: {name}`FVM.Concurrency.PSpec.race_free`, {name}`FVM.Concurrency.PSpec.race_free_reach`,
  {name}`FVM.Concurrency.PSpec.race_free_graph_modes`,
  {name}`FVM.Concurrency.PSpec.race_free_graph`,
  {name}`FVM.Concurrency.PSpec.race_free_graph_atom`.

Tests: `FVM.Tests.Memory.Binding.LogicRace`: a mutex, fork and join, re-publication; and
`FVM.Tests.Memory.Binding.LogicRaceBarrier`, with barriers.

{docstring FVM.Concurrency.PSpec.race_free_graph_modes}

## `FVM.Libraries.Memory.Binding.LogicRaceSync`
%%%
tag := "bindings-memorybindinglogicracesync"
%%%

The run-level happens-before with barrier and rendezvous edges, and its place in a graph of the
log ({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]).

- Definitions: {name}`FVM.Concurrency.PoolEv.isOrd`, {name}`FVM.Memory.Binding.RunStepS`,
  {name}`FVM.Memory.Binding.RunHBS`.
- Theorems: {name}`FVM.Memory.Binding.RunHB.runHBS`, {name}`FVM.Memory.Binding.hb_of_runStepS`,
  {name}`FVM.Memory.Binding.hb_of_runHBS`.

Tests: `FVM.Tests.Memory.Binding.LogicRaceSync`: a write before a barrier handoff, or a rendezvous
exchange, happens before the read after it.

## `FVM.Libraries.Memory.Binding.LogicRaceK`
%%%
tag := "bindings-memorybindinglogicracek"
%%%

The pool invariant with named parts at any ghost component, the held resource named, and its steps.

- Definitions: {name}`FVM.Memory.Binding.PInvXK`.
- Theorems: {name}`FVM.Concurrency.PInv.namedK`, {name}`FVM.Memory.Binding.PInvXK.step_run`,
  {name}`FVM.Memory.Binding.PInvXK.step_join`, {name}`FVM.Memory.Binding.PInvXK.step_wake`,
  {name}`FVM.Memory.Binding.PInvXK.step_detach`, {name}`FVM.Memory.Binding.PInvXK.step_bar`.

Tests: no module of its own; the named invariant's steps carry every race-freedom proof at a
component (`FVM.Libraries.Memory.Binding.LogicRaceAt`), which
`FVM.Tests.Memory.Binding.LogicRaceAt`, `FVM.Tests.Memory.Binding.SyncHandoff`,
`FVM.Tests.Memory.Binding.SyncComplete` and `FVM.Tests.Memory.Binding.SyncExchange` apply.

## `FVM.Libraries.Memory.Binding.LogicRaceHold`
%%%
tag := "bindings-memorybindinglogicracehold"
%%%

The holders of a component that holds resources: what a phase or round knows, and how the
component's moves move resources.

- Definitions: {name}`FVM.Memory.Binding.KnowsS`, {name}`FVM.Memory.Binding.Ph`,
  {name}`FVM.Memory.Binding.PhaseKnows`, {name}`FVM.Memory.Binding.Flow`,
  {name}`FVM.Memory.Binding.HoldSplit`.
- Theorems: {name}`FVM.Memory.Binding.knowsS_of_leave`.

Tests: `FVM.Tests.Memory.Binding.LogicRaceSync`: a phase knows a write before a synchronising
arrival at it, and so does the thread that leaves it (`knowsS_of_leave`); the holders of the
barriers' and rendezvous' component through `FVM.Tests.Memory.Binding.SyncHandoff`,
`FVM.Tests.Memory.Binding.SyncComplete` and `FVM.Tests.Memory.Binding.SyncExchange`.

{docstring FVM.Memory.Binding.HoldSplit}

## `FVM.Libraries.Memory.Binding.LogicRaceAt`
%%%
tag := "bindings-memorybindinglogicraceat"
%%%

Race freedom of a run's graph at a component whose held resource splits into holders.

- Definitions: {name}`FVM.Concurrency.PSpec.GuardedK`, {name}`FVM.Concurrency.PSpec.GuardModesK`,
  {name}`FVM.Concurrency.PSpec.AtomInK`, {name}`FVM.Memory.Binding.RaceInvS`,
  {name}`FVM.Memory.Binding.joinHoldSplit` (the join permissions' holders: none).
- Theorems: {name}`FVM.Concurrency.PSpec.race_orderK`,
  {name}`FVM.Concurrency.PSpec.race_free_graph_modesK`,
  {name}`FVM.Concurrency.PSpec.race_free_graph_atomK`,
  {name}`FVM.Concurrency.PSpec.scRaceFreeA_modesK`,
  {name}`FVM.Concurrency.PSpec.race_free_graph_modes_of_K` (the join permissions' theorem through
  the generic one).

Tests: `FVM.Tests.Memory.Binding.LogicRaceAt`: the fork-and-join toy's race freedom through the
generic theorem at the join permissions.

{docstring FVM.Concurrency.PSpec.race_free_graph_modesK}

## `FVM.Libraries.Memory.Binding.SyncHold`
%%%
tag := "bindings-memorybindingsynchold"
%%%

The holders of the barriers' and rendezvous' component, and its moves at Res level: at a barrier, a
creation, a member's arrival, waiting or not, a completion, a leave, a test and a drop; at a
rendezvous, a creation, a meeting, a gathering and a quit
({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]).

- Definitions: {name}`FVM.Memory.Binding.syncHoldSplit`,
  {name}`FVM.Memory.Binding.syncHoldSplitAll`.
- Theorems: {name}`FVM.Memory.Binding.sync_move_new`, {name}`FVM.Memory.Binding.sync_move_arrive`,
  {name}`FVM.Memory.Binding.sync_move_pend`, {name}`FVM.Memory.Binding.sync_move_spend`,
  {name}`FVM.Memory.Binding.sync_move_leave`, {name}`FVM.Memory.Binding.sync_move_test`,
  {name}`FVM.Memory.Binding.sync_move_drop`, {name}`FVM.Memory.Binding.sync_move_rdv_new`,
  {name}`FVM.Memory.Binding.sync_move_meet`, {name}`FVM.Memory.Binding.sync_move_gathered`,
  {name}`FVM.Memory.Binding.sync_move_quit`,
  {name}`FVM.Concurrency.SyncPSpec.race_free_graph_modes`,
  {name}`FVM.Concurrency.SyncPSpec.scRaceFreeA_modes`,
  {name}`FVM.Concurrency.SyncPSpec.race_free_graph_modes'`,
  {name}`FVM.Concurrency.SyncPSpec.scRaceFreeA_modes'`.

Tests: `FVM.Tests.Memory.Binding.SyncHandoff` (a member hands a cell to another through a phase),
`FVM.Tests.Memory.Binding.SyncComplete` (a thread that is not a member completes the phase handing
the cell in) and `FVM.Tests.Memory.Binding.SyncExchange` (a member hands a cell to another through
a rendezvous).

{docstring FVM.Concurrency.SyncPSpec.race_free_graph_modes'}

## `FVM.Libraries.Memory.Binding.LogicRacePo`
%%%
tag := "bindings-memorybindinglogicracepo"
%%%

Race freedom by program order from the pool logic, for a program that makes no atomic access, and
its link to DRF-SC by program order
({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]).

- Definition: {name}`FVM.Memory.Binding.NoAtomicAccess`.
- Theorems: {name}`FVM.Concurrency.Graph.poOrdered_iff_not_racy`,
  {name}`FVM.Concurrency.Graph.PoOrdered.of_not_racy`, {name}`FVM.Memory.Binding.po_of_runStepS`,
  {name}`FVM.Memory.Binding.po_of_runHBS`, {name}`FVM.Memory.Binding.exists_access_of_loc`,
  {name}`FVM.Memory.Binding.poOrdered_of_runHBS`, {name}`FVM.Concurrency.PSpec.AtomInK.no_atomic`,
  {name}`FVM.Concurrency.PSpec.poOrdered_graphK`, {name}`FVM.Concurrency.PSpec.scPoOrderedK`,
  {name}`FVM.Concurrency.SyncPSpec.poOrdered_graph`, {name}`FVM.Concurrency.SyncPSpec.scPoOrdered`,
  {name}`FVM.Concurrency.SyncPSpec.drfSc_of_shape`.

Tests: `FVM.Tests.Memory.Binding.LogicRacePo`: the barrier handoff of
`FVM.Tests.Memory.Binding.SyncHandoff` through the link; the same program logging a read of each
cell it changes before the write, whose every well-formed graph that coherence-only accepts is
race-free by program order and reads each location's latest write before the read; and one run,
computed, in which the second member's read has main's write as its source in every such graph.

{docstring FVM.Concurrency.SyncPSpec.drfSc_of_shape}

## `FVM.Libraries.Memory.Binding.LogSteps`
%%%
tag := "bindings-memorybindinglogsteps"
%%%

A program that logs its accesses step by step, its proof carried over
({ref "bindings-from-the-pool-logic-to-drf-sc"}[From the pool logic to DRF-SC]).

- Definitions: {name}`FVM.Memory.Binding.WithLog`, {name}`FVM.Concurrency.Prog.withLog`,
  {name}`FVM.Concurrency.PSpec.withLog`.
- Theorems: {name}`FVM.Concurrency.PInv.withLog_init`, {name}`FVM.Concurrency.Prog.withLog_step`.

Tests: `FVM.Tests.Memory.Binding.LogSteps`.

## `FVM.Libraries.Memory.Binding.DRF.Basic`
%%%
tag := "bindings-memorybindingdrfbasic"
%%%

The conditions of DRF-SC and its race notions ({ref "bindings-drf-sc"}[DRF-SC]).

- Definitions: {name}`FVM.Concurrency.Graph.ScModes`, {name}`FVM.Concurrency.Graph.ScSync`,
  {name}`FVM.Concurrency.Graph.RaceFree`, {name}`FVM.Concurrency.Graph.RaceA`,
  {name}`FVM.Concurrency.Graph.RaceFreeA`, {name}`FVM.Memory.Binding.ScLaws`,
  {name}`FVM.Memory.Binding.RsOk`.
- Theorems: {name}`FVM.Memory.Binding.rf_sub_hbA`.

Tests: `FVM.Tests.Memory.Binding.DRF.Basic`.

## `FVM.Libraries.Memory.Binding.DRF.SCsubRC11`
%%%
tag := "bindings-memorybindingdrfscsubrc11"
%%%

A sequentially consistent graph is RC11-consistent, with either release sequence.

- Theorems: {name}`FVM.Memory.Binding.rc11_of_sc`.

## `FVM.Libraries.Memory.Binding.DRF.Graph`
%%%
tag := "bindings-memorybindingdrfgraph"
%%%

DRF-SC on one graph ({ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]).

- Theorems: {name}`FVM.Memory.Binding.sc_of_rc11A`, {name}`FVM.Memory.Binding.sc_of_rc11_raceFreeA`,
  {name}`FVM.Memory.Binding.rc11_iff_scA`.

Tests: `FVM.Tests.Memory.Binding.DRF.Graph`: store buffering with relaxed accesses, and the
acquire read outside the condition.

## `FVM.Libraries.Memory.Binding.DRF.GraphJ`
%%%
tag := "bindings-memorybindingdrfgraphj"
%%%

DRF-SC on one graph with update atomicity among joint sources, for accesses convex in program
order.

- Theorems: {name}`FVM.Memory.Binding.sc_of_cohJA`.

Tests: `FVM.Tests.Memory.Binding.DRF.GraphJ`: why convexity is needed.

## `FVM.Libraries.Memory.Binding.DRF.Prefix`
%%%
tag := "bindings-memorybindingdrfprefix"
%%%

The first race of a racy graph has an SC witness, through a minimal racy closed prefix, for any
model and race measure that meet the route's laws, RC11 among them
({ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]).

The route's thirteen laws ({name}`FVM.Memory.Binding.PrefixLaws`) are stated of a model, a race
measure and the class of _movable_ accesses, those the route may move:

- of the model: its graphs take their sources' values and meet its rule for reads with no source;
  it accepts the closed prefixes of its graphs; it forbids cycles of program order and reads-from;
  `hb ; eco?` is irreflexive, so that the measure never closes a cycle with one step of
  coherence, reads-from and from-reads; and an update reads the write just before its own in
  coherence;
- of the measure: it is exact on prefixes, a prefix ordering no pair the graph does not and a
  closed prefix every pair of its events the graph orders
  ({name}`FVM.Memory.Binding.RaceRule.PrefixExact`); it contains program order; it is transitive; it
  orders nothing after a new sink, an event appended with no successor in program order or
  communication, and nothing new between the others; into a movable access that is not a fence, it
  ends with program order; and in a race-free graph of the model it contains reads-from;
- of the movable accesses: a movable read given another value stays movable, and acts together
  with the same accesses;
- graph-level DRF-SC: a graph of the model is SC when its only races are between two last events,
  neither movable.

- The route's laws and witness: {name}`FVM.Memory.Binding.PrefixLaws`,
  {name}`FVM.Memory.Binding.RaceRule.PrefixExact`, {name}`FVM.Memory.Binding.WitnessOf`.
- Theorems: {name}`FVM.Memory.Binding.PrefixLaws.exists_witness`,
  {name}`FVM.Memory.Binding.PrefixLaws.witness`, {name}`FVM.Memory.Binding.RaceRule.C11.prefixLaws`,
  {name}`FVM.Memory.Binding.exists_minRacyA`, {name}`FVM.Memory.Binding.MinRacyA.witness`,
  {name}`FVM.Memory.Binding.exists_witnessA`, {name}`FVM.Concurrency.Graph.exists_maximal_above`.

Tests: `FVM.Tests.Memory.Binding.DRF.Prefix` (RC11) and `FVM.Tests.Memory.Binding.DRF.PrefixSc` (SC,
with a racy SC graph and its witness).

## `FVM.Libraries.Memory.Binding.DRF.Program`
%%%
tag := "bindings-memorybindingdrfprogram"
%%%

DRF-SC for programs given by their label functions, finite or infinite
({ref "bindings-drf-sc"}[DRF-SC]).

- Definitions: {name}`FVM.Memory.Binding.GraphProg`,
  {name}`FVM.Memory.Binding.GraphProg.ScRaceFreeA`.
- Theorems: {name}`FVM.Memory.Binding.drf_scA`, {name}`FVM.Memory.Binding.drf_sc`,
  {name}`FVM.Memory.Binding.rc11_iff_sc_of_drfA`, {name}`FVM.Memory.Binding.drf_sc_infA`.

Tests: `FVM.Tests.Memory.Binding.DRF.Program`: a racing read that justifies itself.

{docstring FVM.Memory.Binding.drf_scA}

## `FVM.Libraries.Memory.Binding.DRF.Binding`
%%%
tag := "bindings-memorybindingdrfbinding"
%%%

DRF-SC under the race rule: the SC revaluation along an order, and the label functions of a
binding's logs.

- Definitions: {name}`FVM.Memory.Binding.ScRuleFree`, {name}`FVM.Memory.Binding.ScRuleFreeA`,
  {name}`FVM.Memory.Binding.Binding.LogLabs`, {name}`FVM.Memory.Binding.Binding.RunLabs`,
  {name}`FVM.Memory.Binding.Binding.RunLabsT`, {name}`FVM.Concurrency.Graph.scRev`,
  {name}`FVM.Memory.Binding.RvCtx`.

Tests: `FVM.Tests.Memory.Binding.DRF.Binding`: the two readers, and the racing read that justifies
itself rejected under the rule.

## `FVM.Libraries.Memory.Binding.DRF.Rule`
%%%
tag := "bindings-memorybindingdrfrule"
%%%

DRF-SC under the race rule, over RC11 and over coherence-only, for a graph, for a binding's logs,
and for its behaviours ({ref "bindings-drf-sc"}[DRF-SC]).

- Definitions: {name}`FVM.Memory.Binding.InitConv`, {name}`FVM.Memory.Binding.InitConv.ScOnO`,
  {name}`FVM.Memory.Binding.ScRuleGateFreeA`.
- Theorems: {name}`FVM.Memory.Binding.drf_sc_ruleA`, {name}`FVM.Memory.Binding.drf_sc_ruleA_coh`,
  {name}`FVM.Memory.Binding.Binding.drf_sc_ruleAOf`,
  {name}`FVM.Memory.Binding.Binding.drf_sc_ruleAT`,
  {name}`FVM.Memory.Binding.Binding.drf_sc_ruleAW`,
  {name}`FVM.Memory.Binding.Binding.drf_sc_ruleAU`, {name}`FVM.Memory.Binding.Binding.wcons_of_sc`,
  {name}`FVM.Memory.Binding.ScRuleGateFreeA.of_model`,
  {name}`FVM.Memory.Binding.ScRuleGateFreeA.sc`, {name}`FVM.Memory.Binding.ScRuleFreeA.scOnO_of_sc`,
  {name}`FVM.Memory.Binding.ScRuleFreeA.sc_of_scOnO`.

Tests: `FVM.Tests.Memory.Binding.DRF.Binding`, `FVM.Tests.Memory.Binding.DRF.LockRule`,
`FVM.Tests.Memory.Binding.DRF.LockToy`, `FVM.Tests.Memory.Binding.DRF.Cau`: a racing read before an
unordered spawn, whose revaluation no SC order makes keep the causal axiom; without the axiom at all
the hypothesis fails on labels no causally ordered execution has.

{docstring FVM.Memory.Binding.drf_sc_ruleA}

## `FVM.Libraries.Memory.Binding.DRF.Lock`
%%%
tag := "bindings-memorybindingdrflock"
%%%

DRF-SC with locks: ordered locations and gate reads, on one graph and for a program closed under
removing its gate reads.

- Definitions: {name}`FVM.Concurrency.Graph.LockModes`, {name}`FVM.Concurrency.Graph.LockSync`,
  {name}`FVM.Concurrency.Graph.OrdFree`, {name}`FVM.Concurrency.Graph.ScOn`,
  {name}`FVM.Concurrency.Graph.ScOnO`, {name}`FVM.Concurrency.Graph.Erased`.
- Theorems: {name}`FVM.Memory.Binding.drf_sc_lock`, {name}`FVM.Memory.Binding.drf_sc_lockA`,
  {name}`FVM.Memory.Binding.drf_sc_lock_prog`.

Tests: `FVM.Tests.Memory.Binding.DRF.Lock`: a stale gate read;
`FVM.Tests.Memory.Binding.DRF.LockOut`: lock-based graphs outside the condition.

## `FVM.Libraries.Memory.Binding.DRF.LockProg`
%%%
tag := "bindings-memorybindingdrflockprog"
%%%

DRF-SC with locks for programs: the order carries over from the SC executions.

- Definitions: {name}`FVM.Concurrency.Graph.Conflict`, {name}`FVM.Memory.Binding.LockProg`.
- Theorems: {name}`FVM.Memory.Binding.drf_sc_lockProg`.

## `FVM.Libraries.Memory.Binding.DRF.LockRule`
%%%
tag := "bindings-memorybindingdrflockrule"
%%%

DRF-SC with locks under the race rule, for an execution with no racing read, through the prefix
route.

- Theorems: {name}`FVM.Memory.Binding.drf_sc_lockRuleA`.

## `FVM.Libraries.Memory.Binding.DRF.LockChain`
%%%
tag := "bindings-memorybindingdrflockchain"
%%%

Locks built from updates, and locations written once, are ordered in every execution.

- Definitions: {name}`FVM.Concurrency.Graph.OrdUpd`, {name}`FVM.Concurrency.Graph.OrdOnce`.
- Theorems: {name}`FVM.Concurrency.Graph.OrdUpd.ordFree_rc11`,
  {name}`FVM.Concurrency.Graph.OrdUpd.ordFree_rule`,
  {name}`FVM.Concurrency.Graph.OrdOnce.ordFreeAtomic`.

Tests: `FVM.Tests.Memory.Binding.DRF.LockRule`, `FVM.Tests.Memory.Binding.DRF.LockReuse`.

## `FVM.Libraries.Memory.Binding.DRF.LockRv`
%%%
tag := "bindings-memorybindingdrflockrv"
%%%

DRF-SC with locks under the race rule: the execution with another coherence order is SC but at its
gate reads and but for the causal axiom, which the execution keeps.

- Definitions: {name}`FVM.Memory.Binding.ScRuleGateFree`.
- Theorems: {name}`FVM.Concurrency.Graph.RaceValOk.scOn_setCo_lock`.

## `FVM.Libraries.Memory.Binding.DRF.LockErase`
%%%
tag := "bindings-memorybindingdrflockerase"
%%%

The hypothesis of DRF-SC with gate reads, from the plain hypothesis of the program without its gate
reads, when removing the gate reads of every well-formed graph with the program's labels, consistent
or not, keeps happens-before between the other events: a lock whose failed attempts acquire does not
meet this condition.

- Definitions: {name}`FVM.Concurrency.Graph.HbErased`.
- Theorems: {name}`FVM.Memory.Binding.scRuleGateFree_of_erased`.

## `FVM.Libraries.Memory.Binding.DRF.FreeRead`
%%%
tag := "bindings-memorybindingdrffreeread"
%%%

Free reads, which write nothing and whose value their thread ignores: an SC execution that keeps
them, with other values, when no free read reaches the source of a causal edge along program order
and reads-from.

- Theorems: {name}`FVM.Concurrency.Graph.ScOn.reval_free`,
  {name}`FVM.Memory.Binding.drf_sc_lock_freeA`.

Tests: `FVM.Tests.Memory.Binding.DRF.FreeRead`, `FVM.Tests.Memory.Binding.DRF.Cau`: a free read
before an unordered spawn whose thread writes its location has no SC revaluation; after the spawn
it has one.

{include 2 FVMManual.Libraries.Memory.Binding.Reference.DRF.Receptive}

{include 2 FVMManual.Libraries.Memory.Binding.Reference.DRF.Laws}

{include 2 FVMManual.Libraries.Memory.Binding.Reference.DRF.Lift}

{include 2 FVMManual.Libraries.Memory.Binding.Reference.DRF.Rvwmo}

## `FVM.Libraries.Memory.Binding.DRF.Tso`
%%%
tag := "bindings-memorybindingdrftso"
%%%

DRF-SC for TSO through the prefix route, under RVWMO's measure
({ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]).

- Definitions: {name}`FVM.Concurrency.Graph.TsoModes`.
- Theorems: {name}`FVM.Memory.Binding.Tso.prefixLaws`, {name}`FVM.Memory.Binding.Tso.graphDrfSc`,
  {name}`FVM.Memory.Binding.Tso.drf_sc`, {name}`FVM.Memory.Binding.Tso.coh`,
  {name}`FVM.Memory.Binding.Tso.rf_sub`, {name}`FVM.Memory.Binding.Tso.eco_main`.

Tests: `FVM.Tests.Memory.Binding.DRF.Tso`: the laws at an instruction set's modes, TSO rejecting the
load-buffering graph RVWMO accepts, and DRF-SC for TSO on the program with load buffering through
control dependencies its modes do not cite.

{include 2 FVMManual.Libraries.Memory.Binding.Reference.DRF.Stamped}

{include 2 FVMManual.Libraries.Memory.Binding.Reference.DRF.Stamped.Graph}

{include 2 FVMManual.Libraries.Memory.Binding.Reference.DRF.Stamped.Interleave}

{include 2 FVMManual.Libraries.Memory.Binding.Reference.DRF.Stamped.Accept}

{include 2 FVMManual.Libraries.Memory.Binding.Reference.DRF.Stamped.Whole}

## `FVM.Libraries.Memory.Binding.DRF.GraphAny`
%%%
tag := "bindings-memorybindingdrfgraphany"
%%%

DRF-SC on one graph with every source joint, under the rule for updates that read no write, with no
convexity hypothesis: with SC modes and no race, the rule puts every update that reads no write
first in coherence, and the graph is then consistent under coherence-only
({ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]).

- Theorems: {name}`FVM.Concurrency.Graph.UpdNoneOk.not_co`,
  {name}`FVM.Concurrency.Graph.UpdNoneOk.not_co_lock`,
  {name}`FVM.Concurrency.Graph.UpdNoneOk.first`,
  {name}`FVM.Memory.Binding.Coh.cons_of_catJ_any`, {name}`FVM.Memory.Binding.updNoneOk_iff_first`,
  {name}`FVM.Memory.Binding.sc_of_cohAny`, {name}`FVM.Memory.Binding.sc_of_rc11Any`,
  {name}`FVM.Memory.Binding.drf_sc_lockAny`.

Tests: `FVM.Tests.Memory.Binding.DRF.GraphAny`: the lost update, race-free with SC synchronisation
and rejected by SC, rejected by the rule; the graph that shows the theorem for any reading needs
convexity, rejected by the rule; and message passing into an SC update whose source is a plain
write, SC-consistent.

## `FVM.Libraries.Memory.Binding.DRF.Check`
%%%
tag := "bindings-memorybindingdrfcheck"
%%%

Whether a finite graph has a race, and whether it is in the fragment of the DRF-SC theorem, decided
by evaluation over the rows of bits of
{ref "graphs-and-models-fvmconcurrencymodelcheck"}[`Model.Check`], so that a language's tests prove
the hypotheses of the DRF theorems on a litmus graph: a data race under RC11's happens-before, a
race of either kind, every synchronising event SC with no two atomic accesses to one location
apart, and accesses convex in program order.

- Definitions: {name}`FVM.Memory.Binding.DRF.racyB`, {name}`FVM.Memory.Binding.DRF.racyAB`,
  {name}`FVM.Memory.Binding.DRF.scSyncB`, {name}`FVM.Memory.Binding.DRF.locsB`,
  {name}`FVM.Memory.Binding.DRF.convexB`.
- Theorems: {name}`FVM.Memory.Binding.DRF.raceFree_of_check`,
  {name}`FVM.Memory.Binding.DRF.racy_of_check`, {name}`FVM.Memory.Binding.DRF.raceFreeA_of_check`,
  {name}`FVM.Memory.Binding.DRF.racyA_of_check`, {name}`FVM.Memory.Binding.DRF.scSync_of_check`,
  {name}`FVM.Memory.Binding.DRF.not_scSync_of_check`,
  {name}`FVM.Memory.Binding.DRF.scModes_of_check`,
  {name}`FVM.Memory.Binding.DRF.accConvex_of_check`.

Tests: the tests of DRF-SC decide their graphs' hypotheses with it (`FVM.Tests.Memory.Binding.DRF`).

## `FVM.Libraries.Memory.Binding.DRF.Agreed`
%%%
tag := "bindings-memorybindingdrfagreed"
%%%

Races between accesses that agree ({ref "bindings-writes-that-agree"}[Writes that agree]): along a
rank in which program order and the causal edges go forward, a graph's re-choice is SC, every read
returning the same value, exactly when every read reads the latest write before it; a graph whose
conflicts an order orders but between accesses that agree, its reads coherent with the order, meets
that condition along any rank in which the order goes forward, a sufficient and coarser condition;
along a log's order every read reads the latest write before it, agreement asked only up to reads
that already do; and a binding's consistent runs with such a rank or such an order have an SC
re-choice.

- Definitions: {name}`FVM.Concurrency.Graph.AgreedW`, {name}`FVM.Concurrency.Graph.AgreedR`,
  {name}`FVM.Concurrency.Graph.Agreed`, {name}`FVM.Concurrency.Graph.OrderedBut`,
  {name}`FVM.Concurrency.Graph.CohWith`, {name}`FVM.Concurrency.Graph.rechoose`,
  {name}`FVM.Concurrency.Graph.OrderedButUpTo`, {name}`FVM.Concurrency.Graph.ReadsLatest`,
  {name}`FVM.Concurrency.Graph.AgreedOrder`, {name}`FVM.Memory.Binding.Binding.AgreedSC`.
- Theorems: {name}`FVM.Concurrency.Graph.sc_rechoose_of_readsLatest`,
  {name}`FVM.Concurrency.Graph.rechoose_wval_iff`, {name}`FVM.Concurrency.Graph.sc_rechoose_agreed`,
  {name}`FVM.Concurrency.Graph.exists_sc_agreed`, {name}`FVM.Concurrency.Graph.latestW_agreed`,
  {name}`FVM.Concurrency.Graph.latestW_agreedUpTo`, {name}`FVM.Concurrency.Graph.valLast_of_agreed`,
  {name}`FVM.Concurrency.Graph.sc_rechoose_of_valLast`,
  {name}`FVM.Concurrency.Graph.ReadsLatest.rval`,
  {name}`FVM.Memory.Binding.Binding.consRF_of_readsLatest`,
  {name}`FVM.Memory.Binding.Binding.consRF_of_agreed`; agreement:
  {name}`FVM.Concurrency.Graph.AgreedW.symm`, {name}`FVM.Concurrency.Graph.Agreed.symm`,
  {name}`FVM.Concurrency.Graph.AgreedW.wval_eq`, {name}`FVM.Concurrency.Graph.Agreed.wval_eq`,
  {name}`FVM.Concurrency.Graph.Agreed.rf_wval`; on a finite graph, decided:
  {name}`FVM.Concurrency.Graph.agreedW_iff`, {name}`FVM.Concurrency.Graph.orderedBut_iff`,
  {name}`FVM.Concurrency.Graph.orderedButUpTo_iff`, {name}`FVM.Concurrency.Graph.CohWith.of_events`.

Tests: `FVM.Tests.Memory.Binding.DRF.Agreed`: two writes that agree, then a reader after joining
both, whose re-choice is SC and reads from the other write, and the same with one write relaxed;
2+2W with values that agree, accepted by RC11 and not by SC, whose re-choice is SC, with program
order as an order that gives it; a read racing with a write of its source's value; a log with two
reads, each reading the latest write before it; a log in which two threads copy what they read into
one location, for every value, using the induction's hypothesis; load buffering of one value after
a thread wrote `1` to both locations, which no order serves and the exact form accepts; the toy
binding's consistent runs, with the transfer; and the same shapes with values that differ, where
program order leaves a conflict unordered.

## `FVM.Libraries.Memory.Binding.DRF.PoOrdered`
%%%
tag := "bindings-memorybindingdrfpoordered"
%%%

Race freedom by program order, the shape of a graph, and communication along program order, from
which SC and one source per read follow
({ref "bindings-race-freedom-by-program-order"}[Race freedom by program order]).

- Definitions: {name}`FVM.Concurrency.Graph.PoOrdered`, {name}`FVM.Concurrency.Graph.SameShape`,
  {name}`FVM.Concurrency.Graph.CommPo`, {name}`FVM.Memory.Binding.RaceRule.po`.
- Theorems: {name}`FVM.Concurrency.Graph.PoOrdered.of_shape`,
  {name}`FVM.Concurrency.Graph.PoOrdered.of_sameThread`,
  {name}`FVM.Concurrency.Graph.raceFreeR_iff_poOrdered`,
  {name}`FVM.Concurrency.Graph.CommPo.of_back`,
  {name}`FVM.Concurrency.Graph.CommPo.of_locCat`, {name}`FVM.Concurrency.Graph.CommPo.of_sc`,
  {name}`FVM.Concurrency.Graph.CommPo.of_hb`, {name}`FVM.Concurrency.Graph.CommPo.of_rc11`,
  {name}`FVM.Concurrency.Graph.CommPo.of_cohHb`,
  {name}`FVM.Concurrency.Graph.CommPo.ord_sub`, {name}`FVM.Concurrency.Graph.CommPo.causalAx_holds`,
  {name}`FVM.Concurrency.Graph.CommPo.sc_cons_iff`, {name}`FVM.Concurrency.Graph.CommPo.sc_of_cons`,
  {name}`FVM.Concurrency.Graph.CommPo.rf_latest`,
  {name}`FVM.Concurrency.Graph.CommPo.rf_none_latest`, {name}`FVM.Concurrency.Graph.rf_eq_of_shape`,
  {name}`FVM.Memory.Binding.raceFreeR_po_iff`,
  {name}`FVM.Memory.Binding.GraphProg.raceWitness_of_shape`.

Tests: `FVM.Tests.Memory.Binding.DRF.PoOrdered`: message passing through a join, race-free by
program order, SC, its read's source fixed by its shape under coherence-only, communication along
program order under SC, RC11 and coherence-only in its happens-before formulation; the same through
a barrier's phase instead of a join; two unordered writes of different values before a read, racy,
with two accepted graphs of one shape whose read has different sources and values.

## `FVM.Libraries.Memory.Binding.DRF.PoOrderedLogs`
%%%
tag := "bindings-memorybindingdrfpoorderedlogs"
%%%

DRF-SC over a binding's logs by program order, the `hdrf` link of the chain, for logs whose graphs
have the shape of SC graphs of the logs' label functions.

- Theorem: {name}`FVM.Memory.Binding.Binding.drfSc_of_shape`.

Tests: `FVM.Tests.Memory.Binding.DRF.PoOrderedLogs`: the theorem at the toy language bound to
coherence-only in its SC-per-location formulation, the obligation discharged by
{name}`FVM.Concurrency.Graph.CommPo.of_locCat`. `FVM.Tests.Memory.Binding.DRF.PoOrderedProg`: a
program whose main thread writes `x` and then spawns a thread that reads it, bound to coherence-only
and to RC11; every log of its runs consistent as a whole is race-free by program order, with
communication along it, and SC, the run invariant giving the shapes and the race freedom of its SC
executions.

## `FVM.Libraries.Memory.Binding.Bytes.Lab`
%%%
tag := "bindings-memorybindingbyteslab"
%%%

Byte labels: an access as one event per byte ({ref "bindings-byte-bindings"}[Byte bindings]).

- Definitions: {name}`FVM.Memory.Binding.ByteInit`, {name}`FVM.Memory.Binding.AccLoc`,
  {name}`FVM.Memory.Binding.AccessPointer`, {name}`FVM.Memory.Binding.AccLoc.of`,
  {name}`FVM.Memory.Binding.ByteLoc`, {name}`FVM.Memory.Binding.ByteMode`,
  {name}`FVM.Memory.Binding.ILab`, {name}`FVM.Memory.Binding.ILab.expand`.
- Theorems: {name}`FVM.Memory.Binding.ByteMode.untorn_eq`,
  {name}`FVM.Memory.Binding.ByteMode.untornAtomic`, {name}`FVM.Memory.Binding.ByteMode.orders_eq`.

## `FVM.Libraries.Memory.Binding.Bytes.Req`
%%%
tag := "bindings-memorybindingbytesreq"
%%%

The byte binding's requests, its two memories, the models and bindings indexed, and the obligations
that hold for every model.

- Definitions: {name}`FVM.Memory.Binding.BReq`, {name}`FVM.Memory.Binding.OneKey`,
  {name}`FVM.Memory.Binding.byteBinding`, {name}`FVM.Memory.Binding.BIx`,
  {name}`FVM.Memory.Binding.BIx.Ok`, {name}`FVM.Memory.Binding.BIx.sc`,
  {name}`FVM.Memory.Binding.BIx.rc11`, {name}`FVM.Memory.Binding.BIx.coh`,
  {name}`FVM.Memory.Binding.BTear`, {name}`FVM.Memory.Binding.BRace`,
  {name}`FVM.Memory.Binding.BRace.Ok`, {name}`FVM.Concurrency.SplitModel.withFin`,
  {name}`FVM.Memory.Binding.byteModel`, {name}`FVM.Memory.Binding.byteBind`.
- Theorems: {name}`FVM.Memory.Binding.keyIx_default`, {name}`FVM.Memory.Binding.BIx.sc_ok`,
  {name}`FVM.Memory.Binding.BIx.rc11_ok`, {name}`FVM.Memory.Binding.BIx.coh_ok`,
  {name}`FVM.Memory.Binding.BIx.Ok.withTear`, {name}`FVM.Memory.Binding.BIx.Ok.withUpd`.

Tests: `FVM.Tests.Memory.Binding.Bytes.Toy`: a toy instance of the byte binding; an index with no
tearing in coherence and every source joint, fit; the race rule with a condition on the whole run,
lawful on whole runs when one-thread graphs meet it. `FVM.Tests.Memory.Binding.Bytes.Untorn`: a
language whose aligned plain accesses of at most four bytes do not tear: one key for such a plain
write, a plain read torn in coherence rejected, kept over the atomic modes; and at the default
instance, the atomic key and the former model, by `rfl`.

{docstring FVM.Memory.Binding.byteBind}

## `FVM.Libraries.Memory.Binding.Bytes.Onto`
%%%
tag := "bindings-memorybindingbytesonto"
%%%

Decoder completeness of the byte bindings, over the accesses with one key per untorn request.

## `FVM.Libraries.Memory.Binding.Bytes.Extend`
%%%
tag := "bindings-memorybindingbytesextend"
%%%

Every request of the byte bindings has an answer, without tearing, with no tearing among joint
sources and with no tearing in coherence.

- Theorems: {name}`FVM.Memory.Binding.byteNTC_choose_nonempty`.

## `FVM.Libraries.Memory.Binding.Bytes.OneThread`
%%%
tag := "bindings-memorybindingbytesonethread"
%%%

One-thread agreement of the byte bindings, and the models fit for bytes.

- Definitions: {name}`FVM.Memory.Binding.ByteOk`.

## `FVM.Libraries.Memory.Binding.Bytes.Lawful`
%%%
tag := "bindings-memorybindingbyteslawful"
%%%

Lawfulness of the byte bindings, in order and on whole runs.

- Definitions: {name}`FVM.Memory.Binding.BOk`, {name}`FVM.Memory.Binding.BOkW`.
- Theorems: {name}`FVM.Memory.Binding.byteModel_ok`, {name}`FVM.Memory.Binding.byteBind_lawful`,
  {name}`FVM.Memory.Binding.byteNTC_ok`, {name}`FVM.Memory.Binding.byteNTC_okW`.

## `FVM.Libraries.Memory.Binding.Bytes.Rule`
%%%
tag := "bindings-memorybindingbytesrule"
%%%

The byte bindings under the race rule, whose racing read reads the initial byte, alone or with a
condition on the whole run beside it, lawful on whole runs, with the condition when one-thread
graphs meet it.

- Definitions: {name}`FVM.Memory.Binding.byteRule`, {name}`FVM.Memory.Binding.byteRuleW`.
- Theorems: {name}`FVM.Memory.Binding.byteBind_lawfulW`,
  {name}`FVM.Memory.Binding.byteRuleW_lawfulW`.

## `FVM.Libraries.Memory.Binding.Bytes.Race`
%%%
tag := "bindings-memorybindingbytesrace"
%%%

Race freedom and DRF-SC from the pool logic over byte labels, and the byte accesses of a step.

- Theorems: {name}`FVM.Memory.Binding.race_free_bytes`, {name}`FVM.Memory.Binding.drf_sc_bytesA`.

## `FVM.Libraries.Memory.Binding.Request.Basic`
%%%
tag := "bindings-memorybindingrequestbasic"
%%%

The requests, the guessing and sequential memories, the settings, the canonical accesses, the
request binding, also under the race rule, and the statement of its lawfulness. What it asks of a
model, a model fit for the admissible labels on whole runs, is in
`FVM.Libraries.Concurrency.Model.Extension.Fit`
({ref "graphs-and-models-fvmconcurrencymodelextensionfit"}[its section] in Graphs and models).

- Definitions: {name}`FVM.Memory.Binding.Request.Req`,
  {name}`FVM.Memory.Binding.Request.Req.updMode`,
  {name}`FVM.Memory.Binding.Request.Req.updateConst`, {name}`FVM.Memory.Binding.Request.Req.adm`,
  {name}`FVM.Memory.Binding.Request.Canon`, {name}`FVM.Memory.Binding.Request.Settings`,
  {name}`FVM.Memory.Binding.Request.binding`, {name}`FVM.Memory.Binding.Request.bindingRule`,
  {name}`FVM.Memory.Binding.Request.LawfulWStatement`.

## `FVM.Libraries.Memory.Binding.Request.Lawful`
%%%
tag := "bindings-memorybindingrequestlawful"
%%%

The request binding is lawful on whole runs for every model fit for the admissible labels:
extension by a sink, one-thread agreement, decoder completeness and errors; in order for a
truncation-exact one; under the race rule on whole runs, for a model that also reads only events.

- Theorems: {name}`FVM.Memory.Binding.Request.ext_req`,
  {name}`FVM.Memory.Binding.Request.seqRun_iff`, {name}`FVM.Memory.Binding.Request.one_thread_req`,
  {name}`FVM.Memory.Binding.Request.accOf_onto`, {name}`FVM.Memory.Binding.Request.binding_lawfulW`,
  {name}`FVM.Memory.Binding.Request.binding_lawful`,
  {name}`FVM.Memory.Binding.Request.bindingRule_racy`,
  {name}`FVM.Memory.Binding.Request.bindingRule_lawfulW`.

Tests: `FVM.Tests.Memory.Binding.Request`: the toy's modes through the request binding to
coherence-only, lawful on whole runs, also under the race rule with racing reads reading `0`, and
to SC, lawful in order; a model whose one-thread runs are nondeterministic, not fit on whole runs,
fit for the accesses it admits; an update whose mode depends on the value it reads, and graphs of
message passing through it checked against RC11.

## Using bindings
%%%
tag := "bindings-using-bindings"
%%%

:::table +header
*
  * you have
  * you get
  * how
*
  * a language's requests, a memory that guesses their choices, its sequential memory, and a
    model
  * a binding, lawful in order or on whole runs
  * {name}`FVM.Memory.Binding.Binding`; obligations {name}`FVM.Memory.Binding.Binding.Lawful` or
    {name}`FVM.Memory.Binding.Binding.LawfulW`
*
  * a memory of bytes, with modes, blocks and the initial byte
  * a binding to SC, RC11 or coherence-only, lawful on whole runs, and in order with SC or RC11, not
    under the race rule
  * {name}`FVM.Memory.Binding.byteBind`, {name}`FVM.Memory.Binding.byteBind_lawful`,
    {name}`FVM.Memory.Binding.byteBind_lawfulW`
*
  * a model of the language's own, the modes and locations it admits, and its settings, the race
    rule among them, which has no default
  * a binding of reads, writes, updates and fences, lawful on whole runs once the model is fit for
    the admitted labels, in order for a truncation-exact model, and under the race rule on whole
    runs when the model also reads only events
  * {name}`FVM.Memory.Binding.Request.binding`; obligation
    {name}`FVM.Concurrency.SplitModel.FitWOn`; {name}`FVM.Memory.Binding.Request.binding_lawfulW`,
    {name}`FVM.Memory.Binding.Request.binding_lawful`;
    {name}`FVM.Memory.Binding.Request.bindingRule`,
    {name}`FVM.Memory.Binding.Request.bindingRule_lawfulW`
*
  * a binding, and what a race does in the language
  * the binding judged under that rule
  * {name}`FVM.Memory.Binding.RaceRule.c11` or {name}`FVM.Memory.Binding.RaceRule.none`, then
    {name}`FVM.Memory.Binding.Binding.ofRule`; the race rule,
    {name}`FVM.Memory.Binding.Binding.raceVal`
*
  * a program whose steps make one request each
  * its pool program, and its behaviours in order, on whole runs, letter-first
  * {name}`FVM.Memory.Binding.Binding.prog`; {name}`FVM.Memory.Binding.Binding.Behaves`,
    {name}`FVM.Memory.Binding.Binding.BehavesW`, {name}`FVM.Memory.Binding.Binding.BehavesT`
*
  * the log of a pool run whose events carry the natural-number keys of their sources and of their
    writes, and a model of the relational language
  * whether the model accepts the graph of the whole run, decided by evaluation; for memories that
    start at `0`, SC with these initial values
  * {name}`FVM.Memory.Binding.poolGraph_eq_mkG`, {name}`FVM.Memory.Binding.rfList`,
    {name}`FVM.Memory.Binding.coList`, then {name}`FVM.Concurrency.Check.cons_of_check`;
    {name}`FVM.Memory.Binding.initB`, {name}`FVM.Memory.Binding.sc_of_checks`
*
  * a lawful binding
  * judging in order loses no consistent graph; the post-UB rule does not matter
  * {name}`FVM.Memory.Binding.Binding.corresponds`,
    {name}`FVM.Memory.Binding.Binding.rules_coincide`
*
  * a program over requests on a guessing memory with no state, one access per operation, bad joins
    of kind `ub`, a truncation-exact model that reads only events, the model's threads the pool's
  * the two judgements report the same undefined behaviour under truncation
  * {name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff`
*
  * a pool program started with one thread that requests no barrier and no rendezvous, its runs with
    undefined behaviour closed under re-orderings that keep each facet's order, and the same model
  * the same
  * {name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_of`; over whole steps acyclic along
    program order, reads-from and the causal edges,
    {name}`FVM.Memory.Binding.Binding.reports_stop_whole_iff_blocks_of`
*
  * a proof in the pool logic whose steps access what their thread owns
  * no reachable configuration about to race
  * {name}`FVM.Concurrency.PSpec.race_free_reach`
*
  * the same with the guard discipline and no reused cell
  * no data race in the graph of a run, under RC11's or SC's happens-before
  * {name}`FVM.Concurrency.PSpec.race_free_graph_modes`
*
  * a program whose memory logs no access, and an account of each step's accesses
  * the program logging them, with its proof
  * {name}`FVM.Concurrency.Prog.withLog`, {name}`FVM.Concurrency.PSpec.withLog`
*
  * a program's label functions, closed under closed prefixes and receptive, whose SC graphs are
    race-free
  * its graphs that RC11 accepts, with SC modes, are race-free and SC
  * {name}`FVM.Memory.Binding.drf_scA`; for a guarded proof whose runs realize them,
    {name}`FVM.Concurrency.PSpec.drf_scA_modes`
*
  * a binding to RC11 under the race rule, the race freedom of its executions under the rule that
    SC accepts but for the causal axiom, which the execution keeps, and RC11 accepts, and the
    conditions on each log
  * its logs consistent as a whole are race-free, read no racing value, and are SC
  * {name}`FVM.Memory.Binding.Binding.drf_sc_ruleAOf`, and its forms for behaviours
*
  * a proof of the sequential program, realizability, DRF-SC over the judged logs, the
    simulations, no graph error
  * the safety judgement
  * {name}`FVM.Memory.Binding.Binding.safe_of_chain`,
    {name}`FVM.Memory.Binding.Binding.safe_of_chain_pspec`,
    {name}`FVM.Memory.Binding.Binding.safe_of_chain_guarded`, or under the race rule
    {name}`FVM.Memory.Binding.Binding.safe_of_chain_rule`
*
  * the safety judgement, and a language's definition that leaves open which events of a faulting
    operation stay
  * the exact safety judgement; the two are one when no move that faults logs a memory event
  * {name}`FVM.Memory.Binding.Binding.Safe.exact`,
    {name}`FVM.Memory.Binding.Binding.safe_iff_exact_of_fixed`
*
  * a log that the race rule over coherence-only accepts, with the three conditions of the
    plain-races theorem
  * the rule over RC11 accepts it too
  * {name}`FVM.Memory.Binding.Binding.raceVal_wcons_iff_of_plainRaces`
*
  * a view of block liveness in the labels, and a reuse rule
  * address reuse judged on the graph of every prefix
  * {name}`FVM.Memory.Binding.Binding.addrOk`
:::
