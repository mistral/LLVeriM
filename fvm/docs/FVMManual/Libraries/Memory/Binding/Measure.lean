import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "DRF-SC for any race measure" =>
%%%
tag := "bindings-drf-sc-for-any-race-measure"
%%%

The DRF-SC theorems ({ref "bindings-drf-sc"}[DRF-SC]) are about races measured with RC11's
happens-before, over RC11 or, under the race rule, coherence-only. A language whose model is not
RC11, an instruction set's, say, needs the theorem over its own notion of race. The library
states it over any _race measure_: a race rule ({name}`FVM.Memory.Binding.RaceRule`) read only
through its order {name FVM.Memory.Binding.RaceRule.hb}`hb` and its
{name FVM.Memory.Binding.RaceRule.together}`together`. Two accesses race under a measure as under
any rule ({name}`FVM.Concurrency.Graph.RaceR`), and a graph in which no two do is _race-free_ under
it ({name}`FVM.Concurrency.Graph.RaceFreeR`).

The theorem holds under two hypotheses, H1 and H2, stated in *From one graph to a program*, which
the language proves for its model and measure. The library proves both for RC11 under C11's measure,
on graphs whose synchronising accesses are SC, and for TSO, for "total store order", the model of
x86 processors and of RISC-V's Ztso extension ({ref "graph-models-tso-total-store-order"}[TSO, total
store order] in Weak memory models), under RVWMO's measure, on graphs with acyclic program order
whose modes are in TSO's fragment ({ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]). It
proves H1 alone for RVWMO, among graphs with acyclic program order, under a measure of its own. Five
laws, one of which asks the measure to be transitive, give H1 with SC's conditions on values,
sources, update atomicity and the causal axiom; a language whose measure is not transitive must
prove H1 another way.

The measure is a second value of the type, apart from the binding's rule, for the reason
{ref "bindings-what-a-race-does"}[What a race does] gives for RC11's own notion of race: the rule
says what a race does, the measure which programs count as race-free. For C11's shape the two
coincide; for an instruction set whose rule is that nothing races
({name}`FVM.Memory.Binding.RaceRule.none`) they cannot, since under that rule every program is
race-free, and DRF-SC would be false for any model that allows an outcome SC forbids.

*On one graph.* SC ({ref "graphs-and-models-sequential-consistency"}[Sequential consistency]) asks,
besides values, sources, update atomicity and the causal axiom, that program order and
communication (`com`: reads-from, coherence and from-reads) have no cycle. Five laws give that on a
race-free graph ({name}`FVM.Memory.Binding.DrfLaws`). Besides the measure's order `hb`, they speak
of two things the language chooses when it proves them for its model: `sync`, the events that may
meet unordered without racing (every access that acts together with another is one; for RC11, on
graphs whose synchronising accesses are all SC, the SC accesses and fences), and `so`, an order
among them that the model keeps acyclic (for RC11, its partial SC order):

:::table +header
*
  * law
  * what it says
*
  * 1
  * program order is inside `hb`
*
  * 2
  * every communication edge is inside `hb`, or joins two `sync` events and is inside `so`
*
  * 3
  * `hb` is transitive and irreflexive
*
  * 4
  * `so` relates `sync` events only, and `hb` between two `sync` events is an `so` path
*
  * 5
  * `so` is acyclic
:::

Under the laws `po ∪ com` is acyclic ({name}`FVM.Memory.Binding.DrfLaws.acyclic`), so a graph whose
reads take their sources' values, that meets SC's rule for reads with no source write (forbidden,
or any value: {ref "graphs-and-models-models-in-a-relational-language"}[Models in a relational
language]), keeps update atomicity and meets the causal axiom is SC-consistent
({name}`FVM.Memory.Binding.DrfLaws.sc_cons`).
The proof follows a cycle and replaces each stretch of `hb` between two `sync` events by an `so`
path, which gives a cycle of `hb` or of `so`; laws 3 and 5 forbid both. Law 2 combines three facts
({name}`FVM.Memory.Binding.DrfLaws.ofParts`): race freedom, by which the measure orders, one way or
the other, each communication edge whose ends are not both `sync`; the measure never running against
a communication edge; and `so` containing the communication edges between two `sync` events.

RC11, on race-free graphs whose synchronising accesses are SC, meets the laws with its
happens-before, its SC events (accesses and fences) and its partial SC order, and its own
graph-level theorem is this argument ({ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]
says why RC11 meets them); the tests derive that theorem from the laws
(`FVM.Tests.Memory.Binding.DRF.Laws`). No law mentions `po ∪ rf`, so the graph-level theorem the
laws give holds also for models whose graphs may have a `po ∪ rf` cycle, such as load buffering's;
only the step to a program needs more, as the limits that close this section say.

*RVWMO's measure.* {ref "graph-models-rvwmo-an-ordering-model"}[RVWMO], RISC-V's weak memory model,
meets the laws ({name}`FVM.Memory.Binding.Rvwmo.drfLaws`) with the measure
`(po ∪ [RL] ; rfe ; [AQ])⁺`: program order, and a releasing write read by an acquiring read of
another thread. Two accesses act together when both are sequentially consistent, as
{name FVM.Concurrency.ModeClass.sc}`sc` classifies them (read-modify-writes and exclusive accesses
that carry an annotation, and the load-acquire and store-release of the Zalasr extension;
{name}`FVM.Memory.Binding.RaceRule.rvwmo`); they are `sync`. RVWMO's _main axiom_ asks that its
_preserved program order_, the pairs of each thread's accesses it keeps in order, have no cycle with
coherence, from-reads and reads-from between threads
({ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an ordering model]); `so` is the main axiom's
relation, transitively closed, between `sync` accesses.

A path of the measure that synchronises leaves its first access in program order towards a
releasing write, passes from each acquiring read to the next releasing write in program order, and
reaches its last access in program order from an acquiring read. The preserved program order
contains each of these stretches: it puts every access before a later releasing one, and an
acquiring read before every later access. A synchronisation edge is reads-from between threads,
and two sequentially consistent accesses in program order are in the preserved program order too.

So the measure between two accesses is program order or a path of the main relation, and a cycle of
the measure through synchronisation is a cycle of the main axiom. A cycle of program order alone is
another matter. Program order has edges between threads too, from a spawn to the spawned thread,
from a thread to its join and across a barrier, and none of RVWMO's axioms orders them: a graph
whose two threads spawn each other is consistent, and its measure has a cycle. The laws hold on
graphs whose program order is acyclic, as well-formed thread creation makes it, and graph-level
DRF-SC for RVWMO ({name}`FVM.Memory.Binding.Rvwmo.graphDrfSc`) is H1 among those graphs.

*What a measure leaves out.* Race freedom must still say something. A transitive measure whose order
contains coherence, reads-from and from-reads orders every two conflicting accesses of a well-formed
graph, so every well-formed graph is race-free under it. _Store buffering_, where each of two
threads writes one location and then reads the other's initial value, is then race-free, consistent
under any model that allows it, and not SC, so graph-level DRF-SC fails. A model's own ordering
relation fails the same way when it orders plain accesses through reads-from, as
{ref "graph-models-rvwmo-an-ordering-model"}[RVWMO], RISC-V's weak memory model, does with
`(ppo ∪ rfe)⁺`: under it _load buffering_, where each thread reads the location the other writes
after its read and takes the other thread's write, is race-free, consistent and not SC. The tests
check both on RVWMO's graphs (`FVM.Tests.Memory.Binding.DRF.Lift`).

So a measure should order accesses by program order and synchronisation only, never through
communication between accesses that do not synchronise: advice drawn from these failures, which the
library does not check. It has a cost, which is a limit of DRF-SC: code whose accesses are all plain
and ordered only by fences is racy under such a measure, since
{name FVM.Memory.Binding.RaceRule.together}`together` sees two labels, not the fences around them.
Under RVWMO's measure, release and acquire accesses that are not sequentially consistent cost the
same: in message passing, the run where the acquiring read of the flag comes before the releasing
write leaves the two flag accesses unordered, so the program is racy (the tests), much as RC11's
theorem covers only graphs whose synchronising accesses are SC. DRF-SC says nothing about such
code; its runs are those its model allows, judged by the binding as any others.

*From one graph to a program.* The program-level theorem
({name}`FVM.Memory.Binding.GraphProg.drf_sc_of_witness`) composes two hypotheses. H1 is the
graph-level theorem for the model ({name}`FVM.Memory.Binding.GraphDrfSc`): every graph it accepts
that is race-free under the measure is SC-consistent. H2 is the _race witness_
({name}`FVM.Memory.Binding.GraphProg.RaceWitness`): every racy graph of the program that the model
accepts has a racy SC graph of the program. If the SC graphs of a program are race-free under the
measure, H2 makes every graph of it that the model accepts race-free, and H1 makes it SC-consistent.
For one program, H2 is the race-free half of that conclusion and no more
({name}`FVM.Memory.Binding.GraphProg.raceWitness_iff`), so the theorem has content when H2 comes,
for every program at once, from a property of the model's graphs.

*The prefix route* gives such a property ({name}`FVM.Memory.Binding.PrefixWitness`): every racy
graph the model accepts has a closed prefix for whose labels there is a racy SC graph, with exactly
those labels, or with those labels but one last read of a thread returning another value, a read of
a kind the route names. The program contains those labels, by its two properties
({ref "bindings-receptive-reads"}[Receptive reads]), so H2 follows for every program whose receptive
reads include those the route may give another value
({name}`FVM.Memory.Binding.GraphProg.raceWitness_of_prefix`). A model and a measure that meet the
route's own thirteen laws, apart from the five above, have the property
({name}`FVM.Memory.Binding.PrefixLaws.prefixWitness`;
{ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]): TSO under RVWMO's measure does
({name}`FVM.Memory.Binding.Tso.prefixLaws`). RC11 under C11's measure, among the graphs
whose synchronising accesses are SC, has the property and meets H1
({name}`FVM.Memory.Binding.RaceRule.C11.prefixWitness`;
{name}`FVM.Memory.Binding.RaceRule.C11.graphDrfSc`, which is
{name}`FVM.Memory.Binding.sc_of_rc11_raceFreeA` read as H1), so the DRF-SC theorem for programs
({name}`FVM.Memory.Binding.drf_scA`) is an instance of this one;
{ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved] gives RC11's racy SC graph.

*Limits.* The prefix route may fail where every racy closed prefix contains a `po ∪ rf` cycle: a
closed prefix that keeps one event of the cycle keeps all of it, so the first race is not found on a
smaller graph, and when the cycle's reads take values that only the cycle's writes give, no SC graph
has those labels. Load buffering, racy under program order as the measure, is such a graph (the
tests).

For RVWMO under its measure, H2 fails under a binding whose modes do not cite control dependencies:
an access's mode names the earlier events of its thread that it depends on, and the language
decides which ({ref "graph-models-rvwmo-an-ordering-model"}[RVWMO, an ordering model]). Let each
of two threads initialise a location, read it, and, only if it read `1`, write `1` to the location
the other thread reads. In every SC graph both reads return `0` and no thread writes the other's
location, so the graph is race-free; with the writes' control dependencies uncited, RVWMO accepts
the racy graph where both reads read `1` from the other thread's write, and the program has no race
witness. No RISC-V program has that graph: every branch on a loaded value is a syntactic control
dependency, and the preserved program order puts the store after it. With the dependencies cited,
the same program has a race witness and is DRF-SC (the tests).

For RVWMO the library proves H1, among graphs whose program order is acyclic, and its lift to a
program that has a race witness ({name}`FVM.Memory.Binding.Rvwmo.drf_sc_of_witness`). For one
program that lift adds nothing to H1: the witness is the race-freedom half of the conclusion.
Program-level DRF-SC for RVWMO needs the witness for every program whose modes cite their
dependencies, from a property of RVWMO's graphs; the prefix route does not give it, since it already
fails on plain load buffering, and the library proves no other route, nor a counterexample.

Which accesses act together follows {name FVM.Concurrency.ModeClass.sc}`sc`. herd7, the simulator
of memory models whose verdicts the tests of Weak memory models compare with
({ref "graph-models-how-the-models-are-checked"}[How the models are checked]), reads the litmus
suite's `lw.aq` and `sw.rl` under its model of RVWMO as release-consistent only, not as the Zalasr
extension's sequentially consistent instructions. Code synchronised through accesses classified so
counts as racy under RVWMO's measure.

Under the race rule, with C11's measure, the library proves DRF-SC over coherence-only by another
theorem, not through H2: its hypothesis ranges over the rule's SC executions, and its witness
re-chooses the coherence order ({name}`FVM.Memory.Binding.drf_sc_ruleA_coh`,
{ref "bindings-how-drf-sc-is-proved"}[How DRF-SC is proved]). That RC11 meets the five laws is
proved only in the tests.
