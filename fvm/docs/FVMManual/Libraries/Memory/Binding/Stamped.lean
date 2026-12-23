import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Time-stamped executions" =>
%%%
tag := "bindings-time-stamped-executions"
%%%

Some memory models have no coherence order. They judge an execution through time stamps: the
events' stamps are totally ordered (`tot`), a happens-before order comes with the execution and lies
inside `tot`, and a read takes each location it reads from one write, not necessarily the last
before it in `tot`. Two reads of one location may then disagree on which write came last, and a
racing read may even take a write later in `tot`. A language whose binding judges its runs under
sequential consistency, while its semantics is such a model, needs to know what its reads that are
not racing return. The library answers for any such execution, with no language in its terms
({name}`FVM.Memory.Binding.StampedExec`): what the interleaving in `tot` order gives them. An
execution of this kind is not a graph (there is no coherence to build communication from), so the
laws of {ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure] do not apply; the
theorem here is per read and per location.

*The growing memory, this section's running example* (`FVM.Tests.Memory.Binding.DRF.Stamped`).
Location `0` is a memory's length and location `1` a byte of its data; time stamps are the event
numbers. Thread `0` initialises the length to `1` (event `0`) and the byte to `0` (event `1`), and
happens before everything. Thread `1` grows the memory by an atomic update of the length from `1`
to `2` (event `2`). Thread `2` checks the length without synchronising (event `3`), then reads
the byte (event `4`); both reads take the initial writes. The check reads the initial length
although the grow lies between them in `tot`: no coherence forbids it.

*The execution.* A _time-stamped execution_ has time stamps, happens-before (transitive, inside
`tot`), the locations each event reads and writes, a _synchronisation relation_ between events,
symmetric and transitive, for the pairs that synchronise (two atomic accesses to the same bytes,
say), and the write from which each read takes each location. This relation plays the part that
acting together plays in a race rule; it relates pairs of events, where the `sync` of the laws of
{ref "bindings-drf-sc-for-any-race-measure"}[DRF-SC for any race measure] is a set of events. In
the example it relates the grow to itself only, so no two events of the example synchronise; that
pair changes no verdict, since the conditions and races that follow read the relation only between
two different events.

An execution is _valid_ ({name}`FVM.Memory.Binding.StampedExec.Valid`) when each read `r` takes each
location `x` from another event `w`, a write of `x`, under two conditions:
- _happens-before consistency_: `r` does not happen before `w`; if `r` and `w` synchronise, `w`
  happens before `r`; and no other write to `x` lies between `w` and `r` in happens-before, hiding
  `w` from `r`;
- _no synchronising write in between_ ({name}`FVM.Memory.Binding.StampedExec.ScLastVisible`): when
  `w` happens before `r`, no write `w'` to `x` that comes after `w` synchronises with `r` or with
  `w`, in these three cases:
  1. `w'` lies between `w` and `r` in `tot`, and `w` synchronises with `r`: `w'` does not
     synchronise with `r`;
  2. `w'` comes after `w` in happens-before and before `r` in `tot`: `w'` does not synchronise with
     `r`;
  3. `w'` comes after `w` in `tot` and happens before `r`: `w'` does not synchronise with `w`.

The second condition makes synchronising accesses behave as under an interleaving; it says nothing
about a read and a write that neither synchronise nor are ordered.

*The latest write.* Two events race at `x` as in {ref "bindings-what-a-race-does"}[What a race
does], with the execution's happens-before as the order and synchronisation as acting together: both
access `x`, one writes it, happens-before orders neither, and they do not synchronise
({name}`FVM.Memory.Binding.StampedExec.DataRace`). A read is _racing at_ `x` when two among it and
the writes to `x` it may see race at `x`, the writes it may see being those it does not happen
before and that no write to `x` hides from it in happens-before. The theorem: a valid read that is
not racing at `x` takes `x` from the latest write to `x` before it in `tot`
({name}`FVM.Memory.Binding.StampedExec.read_tot_latest`).

The proof first finds that the source `w` happens before the read: otherwise the two would race or
synchronise, and happens-before consistency makes a synchronising source happen before its read. It
then takes a write `w'` to `x` between `w` and the read in `tot`, and the read not racing at `x`
rules it out in each of two cases:
- `w'` happens before the read. Then a write `m` to `x`, `w'` or one after it in happens-before,
  happens before the read with no write to `x` between them, so the read may see `m`. Happens-before
  orders `m` and `w` neither way, so the two synchronise, which case 3 forbids.
- `w'` does not happen before the read. Then the read may see `w'`, and nothing orders the two, so
  they synchronise. Case 2 forbids it when `w'` comes after `w` in happens-before; otherwise `w'`
  and `w` are unordered and synchronise too, so `w` synchronises with the read by transitivity, and
  case 1 forbids it.

The proof uses no coherence and no acyclicity.

*Exempt locations.* A language may have a location on which races are allowed, as the length in the
example: a bounds check reads it without synchronising while another thread grows the memory. The
execution then has races, and a theorem that asks for none says nothing. DRF-SC with exempt
locations ({name}`FVM.Memory.Binding.StampedExec.drf_sc_except`) asks of a valid execution only that
every race be at an exempt location, and gives that every other location is sequentially consistent:
each read of it takes the latest write to it before the read in `tot`. With nothing exempt it is
DRF-SC for one execution ({name}`FVM.Memory.Binding.StampedExec.drf_sc`). An exempt location is not
an exempted access of a race rule ({ref "bindings-what-a-race-does"}[What a race does]): its races
still race, and the theorem says nothing about its reads. In the example every race is at the
length (the check against the grow); so the byte is sequentially consistent, and the length is
not.

What a racy read of an exempt location still knows is a bound. The length's writes are ordered by
happens-before and grow along it, so a read of the length takes at least the value of every write
that happens before it ({name}`FVM.Memory.Binding.StampedExec.read_ge_of_chain`); in the example,
the check reads at least the initial length.

*On a graph.* A binding judges a run by its graph, under its race rule
({ref "bindings-what-a-race-does"}[What a race does]), so a theorem about an execution reaches the
binding once the execution's races are the graph's. The execution is _on_ a graph under a rule
({name}`FVM.Memory.Binding.StampedExec.OnGraph`) when a map sends each access, an event with a
location it accesses, to a graph event: one to one on the accesses to each location and onto the
graph's accesses, keeping what each access reads and writes, with synchronising as acting together
under the rule. The map takes the location as well as the event because an event of the execution
may access several locations under one time stamp, where a graph event accesses one.

Happens-before is not part of the map, since a binding's rule builds its order from the graph.
When the rule's order relates two accesses to one location only where happens-before does, the
execution's races and racing reads are among the graph's: every data race of the execution is a
race of the graph, and every read racing in the execution is a racing read of the graph. When,
conversely, happens-before relates two such accesses only where the rule's order does, the graph's
races and racing reads are among the execution's. With both inclusions, the execution's racing
reads are the graph's under the rule ({name}`FVM.Concurrency.Graph.RacyReadR`).

The first direction is the one DRF-SC needs: a valid execution on a graph whose races are all at
exempt locations, under a rule whose order lies inside happens-before at the other locations, is
sequentially consistent at those locations
({name}`FVM.Memory.Binding.StampedExec.OnGraph.drf_sc_except`). In the example, on a graph of its
three threads under a rule that carries the execution's happens-before over to the graph, every race
of the graph is at the length, so the byte is sequentially consistent through the graph. Under a
rule whose order relates every two events, the graph has no race, yet the length is not sequentially
consistent: the inclusion is needed.

*The run.* A language that binds such a model to sequential consistency, its racing reads given
any value and judged on whole runs, needs every valid execution to be a run its binding accepts.
The run performs the execution's events, with its values, in a _rank_ that orders them as the time
stamps do ({name}`FVM.Memory.Binding.StampedExec.Rank`): one number per graph event, agreeing with
`tot` between two accesses to one location, with program order and the causal edges going forward.

What remains to choose is which reads name a source, and the choice is circular: a read racing in
the run must name none, and whether a read races depends, through the rule's order, on which reads
name one. For a set of reads, give exactly those reads their latest writes in the rank as sources;
the run's _sourced reads_ ({name}`FVM.Concurrency.Graph.runSrc`) are the least set that contains
every read not racing in the graph so obtained. The rule's order _grows with the sources_
({name}`FVM.Memory.Binding.RaceRule.RfMono`) when giving more reads a source, with the same events
and coherence, removes no edge from it; then a read is sourced exactly when it does not race with
the sourced reads given their sources. A rule of C11's shape grows with them when its release
sequence reads neither coherence nor values, as both of RC11's do
({name}`FVM.Memory.Binding.RaceRule.C11.rfMono`).

Sourcing the execution's own non-racing reads instead would not do. A read of the execution may
race with one write and synchronise with another, which gives happens-before an edge; in the run it
takes the latest write before it, or none, and the edge may be lost, so a read that happens-before
orders through it may race in the run.

When the rule's order lies inside happens-before once the execution's non-racing reads take their
sources ({name}`FVM.Memory.Binding.StampedExec.HbInside`), the sourced reads do not race in the
execution, so each takes in the run the write it takes in the execution, the latest before it in
`tot`. The run is then accepted
({name}`FVM.Memory.Binding.StampedExec.OnGraph.run_accepted`): its graph is well formed, its racing
reads name no source, and once given the values of their latest writes it is the graph of the
interleaving in the rank, sequentially consistent since every edge of program order, communication
and the causal order goes forward in the rank. In the example, the check races and names no source,
the read of the byte takes the initial byte, and in the interleaving the check reads the grown
length.

*Whole runs.* A binding judges a program by its whole runs
({ref "bindings-the-whole-run-judgement"}[The whole-run judgement]). What a language supplies to
judge its model's executions by them is one structure
({name}`FVM.Memory.Binding.StampedExec.RunBy`): the graph of an execution's run with its values, the
map of its accesses, the rank, the rule's order inside happens-before once the execution's
non-racing reads take their sources, and a run of the program whose graph is the run's, its sourced
reads naming their sources and the others none. The last is the language's own: how a read names its
source depends on its threads and memory, and no generic statement gives it. The tests meet it for
one execution of the toy language of the binding tests, whose reads name the key of their source
through the oracle.

Then the execution's run is a whole run the binding accepts
({name}`FVM.Memory.Binding.StampedExec.RunBy.accepted`), and DRF-SC holds over the program's whole
runs: if every whole run the binding accepts has its races at exempt locations only, every valid
execution the program runs is sequentially consistent at every other location
({name}`FVM.Memory.Binding.StampedExec.RunBy.drf_sc_except`). In the tests, the toy language's
program whose first read races with a write of another thread runs an execution in which that read
takes a write older than the latest; the theorem then gives an accepted whole run that races at that
location.

Whole-run DRF-SC may give fewer locations than the theorem on one execution. The run may source
fewer reads than the execution's non-racing ones, and then race where the execution does not. In
the tests, a read that synchronises with one write and races with a later one takes the later in
the run, so the order the synchronisation gave is lost, and a read it ordered races in the run at a
location where the execution is sequentially consistent.

*Limits.*
- The program's run of each execution is the language's to show; the library gives it for no
  language.
- The map asks two accesses to one location to synchronise exactly when they act together, and
  synchronising is transitive: a rule whose acting together is not transitive on the accesses to one
  location, such as a scoped rule under which being not apart is not transitive, has no execution
  on a graph where transitivity fails.
- Under the rule that a sourceless read may take any value
  ({name FVM.Concurrency.Sourceless.anyValue}`Sourceless.anyValue`), a run whose
  reads name no source and come, in an order of the run, before every write to their location is
  accepted whatever values they read. A program that synchronises through reads-from has such runs,
  and they race, so the hypothesis of DRF-SC over whole runs fails for it. A language with
  initialising writes can judge under
  {name FVM.Concurrency.Sourceless.forbidden}`Sourceless.forbidden` instead, under which the tests'
  run is accepted too.
- The theorems need every read of the execution to take each location it reads from some write,
  and judge finite runs: whether a read races can depend on a write arbitrarily later, so an
  infinite run is not judged through its closed prefixes.
- A rule whose order may lose an edge when a read gains a source, one that reads from-reads, is not
  covered.
- The step cannot go through the program's sequentially consistent runs alone: on the program whose
  racing reads justify themselves ({ref "bindings-drf-sc"}[DRF-SC]), every such run reads `0`,
  writes nothing and has no race, yet the two conditions let each read take the other thread's
  write, later in `tot`, and read `1`.
