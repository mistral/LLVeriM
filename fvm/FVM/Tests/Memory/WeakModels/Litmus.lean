import FVM.Tests.Memory.WeakModels.Litmus.MessagePassing0
import FVM.Tests.Memory.WeakModels.Litmus.MessagePassing1
import FVM.Tests.Memory.WeakModels.Litmus.StoreBuffering
import FVM.Tests.Memory.WeakModels.Litmus.LoadBuffering
import FVM.Tests.Memory.WeakModels.Litmus.TwoPlusTwoW

/-!
# The litmus suite on the library's models

Three modules: this one (message passing, store and load buffering, 2+2W),
`FVM.Tests.Memory.WeakModels.LitmusCo` (IRIW, the SC order, coherence, write-to-read causality),
`FVM.Tests.Memory.WeakModels.LitmusSync` (release sequences, thread creation and joins, sourceless
reads, and the mutants of RC11 that the suite tells apart from it). Each imports its parts, named by
their group of tests, as the validation's `FVM.Validations.Memory.WeakModels.LitmusSuite` does: a
verdict is a kernel decision, the decisions of one module run one after another, and small parts
build side by side. What parts share is in `FVM.Tests.Memory.WeakModels.Support` (the lemmas that
derive a verdict, `mpRA`, `sbRlx`) and in `FVM.Tests.Memory.WeakModels.LitmusBase` (the three tests
whose verdicts the mutants reuse); only `LitmusSync.Mutants` also imports parts of its own module.

This module's parts: `MessagePassing0`–`1`, `StoreBuffering`, `LoadBuffering`, `TwoPlusTwoW`.

Each test is a list of threads whose labels fix the values read; thread `0` is the initialising
thread (docs: graphs and models, "The initial state"): it writes `0` to every location with release
writes, then spawns the test's threads. A verdict is about **every** reads-from and coherence choice
(`FVM.Tests.Concurrency.Model.Check`): `verdict = some true` proves the outcome allowed,
`some false` forbidden. Locations: `x` is `0`, `y` is `1`.

Modes are the memory orders of C11 litmus tests (`Mo`, `FVM.Tests.Concurrency.Model.Support`).
Expected verdicts:

* SC, RC11 (release sequence `rs11`), and the C11 model of Dat3M (`c11.cat`, no no-thin-air axiom)
  for the coherence-only model in the happens-before formulation: Dat3M's runs on the C11 litmus
  tests of the suite `eg`, recorded by the library's validation
  (`FVM/Validations/Memory/WeakModels/scripts/litmus/results/dat3m-eg.tsv.gz`, `PASS` allowed,
  `FAIL` forbidden, under the models `sc`, `rc11` and `c11`; docs: weak memory models, "The litmus
  suite"). `c11.cat` is not RC11 without `acyclic (po ∪ rf)`. It differs in its SC axiom (`scp`
  instead of `psc`) and its release sequence (the standards', contiguous in coherence; `RC11.rs11`
  is not); a non-atomic read must read a visible side effect and coherence is restricted to atomic
  locations (`NaRf`), where the library treats every access alike and leaves races to the libraries
  that bind a language to a model; and in Dat3M no release sequence continues through another
  thread's update, since Dat3M splits an update into two events. The `c11` verdicts cited here are
  of tests none of these touches (no non-atomic access, no update in a release sequence, no
  same-thread release sequence), and they coincide; the
  cross-check against the tools (`FVM.Validations.Memory.WeakModels.LitmusSuite`) lists the tests
  where they do not (`RACE+na`, `arfna`, `MP+rel+rmw+acq`).
* RC11 with the release sequence `rs20`: Dat3M's runs of `rc11-cpp20.cat`, the model `rc11-cpp20` of
  the same recorded runs.
* Coherence only, SC per location: the coherence tests are what SC per location forbids; it admits
  load buffering (`FVM.Tests.Memory.WeakModels.Coh`).
* Verdicts that follow from another model's are derived, not recomputed: RC11 is coherence-only plus
  no-thin-air (`Coh.rc11_iff`), and the release sequence `rs20` weakens `rs11`
  (`RC11.cons20_of_cons11`); so an outcome RC11 allows, the coherence-only model and RC11 with
  `rs20` allow, and an outcome either of those forbids, RC11 forbids (`cohOf11`, `rc20Of11`,
  `forbid11OfCoh`, `forbid11Of20`, in `FVM.Tests.Memory.WeakModels.Support`).
* Thread creation and joins: program order includes the spawn, join and spawn-join edges (docs:
  graphs and models, "Program order across threads"); the expected verdicts are derived by hand
  (`FVM.Tests.Memory.WeakModels.LitmusSync.ThreadCreation0`–`2`).

**Credits.** That the coherence tests are what SC per location forbids is from J. Alglave, L.
Maranget, M. Tautschnig, "Herding Cats: Modelling, Simulation, Testing, and Data Mining for Weak
Memory", TOPLAS 36(2), 2014, §4.3; the expected verdicts of this module's parts are Dat3M's (docs:
credits, "Weak memory models").
-/
