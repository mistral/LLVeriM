# FVM

FVM, the formal virtual machine, is a Lean 4 library that gives low-level languages their meaning
directly in Lean, as deep embeddings, and proves theorems about their programs once, for every
language built on it. It has a core of generic layers, from loops and their program logic up to a
memory, which every semantics built on FVM uses, and libraries beside it, such as threads that
share a memory, which a semantics uses only if it needs them. Both depend on a language only
through what it supplies: type classes for what a type fixes, structures for what varies per
program (a frame semantics `FrameSem`, the memory's lens `Memory.Lens`, the pool's program
`Concurrency.Prog`), and an event step.

FVM is the Lake package `fvm`, in this folder, `fvm/`, of the repository `mistral/LLVeriM`;
each language built on FVM is a package of its own beside it (`../README.md`). The paths below are
relative to this folder.

## Documentation

The FVM manual is written for reviewers and maintainers, and for those who build a language on FVM.
It has two parts: the core (the main ideas of the design, one chapter per layer and one on the
bases, each an explanation, then a reference) and the libraries (a chapter per library, one for the
graphs and the models together); then a chapter on working on FVM, one on building a language on
FVM, the credits and a glossary. Its source is in `docs/`; `docs/README.md` says how to build it
locally. The cases in which this release answers otherwise than the standard or the system it
follows are listed in the sections "Known wrong answers of this release" of the chapters on the
operating system and on the weak memory models, and in two sections on what a library leaves open:
in the chapter on graphs and models (sourceless reads in a model that filters coherence) and in the
chapter on the graph of a pool run (a rendezvous quit).

## Contents

FVM's code is under `FVM/`, and a module's name is its path from this folder, with dots for
slashes. `FVM/Core/` holds the core, `FVM/Libraries/` the libraries, `FVM/Tests/` the tests
of the core and of each library, and `FVM/Validations/` the libraries' validations:
`FVM.Core.Machine.Frame` is `FVM/Core/Machine/Frame.lean`, and its tests are
`FVM.Tests.Core.Machine.Frame`; the library `IEEEFloat` is `FVM.Libraries.IEEEFloat`, with its tests
in `FVM.Tests.IEEEFloat` and its validation in `FVM.Validations.IEEEFloat`.

The Lake library `FVM` holds the core: the layers of the formal virtual machine that every
semantics built on FVM uses, each importing only the lower layers. The manual's part The core
(`docs/FVMManual/Core.lean`) lists the layers, lowest first, with their modules and what each gives;
`scripts/layers.py` holds their order and checks every import against it. The tests are in
`FVM.Tests.Core`, and the manual documents every layer. In doc comments,
`(docs: <chapter>, "<section>")` names a chapter of the manual and a section heading in it. The
rules for changes are `CONTRIBUTING.md`.

A library is a part of FVM that a semantics need not use; the core is what every semantics uses. FVM
is for low-level languages, whose semantics always have a memory, so the memory layer is in the
core; a sequential language uses no concurrency, so the execution graphs and memory models, the pool
of threads and their logics are libraries. Libraries sit beside the core: each has its own root
module and tests, may build on some of the layers and on libraries before it, and `FVM` never
imports one (`CONTRIBUTING.md`, "Libraries"). A library checked by experiments against an outside
reference also has a validation, which holds the experiments and checks their recorded results
(`CONTRIBUTING.md`, "Tests and validation"):

- `IEEEFloat`: IEEE 754 binary floating point (formats and encodings, rounding in every mode, the
  exception flags and the operations) over Lean's `Float.Model`. It imports only `Init`. Its
  validation, `FVM.Validations.IEEEFloat`, checks it against reference tables that
  `FVM/Validations/IEEEFloat/scripts/gen.py`, a model of IEEE 754-2019 on exact rationals written
  independently of the library, computes.
- `FrontendKit`: what a front end that checks a program needs, whatever its language: the SHA-256
  digest of a program text, dominators, natural loops and reducibility of a control-flow graph, the
  checking monad, programs as literals of a proof file, and coded tables that the kernel checks fast
  (provisional). It imports `Init`, and `Lean` in one meta module.
- `TestKit`, provisional (no language uses it in this release): a compiled test runner's kit for a
  package's heavy checks, which an executable runs compiled instead of the build's interpreter: a
  case, the driver that a runner's `main` calls, `#guard_case`, a `#guard` that a runner runs and
  the build does not, and `#check_light_init`, the lint of a runner's imports. It imports `Init`
  and `Std`, and `Lean` in its two meta modules.
- `Concurrency.Graph`, in the group of the concurrency libraries: execution graphs, views of runs
  as per-thread label sequences with reads-from and coherence, finite, partial or infinite, the
  causal edges, the order every run puts on events that order nothing, and the graphs' prefixes,
  construction and linearizations. It imports the core up to the trace layer.
- `Concurrency.Model`: models of execution graphs, defined once over generic labels in a fragment
  of the cat language, SC, the causal axiom that every model of the libraries carries, a barrier's
  phases in them, accesses wider than a location (checks beside a model, no tearing in coherence
  among them, and a model's lift over accesses), the extension of a consistent graph that binding
  a language to a model needs, and a model decided on a finite graph by evaluation. It imports
  `Concurrency.Graph`.
- `Concurrency.Pool`: a pool of threads over one shared memory, whose run is one computation of the
  trace base with its events tagged by thread, judged whole by a model of runs; what follows
  undefined behaviour, and the exact verdict over the readings of what a faulting move did;
  re-orderings of runs, also those that keep the order of each facet of a thread (its own entry, or
  the claim to join or detach it) rather than of each thread; barriers and rendezvous; and an
  executable run that holds the shared memory once, so that compiled code can update it in place
  (checked by tests, not a theorem). It imports the core up to the memory layer, and
  `Concurrency.Graph` for how a drop, an arrival or a spawn synchronises.
- `Concurrency.PoolLogic`: a program logic for the pool's threads, whose specification and
  invariant are proved adequate once, for any number of threads, also for threads that meet at
  barriers, at rendezvous or at both, which redistribute their resources by the phase rule and the
  meeting rule. It imports the core up to the memory layer and `Concurrency.Pool`.
- `Concurrency.PoolGraph`: the graph of a pool run, read off the keys its events carry, with its
  causal edges forward in the run; the exactness of a memory that checks each step, for labelled
  runs; for the pool's own runs, that a run passes the check at every prefix exactly when its graph
  is well formed and consistent and its order follows program order and reads-from (that the pool
  loses no consistent graph is not proved); and graph models as models of runs. It imports the core
  up to the memory layer, `Concurrency.Graph` and `Concurrency.Pool`.
- `Memory.WeakModels`, in the group of the Memory libraries: weak memory models over the execution
  graphs of `Concurrency.Graph` (RC11, coherence-only, RVWMO and TSO) and C11's orderings, and their
  per-model theorems. It imports `Concurrency.Graph` and `Concurrency.Model`, so not the pool. Its
  validation, `FVM.Validations.Memory.WeakModels`, checks RC11, its C++20 variant and SC on 1,123
  C11 litmus tests against Dat3M and herd7 (herd7 has no C++20 variant and parses 1,122 of them),
  and coherence-only, which neither tool has, against their C11 model, with 45 disagreements that
  the validation explains; and RVWMO over whole accesses against herd7's mixed-size model of Arm.
  Its tests check RVWMO against the verdicts that the RISC-V litmus suite records, and five
  variants against verdicts derived by hand, and TSO against herd7's.
- `Memory.Races`, in the group of the Memory libraries: the clock pass, happens-before computed
  along a pool run one event at a time, and the races it finds; tested, not proved. It imports the
  pool's events (`Concurrency.Pool`) and the models' mode classifiers (`Concurrency.Model`).
- `Memory.Product`, in the group of the Memory libraries, provisional: two memories of one language
  state as one, through a lens onto the pair of two disjoint components; the product of two memory
  models with its laws; local triples lifted from one memory to the pair. It imports the core up to
  the memory layer and no library.
- `Memory.Binding`, in the group of the Memory libraries: bindings, what ties a graph model to a
  language's pool runs, judged through the pool graph, whose consistency is decided by evaluation;
  what a race does, a parameter of a binding; what a program does under one, on whole runs or in
  order, and the bridge from the first to the second: the two agree for a program that requests no
  barrier and no rendezvous and starts with one thread, when its runs are closed under re-orderings
  that keep each facet's order, the model is truncation-exact and reads only events, and the binding
  gives distinct threads distinct model threads; and a run that creates barriers or rendezvous
  re-orders into one judged in order under conditions on the run that the pool's runs are not all
  proved to meet; a race rule that gives a racing read the language's value, the DRF-SC theorems,
  race freedom from a proof in the pool logic, and the safety judgement, with the exact one over the
  readings of what a faulting move did. It imports the core up to the memory layer, the five
  concurrency libraries and `Memory.WeakModels`.
- `SyncObjects`: synchronisation objects over atomic operations (the mutex, the condition variable,
  the one-time-initialisation guard and the wait queue), the mutex's lock resource, a registry of
  initialised objects, and the allocator's rule for reusing heap storage. It imports the core up to
  the memory layer, `Concurrency.Pool`, `Concurrency.PoolLogic`, `Memory.WeakModels` for C11's
  orderings, `Memory.Races` for the clock pass, and `Memory.Binding` for its judgement of address
  reuse.
- `GpuKit`: the language-free half of a GPU kernel's launch (a launch's geometry and its threads'
  places, a launched thread's bookkeeping of its barriers and rendezvous and the key of an arrival,
  the host's launch skeleton, and the launch rule, which proves a launch run by the library's host
  program free of barrier, rendezvous and join faults from a specification of its threads and a
  protocol per barrier and rendezvous). It imports the five concurrency libraries.
- `OS`, provisional: the operating system under a process, Linux's: the kernel's state of a process
  (the descriptor table, open file descriptions, pipes, the file-system context, signals, futex
  queues and credentials), the kernel locations at which the kernel's code orders the system calls
  of two threads and how a call touches each, the environment's answers, a kernel critical section's
  specification and its runner, and the OS state as a memory model. It imports the core up to the
  memory layer, `Concurrency.Pool` for thread ids, `Memory.WeakModels` for C11's orderings, and
  `SyncObjects` for the wait queue's state. Its validation holds the native probe's recorded output,
  and `FVM/Validations/OS/scripts/` the probe, its runner and the recheck script of the constants
  and kernel readings.

Lean **v4.35.0**, with the libraries that ship with it (`Init`, `Std` and `Lean`) and no other
package; the checks also need a Git clone of the repository, whose tracked files the hygiene gate
reads, and `git` and Python 3.11 or later as `python3` on the `PATH`. Build and check, from this
folder:

```sh
lake build            # FVM, the libraries beside it, their tests and validation
lake test             # the tests and the validation, through the test driver AllTests
sh scripts/check.sh   # every check: the build, the compiled cases, the package check, the axiom,
                      # layer, hygiene and citation gates, and the gates' self-tests
```

## Requiring FVM

A language built on FVM requires FVM as a Lake package, `fvm`, from Git, in the repository's
folder `fvm/`, at the tag of a version (`CONTRIBUTING.md`, "Versions and tags"). Its
`lakefile.toml` has:

```toml
[[require]]
name = "fvm"
git = "https://github.com/mistral/LLVeriM.git"
rev = "fvm-v0.6.0"
subDir = "fvm"
```

its `lean-toolchain` is FVM's, and it commits the `lake-manifest.json` in which Lake records the
tag's commit. Its root module states the release it requires with `FVM.version`, declared in FVM's
root module `FVM.Core`: `example : FVM.version = "0.6.0" := rfl`, since a build holds one FVM, which
Lake picks without a word when two packages require different releases (`CONTRIBUTING.md`, "Keeping
languages in step"). Its modules import the layers and the libraries they use through their entry
modules, such as `import FVM.Core.Machine` or `import FVM.Libraries.Concurrency.Pool`, whose names
change only as a public declaration's do, listed with their replacement by the release that changes
them (`CONTRIBUTING.md`, "Versions and tags"), and Lake builds those modules and what they import,
not FVM's tests, validation or manual. `sh scripts/package.sh`, a stage of `scripts/check.sh`,
builds such a project from outside the repository. The manual's chapter Building a language on FVM
says what a language supplies, which libraries it picks and how a change it needs reaches FVM, and
builds a toy language step by step.

## Licence

FVM's code and text are under the repository's licence, Apache-2.0 (`../LICENSE`). Material from
other projects keeps its licence: `THIRD-PARTY.md` lists it, with the licence texts in
`LICENSES/`.
