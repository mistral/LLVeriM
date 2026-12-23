# Contributing to FVM

FVM implements the core and the libraries that the FVM manual in `docs/` describes. **The code and
the sources it cites are the truth.** When the manual disagrees with them, the manual is wrong: fix
it, or report the discrepancy (what the manual says, what the code shows), rather than silently
following it.

This repository is a copy of the maintainers' own repository at each release tag (`../README.md`,
"Contributions and maintenance"). Changes, their pull requests and CI happen there: the workflows
that this file names, under `.github/workflows/`, are not copied here. Here, report a problem or
propose a change in an issue, and a security vulnerability privately, as `../SECURITY.md` says.

## Layout

FVM is the Lake package `fvm`, in the folder `fvm/` of the repository `mistral/LLVeriM`; the
languages built on FVM are packages of their own beside it. The paths of this file are relative to
`fvm/`, and its commands run there. The repository's `../AGENTS.md` lists the rules that every
change follows, and what a language package's own `AGENTS.md` holds.

FVM's code is under `FVM/`, and a module's name is its path from `fvm/`, with dots for slashes.
`FVM/Core/` holds the core, `FVM/Libraries/` the libraries, `FVM/Tests/` the tests of the core and
of each library, and `FVM/Validations/` the libraries' validations:
`FVM.Core.Machine.Frame` is `FVM/Core/Machine/Frame.lean`, and its tests are
`FVM.Tests.Core.Machine.Frame`; the library `IEEEFloat` is `FVM.Libraries.IEEEFloat`, with its tests
in `FVM.Tests.IEEEFloat` and its validation in `FVM.Validations.IEEEFloat`.

| path | content |
|---|---|
| `FVM/Core/` | the core of the formal virtual machine, what every semantics built on FVM uses, in layers, which `scripts/layers.py` lists, lowest first, and the manual's core part presents (docs: core). Nothing here depends on a particular language. |
| `FVM/Tests/Core/` | tests, mirroring the library (`FVM/Tests/Core/Machine/Frame.lean` tests `FVM/Core/Machine/Frame.lean`) |
| `FVM/Libraries/R/`, `FVM/Tests/R/`, `FVM/Validations/R/` | a library `R` beside the core, with root module `FVM.Libraries.R`, its tests, and, for a library with experiments, its validation (see "Libraries" and "Tests and validation"); a group of libraries shares a folder (`FVM/Libraries/Group/Name/`, `FVM/Tests/Group/Name/`, `FVM/Validations/Group/Name/`) |
| `FVM/Libraries/IEEEFloat/`, `FVM/Tests/IEEEFloat/`, `FVM/Validations/IEEEFloat/` | the library `IEEEFloat`: IEEE 754 binary floating point, imports only `Init`; its validation holds the reference tables computed from IEEE 754-2019, and `FVM/Validations/IEEEFloat/scripts/gen.py` their generator |
| `FVM/Libraries/FrontendKit/`, `FVM/Tests/FrontendKit/` | the library `FrontendKit`: a front end's toolkit (digest, dominators, natural loops and reducibility, checking monad, programs as literals, coded tables), imports `Init`, and `Lean` in `FVM.Libraries.FrontendKit.Literal` |
| `FVM/Libraries/TestKit/`, `FVM/Tests/TestKit/` | the library `TestKit`, provisional: a compiled test runner's kit (a case, the driver that a runner's `main` calls, `#guard_case`, and the lint of a runner's imports, `#check_light_init`), imports `Init` and `Std`, and `Lean` in `FVM.Libraries.TestKit.GuardCase` and `FVM.Libraries.TestKit.LightInit` |
| `FVM/Libraries/Concurrency/Graph/`, `FVM/Tests/Concurrency/Graph/` | the library `Concurrency.Graph`, in the group `Concurrency`: execution graphs, finite, partial or infinite, their causal edges, the order every run puts on events that order nothing, and their prefixes, construction and linearizations, imports the core up to the trace layer |
| `FVM/Libraries/Concurrency/Model/`, `FVM/Tests/Concurrency/Model/` | the library `Concurrency.Model`, in the group `Concurrency`: models of execution graphs in a fragment of the cat language, SC, the causal axiom that every model of the libraries carries, a barrier's phases in them, accesses wider than a location (checks beside a model, no tearing in coherence among them, and a model's lift over accesses), the extension of a consistent graph, and a model decided on a finite graph by evaluation, imports `Concurrency.Graph` |
| `FVM/Libraries/Concurrency/Pool/`, `FVM/Tests/Concurrency/Pool/` | the library `Concurrency.Pool`, in the group `Concurrency`: a pool of threads over one shared memory, judged whole by a model of runs, what follows undefined behaviour and the exact verdict over the readings of what a faulting move did, re-orderings of runs, also those that keep the order of each facet of a thread (its own entry, or the claim to join or detach it) rather than of each thread, barriers and rendezvous, and an executable run in place, imports the core up to the memory layer and `Concurrency.Graph` |
| `FVM/Libraries/Concurrency/PoolLogic/`, `FVM/Tests/Concurrency/PoolLogic/` | the library `Concurrency.PoolLogic`, in the group `Concurrency`: a program logic for the pool's threads, adequate for any number of threads, also at barriers (the phase rule), at rendezvous (the meeting rule) and at both, imports the core up to the memory layer and `Concurrency.Pool` |
| `FVM/Libraries/Concurrency/PoolGraph/`, `FVM/Tests/Concurrency/PoolGraph/` | the library `Concurrency.PoolGraph`, in the group `Concurrency`: the graph of a pool run, read off the keys its events carry, with its causal edges forward in the run, and graph models as models of runs, imports the core up to the memory layer, `Concurrency.Graph` and `Concurrency.Pool` |
| `FVM/Libraries/Memory/WeakModels/`, `FVM/Tests/Memory/WeakModels/`, `FVM/Validations/Memory/WeakModels/` | the library `Memory.WeakModels`, in the group `Memory`: weak memory models over the execution graphs of `Concurrency.Graph` (RC11, coherence-only, RVWMO, TSO) and C11's orderings, imports `Concurrency.Graph` and `Concurrency.Model`, so not the pool; its validation holds the litmus suite, and `FVM/Validations/Memory/WeakModels/scripts/litmus/` its generator, tool runners and pins, and recorded verdicts |
| `FVM/Libraries/Memory/Races/`, `FVM/Tests/Memory/Races/` | the library `Memory.Races`, in the group `Memory`: the clock pass, happens-before computed along a pool run one event at a time, and the races it finds, imports the pool's events (`Concurrency.Pool`) and the models' mode classifiers (`Concurrency.Model`) |
| `FVM/Libraries/Memory/Binding/`, `FVM/Tests/Memory/Binding/` | the library `Memory.Binding`, in the group `Memory`: bindings, what ties a graph model to a language's pool runs, the consistency of a run's graph decided by evaluation, what a race does as a parameter of a binding, what a program does under one, on whole runs or in order, and the bridge from the first to the second, under conditions on the run for runs that create barriers or rendezvous, a race rule that gives a racing read the language's value, the DRF-SC theorems, race freedom from a proof in the pool logic, and the safety judgement and the exact one over the readings of what a faulting move did, imports the core up to the memory layer, the five concurrency libraries and `Memory.WeakModels` |
| `FVM/Libraries/Memory/Product/`, `FVM/Tests/Memory/Product/` | the library `Memory.Product`, in the group `Memory`: one lens onto two disjoint components of a language state whose writes commute, the product of two memory models with its laws, and local triples lifted from one memory to the pair, imports the core up to the memory layer |
| `FVM/Libraries/SyncObjects/`, `FVM/Tests/SyncObjects/` | the library `SyncObjects`: synchronisation objects (mutex, condition variable, one-time-initialisation guard, wait queue) over atomic operations, a registry of initialised objects, and the allocator's rule for reusing heap storage, imports the core up to the memory layer, `Concurrency.Pool`, `Concurrency.PoolLogic`, `Memory.WeakModels`, `Memory.Races` and `Memory.Binding` |
| `FVM/Libraries/GpuKit/`, `FVM/Tests/GpuKit/` | the library `GpuKit`: the language-free half of a GPU kernel's launch (a launch's geometry and its threads' places, a launched thread's bookkeeping of its barriers and rendezvous and the key of an arrival, the host's launch skeleton, and the launch rule, which proves a launch free of barrier, rendezvous and join faults from its threads' specifications), imports the five concurrency libraries |
| `FVM/Libraries/OS/`, `FVM/Tests/OS/`, `FVM/Validations/OS/` | the library `OS`: the operating system under a process (the kernel's state of a process, the kernel locations at which Linux's code orders the system calls of two threads and how a call touches each, the environment's answers, a kernel critical section's specification and its runner, and the OS state as a memory model), imports the core up to the memory layer, `Concurrency.Pool`, `Memory.WeakModels` and `SyncObjects`; its validation holds the native probe's recorded output, and `FVM/Validations/OS/scripts/` the probe, its runner and the recheck script of the constants and kernel readings |
| `AllTests.lean` | the test driver of `lake test`: imports the tests of the core and of every library, and every library's validation |
| `AllCases.lean` | the root of FVM's compiled test runner `fvm-cases` (`lake exe fvm-cases`): imports the modules whose `#guard_case`s it runs, and runs the lint `#check_light_init` on them when built |
| `scripts/` | `check.sh` (every check), `package.sh` (FVM required from Git by a project outside the repository), `axioms.sh` (the axiom gate), `layers.py` (the layer gate), `hygiene.py` (whitespace, line endings, toolchains, proof escapes, version texts), `citations.py` (the citations of the manual), `api.py` (the public declarations and modules removed since the previous tag) |
| `docs/` | the FVM manual, for reviewers and maintainers: a part on the core (the main ideas, a chapter per layer, each an explanation, then a reference, and one on the bases); a part with a chapter per library; then working on FVM, building a language on FVM, credits, and a glossary; `docs/README.md` says how to build it, the repository's writing guide `../WRITING.md` and `docs/WRITING.md` how to write it |

Namespaces: `FVM` for the core, by layer group ("Names"), and `FVM.R` for a library `R`, except the
concurrency libraries, which declare in `FVM.Concurrency`; the tests and the validations declare in
the names of their modules: `FVM.Tests.Core.*` for the core's tests, `FVM.Tests.R.*` and
`FVM.Validations.R.*` for a library's. A library's declaration that extends a type of the core or
of another library and is called with dot notation keeps that type's namespace.

Frozen base modules (change them only deliberately, in a change of their own: every layer builds on
them): `FVM/Core/Order.lean` (`BindAdm`, the `ExceptT` `MonoBind` bridge) and `FVM/Core/Iter.lean`
(`iter`, `kont`, `iter_unfold`, the prefixed-point rule, `monotone_iter`).

A new module goes into its aggregator (`FVM/Core/Machine.lean` for `FVM/Core/Machine/X.lean`):
`lake build` builds only what the roots of the package's libraries import.

## Rules for every change

- **Lean v4.35.0 and the libraries that ship with it (`Init`, `Std`, `Lean`) only.** No Mathlib, no
  other dependency.
- **No `sorry`, no axioms.** Every constant of every module of the core, the libraries, their
  tests and their validation (theorems, definitions, opaques, instances, inductive types, private
  and auxiliary names) uses only `propext`, `Classical.choice` and `Quot.sound`: the axiom gate of
  `scripts/check.sh` must pass. A test closed by an axiom shows nothing. Hence no `bv_decide` and
  no `native_decide`, in the tests either. `decide`, `simp`, `omega` and `grind` are fine. Tests
  may use `#guard` and `#eval`. A test that shows a definition failing elaborates it inside
  `withoutModifyingEnv`: a failed definition that `#guard_msgs` consumes is still added, closed by
  `sorry`.
- **No warnings.** `lakefile.toml` sets `warningAsError`, so a warning fails `lake build`, in the
  library and the tests alike. For `FVM` and every library it also turns on Lean's
  `linter.missingDocs`: every public definition, structure and inductive type, with its fields and
  constructors, has a docstring.
  Test helpers need none.
- **Elegant over clever.** Small definitions with one job; `@[simp]` lemmas that state normal forms;
  no copy-paste between cases (factor a helper); names that say what a thing *is*. A proof longer
  than its statement deserves a second look for a missing lemma.
- **Docstrings explain why**, in the style of the existing files: what a definition means, where
  the manual describes it or which source it follows, and any non-obvious choice. No restating of
  names. `(docs: <chapter>, "<section>")` names a chapter of the manual, by its citation name in
  `docs/README.md` (its title without a leading "The", in lower case), and a section heading in
  it, such as `(docs: machine layer, "FVM.Core.Machine.Frame")` or
  `(docs: program-logic layer, "Jumps as exceptions")`. `scripts/citations.py` checks that both
  exist.
- **Credit borrowed ideas.** An idea taken from other work is credited in the module doc, in a
  `**Credits.**` paragraph, and in the manual's Credits chapter, which the paragraph cites, such as
  `(docs: credits, "Lean")`. A declaration whose counterpart the source names also carries a
  one-line credit in its docstring.
- **Tests check what the proofs cannot.** A proved property needs no test. Tests check that:
  - every definition computes what is intended (`#guard` on concrete inputs);
  - every main theorem applies at a concrete monad: an `example` that discharges its hypotheses
    shows they can be met, and that instance search and `vcgen` find what the theorem needs;
  - the behaviour of Lean's tactics that a module relies on still holds (`#guard_msgs`);
  - compiled code updates a value in place, or builds a value once, where a module relies on it:
    an `#eval` under `#guard_msgs` reads the value's address before and after each update, or at
    two reads of the value built once, in `unsafe` code that only `#eval` runs and no definition or
    theorem uses (`FVM/Tests/Core/Trace/Exec.lean`, `FVM/Tests/Core/Memory/InPlace.lean`,
    `FVM/Tests/Concurrency/Pool/Run/InPlace.lean`,
    `FVM/Tests/Concurrency/Pool/Run/InPlace/LetterFirst.lean`; built once:
    `FVM/Tests/Concurrency/Pool/Basic.lean`, `FVM/Tests/Concurrency/Pool/Replay.lean`).

  The core's tests live in `FVM.Tests.Core` and a library `R`'s in `FVM.Tests.R` ("Libraries"), by
  default one test module per module, at the mirrored path. A module whose definitions and theorems
  another test module already exercises needs none of its own:
  `FVM/Tests/Core/Iteration/Laws.lean` covers `FVM.Core.Order` and `FVM.Core.Iter`.
- **Slow tests come in parts.** The proofs of one module are checked one after another. A test
  module that takes more than about 15 s to build imports parts of at most about 12 s,
  `X/<Group>.lean`, named by their group of tests, as the validation's generated suites are
  (`FVM/Tests/Memory/WeakModels/LitmusSync/`, `FVM/Validations/Memory/WeakModels/LitmusSuite/`).
  What several parts use goes into a support module rather than a chain of imports, so that the
  parts build side by side.
- **Import what the module uses, and nothing else.** No import is kept so that downstream modules
  get it for free. Aggregator modules (`FVM/Core.lean`, `FVM/Core/Machine.lean` and the like) are
  the only exception. Tactic syntax counts as a use: a module that runs `vcgen` imports
  `Std.Tactic.Do`.
- **Imports follow the layers.** A module imports only its own layer and lower layers. The layers,
  lowest first, are the rules of `scripts/layers.py`, and the manual's core part presents them
  (docs: core). The trace layer's event steps, `FVM/Core/Trace/Step*.lean`, which do not use the
  trace base `T`, are lower than the rest of `FVM/Core/Trace`. Within the effects layer,
  `FVM.Core.Effects.Oracle` imports only `Std.WP`, so that the choice layer's decoders
  (`FVM.Core.Choice.Decoders`), which import only it, build without the semantic monad and work over
  any base. A language built on FVM sits outside the layers: nothing in FVM imports it ("A change
  for a language").
- **A test imports only its layer and lower layers.** `FVM/Tests/Core/X` has the layer of
  `FVM/Core/X`.
- **Doc comments follow the layers too.** A lower layer's doc comments describe its items on their
  own terms, without the names of higher layers: the machine layer says "a base whose runs keep
  their events", not `T` or `SemT`. A relation between layers is stated on the higher side, and an
  aggregator module may keep one pointer to where the higher forms live.
- **A theorem about runs is stated on the lowest monad where it holds**: on `SemB ε σ B`, for every
  base with a result view (`FVM/Core/Machine/{View,Stack,StackLogic}.lean`), when it only says
  whether and how a run ended. Its forms on richer monads (such as `SemT` of the trace layer and
  `SemM` of the effects layer) are not shipped: a higher layer ships the bridges that lift it, and a
  form of its own only when a tactic needs it (a `@[spec]` triple for `vcgen`) or the statement is
  new there (docs: bases, "One theorem on four monads").
- **A new base's instances sit where the base is defined** (those of `Option` and of the log base
  sit with their type classes), and a new base gets a section of the manual's chapter on the bases
  and a column of its table (docs: bases, "What a base is").
- **`python3 -I scripts/layers.py` checks the layers**, tests included. A new module tree gets its
  layer, or its library's row, in that script.

## Names

The reasons, and the table of the abbreviations kept, are in the manual (docs: working on FVM,
"Code names").

- **New names spell out the Glossary's term**, in Lean's case conventions: `MoveFault`, a move
  that ends in a fault; `isSilenced`, whether a thread is silenced. A new name abbreviates only as
  a row of the code-names table does, and a new abbreviation comes with its row. A suffix marks a
  form of a concept, not an abbreviation: `…Bare` the form on the bare state, `…T` the threaded
  form of the memory layer, `…J` the pool's form under a judge, or, in the graphs and models and
  the weak memory models, the form among joint sources (`Graph.NoTearJ`, `RC11.catJ`; the memory
  layer's older `KeepsJ`, `KeepsJAll` and `ViaRunT.keepsJ` name a joint invariant `J`), `…B` on
  the name of a proposition or a relation the Boolean that decides it. Older names that abbreviate
  otherwise (`ArbRun`, `HbThr`) stay until a change renames them.
- **Namespaces by layer group.** The layers lower than the memory layer declare in `FVM`, the
  memory layer in `FVM.Memory`, and the concurrency libraries (`FVM/Libraries/Concurrency/`) in
  `FVM.Concurrency`. A declaration about a type goes in that type's namespace (`Cfg.init`,
  `IG.ofGraph`), so that dot notation finds it, and a lemma about a function is named after the
  function, in its namespace, also when the type or the function is another layer's or Lean's: the
  pool logic's `FVM.Memory.LTriple.withS`, the effects layer's `Functor.discard_tickRead`.
- **One parameter order per layer group.** A layer group's types take the type parameters of its
  central type in that type's order, each type the subset it has; a parameter the central type
  lacks keeps its place. In the libraries of the pool, the pool logic and the graph of a pool run,
  the central type is the pool program, `Prog σ μ ε E C R M`:
  `Thr σ μ E C R`, `Cfg σ μ E C R`, `Out σ μ ε E C R`, `Judge σ μ ε E C R M`,
  `PGhost X σ μ E C R Blk Loc Cell Info`. Their `variable` lines follow it, except that `μ` comes
  first where an instance argument needs it (`[MemModel μ …]`). In the lower layers the central
  type is the monad, `SemM ε σ E` (`EPost ε σ E`), and its bases keep its order (`SemT ε σ E`,
  `SemB ε σ B`). A statement then writes its variables in one order, and, the variables being
  distinct, an argument out of place is a type mismatch wherever the statement relates two of
  these types.
- **Docstring forms**, for new docstrings and those a change rewrites: a field's or a
  constructor's docstring is a lowercase fragment that reads after its name ("the thread's id:
  …"); a module's main definitions and theorems open with a bold headline
  (`/-- **A pool specification** …`). Older docstrings in other forms stay until rewritten.

## Libraries

A library is a part of FVM that a semantics may not use; the core is what every semantics built on
FVM uses (docs: libraries). FVM is for low-level languages, whose semantics always have a memory, so
the memory layer is in the core; a sequential language uses no concurrency, so the execution graphs
and memory models, the pool of threads and their logics are libraries, the group `Concurrency`. A
library sits beside the core: it builds on some of the core's layers, or on none, and on libraries
before it, and the core never imports it (docs: working on FVM, "Libraries and imports"). A library
`R` has:

- its code in `FVM/Libraries/R.lean` and `FVM/Libraries/R/`, in the namespace `FVM.R` (the concurrency
  libraries in `FVM.Concurrency`); its tests in `FVM/Tests/R.lean` and `FVM/Tests/R/`, in
  `FVM.Tests.R`, mirroring the library as `FVM/Tests/Core/` mirrors `FVM/Core/`; and, if it has
  experiments, its validation in `FVM/Validations/R.lean` and `FVM/Validations/R/`, in
  `FVM.Validations.R` ("Tests and validation"). Its Lake libraries are `R`, `RTests` and
  `RValidation`, without the dots of `R`, with the roots `FVM.Libraries.R`, `FVM.Tests.R` and
  `FVM.Validations.R`. A group of libraries shares a folder (`FVM/Libraries/Group/Name/`) and, but
  for the group `Concurrency`, a namespace prefix (`FVM.Group.Name`), and has no module of its own;
  its libraries declare nothing directly in the prefix, which for the Memory libraries is the memory
  layer's namespace, `FVM.Memory`;
- a row of `LIBS` in `scripts/layers.py`: the packages it may import, the highest layer of the core
  it may import, the libraries, listed before it, that it may import, the libraries, listed before
  it, whose modules (not their tests) its tests may also import (`test_libs`, for a comparison the
  library itself does not need, as the tests of `Memory.Races` compare the clock pass with RC11's
  happens-before), its meta modules, the only modules that may also import `Lean`, and whether it
  has experiments. `Lean` goes in a row's
  packages only if every module may import it; otherwise the modules that need it are the row's
  meta modules.

The layer gate checks these rules, and no order inside a library, since Lean refuses import cycles:

- the core, its tests included, imports no library, no library's tests and no validation;
- a library's module imports only its packages, its own modules, the core's modules up to the layer
  of its row, and the libraries of its row, and never a test module;
- a library's test may also import the library's tests, the core's tests up to that layer, and the
  tests of the libraries of its row, and the modules of the libraries of its `test_libs`;
- a library's validation may import what its tests may, the library's tests included, and only the
  test driver imports it from outside;
- only a meta module and its counterparts in the tests and the validation import `Lean`, and only
  they and the library's umbrellas import a meta module or the umbrella of a library that has one;
- nothing in FVM, the test driver included, imports a language ("A change for a language").

### Adding a library

A new library `R` changes these places, in one change, so that the gates check it whole (docs:
working on FVM, "Adding a library"):

1. its code and tests, and its validation if it has experiments;
2. `lakefile.toml`: two `lean_lib` entries, `R` with Lean's `linter.missingDocs` and `RTests`, and a
   third, `RValidation`, if the library has one, all in `defaultTargets`, named without the dots of
   `R`, with the roots `FVM.Libraries.R`, `FVM.Tests.R` and `FVM.Validations.R`, as the comment
   there shows;
3. `scripts/layers.py`: a row of `LIBS`, after the libraries it imports, with `experiments=True`
   for a library with a validation;
4. `AllTests.lean`: an import of `FVM.Tests.R`, and of `FVM.Validations.R` if there is one, so that
   `lake test` builds them;
5. the manual: a chapter `docs/FVMManual/Libraries/<Name>.lean`, included by
   `docs/FVMManual/Libraries.lean`, or a chapter `docs/FVMManual/Libraries/<Group>/<Name>.lean`
   included by its group's part `docs/FVMManual/Libraries/<Group>.lean`, whose tag goes in
   `groupTags` of `docs/Main.lean` so that each of its chapters is a page of its own; in
   `docs/README.md`, a row in the table of chapter files, a row in the table of citation names, and
   its tag; a section of the Credits for the ideas it takes from other work, with its works in the
   references, and an import of `FVM.Libraries.R` in `docs/FVMManual/Credits.lean` when the section
   names the library's declarations;
6. `README.md` and this file: the library in their descriptions of the code.

`scripts/layers.py` fails until steps 2 to 4 agree, and `scripts/citations.py` until step 5 gives
each citation in the library's comments its chapter and heading. The axiom and citation gates need
no change: `scripts/check.sh` gives the axiom gate the roots that `python3 -I scripts/layers.py
--roots` prints, and the citation gate reads every file outside `docs/`.

## Tests and validation

Regression tests and validation are kept apart (docs: working on FVM, "Tests and validation").

- **Regression tests** check that the code still does what it did. They are fast, need nothing but
  Lean, and run in every build and every gate, but `#guard_case`s, which the compiled runner runs
  (`lake exe fvm-cases`, the gate's stage `cases`). An expected value written by hand is a test,
  even when it comes from an outside reference.
- **Validation** is an experiment against a reference independent of the library (tables that a
  script computes from a standard's text, herd7, Dat3M, a running Linux kernel), which grounds the
  trust that the semantics agrees with that reference on the cases run; for the operating system,
  that the kernel readings the library's rows follow agree with it. Experiments need tools outside
  Lean (Python, herd7 and Dat3M, a Linux machine), so their results are recorded. A library with
  experiments has `FVM.Validations.R` beside `FVM.Tests.R`: the generators and tool runners
  (`FVM/Validations/R/scripts/`), the tool pins, the recorded results, and the Lean modules that
  check the recorded verdicts. It may import what the tests may, and the library's tests for
  shared support; outside it, only `AllTests.lean` imports it.
- **The gate checks the recorded verdicts only**: `lake build` and `lake test` build the
  validation, and no experiment runs. Rerunning an experiment is a separate script, under
  `FVM/Validations/R/scripts/`, whose docstring or README says how.
- **FVM's tests are not API.** A test module, its declarations and its toy machines, memories and
  fixtures may be renamed, split, moved or removed in any release, with no deprecated alias and no
  entry among the breaking changes. A language imports none of them, and the layer gate checks it
  ("Language packages"): a checker or a theorem that a language needs moves into the library, with
  its docstring, and a toy or fixture that a language's tests want is copied there. A declaration
  that leaves a test module for the library is named by its library name in FVM's own tests too:
  no test namespace re-exports it.

## Building and checking

```sh
lake build               # the core, the libraries, their tests and validation (checked when built)
lake test                # the tests and the validation, through the test driver AllTests
lake exe fvm-cases       # the #guard_case cases, compiled, through the runner AllCases
sh scripts/check.sh      # every check below, one line each
```

`check.sh` runs these stages, in order:

- `build`: `lake build --wfail`, which fails on any warning;
- `cases`: `LEAN_ABORT_ON_PANIC=1 lake exe fvm-cases`, FVM's compiled test runner: the
  `#guard_case`s of the modules that `AllCases.lean` imports, each timed; a panic stops it. Building
  the runner runs the lint `#check_light_init` on its imports (docs: test kit, "What a runner
  imports");
- `package`: `sh scripts/package.sh`, in which a Lake project outside the repository requires
  FVM from Git, in the repository's folder `fvm/`, at a commit and at the tag of its version, and
  builds a module that imports a layer of the core and a library ("Versions and tags");
- `axioms`: the axiom gate, `sh scripts/axioms.sh` on every root that
  `python3 -I scripts/layers.py --roots` prints (the core, the libraries, their tests and
  validation); every constant goes through the kernel again and uses only the standard axioms, each
  name is defined by one module, and the gate lists, without failing on them, the constants a build
  trusts without proof: each `opaque` (declared so, a `partial def`, or set by `initialize`), whose
  value no proof unfolds, and each `@[extern]` or `@[implemented_by]` constant, whose compiled code
  is not the definition the proofs see;
- `layers`: the layer gate, `python3 -I scripts/layers.py`, which also checks the libraries'
  imports, that `lakefile.toml` and `AllTests.lean` agree with its table of libraries, and that an
  executable of `lakefile.toml` imports each module that declares a `#guard_case`;
- `hygiene`: `python3 -I scripts/hygiene.py`: no trailing whitespace, a final newline and LF line
  endings in every tracked text file of FVM and of the repository's own (at its top and under
  `.github/`), no tab in a Lean file, and `docs/lean-toolchain` identical to `lean-toolchain`; no
  `native_decide`, `decide +native`, `bv_decide` or `debug.skipKernelTC` in a Lean file outside its
  comments and strings (an `example` leaves no constant for the axiom gate to check); and every
  `rev = "fvm-v…"` and `FVM.version = "…"` of the two READMEs, this file and the manual naming the
  version of `lakefile.toml`;
- `citations`: `python3 -I scripts/citations.py`: every `(docs: <chapter>, "<section>")` names a
  chapter of the manual and a heading of that chapter;
- `self-tests`: each gate (axioms, layers, hygiene, citations, and `api.py`) with `--self-test`,
  which plants violations and fails if the gate misses one.

It runs every stage even after a failure, prints one line per stage, and exits 1 if any stage
failed. While you work, `lake build` is enough: building a test module runs its `#guard`s, and a
warning fails the build; its `#guard_case`s run only in the runner, `lake exe fvm-cases` (stage
`cases`). Before you push, run `sh scripts/check.sh`. Each `lake build` runs up to
one `lean` process per CPU (at least 0.5 GB each), so run one build at a time on a shared machine.
Lake and Lean count the CPUs that the host reports, even in a container limited to fewer, unless
`LEAN_NUM_THREADS` gives the number: set it to the CPUs you have.

## A change for a language

A language built on FVM is a Lake package of its own ("Language packages"). It changes FVM's shared
code only through FVM's own changes, under every rule of this file (docs: building a language on
FVM, "Changing FVM for a language"):

- **What goes into FVM** is what another language could use and what can be said without the
  language's name: a parameter of a type class or a structure, a definition or a theorem about
  FVM's types, a module, a library. What only one language needs stays in its package: its syntax
  and front end, its instances of FVM's type classes and its values of FVM's structures, and its
  proofs about its programs.
- **A language declares nothing in FVM's namespaces**: its rules about its own instances live in
  its own namespace, so that a name that FVM adds never meets one of the language's ("Versions and
  tags", "A change breaks requirers"). What a language needs under FVM's names, such as a way to
  read its pointers as locations, is FVM's own change.
- **No copy.** A language never builds on a patched copy or a fork of FVM, and never carries its own
  changes to FVM's files: it proposes each as a change to `fvm/`. Its fixes would not reach the
  other languages, nor FVM's reach it.
- **Used before it is merged, or provisional.** A change that a language asks for may be merged
  before the language requires it and before it is shown to use each piece, so that a release line
  that several languages share is not blocked on one of them. Such a change enters as provisional
  ("Versions and tags", "Stability tiers"): a release may change or remove it without an alias, and
  the tag lists that as a break. Where a branch of the language builds against the change's branch
  and uses it where it asked for it, the pull request links that branch, and that is the better
  evidence that the form is right. A lemma whose hypotheses the language cannot prove, or a
  parameter it does not set, serves nobody; one that the language never uses may be removed, as
  any provisional piece may. A generic piece, one that serves any language and can be said without a
  language's name, such as a library, a module, a definition or a theorem about FVM's types, or a
  proof tool, that no language has asked for yet may be merged without a user. Such a piece is
  merged so that languages need not each write it; since no language has shown that it can use it,
  it enters as provisional in the same way, so that a version may still change its form once a
  language uses it. Either kind is tested on toys and explained in the manual like any other change,
  and the pull request that merges it adds it to the list of provisional pieces.
- **Tested and explained in FVM.** FVM never imports a language, so the change is tested on a toy
  instance in FVM's tests, and explained in its chapter of the manual. Its pull request says which
  language needs it and why, and links the language's branch where one builds against it, or, for
  a generic piece, that no language has asked for it yet, what it serves and which kind of language
  could use it; its code and text name no language.
- **Prefer what keeps requirers building:** a new module or library, or a new declaration that is
  neither an instance nor a `@[simp]` lemma, rather than a renamed or restated declaration
  ("Versions and tags"). A field with a default breaks fewer requirers than one without, only those
  that build the type's values or match them by position (`⟨…⟩`), not those that write them with
  `where` or `{ … }`, but it still counts as a change that breaks requirers.
- **A language's choice has a named default, or none.** Where a language's definition decides what
  FVM cannot (a classifier of errors, a reading of synchronisation, a flag the standard leaves to
  the implementation), FVM gives a default only when one reading is neutral: one that
  over-approximates what a language may leave undefined, or the reading the library held before the
  choice existed. The rule covers the choices that decide a verdict: an error's kind, a reading of
  synchronisation, an implementation-defined result, such as IEEEFloat's min/max rules
  (`MinMaxRule`), the binding's `flagErr` and `postUB`, and the pool's kinds (`PoolKinds`). It
  leaves out the defaults that say a feature is absent, of a field that describes a type
  (`ModeClass`'s fields describe a mode type) or of a hook a language may fill (`Prog.ext`,
  `ThreadSem.enter`), and the parameters of a proof, which scope or strengthen an obligation and
  change no verdict (the binding's `adm` and `wake`, `GraphProg.rcv`). The default is a named
  definition whose docstring says why it is the default (`Prog.defaultKind`, `BarFail.defaultKind`,
  `PoolKinds.default`, `MinMaxRule.defaultSNaN`, `Binding.defaultPostUB`,
  `FVM.IEEEFloat.Config.riscv`), and every field or parameter default points at it, never at a
  literal of its own: `<Owner>.default<Field>` for one field's default, `<Type>.defaultKind` for a
  kind by reason, `<Type>.default` for a whole record, or the name of whose choice it copies
  (`Config.riscv`). A record whose fields are each a choice names each field's default, and its
  named default collects them as `{}` (`Config.defaultTininess`, `Config.riscv`), since Lean cannot
  point a structure's field default at a definition made from the structure. A lemma about a
  definition that takes the choice as an argument, rather than reading a language's field, is stated
  at the named default (`Out.bad_default_iff`), and one about a default value with a name of its own
  ends in that name (`Mutex.lockThen_posixDefault`). A choice with no neutral reading has no
  default, and its docstring says so in a sentence "No default, since …" (or "No default for
  `<field>`, since …") that says what either reading would get wrong (`Binding.rule`). A lemma that
  holds at the default is named `<decl>_default` (an equation) or `<decl>_default_iff`, with
  `_<choice>` before `_default` only to tell two such lemmas of one declaration apart, and takes the
  default as a hypothesis on the language's value (`p.poolKinds = PoolKinds.default`,
  `c.apart = false`, `ModeClass.UntornAtomic Md`), so that a language at the default uses it and one
  that chose otherwise sees which statements it leaves. Pointing a default at a new name, or
  changing what a named default is, changes a definition's body, so it breaks requirers ("Versions
  and tags").
- **Until it is in a version**, a development branch of the language may require FVM at a commit,
  by its hash, and a person may build the language against a local FVM through an override
  ("Language packages"); its main branch requires tags only, since a branch's commit may be gone
  once the branch is rewritten.

The layer gate checks a language's imports too, on the language's package, against the language's
row, a TOML file there: a language's modules import only its own modules, the packages that the
row names, FVM's core, at any layer, and the libraries it picks, and no test module; its tests also
import its own tests, and none of FVM's ("Tests and validation"); none imports a validation, FVM's
test driver or another language.

From its package's folder, a language runs the gate of the version of FVM it requires,
`python3 -I .lake/packages/fvm/fvm/scripts/layers.py --language <file>` (docs: building a
language on FVM, "Checking what a language imports"). FVM's package holds no language, so the
gate's own table of languages, `LANGS`, stays empty: each language checks its own imports, from its
own folder.

## Language packages

The repository holds independent Lake packages, one per folder: FVM in `fvm/`, and each language
built on FVM in a folder of its own beside it, named after its package (docs: building a language
on FVM, "A language's package"). Nothing in FVM requires or imports a language. A language package:

- **is a package of its own**, with its own `lakefile.toml`, `lean-toolchain` (that of the FVM
  release it requires), checks (its build, its tests and its gates, below),
  tags and pull requests, and its own `lake-manifest.json`, committed. Every package of the
  repository commits its manifest, FVM's included though it has no dependency: without one, Lake
  warns each requirer that it ignores a missing manifest;
- **mirrors FVM's layout**: its code under `<Lang>/` (modules `<Lang>.*`), its tests under
  `<Lang>/Tests/`, its validations, the comparisons with an outside reference, under
  `<Lang>/Validations/` ("Tests and validation"), and its manual under `docs/`. Its row of the
  layer gate lists `<Lang>` in `roots`, and both `<Lang>.Tests` and `<Lang>.Validations` in
  `tests`. The gate then fails an import of a test or a validation module from the code, the
  language's own or FVM's, and an import of one of FVM's tests or validations from anywhere in the
  language; it scans the whole package but `docs/` and `scripts/`. It does not tell the language's
  tests from its validations: that no test imports a validation, as in FVM, is for review to check.
  Inside `<Lang>/`, the manual recommends a folder for each piece of a language (docs: building a
  language on FVM, "Where a language's parts go");
- **requires FVM from Git at an FVM tag** on its `main`, by the `[[require]]` of `README.md`,
  "Requiring FVM", with `rev = "fvm-v<version>"`, or at a commit of FVM by its hash on a
  development branch ("A change for a language"). Never by `path = "../fvm"` in a committed
  `lakefile.toml`: the language would build against whatever `fvm/` holds, so every language on
  `main` would move with FVM's `main` and none could stay on a release, and a user who requires the
  language from Git would get the `fvm/` of the language's commit rather than a release;
- **builds against a local FVM through an override**, never an edit of its `lakefile.toml`. To
  change FVM and the language together, a person writes `.lake/package-overrides.json` in the
  language's folder, which `.gitignore` keeps out of every commit with the rest of `.lake/`; every
  build there then takes FVM from `../fvm`, and `lake build --packages=<file>` does the same for one
  build. `lake update` ignores the override, and deleting the file returns to the release that the
  manifest records:

  ```json
  {"schemaVersion": "1.3.0",
   "packages": [{"type": "path", "name": "fvm", "dir": "../fvm", "inherited": false}]}
  ```
- **states the FVM release it requires** in its root module,
  `example : FVM.version = "<version>" := rfl` ("Keeping languages in step");
- **tags its own versions** `<package>-v<version>`, by the rules of "Versions and tags" with its
  own name in place of `fvm`, never on a commit that another package's tag is on;
- **checks its own imports** from its folder with FVM's layer gate, `--language` ("A change for a
  language");
- **checks its citations** from its folder with FVM's citation gate,
  `python3 -I .lake/packages/fvm/fvm/scripts/citations.py --root .`:
  `(docs: <chapter>, "<section>")` cites the language's own manual, and
  `(fvm docs: <chapter>, "<section>")` FVM's, read from the copy of FVM that the language builds
  against (`.lake/packages/fvm/fvm/docs/`, or the FVM that `.lake/package-overrides.json` names), so
  a citation is checked against the release it requires; a missing copy fails the gate. Any required
  package's manual is cited the same way, by its name;
- **gates its own axioms** from its folder with FVM's axiom gate,
  `sh .lake/packages/fvm/fvm/scripts/axioms.sh --language .`, which reads the same row: every module
  of the row goes through the kernel again and uses only the standard axioms, and no Lean file of
  the row uses `native_decide` or `debug.skipKernelTC`. A language that proves programs with
  `bv_decide` lists the roots of those proof libraries in the row's `bv_decide` and each
  certificate in `bv_decide_certificates`, a reviewed list; the gate checks each certificate again
  and fails on any other, and on a `bv_decide` anywhere else. FVM allows `bv_decide` nowhere;
- **is built and tested on each of its changes, at the FVM it requires.** On every pull request,
  and every push to `main`, the workflow `.github/workflows/package.yml` checks each language
  package with a changed file, `ci.toml` included (on a push, changed since the commit it
  replaced): how it requires FVM, by the rules above (`.github/scripts/lakefile.py`: from Git with
  `subDir`, at an `fvm-v` tag on `main` or a commit's full hash elsewhere, the manifest in step,
  FVM's toolchain, `version` and `versionTags`), then `lake build`, then `lake test` if the package
  has a test driver, with no override, so that Lake fetches FVM from this repository, in its folder
  `fvm/`, at the tag or commit that the package's `lake-manifest.json` records, then, from that FVM,
  the layer gate and the axiom gate on the package's row, as above (a package that requires
  a release before 0.3.0, by its manifest's `inputRev`, a release whose axiom gate has no
  `--language`, gets the layer gate only, with a warning; every other pin, a later tag or a commit's
  hash, runs both). A failure fails the run. Pushes to other branches are left to their pull
  requests. The workflow's job `All changed packages` runs every time and passes when every changed
  package passed, or none changed, so it is the check to require on pull requests; which checks are
  required is set in the repository's rules, not here. This is the package's own check; when FVM
  changes, the early warning, `languages.yml`, which is never required, also builds every language
  against FVM's `main`, and fails only when the change breaks a language that built at its base;
- **says how CI checks it**, when the defaults do not fit, in an optional `ci.toml` in its folder,
  which `.github/scripts/packages.py` reads for both workflows. A field that the file omits, or
  every field when there is no file, takes its default. An unknown field or a value of the wrong
  type is an error, which fails both workflows. The fields:
  - `runner`: the runner label for the package's own check. The default has 2 CPUs and 4 GiB;
  - `early_warning_runner`: the label of the early-warning job's runner; by default `runner`;
  - `timeout`: the time limit of the build and its tests in both workflows, in minutes, at most
    360; by default 120. Each job's own limit adds 20 minutes for the steps around the build, and
    the early warning's allows two builds;
  - `targets`: the Lake targets that the early-warning job builds, such as `["<Lang>"]`; by default
    `[]`, the package's default targets (`lake build`). The package's own check always builds its
    default targets;
  - `test`: whether the package's own check runs `lake test`; by default `true`;
  - `early_warning_test`: whether the early-warning job runs `lake test`; by default `true`.

  A package without a test driver runs no tests, whatever `test` and `early_warning_test` say, and
  each job logs a notice that it has none. Each job sets `LEAN_NUM_THREADS` to its runner's CPUs,
  read off the label, since Lake would otherwise run a `lean` process per CPU of the host
  ("Building and checking").

  A language whose full build or tests need more than the default runner sets `runner`. Since the
  early-warning job runs on every pull request that changes FVM, such a language may also limit
  that job to its library roots, with `targets` and `early_warning_test = false`, on a smaller
  runner, `early_warning_runner`; its own check still builds and tests it whole:

  ```toml
  timeout = 180
  targets = ["<Lang>"]
  early_warning_test = false
  ```
- **writes its manual by the repository's writing guide**, `../WRITING.md`, whose section "A
  language's manual" gives the manual's recommended shape: the manual names its language, cites
  the language's specification by a pinned version and section, and points to FVM's manual for
  what FVM provides;
- **publishes its documentation**, if it has some, on the repository's site, under
  `/<package>/`: a Lake package in its `docs/` folder whose executable `<package>-manual` writes the
  site to `docs/_out/html-multi/`, as FVM's manual does. CI builds it against the FVM release that
  the language requires and publishes it with the site. The package also adds `docs/site.toml`, as
  FVM does, for its card on the site's landing page, which `.github/scripts/site.py` generates, with
  the fields `name`, the package's display name; `description`, one line; `kind`, `"language"`
  (FVM's is `"framework"`); and `manual`, the folder of its documentation in the site, such as
  `"/<package>/manual/"`, only when it is not `/<package>/`. The card also shows the package's
  latest tag and the FVM release that its `lake-manifest.json` records.

## Versions and tags

A language built on FVM requires FVM as a Lake package, `fvm`, from Git in the repository's folder
`fvm/` (`subDir = "fvm"`) at a tag, so that it moves to a newer FVM only when it chooses, and
commits its `lake-manifest.json`, which records the tag's commit, so that each of its builds sees
the same FVM (`README.md`, "Requiring FVM"; docs: building a language on FVM, "A language's
package").

- **The version** is `version` in `lakefile.toml`, `MAJOR.MINOR.PATCH`. Its tag is `fvm-v`
  followed by the version, such as `fvm-v0.6.0`: the repository holds several packages, and each
  tags its versions with its name. `versionTags` in `lakefile.toml` gives Lake that form.
  `FVM.version`, in FVM's root module `FVM/Core.lean`, is the same version, for a language to check
  ("Keeping languages in step"); the `package` stage fails when the two differ.
- **What a release carries.** A change asked for by a language may be merged before the language
  requires it, as provisional ("A change for a language"). A release carries the changes its
  requirers use and the pieces merged as provisional, asked for by a language or generic, since
  the previous tag ("Stability tiers"), and the tag's message repeats the
  additions to the list of provisional pieces. A change that no requirer needs, such as one to
  these rules or to the manual, is merged without a release.
- **A release** is made when a requirer needs a change that `main` has and the last tag lacks. It is
  a change of its own, which sets the new version in `lakefile.toml` and `FVM.version` (and the
  example in its docstring), and in the texts that show a language's requirement: the `[[require]]`
  blocks and `FVM.version` lines of `README.md`, `../README.md`, "Keeping languages in step" and the
  manual's chapter on building a language. Once it is merged, its commit is tagged
  `fvm-v<version>`, an annotated tag whose message lists each change since the previous tag that
  breaks requirers ("A change breaks requirers", below; `python3 -I scripts/api.py run`, which
  builds the previous tag in a temporary worktree, lists the public declarations removed without a
  deprecated alias and the modules removed), with what a requirer does about it: a renamed, moved
  or removed declaration or entry module with its replacement (`old → new`); a changed statement,
  signature or definition; a changed or added instance or `@[simp]` lemma; a new field; a new Lean
  toolchain. A change that breaks requirers lists the same
  in its pull request's description, from which the release collects it.
- **One package's tag per commit.** Two packages of the repository are never tagged on the same
  commit. Lake looks for a package's prebuilt build under the release of the tag on the commit it
  checked out (`git describe --tags --exact-match`), so a second tag there could send it to the
  other package's release. FVM publishes no prebuilt build; Lake can fetch one for a package in
  a folder of its repository (`releaseRepo` and `preferReleaseBuild` in `lakefile.toml`), one
  archive per platform.
- **A change breaks requirers** when code that built at the previous tag may not build after it: a
  declaration of the core or of a library, or an entry module (the next bullet), renamed, moved or
  removed (FVM's tests are not API, "Tests and validation"); a statement or a signature changed; a
  definition's body, an instance or the `@[simp]` lemmas about existing declarations changed or
  added, which proofs by unfolding, by instance search or by `simp` may rely on; a field added to a
  type class or structure that a language supplies, with or without a default (a value written
  `⟨…⟩` or matched by position needs every field); a new Lean toolchain. A new module or library, a
  new declaration that is neither an instance nor a `@[simp]` lemma nor another form that changes
  how Lean elaborates (an `@[ext]` lemma, a notation), or a new proof of an unchanged statement does
  not count: it breaks only code that declares the same name or uses it unqualified under an
  `open`.
- **Entry modules.** A language imports FVM through its entry modules, whose names are kept as a
  declaration's are: `FVM.Core`; the umbrella of each layer of the core, `FVM.Core.Iteration`,
  `FVM.Core.Logic`, `FVM.Core.Machine`, `FVM.Core.Trace`, `FVM.Core.Effects`, `FVM.Core.Choice` and
  `FVM.Core.Memory`; the base's three modules, `FVM.Core.Order`, `FVM.Core.Iter` and
  `FVM.Core.IterMorph`; the trace layer's event steps, `FVM.Core.Trace.Step`,
  `FVM.Core.Trace.StepActivation`, `FVM.Core.Trace.StepTermination`,
  `FVM.Core.Trace.StepQuietProgress` and `FVM.Core.Trace.StepSafety`, for a language that builds an
  event step without the trace base; the choice layer's partial decoders, `FVM.Core.Choice.Partial`,
  which import nothing, and
  its decoders, `FVM.Core.Choice.Decoders` with the oracle's `FVM.Core.Effects.Oracle`, which work
  over any base, for a language that uses them without the semantic monad; and the root of each
  library, `FVM.Libraries.R`. Each umbrella and each library's root
  imports every module of its layer or library, and `FVM.Core` every layer (a new module goes into
  its aggregator, "Layout"), so every declaration that a language may use is reached through one of
  them. Any other module is FVM's inside: a release may rename,
  move, split or merge it without notice, and only the names of its declarations are kept. FVM's
  own modules still import what they use and nothing else ("Rules for every change").
- **Stability tiers.** Every module, library and declaration is in one of two tiers:
  - *stable*, the default: it changes only by the rules above, with an alias for one release where
    an alias can keep the old form, and a language may rely on it. Among FVM's proof tools, on which
    a language builds its proofs, the stable ones are the rules of the local triple `LTriple` in
    the memory layer, but for the provisional ones below, the registry of the walker `semwalk` (the
    `@[semwalk]` attribute, `FVM/Core/Effects/Walk/Registry.lean`), `lvcgen`'s `Config`
    (`FVM.Memory.VCGen.Config`), the
    error assertion by kind `kindQE`, the pool's termination `PoolTerminates`, and Synchronisation
    objects' unfold set `sync_unfold` with the wait queue's rule for what it leaves out,
    `WaitQueue.pick_closed`: the tactic's form is stable, while the set of definitions it unfolds
    grows with the library, and a release's tag lists the additions;
  - *provisional*: every module, library or declaration that entered without a language that uses
    it, or before the language that asked for it required it ("A change for a language"), and these
    proof tools: the ghost forms of the loop, jump and recursion rules (`GhostLoopInv`,
    `GhostCutMap`, `iter_total_ghost`, `runBM_total_ghost`, `LTriple.rec_ghost` and their `Spec.`,
    `_total` and `_wf` forms; `rec_partial_ghost` and `LTriple.rec_partial_ghost`;
    `callBig_rec_partial_ghost`, `callBig_rec_total_ghost` and `callBig_rec_total_ghost_wf`
    (`Machine.Contracts`); `vc_iter_total_ghost_fr`, `vc_iter_total_ghost_wf_fr`,
    `vc_runBM_total_ghost_fr` and `vc_runBM_total_ghost_wf_fr` (`Memory.VCGen`);
    `LTriple.rec_total_ghostMeasure` and `LTriple.rec_total_ghostMeasure_wf`, `blockPostG` and
    `BlockTripleG` (`Memory.ProgTotal`)), `TerminatesAfter`, the module `FVM.Core.Memory.ProgTerm`
    of termination triples (`termQE` and its rules, such as `LTriple.memOpTerm`), the pool logic's
    `ghost_simp`, and the `@[spec]` lemmas that FVM registers for Lean's `vcgen` (such as
    `emit_spec`), which Lean marks experimental. They are young, and most have no language user yet,
    so they may still change with use: a release may change or remove one without an alias, and its
    tag lists the change as any other that breaks requirers. A provisional piece says so in the first
    paragraph of its docstring, in one form: "Provisional", then a colon and what it covers or why
    ("Provisional: …"), or a full stop. The module docstring of a provisional module or library says
    so; so does the docstring of a provisional declaration in a stable module, right after its bold
    headline where it has one (`/-- **A headline.** Provisional: …`, "Docstring forms"), and as its
    first word where it has none (`/-- Provisional: …`). This paragraph names the proof tools, and
    the list below every other provisional piece.

    Provisional modules, libraries and declarations: the pull request that merges one adds it to
    this list, and the release that makes one stable removes it. The tag's message repeats the
    additions since the previous tag. A module named here is provisional with all its
    declarations; a library, with all its modules.

    - The core: the modules `FVM.Core.Trace.StepSafety`, `FVM.Core.Effects.SafeAfter` and
      `FVM.Core.Effects.TerminatesAfter`; `FVM.mstep_of` (`Machine.Frame`); `SemM.Preserves`
      with its lemmas and `FixesFrom.preserves` (`Effects.Fixes`); `LTriple.noErr` and
      `LTriple.noErrWf` (`Memory.Prog`); `LTriple.runBM_body_ghost` and
      `LTriple.runBM_body_ghost_wf` (`Memory.Body`).
    - `FrontendKit`: the module `FrontendKit.Table`; `Check.allOk_flatten`; in `FrontendKit.Cfg`,
      `labelOfOrder`, `Cfg.build_labelOf`, `Cfg.build_order`, `PostorderState`, `postorderStep`,
      `postorderInit` and `postorder_eq_fold`.
    - `TestKit`, `OS` and `Memory.Product`: the whole libraries.
    - `IEEEFloat`: the module `IEEEFloat.Exact`; in `IEEEFloat.Error`, `Describes.exact_of_multiple`,
      `Describes.significand_pos`, `totalExponent_eq_of_describes` and `DescribesSq.describes`; in
      `IEEEFloat.Format`, `instDecidableEqFormat`, `Format.Widens` and its decision instance.
    - `SyncObjects`: the lemmas of `Mutex.lockByKind`, `Mutex.initFields`, `Mutex.mark`,
      `Mutex.markUnchecked`, `Mutex.ownerCheck`, `Mutex.ownerSet`, `Mutex.ownerClear`,
      `Mutex.holdersRead`, `Mutex.holdersWrite`, `Mutex.unlockRelease`, `Mutex.releaseWord` and
      `Cond.clear` (such as `lockByKind_of_ne`, `ownerSet_rets` and `ownerSet_tickRead`); the `rets`
      and `tickRead` lemmas of the nine `SyncStep` constructors added in 0.6.0.
    - `Concurrency.Graph`: the module `Graph.NoLeave`; `Lab.barEdge_drop_leave_self` and
      `Graph.barE_of_lab` (`Graph.Basic`); `Graph.not_barE_of_named` (`Model.Barrier`).
    - `Concurrency.Pool`: the modules `Pool.Barrier.Cohort` and `Pool.FairMeasure`;
      `Cfg.barMove_arrive` and `Cfg.barMove_arrive_open` (`Pool.Barrier.Moves`); in the modules of
      `Pool.Barrier`, the named phases (`Bar.CountFree` with its lemmas, and the lemmas of
      `Bar.named`, `Bar.runStart` and `Bar.dropsFrom`), `Bar.arrive_of_pass`, and the commute
      machinery's lemmas (`Bar.Perm.named`, `dropsFrom`, `observe`, `freed` and `free`;
      `BarOp.record_of_not`, `record_tx`, `record_tested`, `record_freed`, `untested_record`,
      `allowed_needClash` and `apply_dropsFrom`; `BarArr.txOut_congr`); in `Pool.Shape`,
      `Reach.dropsFirst` and `PoolEv.leavesAfterDrop_eq_false`.
    - `Concurrency.PoolLogic`: the modules `PoolLogic.TxRule`, `PoolLogic.AgreedRule` and
      `PoolLogic.AgreedMeet` with their submodules, and `PoolLogic.SyncRule.Steady`; the modules
      `PoolLogic.Logic.Hand`, `PoolLogic.SyncRule.Hand` and `PoolLogic.SyncRule.Progress`; in
      `PoolLogic.PhaseRule`, `BarOk.spend_txOut_false`, the generic helpers (`sum_ite_le`,
      `sum_map_upd`, `BarProtocol.sum_map_ite_le`, `all_of_sum_ite`, `BarProtocol.sum_map_zero`),
      the definitions of rights handed on, carried and spent that the agreement does not state
      (`BarProtocol.testSlots`; `BarView.gatherAll`; `BarGhost.mhandIn`, `reassign`, `mheld`,
      `mreveal`, `handIn`, `takeOut`, `issue` and `free`), the observer gate
      (`BarProtocol.obsPhased`, `obsAt`, `ObsGate`, `ObsGateAt` and `ObsLag`; the field `obsGate` of
      `BarProtocol`, which `BarProtocol`, `BarProtocol.startSlots`, `ArrAsks`, `BarView.add`,
      `barWaitAssn`, `barRequestAssn`, `BarOk`, `BarPre` and their fields `BarOk.obs` and
      `BarPre.obs` read, each stable at its default; the fields `BarOk.lag` and `BarPre.lag`, which
      `BarProtocol.lag_of_obs` fills at the default, and the hypothesis `hgate` of `BarOk.arrive`
      and `BarOk.held_arrive`, which `BarProtocol.gate_of_obs` fills by default, both lemmas stable
      but for what they read of the gate), `BarsOk.active_pend` and `level_pend`, and the lemmas the
      phase rule gained in 0.6.0 but `BarView.union_empty`, `BarProtocol.handIn_hand`,
      `BarProtocol.lag_of_obs` and `BarProtocol.gate_of_obs`, each marked in its docstring; but not
      what a language may state its protocol with (`BarProtocol`'s fields but `obsGate`,
      `BarProtocol.rIdx`, `BarProtocol.oIdx`, `BarProtocol.startSlots`, `BarOk`'s fields but `lag`,
      `BarPre`'s fields but `lag`, `ArrOpt.ArrivesNoWait`, `ArrOpt.Completes`, `BarSlot.pend`), nor
      the meeting carry that a language may use (`BarView.MCarried`, `BarView.SharesL`); the steady
      threads in `PoolLogic.SyncRule.Defs` (`Status.Steady`, `SteadyOk`, `steadyJn`, `SyncOkS`,
      `SteadyEnd`, `SyncEndJoin`, `SyncEndOkS`); the parameter `sd` of `syncGhost` and `SyncPSpec`,
      the parameter `hd` of `syncGhost`, `SyncSpec` (with its field `SyncSpec.join`) and `SyncPSpec`,
      and of the `SyncSpec` that `BarSpec.toSyncSpec` builds at the default, the parameter `jn` of
      `BarsOk`, `MeetsOk`, `RdvOkAll` and `SyncOkJ`, each stable at its default, and the premise `hjn` of the
      theorems that take it; `Cfg.JoinsLive`, `Cfg.joinsLive_none`, `BarsOk.mono`, `MeetsOk.mono`,
      `SyncOkJ.mono`, `barGhost_ok_step_join`, `rdvGhost_ok_step_join` and `syncGhost_ok_step_join`;
      `RdvSlotMove`, `RdvSlotStep` with its lemmas and `syncGhost_bar_step_slots`
      (`PoolLogic.SyncRule.Moves`); the machinery of what meetings carry, beside the pieces a
      language uses: in `PoolLogic.SyncRule.Carry`, the lemmas of what meetings carry
      (`MeetCarryOk.empty`, `of_none`, `none_mcarried`, `none_mtransit`, `none_mview`, `mview_eq`,
      `bar`, `give`, `create`, `quit`, `leave`, `mheld_eq`, `arrive`, `complete`, `arrive_complete`,
      `arrive_shares` and `none_keep`), `MeetOk.quit_complete`, `MeetOk.wait_of_complete`,
      `RdvProtocol.gatherOf_val`, `CarryOk.reassign`, `barsHeld_reassign`,
      `BarOk.exited_nil_of_idle`, `BarProtocol.holds_remap` and the lemmas of `RdvCarry.share`; in
      `PoolLogic.SyncRule.Empty`, the lemmas at the default carry (`SyncOkAll.mtransit_none`,
      `mview_eq`, `view_eq`, `meet_keep`, `ghost_view`, `bar_mview` and `of_six`) and
      `gathered_of_none`; in `PoolLogic.SyncRule.Pool`, `BarGhost.mview_congr`, `MeetsOk.noWait` and
      `MeetsOk.noWait_none`; `rdvGhost_step_new`, `rdvGhost_step_meet`, `rdvGhost_step_leave` and
      `rdvGhost_step_quit` (`PoolLogic.RdvRule.Moves`) and `rdvGhost_ok_step_of`
      (`PoolLogic.RdvRule.Pool`); the hand-overs beside the pieces a language uses: in
      `PoolLogic.Logic.Ghost`, the fields `PGhost.detached`, `detach`, `view_detach`, `ix_detach`
      and `hold_detach`, which `PGhost`, its fields `ok_detach` and `bar_step`, `stK` and `wtK`
      name, each stable at the defaults (the join's data), and `ix_detach_apply`; in `PoolLogic.SyncRule.Spec`, `HandEndO`, `SyncEndOkH.of`
      and `SyncSpec.hands_end`; in `PoolLogic.SyncRule`, `syncGhostH_start_ok`,
      `syncGhostH_ok_step`, `syncGhostH_ok_spawn`, `syncGhostH_ok_join`, `syncGhostH_view_join`,
      `syncGhostH_ok_wake`, `syncGhostH_ok_detach` and `syncGhostH_bar_step`.
    - `Concurrency.PoolGraph`: in `PoolGraph.Judged`, `Thin` with its lemmas, `RunJ.logShape`,
      `RunJ.slotsFirst`, `ReachJ.thin`, `MoveFault.plain`, `PoolEv.Plain` and
      `SlotsFirst.append_plain`; `Judge.ubAlways_sublist`.
    - `Memory.Binding`: the modules `Binding.Transfer`, `Binding.SyncHold`, `Binding.LogicRaceSync`,
      `Binding.LogicRaceK`, `Binding.LogicRaceHold`, `Binding.LogicRaceAt`, `Binding.LogicRacePo`,
      `Binding.DRF.Agreed`, `Binding.DRF.PoOrdered` and `Binding.DRF.PoOrderedLogs`;
      `Graph.po_mapMd`, `Graph.cau_mapMd`, `Graph.cau_eq_of_lab`, `labelRun_mapLab`,
      `LabRun.proj_map`, `Binding.plab_eq_mapMd`, `mlog_eq`, `graph_thr_eq_mapMd`, `graph_po_eq`
      and `graph_cau_eq` (`Binding.Judged`); `post_of_chain` and `SimEnd.refl` (`Binding.Post`);
      `NoTest`,
      `NoOpenTest`, `NoTest.noOpenTest` and `NoFree` (`Binding.BarShape`), with the hypotheses
      `NoOpenTest` and `NoFree` of the bridges of `Binding.RunPo`, which stand for the label that
      open tests and frees lack in a run's model; `ScRuleFreeA.scOnO_of_sc_noLeave` and
      `Binding.graph_noLeave` (`Binding.DRF.Rule`).
    - `GpuKit`: the modules `GpuKit.TransactionPlan` and `GpuKit.LogicAgreed`; in
      `GpuKit.LogicSync`, `liftEs`, `liftHd`, `estOf_lift`, `handEndO_lift`, `liftP_handed`,
      `liftP_sub_of_lower`, `syncJoined_lift`, `SyncLaunchSpec.hands_launched`,
      `SyncLaunchSpec.joined_launched` and `GeoSyncLaunchSpec.hands_launched`, and the parameter
      `hd` of `SyncLaunchSpec` and `GeoSyncLaunchSpec`, stable at its default, with the declarations
      that take it (`syncLaunchSpec`, `sync_launch_ready`, `sync_launch_start`,
      `SyncLaunchSpec.no_join_host`, `SyncLaunchSpec.host_not_joined` and
      `GeoSyncLaunchSpec.toSyncLaunchSpec`) or set it to its default (`LaunchSpec.toSync` and
      `GeoLaunchSpec.toGeoSync`).

  A provisional tool, module, library or declaration becomes stable in the release whose tag says
  so, once a language relies on it.
- **The number.** While the major version is `0`, a release that breaks requirers raises the minor
  version, and any other release the patch version. From `1.0.0` on, a release that breaks
  requirers raises the major version, one that adds without breaking the minor version, and one
  that only fixes the patch version.
- **A tag never moves** and is never deleted: a requirer's manifest records the commit of the tag
  it required, and a moved tag would give one version two contents. A wrong release is followed by
  a new one.
- **One toolchain.** FVM is checked at the toolchain of its `lean-toolchain` only, so a requirer
  uses the toolchain of the version it requires. `lake update` moves a requirer's `lean-toolchain`
  to the newest of its own and its direct dependencies' toolchains, so to FVM's when FVM's is the
  newest; it warns and leaves the file when two of them cannot be compared, such as a release and a
  nightly.

`scripts/package.sh` checks this path from outside ("Building and checking", `package`).

## Keeping languages in step

FVM moves on while each language stays on the release it requires, and moves when it chooses.
These rules keep each move small and let languages be used together (docs: building a language on
FVM, "Keeping in step with FVM"):

- **A renamed declaration keeps its old name for one release**, as an alias marked deprecated,
  whose docstring names the new one, but for a provisional piece ("Versions and tags", "Stability
  tiers"):

  ```lean
  /-- The old name of `newName`, until the release after `fvm-v<version>`. -/
  @[deprecated newName (since := "fvm-v<version>")]
  abbrev oldName := @newName
  ```

  `since` is the release that renames. A language that moves to it still builds, and each use of
  the old name warns with the new one; the next release removes the alias. FVM's own code uses the
  new name only: a use of the alias warns, and a warning fails FVM's build.
- **What an alias cannot keep is batched.** An alias keeps a declaration's name, not the rest of
  its interface: a renamed or removed namespace, attribute, field or constructor, an implicit
  argument added, removed or reordered, and an entry module renamed, moved or removed ("Versions and
  tags") break requirers with no deprecated form to cross. Such changes wait for one release that
  carries them together, rather than one in each release, and that release says so at the head
  of its tag message and lists each with what a requirer does about it. Before the tag,
  `scripts/api.py` lists the public declarations that the previous tag has and the release lacks
  without a deprecated alias, and the modules removed, so that no removed name is missed.
- **Each release's tag message lists the changes that break requirers** ("Versions and tags"), and
  ends with the table of its renames, `old → new`, one per line, so that a language moves by
  following the list.
- **A language stays at most one minor release behind FVM**: its `main` requires FVM's latest
  minor release or the one before (the latest major release or the one before, from `1.0.0` on).
  Each move then crosses one release's list, while its deprecated aliases still stand.
- **One FVM per build.** A Lake workspace holds one `fvm`, picked without a message: the one that
  the workspace's own `lakefile.toml` requires, otherwise the pin of the last dependency it lists
  that requires FVM. A mismatch shows only as errors in a language's modules. So languages meant to
  be used together require the same FVM release, and a user who combines languages requires that
  release of FVM in its own `lakefile.toml`. Each language states in its root module the release it
  is checked against, `example : FVM.version = "0.6.0" := rfl`, which turns a mismatch into an
  error at that line, with the version it expected.
- **A language never carries its own changes to FVM's files.** A change that a language needs in
  `fvm/` is FVM's own change, made and released by FVM's rules ("A change for a language"); a
  language's change touches its own folder only.
- **A language is built on FVM's `main` before it moves.** A language sees what its next move costs
  by building against FVM's `main`, with FVM taken from a checkout of this repository through the
  override of "Language packages", and running its tests. A failure there holds nothing back: an
  FVM change that breaks a language is not held back, and the build shows what the move needs.
