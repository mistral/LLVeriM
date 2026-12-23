# Contributing to `LLVM2Lean`

LLVM2Lean is a language package of LLVeriM: the Lake package `llvm2lean`, in the folder
`llvm2lean/`, a semantics of LLVM IR built on FVM. The paths of this file are relative to
`llvm2lean/`, and its commands run there. **The code and the sources it cites (LangRef at its
pinned commit, LLVM's sources, the C standard) are the truth.**

Changes are made in the maintainers' repository, from which the public one is copied at each
release: the pull requests, branches and CI that this file names are that repository's. The public
repository takes issues (`../README.md`, "Contributions and maintenance").

## What a change follows

- The rules of the whole repository, `../AGENTS.md`: one package per pull request, a language's
  pull request never edits `fvm/`, one idea per commit and each commit passing this package's checks
  alone, no `sorry` and no new axiom, no secrets and no personal data.
- FVM's rules for a language, `../fvm/CONTRIBUTING.md`, "Language packages" and "A change for a
  language".
- This package's `AGENTS.md`: its checks, with the CPUs, memory and time each takes, its
  validation, the specification it pins and the FVM release it requires. Its own rules win inside
  this folder where they differ from the repository's.
- The rules below.

A pull request follows the template, `../.github/pull_request_template.md`: the checks run on each
commit, and the validation (which verdicts changed, and why, or why no validation needed rerunning).

## Citations

- **`LangRef c46feed:n`**: line `n` of LLVM's LangRef at the pinned `main` commit `c46feed91da4`
  (`AGENTS.md`, "The pinned specification"). A docstring cites the line it implements.
- **`(docs: <chapter>, "<heading>")`**: a section of the package's manual, in `docs/`, by the
  chapter's citation name (the table in `docs/README.md`) and the heading verbatim, backquotes
  dropped; `(docs: <chapter>)` cites a whole chapter, and `(fvm docs: <chapter>, "<heading>")` cites
  FVM's manual the same way. FVM's `citations.py` checks that each target exists: `python3 -I
  .lake/packages/fvm/fvm/scripts/citations.py --root .`, which the gate runs in its `manual`
  stage. A citation runs to its closing parenthesis,
  so it ends its parenthetical. A new comment cites the section that explains its point, or explains
  it itself.

## Layout

The package mirrors FVM's layout (`../fvm/CONTRIBUTING.md`, "Language packages"): the code under
`LLVM2Lean/`, the tests under `LLVM2Lean/Tests/`, the validations, the comparisons with an outside
reference, under `LLVM2Lean/Validations/`. Each library is a folder and a `lean_lib` whose `roots`
name its root module (`lakefile.toml`); a library in another's folder is listed after it, and its
modules are its own.

| path | content |
|---|---|
| `fvm` (`.lake/packages/fvm/fvm/`) | FVM, the generic core and libraries LLVM2Lean is an instance of, a dependency (*The `fvm` dependency* below): the core (`FVM/Core/`: iteration, trace monad, effects, program logic, machine, traces and progress, choice and refinement, the generic memory layer) and the libraries (`FVM/Libraries/`: the concurrency libraries, with the pool of threads, events and execution graphs, the memory libraries, with the weak models, races and bindings, and `IEEEFloat`, `FrontendKit`, `SyncObjects`, `OS`, `GpuKit` and `TestKit`), with their tests in `FVM/Tests/`. Nothing there mentions LLVM. Its `CONTRIBUTING.md` holds its rules, and its manual documents it. |
| `LLVM2Lean/IR/` | the LLVM instance: types, values, syntax, checker, memory, semantics, calls |
| `LLVM2Lean/Frontend/` | `.ll` parser, printer, elaborator to `IR` syntax |
| `LLVM2Lean/ProofKit/` | the proof kit's generic half, a side library over FVM's core: tactics, commands and lemmas that make sequential verification cheaper and need no LLVM notion (goal and hypothesis names for a VC generator, kernel evaluation of a frame semantics' runs and why it failed, proof profiling, recursion rules over well-founded orders and relational contracts, bit-vector facts: array indices, overflow flags, truncations). Only the top imports it (`LLVMKit`, the user proofs). It is meant to move to FVM as a library: its statements hold no LLVM notion, and its docs name LLVM only where they say what a lemma serves. Its tests are in `LLVM2Lean/Tests/ProofKit/`, one folder per area. |
| `LLVM2Lean/FrameWrap/` | a staged library (*Side libraries sit beside the layers* below): the wrappers of a frame semantics in FVM's terms, over FVM's core: the asynchronous entry `withEntry` and the non-local jump `withJump`, with its refinement and triple transfers, the records layer that compiles jumps through buffers to its hooks, and the step simulation that carries progress claims through it. The instance imports it; it is written in FVM's terms so that it can move to FVM as a library. Its tests are in `LLVM2Lean/Tests/FrameWrap/`, on a toy frame semantics of their own, and no other module imports them. |
| `LLVM2Lean/Kit/` | the proof kit's other half, LLVM2Lean's proof library: a top library over `LLVM2Lean` and `ProofKit` with LLVM-specific tactics and lemmas for user proofs (named verification conditions over `llvm_lvcgen`, evaluation of modules, memory intrinsics, the overflow intrinsics, conversions, stack bounds and the forms of `ProofKit`'s recursion rules at `Module.call`). The case studies import it, the code never does. Neither kit restates a lemma of Lean core or of LLVM2Lean: a proof uses the original. Its tests are in `LLVM2Lean/Tests/Kit/`, one folder per area. |
| `LLVM2Lean/Tests/` | tests (library `Tests`): `LLVM2Lean/Tests/IR` is grouped by feature (`LLVM2Lean/Tests/IR/Memory/Model/Ops.lean` runs the memory instance's operations, whichever module defines their steps), `LLVM2Lean/Tests/Frontend` tests the front end and `LLVM2Lean/Tests/InterpCli` the executables. The kits' tests and the user proofs below are libraries of their own in its folder. FVM's tests are FVM's (`FVM/Tests/`). |
| `LLVM2Lean/Tests/Bench/` | the bench proofs (library `BenchProofs`): user-level proofs of the programs in `bench/` |
| `LLVM2Lean/Tests/CaseStudies/` | the case studies (library `CaseStudies`): user-level proofs of the validation cards' programs in `bench/cases/`, with their helpers in `Kit/` |
| `LLVM2Lean/Validations/` | validations (library `Validations`): the tables generated by llubi and LLVM's `APFloat` with their generators and evaluators (`Value/`), and the vector rows of llubi's table run as instructions (`Sem/Vec.lean`); their results are recorded and checked, no test imports them |
| `Interp.lean`, `Main*.lean` | the roots of the executables: `llvm2lean-run` (the interpreter), `ll-roundtrip`, `ll-elab` and `llvm2lean_test`, the driver of `lake test` |
| `corpus/` | the differential test's corpus (stages S0-S2) and llubi's recorded results (`corpus/expectations/`), the reviewed differences (`corpus/allowlist.txt`), the negative corpus with LLVM's vendored Verifier inputs (`corpus/neg/`), LLVM's readings (`corpus/llvm-readings/`), the corpus's C library (`corpus/libc/`), the non-local jump programs (`corpus/sjlj/`, `corpus/tinygo/`) and the system-call and POSIX programs (`corpus/syscall/`, `corpus/os-ub/`, `corpus/os-replay/`), each with its `gen.sh` |
| `bench/` | the programs of the bench proofs (`bench/b1/`, `bench/b2/`) and the validation cards (`bench/cases/`, its README) |
| `scripts/` | `check.sh` (the gate, every check that needs no LLVM tool), `axioms.sh` (the axiom gate), `layers.py` (the layer gate), `fvm-layers.sh` (FVM's gate of a language, over the row in `layers.toml`), `vocab.py`, the generators of the standard-library tables (`gen-libc-names.py`, `gen-tli-protos.py`), the generators of the manual's coverage table and list of modules (`coverage.py` over `coverage/`, `reference.py` over `reference/homes.tsv`), the differential test (`difftest/`, `corpus/`), the negative corpus (`neg/`), the experiments against LLVM (`llvm/`, its README), the litmus suites (`litmus/`), the declaration dump (`decls/`), the cards' checker (`cases/card.py`) and the property-based tests (`pbt/`, a Lake package of its own over this one and Plausible, under `scripts/` so that FVM's layer gate, run from this folder, does not scan it; `scripts/pbt/README.md`) |

Namespaces: FVM's for its core and libraries (`FVM`, `FVM.Memory` for the memory layer; FVM's
`CONTRIBUTING.md`), `LLVM2Lean.IR` for the LLVM instance (`LLVM2Lean.IR.MemInst` for its memory as an
instance of the generic layer, `IR/Memory/Model` and `IR/Spec/MemModel`), `LLVM2Lean.Frontend` for
the front end, `ProofKit` for the proof kit, its own name for a staged library (below) and
`LLVMKit` for the top library
(`<Name>Tests.*` for their tests; the kits' modules are `LLVM2Lean.ProofKit.*` and
`LLVM2Lean.Kit.*`, their namespaces their own), `BenchProofs` and `CaseStudies` for the user
proofs (outside `LLVM2Lean`, so they may use `bv_decide`), `LLVM2Lean.Tests.*` for tests and
`LLVM2Lean.Validations.*` for validations. The instance's
`MemInst.run`, `MemInst.fp`, `MemInst.kind` and `MemInst.GRel` are `protected` and equal the class
fields `MemModel.run`, `MemModel.fp`, `MemModel.kind` and `MemModel.GRel` at `Mem` by `rfl`: a
short `run` or `fp` is the class field, even with `LLVM2Lean.IR.MemInst` open; write `MemInst.run`
for the instance's.

Frozen base modules (changed only by a change of their own, reviewed as such): `IR/Basic.lean` (`Ty`, `FTy`, `PVal`, `Ptr`,
`PPtr`, `Val`), `IR/Ops.lean` (operation and flag vocabularies), `IR/Outcome.lean`. FVM freezes
its own, `FVM/Core/Order.lean` and `FVM/Core/Iter.lean` (its `CONTRIBUTING.md`).

## Rules for every change

- **Lean v4.35.0, core and `Std`, and `fvm` at its pin.** No Mathlib, no other dependency
  (*The `fvm` dependency* below). `scripts/pbt/` alone also requires Plausible.
- **No `sorry`, no new axioms.** Library theorems use only `propext`, `Classical.choice`,
  `Quot.sound`: `sh scripts/axioms.sh` must pass. It loads the side libraries with their tests,
  `LLVM2Lean`, `Tests`, `Validations`, `BenchProofs`, `LLVMKit` with its tests, `CaseStudies` and
  `Interp` into one environment, replays the package's constants through the kernel and gates
  every constant of them. Hence no `bv_decide` and no `native_decide` in `LLVM2Lean`, `Tests`,
  `Validations`, a side library or a kit
  (`ProofKit`, `LLVMKit` and their tests: libraries, not user proofs) (docs: limits,
  "Compiler-trusting tactics and the axiom gate"); the user proofs, `BenchProofs` (of `bench/`, in
  `LLVM2Lean/Tests/Bench/`) and `CaseStudies` (of the validation cards, in
  `LLVM2Lean/Tests/CaseStudies/`), may use `bv_decide`. A kit tactic may emit `bv_decide` into a
  user proof, but a test of such a tactic that runs it belongs in `CaseStudies`. Each certificate is
  listed in `BV_DECIDE_CERTIFICATES` (`scripts/axioms.sh`), and the gate checks it again: a new
  `bv_decide` proof adds its certificate to that list. `decide`, `simp`, `omega`, `grind`,
  `bv_omega`-free BitVec lemmas are fine. Tests may use `#guard` and `#eval`.
- **One name, one declaration.** A name declared in two modules fails the axiom gate, so a
  program's entry point in a library has a name of its own (`Tests.Frontend.RoundTrip.main`).
  Besides `Interp`'s (the root of `llvm2lean-run`, gated with the libraries), `main` is in an
  executable's root module, a package-root `Main*.lean` outside the libraries that only calls
  that function. The gate checks each root in an environment of its own (its constants replayed
  through the kernel, standard axioms only) and, as a style rule, that it stays a few lines.
- **Exactness** (docs: readings of LangRef, "How a reading is chosen"): the semantics gives the
  text's meaning exactly where LangRef decides, and follows four steps, never more UB than they give
  and never less:
  1. UB where LangRef, C17, C++ or POSIX says so.
  2. UB where LangRef states a guarantee whose breach LLVM 23.1.6's optimiser acts on.
  3. Where LangRef reads two ways and no pass acts, llubi's reading settles the case, read from its
     source and checked by a run. llubi's run is its reading wherever its source handles the
     construct, also where it deliberately does not check it; where its source marks the construct
     as not modelled (a `TODO`, an "Unrecognized" error) or never names it (as `returned` and the
     `tail` marker), llubi gives no answer. The run answers
     `Outcome.unsupported` (or the front end rejects the construct) only where LLVM's code gives no
     answer or a run cannot tell. Where llubi gives no answer and no pass can act on the case,
     because every pass reads a weaker guarantee (`captures(address_is_null)` read as
     `captures(address)`), the case is defined.
  4. A short list of named deviations, each kept for a stated reason, such as `undef` read as
     poison and alignment judged over every placement of the block; the manual lists them with
     their reasons (docs: readings of LangRef, "Deviations that add undefined behaviour").

  Where a pass and llubi disagree, the pass decides, since it decides what the compiled program
  does, and the reading's ledger row records the disagreement as a possible LLVM or llubi issue
  (*The LLVM release*, below). A fact about what lies outside the module is a named assumption that
  `llvm2lean-run --assumptions` reports; every place not yet exact is a row of the coverage table
  (until the manual's; docs: coverage, "How each construct is classified").
- **Elegant over clever.** Small definitions with one job; `@[simp]` lemmas that state normal forms;
  no copy-paste between cases (factor a helper); names that say what a thing *is*. A proof longer
  than its statement deserves a second look for a missing lemma.
- **Docstrings explain why**, in the style of the existing files: what a definition means, which
  LangRef rule it implements (*Citations* above), and any non-obvious choice. No restating of names.
- **Tests:** executable checks (`#guard`) of the definitions on concrete inputs, and `example`s
  that exercise the main theorems on instances. The IR's tests are grouped by feature: a new IR
  module gets a test of its feature, in that feature's test file or a new one. Test-support
  modules with no library counterpart sit beside the tests that use them, such as shared helpers
  (`LLVM2Lean/Tests/IR/Logic/Support.lean`, `LLVM2Lean/Tests/IR/Refine/Support.lean`, `LLVM2Lean/Tests/Frontend/Common.lean`).
  FVM's core and libraries have their tests in FVM, by its rules.
- **A recorded verdict never changes silently.** A change that moves a verdict of the differential
  test, the negative corpus or a validation table says which, and why, in its pull request
  (`AGENTS.md`, "Validation").
- **Import what the module uses, and nothing else.** No import is kept so that downstream modules
  get it for free. Aggregator modules (`LLVM2Lean/IR/Sem.lean` and the like) are the only
  exception. Tactic syntax counts as a use: a module that runs `vcgen` imports `Std.Tactic.Do`.
- **Imports follow the layers.** FVM sits outside the layers, as `Init`, `Std` and `Lean` do:
  every layer imports its core and its libraries, and no module imports FVM's tests, a test
  included (FVM's gate of a language refuses them, and `scripts/layers.py` with it). The layers,
  lowest first: `IR` and `Frontend` (the LLVM instance), then the top: the executables, the user
  proofs (`BenchProofs`, `CaseStudies`), the top library `LLVMKit` and the `pbt` package. A module
  imports only its own layer and the layers below. FVM checks its own layers, and FVM's gate of a
  language checks this package's row, `layers.toml` (`sh scripts/fvm-layers.sh`, in check.sh's
  `layers` stage): the code (`LLVM2Lean`, the side libraries and the kits included, and `Interp`)
  imports no test or
  validation, the tests no validation and no test of FVM's, and only the FVM libraries the row
  lists.
- **The instance's imports are a ratchet.** The imports between library modules of the LLVM
  instance that the layers or the table of nodes (below) reject would be listed in
  `scripts/layers-allow.txt`, one row each with its reason; a row that matches no import fails the
  check, so the list only shrinks. It has no row today. Do not add one: place the new module where
  the layers and the nodes allow it.
- **Side libraries sit beside the layers.** A side library is a library over FVM that holds no
  LLVM notion: a `lean_lib` of its own, `<Name>`, in a folder of `LLVM2Lean/`, with its tests,
  `<Name>Tests`, in the same folder of `LLVM2Lean/Tests/`, and a row of `SIDE_LIBS` in
  `scripts/layers.py`. Its modules import only `Init`, `Std`, its own modules and the base its row
  names; its tests also import the library. It imports no `Lean`, except in the modules listed in
  the `meta` tuple of its row: a tactic written with `elab` goes in such a module. A side library
  is of one of two kinds:
  - A kit serves user proofs, and LLVM2Lean does not use it. There is one, `ProofKit`, the proof
    kit: its base is FVM's core (`FVM.Core`, no library of FVM). It is meant to move to FVM as a
    library, so it holds no LLVM notion and only the top imports it (`LLVMKit`, the user proofs),
    never `LLVM2Lean` or its tests.
  - A staged library is FVM code that the LLVM instance needs and FVM does not hold yet,
    kept here until it moves to FVM as a library (`../fvm/CONTRIBUTING.md`, "Libraries"). It
    holds only what FVM's rules would accept, said in FVM's terms: the wrappers of a frame
    semantics (an asynchronous entry, `withEntry`, and a non-local jump, `withJump`). Its base is
    FVM's core, or the FVM libraries its row names, which `layers.toml` lists too; it imports no
    module of `LLVM2Lean` outside its own, so no kit and no other side library. The instance's tests
    and the top import it, and of the instance's library only the nodes whose rows reach it (the
    table of nodes, below: `IR/Sjlj` names `FrameWrap`), so no semantics node. Its tests run on a
    toy instance of their own (FVM's tests are not API: a toy is copied, never imported), and no
    module outside them imports them, since at the move they become FVM's tests. Its namespace is
    `<Name>`, not `FVM.<Name>`: a language declares nothing in FVM's namespaces
    (`../fvm/CONTRIBUTING.md`, "A change for a language"). Its `lean_lib` sets `linter.missingDocs`,
    as FVM's libraries do, and `scripts/vocab.py` checks its code and its tests' code. There is one,
    `FrameWrap`, the wrappers of a frame semantics: its base is FVM's core.

    A staged library moves at the trigger its row's comment states. Its row also carries a review
    point, `review`, a version of this package: once `version` in `lakefile.toml` reaches it,
    `scripts/layers.py` fails until the library has moved or the row has a later point, with the
    reason in the row's comment. The version counts by its leading `MAJOR.MINOR.PATCH`, so a
    pre-release has reached its own version (`X.Y.Z-rc1` has reached X.Y.Z), and a `lakefile.toml`
    without a version of that form fails too.
    The move is an FVM change by FVM's "Adding a library" (the folder becomes
    `fvm/FVM/Libraries/<Name>/`, its tests `fvm/FVM/Tests/<Name>/`, the namespace `FVM.<Name>`),
    then, at the FVM release that holds it, a change of this package: the pin bump, the folders, the
    row and the library's entries in the gate's lists removed, the imports `LLVM2Lean.<Name>.*`
    renamed `FVM.Libraries.<Name>.*`, and the library added to `libs` of `layers.toml`. A module that
    opens `FVM` keeps its names.

  The libraries that language instances share (`IEEEFloat`, `FrontendKit`, `SyncObjects`,
  `OS`, `GpuKit`, the concurrency and memory libraries) are FVM's, which LLVM2Lean imports from
  `fvm`. A new side library gets its row in `SIDE_LIBS` of `scripts/layers.py` (its kind, its meta
  modules, its base and, for a staged library, its review point) and its entries in the gate's
  library lists: `defaultTargets` of `lakefile.toml`, `scripts/check.sh` (and the stub package
  `scripts/difftest/testdata/checkall-pkg`), `scripts/axioms.sh`, `scripts/decls` and, for a
  staged library, `CHECKED` of `scripts/vocab.py`.
- **Top libraries sit in the top layer.** `LLVMKit`, the LLVM proof kit, with its tests
  `LLVMKitTests` (`TOP_LIBS` in `scripts/layers.py`): no module of a lower layer or of a side
  library imports them. A module of `LLVMKit` imports `LLVM2Lean`, FVM, `ProofKit`, `Init`, `Std`
  and `Lean`; of the top only `LLVMKit` (no user proof, no executable);
  and no test module. Its tests also import `LLVMKit`, LLVM2Lean's tests and `ProofKitTests`. The
  user proofs import both kits; LLVM2Lean's tests and validations (`Tests`, `Validations`,
  `LLVM2Lean/Tests/InterpCli` included) import neither. Every public `def`, `structure` and `inductive` of a kit has a docstring
  (`linter.missingDocs` in `lakefile.toml`).
- **The LLVM instance's library is a table of nodes** (`NODES` in `scripts/layers.py`; docs: what
  LLVM2Lean takes from FVM, "Imports follow the layers"). A node is a directory (each `IR/<X>`, a
  top-level file counting as its own, and `Frontend`) or one of the modules placed apart from
  theirs: `IR/Memory/DataLayout`, `IR/Sound/Logic` and `IR/Spec/MemModel`. Its row gives its kind
  (semantics, proof, or mixed for `IR/Concurrency` and `IR/Sjlj`) and the nodes it may import; a
  library module imports its own node and the nodes its row reaches, row after row. A row may also
  name a staged library, which counts as a mixed node: only `IR/Sjlj`'s names `FrameWrap`, so only
  the nodes that reach `IR/Sjlj` import it. The script checks the table at every run: the rows form
  no cycle, nor do they once merged into their directories, and no semantics node reaches a proof
  node, a mixed node or a staged library, so the semantics (`IR/Sem` and what it imports,
  `Frontend`, `IR/Gpu`) imports no proof. A new IR directory gets its row. An import its row does
  not reach is a row edit: an architecture change, reviewed as one, since every row that reaches the
  edited one widens too.
- **A test imports only its layer and the layers below.** `LLVM2Lean/Tests/X` has the layer of `LLVM2Lean/X`;
  `LLVM2Lean/Tests/InterpCli` tests the executables and is in their layer. The tests of the LLVM instance may
  run modules of any of its nodes. The user proofs (`BenchProofs`, `CaseStudies`) import the
  libraries and the kits only, never a test module: they are not tests, though they sit in the
  tests' folder. A validation imports as a test of the instance does, LLVM2Lean's tests included,
  and only a validation imports a validation.
- **FVM's core and libraries follow FVM's rules** (its `CONTRIBUTING.md`): its layers, its doc
  comments, where a lower layer describes its items on their own terms and a relation is stated on
  the higher side, its tests and its names. A change to them is a change to FVM, made by FVM's
  rules (*Changing FVM* below).
- **A theorem about runs is stated on the lowest stack where it holds**: on `SemB ε σ B`, for every
  base with a result view, when it only says whether and how a run ended; on `SemT ε σ E` when it
  reads the stream. FVM keeps no `SemM` copies of them: a language reaches them at its oracles
  through `SemM.machineStep_at` (FVM's `FVM/Core/Effects/Adequacy.lean`; docs: what LLVM2Lean takes
  from FVM, "Theorems about runs at one oracle").
- **`python3 -I scripts/layers.py` checks the layers**, tests included (`--all` also prints the
  allowlisted imports). `scripts/check.sh` runs it in its `layers` stage. A new module tree gets
  its layer in that script.
- **Scripts** are POSIX `sh` or Python 3 with the standard library only, run as `python3 -I`, and
  need no LLVM tool unless they are experiments (`scripts/llvm/`). No script names a path of the
  machine it ran on.
- **Build only your targets** (`lake build LLVM2Lean.IR.Foo LLVM2Lean.Tests.IR.Foo`), one build at
  a time: each `lake build` runs up to one `lean` process per CPU (at least 0.5 GB each), so
  parallel builds of the whole package exhaust the machine's memory; set `LEAN_NUM_THREADS` to the
  CPUs you have. Before a change lands, its checks run in full (`AGENTS.md`, "Checks").

## The LLVM release

The package follows one LLVM release, 23.1.6 (`scripts/llvm-release.sh`): its passes and llubi
settle the readings where LangRef reads two ways, and each settled reading is a row of the ledger,
`corpus/llvm-readings/README.md`, with what settled it, the release and the command that rechecks
it. A reading settled anew, by a pass or by llubi, gets its row in the same change, with a case
where a run shows it (its outputs and llubi's outcomes stored by `sh scripts/llvm/recheck-readings.sh
--write <release> <case>`), and a citation of the pass or of llubi at `file:line` of the release's
tag where no run shows it.

**An LLVM bump:** run `sh scripts/llvm/recheck-readings.sh <new release>` with the new release's
tools before anything else moves; for each row it flags, decide the reading again by the rule's
steps, change the semantics and its tests where a verdict moves (a verdict never changes silently),
then store the new results and update the row's release and citations; re-read the sources of the
rows with no case; then rerun the other experiments and move `scripts/llvm-release.sh`
(`scripts/llvm/README.md`, "An LLVM bump").

## The `fvm` dependency

`lakefile.toml` requires `fvm`, FVM's package, in the folder `fvm/` of this repository
(`subDir = "fvm"`), at a release tag (`rev = "fvm-v0.6.0"`). The manifests pin the tag's commit,
which a build checks out, so a build never moves on its own, and the root module `LLVM2Lean.lean`
checks the release: `example : FVM.version = "0.6.0" := rfl` fails under another FVM. Lake clones
the repository into `.lake/packages/fvm/`, so FVM's package and its scripts are in
`.lake/packages/fvm/fvm/` (its layer gate of a language, `scripts/layers.py --language`, which
`scripts/fvm-layers.sh` runs on this package's row, `layers.toml`).

**A pin bump:** set `rev` in `lakefile.toml` to the new release's tag and the version in
`LLVM2Lean.lean`'s check to its version, run `lake update fvm` here, in `scripts/pbt/` and in
`docs/`, and check that only the three manifests' `rev` and `inputRev` changed. Then follow the
tag's message: its list of the changes that break requirers, with what to do about each, and its
table of renames. A declaration a release renames keeps its old name for one release as a deprecated
alias, whose warning names the new one. The package stays at most one minor release behind FVM
(`../fvm/CONTRIBUTING.md`, "Keeping languages in step").

## Changing FVM

What LLVM2Lean needs in FVM is FVM's own change, by `../AGENTS.md`, "The rules every change
follows", and `../fvm/CONTRIBUTING.md`, "A change for a language":

- It is made in `fvm/` only, based on the FVM release this package requires, as one-idea commits:
  said without LLVM's name, tested on a toy instance in FVM's tests, and explained in FVM's manual
  (`../fvm/CONTRIBUTING.md`, "A change for a language").
- A development branch of this package requires FVM at the head of the branch that holds the
  change, by its hash, and uses the change where it asked for it. To build both from one checkout,
  write `.lake/package-overrides.json` here (`.lake/` is never committed), never an edit of
  `lakefile.toml`:

  ```json
  {"schemaVersion": "1.3.0",
   "packages": [{"type": "path", "name": "fvm", "dir": "../fvm", "inherited": false}]}
  ```
- This package's `main` requires FVM at tags only: FVM's maintainers take the ready changes onto
  FVM's `main` in a release, and this package then moves to the new tag (*The `fvm` dependency*).
