# Working in LLVM2Lean

This file is for the people who change this package and for their coding agents: its checks and
what each costs, its test driver, its validation against LLVM, the specification it pins, its known
limits and the FVM release it requires. It adds to the repository's `../AGENTS.md`, and wins inside
this folder where the two differ. The rules of a change are in `CONTRIBUTING.md`; what the package
is, in `README.md`. Every command runs from this folder. This repository takes no pull requests for
now (`../README.md`, "Contributions and maintenance"): the sections on checks in CI and on changes
describe how the maintainers work in their own repository, from which each release is copied.

## Checks

Each check, with what it took on 8 CPUs with `LEAN_NUM_THREADS=8`, from a clean `.lake/` (FVM's
modules included), on a machine with no LLVM tool and an empty home. The memory
is the largest single process; the whole job's peak, page cache included, was 11.9 GiB during the
build and 14.0 GiB during the gate:

| check | command | time | memory peak |
|---|---|---|---|
| build | `lake build`: every default target (the libraries, their tests, the validations, the bench proofs and the case studies) | 20 to 26 minutes | 9.3 GiB |
| the gate | `sh scripts/check.sh --build`: every check below but `lake test`, one line per stage | 18 to 23 minutes after the build | 13.1 GiB |
| tests | `lake test`: the test driver (*Test driver*) | 4 minutes | 0.4 GiB |
| axioms | `sh scripts/axioms.sh`, in the gate's `build` stage | 6 minutes | 13.1 GiB |
| layers | `sh scripts/fvm-layers.sh` and `python3 -I scripts/layers.py`, in the gate's `layers` stage | seconds | small |

- **Memory.** Lake runs up to one `lean` process per thread that `LEAN_NUM_THREADS` allows, each
  of at least 0.5 GiB. One test module dominates:
  `LLVM2Lean.Tests.IR.Concurrency.Bind.TornThreads` needs 9.3 GiB on its own (its kernel
  `decide`s), and the axiom gate replays every constant in one process of 13.1 GiB. Measured on
  4 CPUs, `LEAN_NUM_THREADS=4`: the library alone peaks at 5.7 GiB, the library with its tests at
  10.0 GiB, and the build takes about 50 minutes. So the full build and the gate need a machine
  of 16 GiB at least, and a laptop builds only the targets of a change
  (`CONTRIBUTING.md`, "Build only your targets"). Set `LEAN_NUM_THREADS` to the CPUs you have:
  Lake and Lean otherwise count the host's CPUs, even in a container limited to fewer.
- **The gate**, `scripts/check.sh` (its header lists the stages and their options), needs Lean,
  Lake and Python 3 only, and no LLVM tool: it checks the package against LLVM's results recorded
  in it (*Validation*). Its stages: `build` (`lake build --wfail` of every library and
  `llvm2lean-run`, then the axiom gate), `half` (with `--half`: the modules whose proofs were
  split to pass at half the default heartbeats, checked again at half), `self-tests` (of the
  scripts, and the executable's command line), `layers`, `vocab` (the proof kit names no LLVM
  word), `libc-names` and `tli-protos` (the generated standard-library tables against their
  sources), `manual` (the manual's generated coverage table and list of modules against the code,
  and every citation of a manual against its headings), `test-driver`, `faults` (each check on a
  deliberately broken input must fail), `difftest`, `neg` and `pbt` (the property-based tests,
  `scripts/pbt/README.md`). Without `--build`, it checks a package already built.
- **The axiom check**, `sh scripts/axioms.sh`, replays every constant of every module of the
  libraries and the executables' roots through the kernel. It admits `propext`,
  `Classical.choice` and `Quot.sound`, and, in the user proofs alone (`BenchProofs`,
  `CaseStudies`), the certificates of `bv_decide` that `BV_DECIDE_CERTIFICATES` lists (twelve,
  each checked again by the gate). `--self-test` plants violations it must catch.
- **The layer gate** of the FVM this package requires is `sh scripts/fvm-layers.sh`: FVM's
  `layers.py --language layers.toml`, from `.lake/packages/fvm/fvm/scripts/`, over the modules of
  the row in `layers.toml` (roots `LLVM2Lean` and `Interp`; tests `LLVM2Lean.Tests`,
  `LLVM2Lean.Validations` and the test executables' roots). Run from this folder directly, FVM's
  script scans the same modules: the property-based tests, a Lake package of their
  own, sit under `scripts/pbt/`, which it skips. `python3 -I scripts/layers.py` adds the package's
  finer rules (`CONTRIBUTING.md`, "Imports follow the layers").
- **The manual**: in `docs/`, a Verso manual built as FVM's is (`../README.md`, "Documentation";
  `docs/README.md`); the code cites it by chapter and heading (`CONTRIBUTING.md`, "Citations").
- **CI** runs in the maintainers' repository, from which the public one is copied at each
  release.

## Test driver

`lake test` runs `llvm2lean_test` (root `MainTest.lean`, which builds `llvm2lean-run` first):
`sh scripts/check.sh --only difftest,neg`, the recorded checks that `lake build` does not run. The
Lean tests themselves, `#guard`s, `example`s and kernel `decide`s, run when `lake build`
elaborates them.

- `difftest`: `llvm2lean-run` on the differential test's corpus, stages S0-S2 (545 files, with
  the provenance suite), each file run deterministically and under three seeds of the oracle's
  choices, two runs at a time, each capped at 60 s and 2 GiB, against llubi's recorded results
  (*Validation*). `compare.py` judges each pair of runs, with the reviewed differences of
  `corpus/allowlist.txt`, and `expect.py diff` compares the verdicts with the stored ones,
  `corpus/expectations/expectations.tsv`: a new failure, a lost comparison, a changed verdict
  or a change of our own outcome fails. A corpus file without a record of llubi's, or with one
  made from other contents, fails too.
- `neg`: the negative corpus, `corpus/neg/manifest.tsv`: inputs that LLVM's parser or verifier
  rejects, from LLVM's Verifier tests (vendored in `corpus/neg/llvm/`) and from hand-written cases
  (`corpus/neg/cases/`). It fails when `llvm2lean-run` accepts, or crashes on, an input that
  `corpus/neg/known.tsv`, the reviewed list with a reason per input, does not list.

## Validation

The semantics is validated against LLVM itself: its reference interpreter, its verifier, its
floating-point arithmetic and its optimiser. Running LLVM is an experiment, run by a script under
`scripts/llvm/` (its README lists them) on a machine with LLVM's release, never in the gate; its
results are committed, and the gate compares the package with them without rerunning anything.

- **The references and their pins.**
  - llubi, LLVM's UB-aware reference interpreter, and LLVM's parser and verifier, from LLVM
    23.1.6, the official Linux x86-64 release: `sh scripts/llvm-release.sh` fetches it, checks
    its published SHA-256, and unpacks the tools into `$LLVM2LEAN_TOOLS` (default
    `~/.cache/llvm2lean-tools`); it needs 1 GiB of memory and a 1.2 GB download.
  - The value tables of `LLVM2Lean/Validations/Value/`: llubi 23.1.6 (`Llubi/`), and llubi with
    LLVM's `APFloat` at 23.1.6 (`Float/Ref/`); each generator's header names its inputs.
  - LLVM's readings, `corpus/llvm-readings/`: `opt -O2` and single passes of LLVM 23.1.6, and
    llubi's outcomes on their inputs and outputs (`llubi.tsv`), behind the ledger of readings in
    its README: each reading where LangRef reads two ways, what settled it and at which release.
  - The validation cards, `bench/cases/`: programs compiled by Clang 23.1.6 and judged by llubi,
    native runs, the sanitizers, GenMC and Dartagnan against each card's expected behaviour; the
    versions are in each family's `summary.tsv`.
  - The litmus suites, `scripts/litmus/`: FVM's C11 suites (`research34`, `eg`) and Dat3M's and
    diy's, as C programs with threads compiled by Clang; the tool pins are in its README.
- **Recorded and compared.**
  - llubi's runs of S0-S2 are in `corpus/expectations/llubi/`, one shard per corpus folder and
    half of the alphabet, each record keyed by the file's blob hash, with the version, caps and
    flags in `corpus/expectations/llubi.meta.json`; the gate's `difftest` stage compares them.
  - The Verifier inputs and their manifest, `corpus/neg/llvm/` and `corpus/neg/manifest.tsv`,
    with LLVM's licence (`THIRD-PARTY.md`); the gate's `neg` stage runs them.
  - The value tables are Lean modules of the library `Validations`: `lake build` checks every row.
  - The cards' runs are `bench/cases/<family>/summary.tsv`, with the IR they ran in `ll/`;
    `python3 -I scripts/cases/card.py validate bench/cases/<family>` checks the cards.
  - The litmus verdicts are `LLVM2Lean/Tests/IR/Concurrency/litmus/results.tsv` and
    `rule-results.tsv`.
- **How to rerun**, on a Linux x86-64 machine with LLVM 23.1.6, sized for the run, never a laptop:
  - `sh scripts/llvm/llubi-records.sh [--check] [FILE...]`: llubi on S0-S2 (about 1 minute on
    4 CPUs, within llubi's caps of 256 MiB and 10^7 steps per run); `--check` fails on any
    difference from the records.
  - `sh scripts/llvm/neg-inputs.sh [--check]`: fetches LLVM's Verifier tests and rebuilds the
    inputs (about 2 minutes); `--check` fails on any difference from the vendored ones.
  - `sh scripts/llvm/litmus-ir.sh [--run] WORKDIR`: the litmus programs' IR and runs (about 20
    minutes on 4 CPUs).
  - The value tables' generators, `LLVM2Lean/Validations/Value/llubi_gen.py` and
    `LLVM2Lean/Validations/Value/Float/gen.py` with `apf.cpp`; the cards by the campaign's
    runner, which is not part of this package (`bench/cases/README.md`, "Running").
  - `sh scripts/llvm/recheck-readings.sh [--tools DIR] RELEASE [CASE...]`: the readings' cases
    (under a minute); fails on any difference from the stored outputs and `llubi.tsv`, listing
    the ledger rows that cite the changed case.
  - `sh scripts/llvm/recheck-libc.sh [--cc CC] LIB-RELEASE [PROBE...]`: the C library's probes
    (`corpus/llvm-readings/p*.c`) built and run against a glibc or musl release; fails on any
    difference from their stored outputs, listing the second table's rows that cite the probe.
  - `sh scripts/difftest/faults.sh --only roundtrip --only corpus`, with LLVM's tools on `PATH`:
    the fault cases of the tools that run LLVM (`ll-roundtrip` built first).
- **Which change reruns which.** A corpus file added or changed: `llubi-records.sh FILE`, then
  the gate. A hand case added to `corpus/neg/cases/`: `neg-inputs.sh`. A card added or changed:
  `card.py validate` (its runs are recorded, not rerun here). An LLVM bump: `recheck-readings.sh`
  first, each ledger row it flags decided again (`scripts/llvm/README.md`, "An LLVM bump"), then
  every other experiment, and `llvm-release.sh` moved to the new release.
  A glibc or musl bump: `recheck-libc.sh` (`scripts/llvm/README.md`, "A C library bump").
  A change to the semantics alone reruns no experiment: the gate compares it with the records.
- **When a result changes.** A verdict is never re-recorded silently, nor is our own outcome:
  `expect.py diff` fails on any change of the `ours` column of the stored expectations, also
  where the verdict still passes (a move into or out of our own `timeout` included: our fuel, heap
  and stack budgets are fixed by the gate, so it is deterministic), and on an allowlisted entry
  that now agrees, but not on a move to or from a `resource` death (the wall clock or the
  resident memory, which depend on the machine). `check.sh --allow-changed`,
  passed to `expect.py diff`, accepts the changes a pull request intends; `check.sh
  --update-expectations` writes the new verdicts, and refuses when a stage failed (unless
  `--force-update`); a pull request that changes a verdict, our outcome, a record,
  `corpus/allowlist.txt` or `corpus/neg/known.tsv` says which changed and why, in its
  "Validation" section. A per-file rule of the allowlist keyed on the message it covers matches
  nothing once the message changes, which sends it back to review; a `.*` rule matches any
  message.

## The pinned specification

LLVM's Language Reference, `llvm/docs/LangRef.md` of llvm-project at the `main` commit
`c46feed91da4bfa391118cbb7ad2a85f351f5fde`, with `UndefinedBehavior.md` and `Atomics.md` at the
same commit. No release carries that text yet: LLVM 23.1.6's tools serve as the reference
implementation, and the features of the pinned text that they lack are listed in
`corpus/untestable.tsv`, which the differential test reports as untestable rather than failing.

- **A rule cites it** by line, `LangRef c46feed:n` or `LangRef c46feed:n-m` (and
  `UndefinedBehavior.md:n`, `Atomics.md:n`), in the docstring of the definition that implements
  it. The manual cites it by heading at the same commit (`../WRITING.md`, "A language's manual";
  `docs/README.md`).
- **A move to a newer LangRef** re-cites every line citation through the diff of the two texts:
  `python3 -I scripts/langref_recite.py scan` classifies each cited range (unchanged, moved,
  changed, gone), `rewrite` re-cites the unchanged and moved ones, and each changed or gone range is
  read again by hand, with the rule that cites it.

## Known limits

By rule, a construct the semantics cannot model exactly gives `Outcome.unsupported` at run time,
or is rejected by the front end, rather than an answer. This release breaks the rule in the known
gaps and the known wrong answers, where it answers anyway. The limits are listed in:

- the named assumptions about what lies outside the module, which `llvm2lean-run --assumptions`
  reports for each module;
- `corpus/allowlist.txt`: the reviewed differences from llubi, each rule with its reason;
- `corpus/neg/known.tsv`: the inputs LLVM rejects and the front end accepts, with the reason;
- `corpus/untestable.tsv`: the features of the pinned LangRef that LLVM 23.1.6 lacks;
- `LLVM2Lean/Tests/IR/Sem/Pairs/KnownGaps.lean`: the known gaps, as tests (docs: limits, "Known
  gaps pinned by tests");
- the known wrong answers of this release (docs: limits, "Known wrong answers of this release");
- the manual's coverage table (docs: coverage, "The table") and its chapter on limits (docs:
  limits).

## The FVM release

The package requires FVM `fvm-v0.6.0` (`lakefile.toml`, `rev`), whose commit the three manifests,
`lake-manifest.json`, `scripts/pbt/lake-manifest.json` and `docs/lake-manifest.json`, record, and
its root module checks it: `example : FVM.version = "0.6.0" := rfl` in `LLVM2Lean.lean` fails under
another FVM. To move to a newer release: set `rev` to the new tag and the version in that check, run
`lake update fvm` here, in `scripts/pbt/` and in `docs/`, check that only the manifests' `rev` and
`inputRev` changed, then work through the tag's list of the changes that break requirers and its
renames, until every check passes. The package stays at most one minor release behind FVM
(`../fvm/CONTRIBUTING.md`, "Keeping languages in step"; `CONTRIBUTING.md`, "The `fvm` dependency").
What the package needs in FVM is FVM's own change (`CONTRIBUTING.md`, "Changing FVM").
