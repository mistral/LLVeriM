# Working in SvComp

This file documents the checks, test setup, validation boundaries, known limits, and dependency
pins for the `svcomp` package. It adds to `../../AGENTS.md` and wins inside `applications/svcomp/`
where the two differ. Every command runs from `applications/svcomp/`.

## Checks

Set `LEAN_NUM_THREADS` to the available CPUs so Lake does not spawn one `lean` process per host
CPU.

| check | command | time / memory (8 CPUs, `LEAN_NUM_THREADS=8`) | notes |
|---|---|---|---|
| build | `lake build` | ~3 min once `fvm` and `llvm2lean` are built, ~2.3 GiB single-process peak | builds `SvComp`, `Tests`, and `svcomp-check` with `warningAsError = true` |
| tests | `lake test` | < 1 s after build, small | runs `svcomp_test` (`scripts/check_verdicts.py`) against recorded `sv-benchmarks` verdicts |
| layers | `python3 -I .lake/packages/fvm/fvm/scripts/layers.py --language layers.toml` | < 1 s, small | checks library/test separation and allowed imports |
| citations | `python3 -I .lake/packages/fvm/fvm/scripts/citations.py --root .` | < 1 s, small | checks manual citations across package files |
| axioms & hygiene | `sh .lake/packages/fvm/fvm/scripts/axioms.sh --language .` | ~11 s after build, ~8.0 GiB peak | runs `hygiene.py --language layers.toml` and replays all constants through the kernel (standard axioms only) |

- **CI (`ci.toml`)** runs in the maintainers' repository, from which this one is copied at each
  release: it checks the package's pins, then runs `lake build`, `lake test`, FVM's layer gate and
  FVM's axiom gate on 4 CPUs with 16 GiB within 120 minutes.
- **Manual:** `svcomp` does not ship a Verso manual in `docs/` (optional for application packages,
  `../../AGENTS.md`).

## Test driver

`lake test` runs `svcomp_test` (root `MainTest.lean`): `python3 -I scripts/check_verdicts.py`,
which replays each recorded oracle in `validation/verdicts.tsv` through `.lake/build/bin/svcomp-check`
without searching. For each (task, property) row it checks that the module is admitted, that the
status and subproperty are the recorded ones, and that the run is a refutation if the row's
verdict is `expected=false` and is none if it is `expected=true`. All Lean tests (`#guard`s,
kernel `decide`s, and end-to-end proofs and refutations of `unreach-call`, `no-overflow` and
`termination`, the first two also over initialised globals) live in the `Tests` library
(`SvComp/Tests.lean` and `SvComp/Tests/`) and are checked when `lake build` elaborates the default
targets. No end-to-end `valid-memsafety` proof exists yet; `validMemSafety_of_bigStep`
(`SvComp/BigStep.lean`) is its bridge from a big-step proof.

## Validation and pinned specification

- **Pinned specification:** `sosy-lab/sv-benchmarks` commit
  `386399a15f904ff08c4a2d61abb06f8440838dfa`, specifically the four sequential C property files
  `c/properties/unreach-call.prp`, `c/properties/valid-memsafety.prp`,
  `c/properties/no-overflow.prp`, and `c/properties/termination.prp`, adapted to LP64 x86-64 Linux
  GNU LLVM IR over `LLVM2Lean`.
- **Recorded verdicts and comparison check:** `validation/verdicts.tsv` records 12 (task, property)
  pairs from 10 LP64 `sv-benchmarks` tasks accepted by `SvComp.admitModule` across all four
  properties (both `expected=true` and `expected=false`), with their compiled IR in `validation/ll/`
  and third-party notices in `validation/README.md`. For every `expected=false` task, `verdicts.tsv`
  pins one concrete oracle (`seed=<n>` or `env=<n,...>`) and `--fuel` that produces a refutation
  (`violation` for safety properties, `bad-outcome` or `lasso` for `termination`); for every
  `expected=true` task, the recorded run produces no refutation. `lake test`
  (`python3 -I scripts/check_verdicts.py`) compares `svcomp-check` against
  `validation/verdicts.tsv` without rerunning oracle search.
- **How to rerun and when:** Recompile `validation/ll/*.ll` from a local checkout of
  `sv-benchmarks` at commit `386399a15f904ff08c4a2d61abb06f8440838dfa` with
  `python3 -I scripts/check_verdicts.py --compile <sv-benchmarks-dir>` (< 2 s on 1 CPU, small
  memory; needs `clang`). Recompilation is required only when moving the pinned `sv-benchmarks`
  commit, adding tasks, or changing the compilation flags; changes to `SvComp` semantics or
  `svcomp-check` require only `lake build` and `lake test`. Never re-record a verdict in
  `validation/verdicts.tsv` silently: state with the change which verdicts changed and why.
- **Execution checker scope:** Concrete runs of `svcomp-check` never constitute a universal safety
  or termination proof; only a kernel-checked Lean theorem establishes `CanonicalProperty` or
  `CanonicalViolation`.

## Known limits

- Sequential LP64 x86-64 Linux GNU modules only (`int main(void)`); no `argc`/`argv` harness.
- `valid-memsafety` supports only the stack-only / no-heap fragment (`NoHeap`); heap-allocating
  modules are rejected by `admitModule`.
- `no-overflow` rejects `shl` (IR does not distinguish signed vs. unsigned left-shift operands),
  integer arithmetic on vectors, whose lanes the observation does not read, and `llvm.abs`
  (`ovRejectInst`, `SvComp/Overflow.lean`), and counts `INT_MIN % -1` as overflow per C11 6.5.5p6.
- Admitted external declarations are limited to the integer `__VERIFIER_nondet_*` family,
  `__VERIFIER_nondet_memory`, stack built-ins (`abort`, `exit`, `free`, `memcpy`, `memmove`,
  `memset`, `strlen`, `memcmp`), `__assert_fail`, and the `unreach-call` target; indirect calls,
  alias metadata, general floating-point nondet, and concurrency are outside scope.
- Proofs establish IR properties relative to `LLVM2Lean` and `SvComp`'s adapter, not a certified
  C-to-LLVM translation.
- Every proof rests on LLVM2Lean 0.4.1 and inherits its known wrong answers and known gaps
  (LLVM2Lean's manual, chapter Limits, "Known wrong answers of this release" and "Known gaps pinned
  by tests"): a proof about a run that meets one can be false of the compiled program.

## Dependencies (`fvm` and `llvm2lean`)

`svcomp` requires `fvm` at `fvm-v0.6.0` and `llvm2lean` at `llvm2lean-v0.4.1` (`lakefile.toml`,
`rev`), matching `llvm2lean`'s own `fvm` release. `SvComp.lean` enforces the FVM pin with `example : FVM.version = "0.6.0" := rfl`. To move to a newer release: update `rev` in
`lakefile.toml`, update `FVM.version` in `SvComp.lean` and `lean-toolchain` if FVM moved, run
`lake update`, verify `lake-manifest.json`, and run the checks above.
