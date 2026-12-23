# SvComp

SV-COMP verification properties, program-logic adapters, proof helpers, and an admission/execution
checker (`svcomp-check`) for sequential LP64 LLVM IR modules, built on `llvm2lean` and `fvm`.

## Scope

`SvComp` adapts `LLVM2Lean`'s semantics and ownership program logic to four SV-COMP properties on
sequential LP64 x86-64 Linux GNU LLVM IR modules with entry point `int main(void)`:

- **`unreach-call`** (`SvComp.UnreachCall` / `SvComp.ReachableError`): observes a named target
  function at resolved call entry before its body executes.
- **`valid-memsafety`** (`SvComp.ValidMemSafety` / `SvComp.MemoryViolation`): covers `valid-free`,
  `valid-deref`, and `valid-memtrack` on the stack-only / no-heap fragment, as claims about the
  LLVM IR. `valid-free` and `valid-deref` are read as no undefined behaviour, a stronger obligation
  that judges an access by LLVM's block bounds, not by C's subobject bounds. `valid-memtrack` holds
  because no heap block ever exists: the `NoHeap` invariant, defined in `SvComp/Adapter.lean`, which
  `SvComp/NoHeap.lean` proves every step of the fragment keeps. C's undefined behaviour that LLVM
  IR defers as poison, and C's subobject bounds, are left to the translation from C, which is
  trusted.
- **`no-overflow`** (`SvComp.NoOverflow` / `SvComp.OverflowViolation`): observes signed integer
  overflow on `add nsw`, `sub nsw`, `mul nsw`, `sdiv`, and `srem` before execution
  (`SvComp/Overflow.lean`, `SvComp/OverflowLogic.lean`).
- **`termination`** (`SvComp.Terminates`): total correctness of `main` over all oracles, ruling out
  undefined behavior, unsupported/ill-formed steps, stack overflow, and address-space exhaustion
  (`SvComp/Termination.lean`, `SvComp/BigStepTotal.lean`, `SvComp/TotalRules.lean`).

Each property is stated over LLVM2Lean 0.4.1's semantics of the module, so a proof of it inherits
that release's known wrong answers and known gaps (LLVM2Lean's manual, chapter Limits, "Known wrong
answers of this release" and "Known gaps pinned by tests"): a proof about a run that meets one can
be false of the compiled program.

`SvComp/Canonical.lean` exposes the proof-target facade (`svcomp_module%`, `svcomp_module_file%`,
`svcomp_def`, `svcomp_def_file`, `CanonicalProperty`, `canonicalProperty_of_bigStep`,
`canonicalProperty_of_bigStepTerminates`, and `admit_of_toOption`); `CanonicalViolation`, the
violation target, is defined in `SvComp/Adapter.lean`.

## Contents

| path | what it holds |
|---|---|
| `SvComp/Adapter.lean`, `Overflow.lean`, `Termination.lean` | module admission (`admitModule`), external environment calls, and property definitions |
| `SvComp/NoHeap.lean`, `EnvKeeps.lean` | stack-only / no-heap tracking and environment-frame preservation |
| `SvComp/BigStep.lean`, `BigStepTotal.lean`, `Logic.lean`, `OverflowLogic.lean`, `TotalRules.lean` | bridges from big-step triples and ownership walks to SV-COMP safety and termination properties |
| `SvComp/Externals.lean`, `InitGlobals.lean` | external-call proof helpers and global-initialization entry bridges |
| `SvComp/Check.lean`, `MainSvCompCheck.lean` | the `svcomp-check` admission and concrete-execution CLI |
| `SvComp/Canonical.lean` | immutable module elaboration (`svcomp_def`, `svcomp_def_file`) and the canonical property target |
| `SvComp/Tests/` | unit tests, and end-to-end proofs and refutations of `unreach-call`, `no-overflow` and `termination`, the first two also over initialised globals; no end-to-end `valid-memsafety` proof yet, though `validMemSafety_of_bigStep` (`SvComp/BigStep.lean`) bridges to it from a big-step proof |
| `validation/`, `scripts/check_verdicts.py`, `MainTest.lean` | recorded `sv-benchmarks` verdicts (`386399a15f9`) and the `lake test` comparison driver |

## Third-party notices

The source programs, licences, and changes for the validation corpus and the restated termination
example are listed in [THIRD-PARTY.md](THIRD-PARTY.md). Byte-for-byte licence texts are in
[LICENSES/](LICENSES/).

## Requiring it from another project

A project requires the package from Git, with `subDir = "applications/svcomp"`, at a release tag
`svcomp-v<version>` (`../../README.md`, "Requiring a package"):

```toml
[[require]]
name = "svcomp"
git = "https://github.com/mistral/LLVeriM.git"
rev = "svcomp-v0.2.1"
subDir = "applications/svcomp"
```

The package requires `llvm2lean` at `llvm2lean-v0.4.1` and `fvm` at `fvm-v0.6.0`.

## Building and checking

```sh
LEAN_NUM_THREADS=4 lake build
LEAN_NUM_THREADS=4 lake build svcomp-check
lake test
python3 -I .lake/packages/fvm/fvm/scripts/layers.py --language layers.toml
python3 -I .lake/packages/fvm/fvm/scripts/citations.py --root .
sh .lake/packages/fvm/fvm/scripts/axioms.sh --language .
```

`AGENTS.md` lists each check with its resource cost, known limits, and dependency update steps.
