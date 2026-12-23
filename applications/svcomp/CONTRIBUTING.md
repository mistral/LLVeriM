# Contributing to `svcomp`

`svcomp` is a Lake package in this repository built on `llvm2lean` and `fvm`. The paths in this file
are relative to `applications/svcomp/`, and its commands run there. These rules are the
maintainers'; this repository takes issues, not pull requests (`../../README.md`).

## Rules every change follows

- The repository rules in `../../AGENTS.md`: one package per pull request, never edit `fvm/` or
  `llvm2lean/` in a `svcomp` pull request, one idea per commit, no `sorry` and no new axiom, no
  secrets or personal data.
- FVM's rules for packages in `../../fvm/CONTRIBUTING.md` ("Language packages").
- **Lean v4.35.0, core and `Std`, `fvm` and `llvm2lean` at their release pins.** No Mathlib, no
  other dependency.
- **No `sorry`, no extra axioms, no `bv_decide` or `native_decide`.** Every constant in `SvComp`,
  `SvComp.Tests`, and `MainSvCompCheck` uses only `propext`, `Classical.choice`, and `Quot.sound`;
  FVM's axiom and hygiene gates (`sh .lake/packages/fvm/fvm/scripts/axioms.sh --language .`) must
  pass.
- **No warnings.** `lakefile.toml` sets `warningAsError = true`.
- **Keep tests under `SvComp/Tests/`.** Library modules under `SvComp/` never import test modules,
  enforced by `layers.toml` and FVM's layer gate.
- **One executable root outside the libraries.** `MainSvCompCheck.lean` only calls `SvComp.main`
  so `axioms.sh` can check it in its own environment and verify its line budget.

## Dependencies (`fvm` and `llvm2lean`)

`lakefile.toml` requires `fvm` and `llvm2lean` from Git at matching release tags (`fvm-v0.6.0` and
`llvm2lean-v0.4.1`), never by `path = "../../..."`. To develop against a local `llvm2lean/` or `fvm/`
checkout, use `.lake/package-overrides.json` (ignored by `.gitignore`):

```json
{"schemaVersion": "1.3.0",
 "packages": [
   {"type": "path", "name": "fvm", "dir": "../../fvm", "inherited": false},
   {"type": "path", "name": "llvm2lean", "dir": "../../llvm2lean", "inherited": false}
 ]}
```

When moving to a newer `llvm2lean` (and `fvm`) release: update `rev` in `lakefile.toml`, update
`example : FVM.version = "<version>" := rfl` in `SvComp.lean` and `lean-toolchain` if FVM moved,
run `lake update`, and verify that all builds and FVM gates pass.
