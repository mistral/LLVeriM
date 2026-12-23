#!/bin/sh
# FVM's checks, on FVM's package, the folder fvm/ of the repository. Runs every stage, even after a
# failure, prints one line per stage, and exits 1 if any stage failed.
#
#   sh scripts/check.sh      (from any folder: the script runs in its package)
#
# Stages, in order:
#   build       `lake build --wfail`: the default targets, FVM, FVMTests, every library with its
#               tests and its validation (which checks the recorded results of its
#               experiments; no experiment runs), and AllTests. A warning fails it:
#               lakefile.toml sets `warningAsError`, so a `sorry` written in the source
#               (unless a `#guard_msgs` consumes its warning, which the hygiene stage
#               refuses), or a definition of FVM or of a library without a docstring,
#               fails the build.
#               `--wfail` is redundant with the option for Lean's warnings, and stays as a
#               second guard.
#   cases       `LEAN_ABORT_ON_PANIC=1 lake exe fvm-cases`: FVM's compiled test runner, the
#               `#guard_case`s of the modules that AllCases.lean imports, each timed, exit 1 if
#               one fails; a panic, which would return a default value, stops it. Building it runs
#               the lint `#check_light_init` on its imports: no definition without arguments
#               that computes when the runner starts (docs: test kit, "What a runner imports").
#   package     `sh scripts/package.sh`: `FVM.version` is the version in lakefile.toml, and a Lake
#               project outside the repository requires FVM from Git, in the repository's folder
#               fvm/, at a commit and at the tag `fvm-v<version>`, as a language does, and builds a
#               module that imports a layer of the core and a library.
#   axioms      `sh scripts/axioms.sh <roots>`, the roots that `scripts/layers.py --roots` prints
#               (FVM.Core, FVM.Tests.Core, every library, its tests and its validation): every
#               constant of every module of theirs (theorems, defs, instances, private and internal
#               names; every module under their folders, imported by the root or not) uses only
#               propext, Classical.choice and Quot.sound; every constant goes through the kernel
#               again (a replay), and each name is defined by one module. It lists, without failing,
#               the constants trusted without proof (`opaque`, `partial def`, `initialize`,
#               `@[extern]`, `@[implemented_by]`). In the tests this catches what --wfail does not:
#               a `native_decide`, `bv_decide` or declared axiom in a named declaration, a
#               declaration the kernel never checked (`debug.skipKernelTC`), or a failed definition
#               whose error a `#guard_msgs` consumed. It cannot see an `example`, which leaves no
#               constant: the hygiene stage finds those tactics in the text.
#   layers      `python3 -I scripts/layers.py`: every import goes to the importer's layer or a
#               lower one (Base < Iteration < Logic < Machine < Trace < Effects < Choice <
#               Memory, the trace layer's event steps lower than its trace base), tests
#               included; the core imports no library, a library, its tests and its validation
#               import only what its row of the table allows, and only the test driver imports
#               a validation; lakefile.toml and AllTests.lean agree with the table.
#   hygiene     `python3 -I scripts/hygiene.py`: every tracked text file of FVM, and of the
#               repository's own (at its top and under .github/), has no trailing whitespace, a
#               final newline and LF line endings, every Lean file no tab, and docs/lean-toolchain
#               is identical to lean-toolchain. No Lean file of FVM uses, outside its comments and
#               strings, `native_decide`, `decide +native`, `bv_decide` or `debug.skipKernelTC`,
#               which an `example` would hide from the axiom gate. Every `rev = "fvm-v…"` and
#               `FVM.version = "…"` of the READMEs, CONTRIBUTING.md and the manual names the
#               version of lakefile.toml.
#   citations   `python3 -I scripts/citations.py`: every citation `(docs: <chapter>, "<heading>")`
#               outside docs/ (the core, the libraries, their tests and validation, scripts/,
#               CONTRIBUTING.md) names a chapter of the manual (listed in docs/README.md) and a
#               heading of that chapter, verbatim. A language cites the manual of a package it
#               requires, such as FVM's, as `(fvm docs: <chapter>, "<heading>")`, checked in that
#               package's copy; FVM requires none, so in FVM that form is an error.
#   self-tests  `sh scripts/axioms.sh --self-test`, and `python3 -I scripts/X.py --self-test` for
#               X in layers, hygiene, citations and api: each gate fails on its planted violations,
#               for the planted reason (api.py, the release's list of removed declarations, on
#               fixture lists).
#
# Each stage's full output goes to a log in a new temporary directory, printed at the end.
set -u
cd "$(dirname "$0")/.." || exit 2
logs=$(mktemp -d)
failed=0

# stage NAME CMD...: run CMD with its output in $logs/NAME.log and print one line: the verdict,
# the time, and the summary line that SUMMARY (a function of the log) extracts.
stage() {
  _name=$1; shift
  _log="$logs/$_name.log"
  _t0=$(date +%s)
  if "$@" > "$_log" 2>&1; then _verdict=ok; else _verdict=FAILED; failed=1; fi
  _secs=$(( $(date +%s) - _t0 ))
  printf '%-11s %-6s %4ss  %s\n' "$_name" "$_verdict" "$_secs" "$(summary "$_name" "$_log")"
}

summary() {
  case "$1" in
    build) tail -n 1 "$2" ;;
    axioms) grep -E 'axiom gate: [0-9]|axiom gate: no|axioms.sh:' "$2" | tail -n 1 |
              sed 's/^error: //' ;;
    self-tests) grep -E 'self-test: ' "$2" | tr '\n' ';' | sed 's/;$//; s/;/; /g' ;;
    *) tail -n 1 "$2" ;;
  esac
}

self_tests() {
  _rc=0
  sh scripts/axioms.sh --self-test || _rc=1
  python3 -I scripts/layers.py --self-test || _rc=1
  python3 -I scripts/hygiene.py --self-test || _rc=1
  python3 -I scripts/citations.py --self-test || _rc=1
  python3 -I scripts/api.py --self-test || _rc=1
  return $_rc
}

# The axiom gate over every root of the table of libraries; no root list, no gate.
axioms() {
  _roots=$(python3 -I scripts/layers.py --roots) || return 1
  # shellcheck disable=SC2086  # module names, no whitespace
  sh scripts/axioms.sh $_roots
}

stage build lake build --wfail
stage cases env LEAN_ABORT_ON_PANIC=1 lake exe fvm-cases
stage package sh scripts/package.sh
stage axioms axioms
stage layers python3 -I scripts/layers.py
stage hygiene python3 -I scripts/hygiene.py
stage citations python3 -I scripts/citations.py
stage self-tests self_tests

echo "logs: $logs"
if [ "$failed" -ne 0 ]; then echo "check: FAILED"; exit 1; fi
echo "check: ok"
