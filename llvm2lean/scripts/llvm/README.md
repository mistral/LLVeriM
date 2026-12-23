# Experiments against LLVM

The gate, `scripts/check.sh`, needs Lean, Lake and Python 3 only: it checks the package against
results recorded in it and runs no LLVM tool. The experiments that made those results run LLVM's
tools, or for the C library's readings a C compiler and the library; they rerun at an LLVM bump
(scripts/llvm-release.sh pins the release, 23.1.6), at a C library bump, or when their inputs
change, and their output is committed. The first two below take `--check`, and the readings'
rechecks check by default: each reruns the experiment and fails if its results differ from the
recorded ones.

| experiment | script | records | rerun when |
|---|---|---|---|
| llubi on the differential test's corpus (S0-S2) | `llubi-records.sh [--check] [FILE...]` | `corpus/expectations/llubi/` (shards by corpus path), `llubi.meta.json` | a corpus file is added or changed (give it as FILE); an LLVM bump (no FILE) |
| the negative corpus from LLVM's Verifier tests | `neg-inputs.sh [--check]` | `corpus/neg/manifest.tsv`, `corpus/neg/llvm/` (README there) | an LLVM bump; a hand case added to `corpus/neg/cases/` |
| the litmus suites as LLVM programs | `litmus-ir.sh [--run] WORKDIR` | `LLVM2Lean/Tests/IR/Concurrency/litmus/results.tsv` (the IR is not tracked) | a clang bump; a suite changed |
| llubi's own lit tests, expanded (S1) | `python3 -I scripts/difftest/expand_lit.py` | `corpus/stage1/expanded/` (README in `corpus/stage1/`) | an LLVM bump |
| the bench cards' IR and oracle runs | the campaign's runner, not published, so only the maintainers rerun it (`bench/cases/README.md`, "Running") | `bench/cases/<family>/{ll/,summary.tsv}` | a card added; an LLVM bump |
| the value tables (llubi, APFloat) | `LLVM2Lean/Validations/Value/llubi_gen.py`, `LLVM2Lean/Validations/Value/Float/gen.py` with `apf.cpp` | `LLVM2Lean/Validations/Value/Llubi/`, `LLVM2Lean/Validations/Value/Float/Ref/`: Lean tests that `lake build` checks | an LLVM bump |
| LLVM's readings: `opt` outputs and llubi's outcomes on the ledger's cases | `recheck-readings.sh [--tools DIR] [--write] RELEASE [CASE or ROW...]` | `corpus/llvm-readings/` (`<case>.<pass>.ll`, `llubi.tsv`; the ledger in its README) | an LLVM bump (no CASE); a case added (`--write`, the case) |
| the C library's readings: the probes' outputs against glibc or musl | `recheck-libc.sh [--cc CC] [--write] LIB-RELEASE [PROBE or ROW...]` | `corpus/llvm-readings/` (`p*.c`, `<probe>.<lib>.out`; the ledger's second table in its README) | a glibc or musl bump (no PROBE); a probe added (`--write`, the probe) |

On Linux, `sh scripts/llvm-release.sh` puts the release's tools in the tools cache
(`$LLVM2LEAN_TOOLS`, default `~/.cache/llvm2lean-tools`). An experiment takes them from its flag
(`llubi-records.sh --llubi`, `neg-inputs.sh --llvm-bin`, `litmus-ir.sh --llvm`,
`recheck-readings.sh --tools`, the directory of the tools) or, for the first two, from `$LLVM`
(their directory) or `PATH`; the recheck defaults to `$LLVM2LEAN_TOOLS/llvm-RELEASE/bin`. On
macOS, Homebrew's LLVM serves where its version is the release's.

## An LLVM bump

Every reading in the ledger (`corpus/llvm-readings/README.md`) was settled at a release; a move to a
new one rechecks each before the pin moves:

1. Fetch the new release's tools (`sh scripts/llvm-release.sh`, once its pin names the release, or
   any directory of its `opt`, `llvm-as` and `llubi`).
2. `sh scripts/llvm/recheck-readings.sh --tools DIR NEW` (Linux x86-64, a job sized for it: about a
   second per case). Exit 0: every case's outputs and outcomes are unchanged, and the ledger rows
   that cite cases stand. Exit 1: it lists each change (old and new llubi outcomes; the `opt` diffs
   in the work directory it prints) and the rows that cite the changed case.
3. For each flagged row, read the change: a pass that no longer acts, or acts differently, or llubi
   answering otherwise, may change the reading by the rule's steps, and with it a verdict, which is
   then changed in the semantics with its tests, never silently. Then store the new results
   (`--write NEW`), set the row's LLVM column to the new release, and cite the new release's
   `file:line` where a cited line moved.
4. Re-read by hand the source of each row with no case, which the script lists at the end, and
   rerun the other experiments above.

`--self-test` checks the script itself with stub tools, no LLVM tool needed, in a few seconds; the
gate's `self-tests` stage runs it.

## A C library bump

The ledger's second table (`corpus/llvm-readings/README.md`, "The C library's readings") was settled
at musl 1.2.5 and glibc 2.35, with glibc 2.44's files read where its rows say so. A move to another
release of either library rechecks it:

1. On Linux x86-64, with the release's library and a compiler that builds against it (`gcc` for
   the system's glibc, `musl-gcc` for musl): `sh scripts/llvm/recheck-libc.sh [--cc CC] glibc-X`
   (or `musl-X`). Exit 0: every probe prints what is stored. Exit 1: it lists each change (the
   diffs in the work directory it prints) and the rows that cite the changed probe. No musl output
   is stored yet: a first musl run flags every probe as not stored.
2. For each flagged row, decide the reading again by the rule's steps; a verdict that moves is
   changed in the semantics with its tests, never silently. Then store the new outputs (`--write`),
   and update the row's release column and its citations.
3. Re-read at the new tag the source lines each row cites, starting with the rows with no probe,
   which the script lists after a run of every probe.

`recheck-libc.sh --self-test` checks the script with a stub compiler whose programs replay the
stored outputs, no C library needed; the gate's `self-tests` stage runs it.
