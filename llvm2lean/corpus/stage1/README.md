# Corpus stage S1: llubi's own tests

LLVM's tests of llubi, its reference interpreter, as inputs of the differential test
(`scripts/difftest/README.md`).

| path | is |
|---|---|
| `upstream/*.ll` | the 168 files of LLVM's `llvm/test/tools/llubi/` at the tag `llvmorg-23.1.3` (tree `f2106b5a8adff6b50572ebfe1c80dbb7e41d8d78`, the same at `llvmorg-23.1.6`), unchanged |
| `expanded/<test>[.rN].ll` | 195 files that `scripts/difftest/expand_lit.py` derives from them, one per `RUN:` line: its `sed` substitutions applied, its llubi flags in an `; ORACLE-ARGS:` line; the test's `RUN:` and `CHECK` lines are kept as comments, and a comment names the test and the line it comes from |
| `expanded/manifest.jsonl` | per expanded file, the outcome the test's `CHECK` lines expect (`expand_lit.py --check` compares llubi's records with it) |
| `LICENSE.TXT` | LLVM's licence, `llvm/LICENSE.TXT` (the same text at both tags) |

## Licence

These files are part of the LLVM Project, which is under the Apache License v2.0 with LLVM
Exceptions; `LICENSE.TXT` is its text. The files under `expanded/` are modified versions of the
tests they name, made by `scripts/difftest/expand_lit.py` as described above.

## Remaking them

At an LLVM bump, copy `llvm/test/tools/llubi/*.ll` of the new tag into `upstream/` and run
`python3 -I scripts/difftest/expand_lit.py`; then record llubi's results on the changed files
(`sh scripts/llvm/llubi-records.sh FILE...`).
