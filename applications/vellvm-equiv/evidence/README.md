# Agreement between LLVM2Lean and Vellvm in Lean

This folder holds the evidence from running the two Lean 4 semantics of LLVM IR in
this package on the same programs: where they agree, where they disagree, and how
Vellvm in Lean compares against Vellvm's own OCaml interpreter.

- `agreement.tsv`: one row per program of the corpus, the two runs' observations side
  by side and their agreement class.
- `records.jsonl.gz`: the compact per-program verdicts the table is built from, one
  JSON object per line, keyed by the program's number in `../harness/corpus.txt`
  (numbered from 1). This omits timings, paths, diagnostics and output text; it keeps
  the deterministic observations and the SHA-256 of each bounded stdout.
- `disagreements.tsv`: for each `differ` row of the table, the entry of `../DIFFERENCES.md`
  it maps to, the entry's class and the basis of the mapping.
- `data/`: the recorded Vellvm OCaml observations the `ocaml_check` column compares
  against (see `data/README.md`).

The versions are vellvm-equiv 0.2.0, LLVM2Lean 0.4.1, FVM 0.6.0, Vellvm in Lean as in this
folder (Vellvm commit `7f0610c`), Lean 4.35.0, and LLVM's Language Reference at llvm-project commit
`c46feed`, the version LLVM2Lean pins.

## The agreement table

`agreement.tsv` has one row per program of `../harness/corpus.txt` (2,998 programs), in
the same order, with these columns:

| column | meaning |
|---|---|
| `file` | the program's path, as `../harness/corpus.txt` lists it |
| `corpus` | the corpus the program belongs to (by path prefix) |
| `vellvm` | how Vellvm in Lean's run ended (`ret`, `ub`, `noclaim`, `frontend`, `timeout`, `resource`, `crash`, ...); on the 2 `ocaml-substitute` rows, how the recorded OCaml run ended (below) |
| `vellvm_value` | the returned value, where the run returns one |
| `llvm2lean` | how LLVM2Lean's run ended |
| `llvm2lean_value` | low 8 bits for integers, the poison marker or 0 otherwise, where the run returns one |
| `class` | the agreement class (below) |
| `kind` | for `differ`, what differs; for `agree-weak`, what was compared; `-` otherwise |
| `outcomes` | sampled outcomes of LLVM2Lean's nondeterministic run that agree with Vellvm's |
| `llubi` | the recorded `llubi` ending, where available |
| `ocaml_check` | the comparison against the recorded Vellvm OCaml observation (below) |

### Agreement classes

- `agree`: the two runs' standard outputs are equal and their ends match. Only standard
  output is compared: its first 4,096 characters, and the SHA-256 of the whole when either
  run prints more (`harness/run_cli.py`, `classify`); standard error is not compared,
  where the theorems' observations hold both streams. This class is never assigned to a
  return: a return is compared using low 8 bits for integers, the poison marker or 0
  otherwise (below), so every `agree` row is a non-return ending — both runs end the same
  way (in this table, all 194 are both undefined behaviour) with equal output. The ends
  matching does not mean the underlying reasons are identical.
- `agree-weak`: the standard outputs are equal and both runs return, but the returned
  value is not compared for equality. `kind` says what was compared: `low8` (an integer's
  low 8 bits), `poison` (poison markers), or `nonint` (the noninteger placeholder, where
  no value is compared).
- `differ`: the two runs' observations differ; `kind` says what differs (`end`,
  `stdout`, `value`, comma-separated). The differing programs map to families of
  entries in `../DIFFERENCES.md`.
- `scope-vellvm`, `scope-llvm2lean`, `scope-both`: one or both runs leave the
  semantics' scope (Vellvm's failure or an external call it does not interpret;
  LLVM2Lean's `unsupported`).
- `frontend`: at least one front end rejects the program. Of the 974 `frontend` rows, both
  front ends reject the program in 203. In 340, one rejects it and the other runs it to a
  return, undefined behaviour or a trap: 204 where only LLVM2Lean rejects it, 136 where only
  Vellvm does. In the other 431, one rejects it and the other leaves its scope (428) or hits a
  cap (3). LLVM2Lean's negative corpus (`neg`, 492 programs) holds programs LLVM rejects (491;
  LLVM was not run on the other, `non-integer-gep-index.ll`): Vellvm accepts 357 of them and
  runs 100 to a return or undefined behaviour, and 4 of these agree with LLVM2Lean, so they
  count among the 722 agreeing programs. These counts follow the table's labels, and two
  `frontend` labels are not rejections by Vellvm: `yarpgenv1_1.ll`, whose parsed form
  overflowed the printer's stack, and `non-integer-gep-index.ll`, which `vellvm -i` ran; by
  the OCaml records, Vellvm accepts 358 of the `neg` programs.
- `timeout`: a run hit a limit (wall-clock, memory or fuel); which limit is hit may
  vary between runs.
- `crash`: a run crashed.
- `nodata`: no observation was recorded for the program.

### The `ocaml_check` column

This column compares Vellvm in Lean's run against the recorded observation of Vellvm's
own OCaml interpreter. `ocaml_record` reads the original `vellvm -i` record (30-second
cap; see `data/README.md`); after an original timeout, it uses a completed extended
record from `data/vellvm-i-long.jsonl` when one is available. The comparison is of
normalized stdout (the header and, on the OCaml side, the printer's location lines
stripped), the kind of failure, and the success flag — not raw output equality:

- `match`: the recorded OCaml observation agrees with Vellvm in Lean's run.
- `mismatch`: it disagrees.
- `na`: no comparison was made. This covers programs the OCaml front end rejected,
  programs whose recorded OCaml run timed out, and programs where Vellvm in Lean's own
  run hit a cap before a comparison could be made.
- `ocaml-substitute`: the recorded OCaml observation is used as the record's
  observation after Vellvm in Lean's run hit a cap. This is a substitution, not
  evidence that the port would have produced the same observation with a longer
  timeout; the cap reason is kept on the record.

## Counts

Produced by `python3 -I harness/run_cli.py --counts evidence/agreement.tsv` from
this package's folder:

| corpus | programs | agree | agree-weak | differ | scope-vellvm | scope-llvm2lean | scope-both | frontend | timeout | crash | nodata |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| vellvm | 542 | 4 | 296 | 2 | 39 | 0 | 117 | 84 | 0 | 0 | 0 |
| S0 | 173 | 29 | 41 | 22 | 19 | 42 | 12 | 4 | 4 | 0 | 0 |
| S1 | 195 | 62 | 22 | 10 | 20 | 8 | 2 | 65 | 6 | 0 | 0 |
| S1-upstream | 168 | 31 | 21 | 7 | 20 | 8 | 1 | 75 | 5 | 0 | 0 |
| S2 | 177 | 28 | 2 | 6 | 112 | 0 | 6 | 23 | 0 | 0 | 0 |
| llvm-readings | 302 | 6 | 72 | 46 | 28 | 49 | 13 | 67 | 21 | 0 | 0 |
| neg | 492 | 0 | 4 | 0 | 0 | 0 | 88 | 400 | 0 | 0 | 0 |
| bench-cases | 872 | 34 | 68 | 6 | 326 | 5 | 150 | 231 | 52 | 0 | 0 |
| bench-b1 | 35 | 0 | 0 | 0 | 0 | 0 | 18 | 17 | 0 | 0 | 0 |
| bench-b2 | 42 | 0 | 2 | 0 | 0 | 0 | 32 | 8 | 0 | 0 | 0 |
| **total** | 2998 | 194 | 528 | 99 | 564 | 112 | 439 | 974 | 88 | 0 | 0 |

- All rows: 821 compared, 722 agreeing (194 agree, 528 agree-weak), 99 differing, 2177 not compared. Weak agreements: 415 low8, 54 poison, 59 nonint.
- Excluding OCaml substitutions: 819 compared, 720 agreeing (194 agree, 526 agree-weak), 99 differing, 2177 not compared. Weak agreements: 413 low8, 54 poison, 59 nonint.

`ocaml_check` (vellvm-lean against the recorded `vellvm -i`): match 2464, mismatch 0, na 532, ocaml-substitute 2.

### Reading the counts

- **Compared**: 821 programs where both runs produced an observation inside their
  scope (194 `agree` + 528 `agree-weak` + 99 `differ`). This count includes the 2
  OCaml substitutions.
- **Agreeing**: 722 of the 821 compared programs. All 194 `agree` rows are non-return
  endings — both runs end the same way (here, all are both undefined behaviour) with
  equal output; `agree` is never assigned to a return. The 528 **agreeing** returns are
  `agree-weak` (four further ret/ret pairs differ): 415 use low 8 bits for integers,
  54 use the poison marker, and 59 use 0 otherwise (the noninteger placeholder; no value
  is compared). Excluding the 2 OCaml substitutions, 819 programs are compared and 720
  agree (194 `agree`, 526 `agree-weak`). 703 of the 722 print nothing, so they agree only
  on 8 bits of a returned integer (400), on a poison marker (54), on both ending in
  undefined behaviour, without its kind (190), or only on returning, with no value
  compared (59). 4 of the 722 are programs LLVM rejects (`neg`; see `frontend` above).
- **Partly sampled agreement**: three `agree-weak` rows agree on only some of LLVM2Lean's
  sampled outcomes (`outcomes`): `llvm2lean/corpus/stage0/fidelity/freeze.ll` and
  `llvm2lean/corpus/stage0/fidelity/freezepoison.ll` on 1 of 5, and
  `llvm2lean/corpus/stage0/coverage/flags_poison.ll` on 1 of 2. Each freezes poison: Vellvm
  returns 0, and LLVM2Lean's oracle chooses the frozen value (0 at `Orc.zero`; D-0037,
  both-allowed).
- **Differing**: 99 programs, mapping to families of entries in `../DIFFERENCES.md`.
- **Uncounted rows**: the remaining 2,177 programs are not compared — one or both runs
  leave scope (1,115 `scope-*`), at least one front end rejects the program (974
  `frontend`), or a run hit a limit (88 `timeout`). These rows are unclassified for
  agreement: they are neither agreements nor disagreements. A cap takes precedence over
  the other run's definite end (`../harness/run_cli.py:506`), so 12 rows where LLVM2Lean
  ends in undefined behaviour and Vellvm in Lean hits a cap are not among the 99 differing,
  though `../DIFFERENCES.md` documents 11 of them: D-0035's silent cycles (7 rows) and
  D-0036's oversized `alloca` (4 rows).
- **OCaml comparison**: of the 2,998 programs, 2,464 match the recorded OCaml
  observation, 532 have no comparison (`na`), and 2 are substitutions
  (`ocaml-substitute`). No program mismatches. The 2 substitutions are
  `third_party/vellvm/tests/perf/calls-large-fn.ll` and
  `third_party/vellvm/tests/perf/calls-many-fns.ll`, where Vellvm in Lean hit its
  memory cap and the recorded OCaml observation (which ended normally) is kept as the
  record's observation. The 2,464 matches are of three kinds: 870 returns, where the
  output and the printed value are compared; 265 undefined-behaviour ends, where the
  output and the failure kind are compared; and 1,329 runs that both sides stop at the
  same `Failure` kind, where only the output printed before it is compared: 790 at a
  call Vellvm does not interpret, and 539 at another failure (446 of them because the
  program has no `main`). Vellvm in Lean reads the AST that Vellvm's OCaml
  parser recorded (`../harness/run_cli.py:215-235`), so the comparison covers the
  translated interpreter, not parsing.

The differing ret/ret pairs mentioned above are counted from the committed table by this
command, which prints `4`:

```sh
python3 -I - <<'PY'
import csv
with open("evidence/agreement.tsv", encoding="utf-8") as f:
    rows = csv.DictReader(f, delimiter="\t")
    print(sum(r["vellvm"] == r["llvm2lean"] == "ret"
              and r["class"] == "differ" for r in rows))
PY
```

## Reproduction

From this package's folder (`applications/vellvm-equiv/`), with its Lake dependencies
available and Python 3.10+:

```sh
sh evidence/reproduce.sh
```

This checks that `records.jsonl.gz` reproduces `agreement.tsv` byte-for-byte, checks
`disagreements.tsv` with `scripts/check_disagreements.py`, and prints the counts above.
That map check checks coverage (exactly the `differ` rows), entry ids and classes against
`../DIFFERENCES.md`; it does not check that an entry describes its row. The default mode
pairs the compact observations and counts the *recorded* OCaml verdicts; it does not rerun
either interpreter. Volatile timings are excluded from the compact verdicts and from the
agreement table.

The default check reconstructs the table from the recorded results. A fresh `--rerun` depends on
the host and its limits. For example, a run recorded as `timeout` may instead crash, and the
number of available OCaml comparisons may change.

The measurements used a separate build with four trusted thunk implementations. For
reruns `evidence/scripts/runtime.py` installs them in a disposable copy, never in the
proof workspace. The implementations use `unsafeCast` and are not part of the package's
checked libraries; the sources and licences are in `../THIRD-PARTY.md`, "Executable used
for the agreement table". The runs are bounded (wall-clock, memory and fuel caps) and
LLVM2Lean's nondeterministic run is sampled (`--outcomes`); the `outcomes` column records
how many sampled outcomes agree with Vellvm's.

To rebuild both files from a fresh run of the two interpreters (builds both
executables, runs all 2,998 programs, recomputes the OCaml comparisons against the
archived reference data in `data/`, and extracts):

```sh
sh evidence/reproduce.sh --rerun DIR
```

where `DIR` is a new directory. To extract the table and compact verdicts from a
runner's JSONL records without rerunning:

```sh
sh evidence/reproduce.sh --extract RECORDS.jsonl DIR
```

## Changes from the earlier run

The earlier run, at an unreleased llvm2lean commit after 0.4.0, and
this run at LLVM2Lean 0.4.1 used the same corpus and gave the same headline counts:
2,998 programs, 821 compared, 722 agreeing, 99 differing; against
the recorded OCaml interpreter, 2,464 matching and 0 mismatching. The class counts are
unchanged, and so are the `ocaml_check` counts but one: the earlier table counted the 2 OCaml
substitutions as `na` (534 in all), and this one labels them `ocaml-substitute` (`na` 532). After normalizing paths (the earlier table wrote
some paths under a prefix this table drops), six rows changed in non-path cells:

- Four rows changed in the `llvm2lean` column only:
  `llvm2lean/bench/cases/f4/ll/cpp_exc_uncaught.O{0,1,2,2nv}.ll` changed from
  `exception` to `trap`. Their class is unchanged (`frontend`): Vellvm in Lean rejects
  all four programs at its front end, so the LLVM2Lean column does not affect the
  classification. The cause is a change in LLVM2Lean's handling of an unwind from
  `main`: it no longer returns an `unwind` end but emits the abort signal and throws a
  `trap`. The direct command
  `llvm2lean-run --fuel 10000000 --max-mem 268435456 <file>` on each of the four shows
  `ret abort signal 6` where the earlier run showed an unwinding detail.
- Two rows are the recorded OCaml substitutions
  (`third_party/vellvm/tests/perf/calls-large-fn.ll` and
  `third_party/vellvm/tests/perf/calls-many-fns.ll`), now explicitly labelled
  `ocaml-substitute` in the `ocaml_check` column; their treatment is unchanged.

No `differ` row is affected.
