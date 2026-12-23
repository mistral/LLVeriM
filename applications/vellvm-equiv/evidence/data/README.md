# Recorded Vellvm OCaml data

These archives, and the file of longer runs beside them, preserve historical
text records from Vellvm's own OCaml interpreter. They are Vellvm-only
observations, **not new LLVM2Lean 0.4.1 differential results** and not, by
themselves, evidence that LLVM2Lean and Vellvm in Lean agree.

## Archives and record format

| archive | text files | extraction prefix |
|---|---:|---|
| `vellvm-ocaml.jsonl.gz` | 5,013 | `data/vellvm-ocaml/` |
| `vellvm-ocaml-neg.jsonl.gz` | 985 | `data/vellvm-ocaml-neg/` |
| **total** | **5,998** | |

Each gzip stream contains one UTF-8 JSON object per line, sorted by `path`.
Every object has exactly three fields:

- `path`: the unique, normalized, package-relative extraction path;
- `text`: the complete normalized UTF-8 content of that recorded file; and
- `sha256`: the SHA-256 of the UTF-8 bytes of `text`.

The payloads comprise `manifest.tsv` files, Vellvm AST dumps (`.v.ast`), parse
failure records (`.print-ast.json`), and interpreter records
(`.vellvm-i.json`). The positive archive also retains the additional recorded
AST dumps present in its source directory. The former directory README is not
a payload record. JSON string escaping and gzip compression package the
normalized bytes; extraction reverses both without changing the payloads.

An interpreter record reports the recorded exit status, standard output,
standard error, and seconds. A returned value, a Vellvm `Failure`, a parse
failure, and a timeout are different observations. In particular, a timeout
depends on the cap below, a parse failure concerns Vellvm's front end, and
`seconds` is a historical measurement rather than a new benchmark. The text is
the complete content of each **record file**, not a claim that the original
process output was never truncated.

## Source versions, commands, and caps

The records were produced with Vellvm at commit `7f0610c`, built with OCaml
4.14.2 and Rocq 9.1.1. Their inputs are Vellvm's test suite at that commit and
LLVM2Lean corpus and benchmark programs, identified in `../../THIRD-PARTY.md`.

For each program path `F`, the recording commands were:

```sh
ulimit -s 65520
vellvm -op OUT -print-ast F
vellvm -i F
```

The stack limit is 64 MB (`ulimit -s` uses KiB here). The print/AST cap was 120
seconds and the interpreter cap was 30 seconds. The interpreter used argument
vector `["todo"]`. Each program ran in a separate working directory containing
its input at the relative path `F`, with a separate `OUT` directory, so that
concurrent runs could not collide and Vellvm recorded the relative source path.
The recording used at most eight concurrent workers.

These commands describe the historical records. Running this package's checker
does not rerun Vellvm, LLVM2Lean, or either Lean semantics.

## Normalization

Only four literal prefix replacements were made, in this order, to path names
and textual references:

1. The recorded LLVM2Lean source prefix became `llvm2lean/`.
2. The recorded FVM source prefix became `fvm/`, when present.
3. The negative recorded-data root became `data/vellvm-ocaml-neg`.
4. The positive recorded-data root became `data/vellvm-ocaml`.

The negative-data replacement therefore precedes the positive-data replacement.
These are the only content transformations. Every other byte of each UTF-8 text
file is preserved, including recorded seconds, newlines, and ISO dates occurring
in public source filenames or metadata.

## Checking and extraction

From `applications/vellvm-equiv/`, run:

```sh
python3 -I evidence/scripts/ocaml_data.py --self-test
python3 -I evidence/scripts/ocaml_data.py --check
rm -rf /tmp/ocaml-evidence-check
python3 -I evidence/scripts/ocaml_data.py extract \
  --dest /tmp/ocaml-evidence-check
find /tmp/ocaml-evidence-check -type f | wc -l
```

The self-test checks a control and rejects planted bad archive hashes, payload
hashes, and paths. The checker uses only the Python standard library, with no
Git or network dependency. It verifies the two archive hashes in `SHA256SUMS`,
JSON shape, strict path ordering, unique safe paths, per-archive and total
counts, and every payload hash. Successful checks print
`OCAML-DATA-CHECK-OK: 5998`; successful extraction prints
`OCAML-DATA-EXTRACT-OK: 5998`, and the final command prints `5998`.
Extraction requires a new or empty destination and verifies the extracted
bytes and paths.

## Longer interpreter runs

`vellvm-i-long.jsonl`, beside the archives, holds 62 longer `vellvm -i` runs, one per program of
the LLVM2Lean corpus and benchmarks whose 30-second run above timed out: the same command, with the
same stack limit, run again with a 300-second cap. It is plain JSON Lines, one object per program,
with the fields `file`, `cmd`, `cap` (seconds), `exit` (`null` for a timeout), `stdout`, `stderr`
and `seconds`. 54 runs timed out again, 6 were killed by signal 9, and 2 ended, with exit statuses
0 and 2; `../../harness/run_cli.py` (`ocaml_record`) uses an ended run in place of the timed-out
record. Only the LLVM2Lean source prefix in its paths was changed, to `llvm2lean/`. It is not an
archive of the format above: `ocaml_data.py` does not check it, and `SHA256SUMS`, which that script
requires to list the two archives and nothing else, does not list it. Its SHA-256 is
`3de8724e231cce483c556c61eaf406c5d8d1646c2d083f9a24b3890ab98ae006`.

## Licences

Vellvm's test programs are under MIT; see `../../LICENSES/Vellvm-MIT.md`, except
three groups that Vellvm `7f0610c` carries from other projects and that keep their
own licences, listed in `../../THIRD-PARTY.md`: the 71 programs of
`third_party/vellvm/tests/undef/alive2/` (Alive2, MIT, `../../LICENSES/Alive2-MIT.txt`),
`third_party/vellvm/tests/clang-bugs/shr-nop.ll` (LLVM, Apache-2.0 with LLVM exceptions,
text at `../../third_party/llvm2lean/corpus/stage1/LICENSE.TXT`) and
`third_party/vellvm/tests/undef/parsing/rust_buildscript.ll` (a c2rust build script,
BSD-3-Clause, `../../LICENSES/c2rust-BSD-3-Clause.txt`, with instances of Rust's
library functions).
LLVM2Lean corpus and benchmark material retains the licences identified in the
existing LLVM2Lean row of `../../THIRD-PARTY.md`; LLVM's test programs are
Apache-2.0 with LLVM exceptions, with text at
`../../third_party/llvm2lean/corpus/stage1/LICENSE.TXT`.
The normalization and archive packaging do not relicense any input or record.
