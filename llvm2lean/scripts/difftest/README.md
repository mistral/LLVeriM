# difftest: differential testing against llubi

In the manual: the oracle (docs: fidelity, "llubi as the reference oracle"), its protocol (docs:
fidelity, "Deterministic and seeded oracle runs") and the test as a whole (docs: fidelity, "The
differential test"). Python 3 stdlib only. Run every script with `python3 -I`; every script with a
`--self-test` flag checks itself on fixtures.

| script | does |
|---|---|
| `oracle.py [FILE.ll...] [--files-from LIST] [--seeds K]` | runs llubi under caps; one JSON line per (file, mode) |
| `run_ours.sh [--no-build] [runner.py options] [FILE.ll...]` | builds `llvm2lean-run` (unless `--no-build`) and runs `runner.py` |
| `runner.py [FILE.ll...] [--files-from LIST] [-j 2] [--oracle-seeds K] [--outcomes K]` | runs our interpreter under caps (wall clock, resident memory); classifies resource deaths; one JSON line per (file, mode) |
| `compare.py ORACLE.jsonl OURS.jsonl [--allowlist corpus/allowlist.txt] [--jsonl R.jsonl] [--summary-json M.json] [--files LIST --seeds K --oracle-seeds K]` | applies the verdict table below, prints the problems and the metrics, exits 1 on any failing result or a degenerate run (below) |
| `expect.py build ORACLE.jsonl OURS.jsonl R.jsonl` / `expect.py diff OLD.tsv NEW.tsv [--allow-removed] [--allow-lost] [--allow-changed]` | writes / compares the stored expectations (`corpus/expectations/expectations.tsv`) |
| `faults.sh [--only GROUP]...` | fault injection: each check on a deliberately broken input must fail, for the planted reason (the `faults` stage of `check.sh` runs the groups difftest, check, axioms, libcnames; the groups roundtrip and corpus need LLVM's tools) |
| `records.py select\|make\|diff\|shard\|version` | llubi's recorded results: the gate's side (`select`, `version`) and the experiment's (`make`, `diff`; `scripts/llvm/llubi-records.sh`); `shard FILE` names the shard holding FILE's records |
| `os.py --cases DIR [--llvm BINDIR] [--run EXE] [--fuel N] [--timeout S] [--jsonl OUT]` | programs that read standard input and write to file descriptors: compiles each case, runs it natively against a standard input and in `llvm2lean-run --stdin`, compares the exit status and the output of descriptors 1 and 2 (`outputs` is reported only); x86-64 Linux only |
| `osrec/osrec.c` | records a native run's system calls in the format of `--os-replay` (`LLVM2Lean/IR/Sem/Sys/Replay.lean`): linked with the program and ld's `--wrap` of each recorded entry, it writes the start line and one line per call the program makes, not the C library's own calls; `corpus/os-replay/gen.sh` records that corpus with it; x86-64 Linux, glibc linked dynamically |
| `corpus-files.sh` | lists S0–S2, the differential test's corpus |
| `harness.py FILE.ll FUNC ARGS...` | emits a module whose `main` calls `FUNC(ARGS)`, prints `freeze(r)` and returns `trunc(xor r, r)` |
| `expand_lit.py [--check ORACLE.jsonl]` | expands the upstream llubi lit tests (`corpus/stage1/upstream`) into runnable files (`corpus/stage1/expanded`); `--check` validates oracle output against upstream's CHECK lines |

**Two entry points** (their headers are authoritative). `sh scripts/check.sh` is the gate: every
check that needs no LLVM tool. Its difftest stage compares our runs with llubi's
**recorded** results, the shards of `corpus/expectations/llubi/` (made by
`scripts/llvm/llubi-records.sh`, with llubi's version and caps in `llubi.meta.json` beside them):
`records.py select` gives `compare.py` the records of the listed files, and fails on a file
without a record for one of its modes, or with one made from other contents or other llubi flags,
and on a record outside its shard. Its `neg` stage
reads LLVM's Verifier tests vendored under `corpus/neg/llvm/`. `lake test` runs those two stages
(`scripts/check.sh --only difftest,neg`). The experiments run LLVM's pinned release:
`scripts/llvm/llubi-records.sh` and `scripts/llvm/neg-inputs.sh` make what the gate reads, and
with `--check` rerun and compare their results with what is recorded (`scripts/llvm/README.md`).

Stages of check.sh: build and axioms (`--build`), self-tests (`compare.py`, `expect.py`,
`runner.py`, `records.py`, `neg.py`, `layers.py`, `vocab.py`, then
`LLVM2Lean/Tests/InterpCli/{maxmem, exact}.sh` on a fresh `llvm2lean-run`), layers, vocab,
libc-names, tli-protos, manual (`coverage.py --check`, `reference.py --check` and FVM's
`citations.py --root .`), test-driver (`lake check-test`), faults (`faults.sh --only difftest --only
check --only axioms --only libcnames`), difftest, neg, and pbt (`--build`: `lake test` in
`scripts/pbt/`). Flags as in check.sh's header: `--jobs N` (default 2), `--seeds K` (llubi's
recorded seeds, default 3), `--oracle-seeds K` (ours, default 3), `--workdir DIR` (default a new
`mktemp -d` directory, printed), `--update-expectations` (refused if any stage failed, unless
`--force-update`), `--allow-removed`, `--allow-lost`, `--allow-changed`, `--files-from LIST`,
`--expectations FILE`, `--records FILE`, `--only STAGE,...`, `--no-faults`, `--no-difftest`,
`--no-neg`, `--no-pbt`.
Without `--build`, a stale `llvm2lean-run` fails the difftest and neg stages instead of being
rebuilt; with `--build`, so does a build stage that failed (the previous executable is not run).

Caps: llubi's records were made with `--max-steps=10^7` and `--max-mem=256 MiB`, ours run with fuel
10^7 and the same heap cap (`llvm2lean-run` has none unless asked; `runner.py` passes `--max-mem
268435456`, and a file's `--max-mem=N` flag overrides it on both sides; a pinned build from before
the flag reads it as a file name, so `runner.accepts_max_mem` probes each binary once and leaves
the flag out for such a build, which caps at 256 MiB by default, and keeps it, with a warning, on
any other probe answer); each run on either side is killed past 60 s or 2048 MiB of resident
memory.

**Which run of ours.** `run_ours.sh` and `runner.py` run `llvm2lean-run`'s default run, which is
exact (`Interp.lean`, *The default run: exact*): the exact `noalias` check, and the alias metadata
(`!tbaa`, `!tbaa.struct`, scoped metadata, access groups) judged, UB only where every reading
agrees. llubi ignores alias metadata. So a file whose metadata our run cannot judge is ours
`unsupported` (`detail` starting `alias metadata:`, an expectation `skip-ours`), and an alias UB
(`ub_message` starting `tbaa:`) is ours alone. A threaded module or a GPU launch with a statement
to judge is `unsupported` as a whole (the record's `alias.verdict` is `module`): the threads'
accesses are not judged yet. `llvm2lean-run --relaxed` gives the relaxed run for comparison: the
metadata dropped unjudged and the relaxed `noalias` check (`scripts/difftest/threads.py` compares
the threaded programs the default run refuses under it). `--exact` is accepted and changes
nothing.

The difftest stage by hand (what check.sh runs), then the experiment that records llubi's side:

```sh
sh scripts/difftest/corpus-files.sh > files.txt              # S0-S2, one path per line
python3 -I scripts/difftest/records.py select corpus/expectations/llubi \
    --files files.txt --seeds 3 -o oracle.jsonl              # llubi's recorded side
sh scripts/difftest/run_ours.sh -j 2 --fuel 10000000 -t 60 --max-rss-mb 2048 \
    --oracle-seeds 3 -o ours.jsonl --files-from files.txt    # most of lake test's 4 min
python3 -I scripts/difftest/compare.py oracle.jsonl ours.jsonl --allowlist corpus/allowlist.txt \
    --jsonl results.jsonl --summary-json summary.json \
    --files files.txt --seeds 3 --oracle-seeds 3
python3 -I scripts/difftest/expect.py build oracle.jsonl ours.jsonl results.jsonl -o new.tsv \
    --llubi-version "$(python3 -I scripts/difftest/records.py version)"
python3 -I scripts/difftest/expect.py diff corpus/expectations/expectations.tsv new.tsv
# The experiment, with LLVM's pinned release:
python3 -I scripts/difftest/expand_lit.py            # corpus/stage1/expanded/ (checked in)
sh corpus/stage2/gen.sh                              # corpus/stage2/ll/ (checked in)
sh scripts/llvm/llubi-records.sh [FILE.ll...]        # llubi's records (checked in), ~1 min
```

Raw outputs (about 2 MB per run, with three seeds a side) stay untracked. Checked in are the
expectations (docs: fidelity, "Stored expectations and run metrics") and llubi's records, 2,180
records of 545 files in 1.2 MB, so that the gate runs no LLVM tool. The records are split by corpus
path into shards of at most 400,000 bytes, so that each stays under 500 KB: one shard per corpus
directory and half of the alphabet
(`stage2-ll.i-z.jsonl` holds the records of `corpus/stage2/ll/ub_*.O0.ll`; `records.py`'s docstring
gives the rule). Concatenated in name order, the shards are the records sorted by file and mode.

**Fixtures** (`testdata/`, used by `compare.py --self-test`): `oracle-stage0.jsonl` with
`ours-flipped.jsonl` (9 hand-flipped verdicts: 2 critical, 4 bug, 1 allowlisted, 1 skip-ours,
1 inconclusive); `oracle-seeded.jsonl` with `ours-seeded.jsonl` (seeded evidence, resource
deaths, a UB-kind mismatch, a crashed seeded run of ours); `allowlist.txt`, a frozen copy of
`corpus/allowlist.txt` so that later rules do not change the fixtures' verdicts. In
`compare.py` itself: `DEGENERATE` and `RECORDS` (runs that must fail: our records empty or a
file's records lost, nothing compared, a record missing, duplicated or not requested under
`--files`, a duplicate oracle record, a record of ours without a stage, `mycorpus/` paths),
`REJECTED` (which rejections of ours are `rejected-valid`, which crashes of ours are bugs, the
`--disable-verify` spellings), `FILE_KEYS`, and `STRICTER` with `STRICTER_REFUSED` (rule 8: the
row it allowlists, the rows it leaves `critical` or `bug`, the rules `load_allowlist` refuses),
and `CUT` (a `cut` or `launch-failure` record of ours is `skip-ours`, a `cut` outcome entry no
behaviour, and `load` refuses a `cut` or `launch-failure` of llubi's and a `launch-failure`
outcome entry). Used by `faults.sh`: `real/` (the records of four
files from a corpus run, with our wf rejection or det crash planted on two),
`syn/` (synthetic records), `checkall-pkg/` with `checkall-stub.py` and `checkall-stub.sh` (a
stub package for `check.sh`).

Tool versions: LLVM's newest published release, 23.1.6, with its own `llubi`
(`scripts/llvm-release.sh` provisions it on Linux, checked against its published SHA-256; on
macOS, Homebrew's LLVM). LangRef at the pin (`c46feed`, a `main` commit) has features 23.1.6
lacks: a file that uses one is `untestable` (`corpus/untestable.tsv`, below). `llvm/tools/llubi`
is the same at `llvmorg-23.1.3` and `llvmorg-23.1.6` (GitHub's compare of the two tags), so the
llubi sources cited at 23.1.3 below hold for 23.1.6.

## Other test tools

Outside the gate (`check.sh`) except the negative corpus; paths from the package root.

| tool | does | usage |
|---|---|---|
| `scripts/corpus/` | the compile and run path of corpus stages S3–S6 (docs: fidelity, "The staged corpus"): `build.py` compiles C programs for a Linux triple with `corpus/libc` linked as IR, and writes llubi's twins; `run.sh` runs this directory's `oracle.py`, `run_ours.sh` and `compare.py` on a stage directory (with `--files`; `SEEDS=K`, `OSEEDS=K` for seeded runs; `OURS_EXE`, `RESULTS` and `ORACLE_JSONL` to run another `llvm2lean-run` on the built modules into its own results folder), under `watchdog.sh`'s memory cap, then `report.py`, which prints the stage's metrics. `run.sh` and `report.py` exit with `compare.py`'s status, after the report is written: a failing or degenerate comparison is not swallowed | the headers of `scripts/corpus/run.sh` and `watchdog.sh`, the docstrings of `build.py` and `report.py` |
| `scripts/neg/neg.py` | the negative corpus: LLVM's Verifier tests and hand-written cases that LLVM rejects and we must reject too; the `neg` stage of `check.sh`, on inputs vendored under `corpus/neg/llvm/` | its docstring (`run`; `fetch` and `build`: `scripts/llvm/neg-inputs.sh`) |
| `scripts/pbt/` | property-based tests of `LLVM2Lean` with Plausible, in a separate Lake package: `cd scripts/pbt && lake test`, 12 properties | `scripts/pbt/README.md` |

## llubi behaviour, as found

The sources read are `llubi.cpp`, `lib/ExecutorBase.cpp`, `lib/Interpreter.cpp`, `lib/Library.cpp`
and `lib/Context.cpp`, cross-checked by running the stage-0 probes.

### Flags used by the oracle

| flag | default in llubi | oracle default |
|---|---|---|
| `--deterministic` | off | on for mode `det`. Undef and uninitialised bytes read as 0, `freeze poison` gives 0, `br i1 undef` takes the false edge, every NaN result is the positive preferred quiet NaN (`Context.cpp:1186-1188`, `Interpreter.cpp:291-307`), and `nsz` flips no zero operand's sign |
| `--fuse-fmuladd` | true (also when deterministic) | `false` for mode `det` only (`oracle.py` `DET_DEFAULTS`): our det run takes `fmuladd`'s index 0, unfused; the seeded runs keep llubi's fused default, the other member of our choice |
| `--seed=N` | 0 | modes `seed:0..K-1`. Uninitialised bytes are random on each load (`--undef-behavior=nondet` is the non-deterministic default) |
| `--max-steps=N` | 0 (unlimited) | 10^7 (llubi runs about 10^7 simple instructions per second) |
| `--max-stack-depth=N` | 256 | 256 |
| `--max-mem=N` (bytes; unsigned 32-bit) | 0 (unlimited) | 256 MiB |
| `--verbose` | off | only for re-running exit-134 cases (about 500x slower) |

`--max-mem` bounds llubi's modelled memory, not necessarily its process, so `oracle.py` also runs
llubi under `runner.py`'s watchdog: `--timeout` (default 60 s) and `--max-rss-mb` (default 2048
MiB of resident memory) kill the process, giving a `timeout` record with `limit` `wall-clock` or
`rss`. `--jobs` defaults to 4 parallel runs, bounded by memory rather than by the CPU count.

Other knobs exist: `--undef-behavior=nondet|zero`, `--nan-behavior=...` (default `nondet`: a
preferred NaN of either sign or an input NaN propagated, quieted or not; ignored when
deterministic), `--vscale`, `--entry-function`, `--disable-verify`. llubi accepts a repeated
`cl::opt` and keeps its last occurrence; `oracle.py` passes each flag once all the same: a
per-file flag replaces a `--llubi-arg` flag or an oracle default of the same name, so each
record's `llubi_args` shows the value used.

**Twins (`--twin-dir NAME`).** When a file's directory has `NAME/<its name>`, llubi runs that twin
in its place and the record keeps the file's path; its `ran` field names the file llubi ran.
`scripts/corpus/build.py` writes a twin `ll/oracle/<name>` for a module
that calls `memcpy`, `memmove`, `memset`, `strlen` or `putchar`, built-ins of ours that llubi
lacks: the module, which `llvm2lean-run` runs, leaves them declared, and the twin links the corpus C
library's definitions (`corpus/libc/libc.c`). `scripts/corpus/run.sh` passes `--twin-dir oracle`,
and `--check-records` refuses a record whose `ran` is not the file this invocation would run.

**Per-file flags.** A line `; ORACLE-ARGS: <flags>` in a `.ll` file adds those llubi flags for
that file. A `--max-*` value given there replaces the oracle's default. `expand_lit.py` writes this
header for the lit tests that need one, for example `--max-mem=100`, `--vscale=512` or
`--nan-behavior=...`. The Lean interpreter must honour the same header, or report the file as
`unsupported`.

**Data layout.** A file without `target datalayout` runs under llubi as it is, with LLVM's default
layout, which is the one `llvm2lean-run` reads for such a module (LangRef's default
specifications, the module refused where a type it lays out in memory depends on them; docs: modules
and global values, "Modules without a data layout or triple").

### Exit codes

| rc | meaning |
|---|---|
| 0..255 | `main` returned an integer (low 8 bits), or `exit(n)` was called (`n & 0xFF`). The two are **indistinguishable** without `--verbose`. A `void` main, or a main returning a non-integer type, gives 0 |
| 1 | ambiguous: a genuine return of 1, immediate UB, a poison return value, an unsupported construct, a resource limit, rejected input, or a bad option. **Read stderr** |
| 134 | ambiguous: `abort()` or `std::terminate()`, or a genuine return of 134. Stderr is empty in both cases. The `Program aborted.` / `Program terminated.` line is printed only under `--verbose`, so the oracle re-runs these cases with `--verbose` |
| < 0 (signal) | llubi itself crashed (`crash`), except SIGKILL from outside the watchdog, usually the OS's out-of-memory killer (`timeout`, `limit: killed`) |

### Stderr formats (non-verbose)

Execution diagnostics. Each one is preceded by `Stacktrace:` and a `#N <instr> at @fn <file>:<line>`
line per frame, and followed by `error: Execution of function 'main' failed.`

| line | source | oracle verdict |
|---|---|---|
| `Immediate UB detected: <msg>` | `reportImmediateUB()`, 62 distinct messages, listed below | `ub` (`ub_message` = `<msg>`) |
| `Error: Exceeded maximum number of execution steps.` | `--max-steps` | `timeout` (`limit: max-steps`) |
| `Error: Maximum stack depth exceeded.` | `--max-stack-depth` | `timeout` (`limit: max-stack-depth`) |
| `Error: Insufficient stack space.` / `... for byval pointer argument.` / `Error: Insufficient heap space.` | `--max-mem` (heap only for `new`; `malloc` returns null instead) | `timeout` (`limit: max-mem`) |
| `Error: Unsupported constant: <c>.` | constant llubi cannot evaluate | `unsupported` |
| `Unrecognized instruction: <instr>` | an unknown external call, for example `call i32 @rand()`, an unknown intrinsic or instruction, or non-trivial `callbr`. Not preceded by a stack trace | `unsupported` |

Printed by `main()` in `llubi.cpp` (`WithColor`, no colour when piped):

| line | oracle verdict |
|---|---|
| `error: Execution of function 'main' resulted in poison return value.` | `ret`, `value: "poison"` |
| `<argv0>: <file>:L:C: error: <msg>` (parse error; also type errors such as `ret i64` in an `i32` function) | `unsupported` (rejected input) |
| `<verifier message>` then `error: <file>: input module is broken!` | `unsupported` (rejected input) |
| `error: 'main' function not found in module.` | `unsupported` (rejected input) |
| `error: Failed to initialize global values ...` | `unsupported` (rejected input) |
| `warning: The signature of function 'main' does not match 'int main(int, char**)', passing null values for all arguments.` | not a failure; the oracle notes it in `detail` |

Printed only with `--verbose`: `Program exited with code N`, `Program aborted.`,
`Program terminated.`, plus the per-instruction trace.

Immediate-UB messages (`ub_message`). Placeholders are in braces:
`Division by zero.`, `Division by zero (refine RHS to 0).`, `Signed division overflow.`,
`Signed division overflow (refine LHS to INT_MIN).`, `Branch on poison condition.`,
`Switch on poison condition.`, `Indirect branch on poison.`, `Unreachable code.`,
`Assume on false or poison condition.`, `Invalid memory access with a poison pointer.`,
`Invalid memory access via a pointer with nullary provenance.`,
`Memory access is out of bounds. Accessed size: {n}, Address: 0x{a}, Object base: 0x{b}, Object size: {s}.`,
`Misaligned memory access. Address: 0x{a}, Required alignment: {n}.`,
`Try to access a dead memory object at address 0x{a}.`,
`Try to write to a constant memory object: {p}.`, `The value loaded contains undefined bits.`
(a load with `!noundef` of uninitialised memory), `Read uninitialized or poison memory while {...}.`,
`The value {v} violates noundef attribute.`, `The value {v} violates !noundef metadata.`,
`The value {v} violates dereferenceable({n}) attribute.`, `The pointer {p} violates nonnull assumption.`,
`Poison argument passed to a library call at argument index {i}.`,
`Poison argument passed to printf for format specifier '{c}' at argument index {i}.`,
`Unknown or unsupported format specifier '{c}' in printf.`,
`double-freeing a memory object allocated at 0x{a}.`, `freeing a non-heap allocation at 0x{a}.`,
`freeing an invalid pointer at 0x{a}.`, `freeing a pointer with nullary provenance.`,
`memcpy with overlapping source and destination.`,
`Indirect call through invalid function pointer.`,
`Indirect call through a function pointer with {type}, Actual: {type}`,
`Alloca with poison array size.`,
`Non-constrained floating-point operation assumes default floating-point environment`, and others
(`grep -rn 'reportImmediateUB()' llvm/tools/llubi/lib`: 62 call sites at `llvmorg-23.1.3`, among
them `Memory transfer intrinsic with poison length/source/destination pointer.`, `memset called with
poison length/destination pointer.`, `... length overflows uint64_t.`, `Indirect branch on
unlisted/invalid target BB.`, `Assume on poison pointer.`, `The pointer {p} violates
align({n})/nonnull/dereferenceable({n}) assumption.` (assume bundles), `Indirect call through
poison function pointer.`, `Mismatched byval attribute between callee and callsite.`, `Invalid
poison byval pointer argument.`, `Invalid format string in printf: missing conversion specifier.`,
`Not enough arguments provided for the format string. ...`, `Unexpected poison boolean value` /
`Unexpected poison integer value.` (intrinsic immediates, assume-bundle operands)). Their coarse
kinds are `LLUBI_KINDS` in `compare.py`.

### Library and other limits

- External functions: `malloc`, `calloc`, `free`, `operator new`/`new[]`/`delete`/`delete[]`
  (`_Znwm`, `_Znam`, `_ZdlPv`, `_ZdaPv`), `puts`, `printf`, `exit`, `abort`,
  `std::terminate`. Any other declaration gives `Unrecognized instruction`. A poison argument to
  any of them is UB, so passing `r` itself to `printf` is UB.
- `printf` conversions: `d i u o x X c f e E g G a A n p s`. Flags accepted: only `-= #0123456789`;
  length modifiers: `hljzt`. **A precision (`%.2f`), `+`, `*` or `L` is reported as immediate UB**
  (`Unknown or unsupported format specifier '.' in printf.`), although it is valid C. `oracle.py`
  reclassifies that message as `unsupported` (detail `llubi printf limitation`), so that it does not
  show up as a false *critical*.
- Sized deallocation (`_ZdlPvm`, emitted by Clang for C++14 and later) is not implemented. Compile C++
  with `-fno-sized-deallocation`. `putchar`, `strlen`, `memcmp` and the other libc functions are not
  implemented either. Clang turns `printf("x")` into `putchar`, and LoopIdiomRecognize turns
  hand-written strlen loops into `strlen` calls at -O1 and above.
- `llvm.va_start` / `va_arg` (user variadic functions) are not implemented (`Unrecognized instruction`).
- **`llvm.global_ctors` is not run.** A C++ static initialiser has no effect.
- No exception unwinding (`invoke` of a function that throws cannot be modelled).
- No detection of non-termination or `mustprogress` UB, other than through `--max-steps`.

## JSON Lines schema

One object per line, one line per (file, mode). The **oracle** emits every field below marked
"oracle". **Our Lean interpreter must emit at least the six required fields**, with the same
meanings.

| field | type | required | meaning |
|---|---|---|---|
| `file` | string | yes | the `.ll` path as given on the command line. `compare.py` matches the two sides on `file_key`: the normalised path, relative to the package root if it is inside it, then from its first whole `corpus` component on (`/x/corpus/a.ll` is `corpus/a.ll`; `mycorpus/a.ll` and `corpus/b/corpus/a.ll` stay apart). List lines (`--files`, `--files-from`) are stripped of surrounding blanks |
| `mode` | string | yes | oracle: `"det"` (llubi `--deterministic`: every free choice resolved as 0 / first option) or `"seed:N"` (llubi `--seed=N`). Ours: `"det"`, which replays llubi's det choices (`freeze` → 0, uninitialised byte → 0 when llubi reads it as a value, false edge on `br undef`), or `"oseed:N"`, the run at a fixed internal oracle drawn from a PRNG seeded by N (`llvm2lean-run --oracle-seed N`; **not** llubi's RNG, so it never replays a `seed:N` run). Every internal choice reads it, a built-in's included; a built-in's allocation fails only at the answer `1`, so it succeeds under a seed as under llubi, and a block's address is the bump pointer's, as under `det`, unless the answer is an admissible address (about `2^-17`). Our side need only emit `det` (see *Pairing*). Ours may also hold `"sched:N"` (`llvm2lean-run --sched-seed N`: another schedule of the threads, every thread at the zero oracle, as under `det`): llubi has no scheduler seed, so such a record is paired with no oracle record and is no seeded evidence; only its crash counts. `llvm2lean-run`'s other modes (`--env-seed`, `--fail-seed`, `--layout-seed`, `--oracle-list`) are not llubi modes: the bench cards use them, `compare.py` does not |
| `verdict` | string | yes | `"ret"`, `"ub"`, `"unsupported"`, `"timeout"` or `"crash"`; ours also `"resource"`, `"cut"` and `"launch-failure"` |
| `value` | int, string or null | yes | for `ret`: the low 8 bits of `main`'s integer return value as an unsigned int 0..255 (0 for `void` or non-integer `main`; `exit(n)` gives `n & 0xFF`), `"poison"` if the returned value is poison, or `"abort"` for `abort()`/`std::terminate()`. Otherwise null |
| `stdout` | string | yes | everything written by `printf`/`puts`, exactly ("" if nothing). Compared byte for byte |
| `ub_message` | string or null | yes | for `ub`: a human-readable reason. llubi's wording is above; ours need not match. Only its coarse kind is compared (*UB kinds*). Otherwise null |
| `stderr` | string or absent | no, ours (llubi's `stderr` is its own, below) | what the program wrote to file descriptor 2, decoded as `stdout` is; absent: `""`. Not compared with llubi; `os.py` compares it with a native run |
| `outputs` | object or absent | no, ours only | what the program wrote to each descriptor other than 1 and 2, keyed by its decimal number; absent: `{}`. Not compared |
| `inputs_used` | object or absent | no, ours only | what the run read from each descriptor (the trace's `inp` events), keyed by its decimal number; absent: `{}`. Not compared |
| `signal` | number or null | no, ours only | the signal that ended the run by its default action (the trace's last event, `signaled n`: `6` for `abort`, `std::terminate` and a failed `assert`), or `null`. Not compared |
| `detail` | string or null | no | why `unsupported`, `timeout`, `resource`, `crash`, `cut` or `launch-failure`; any note. Allowlist rules also match it |
| `outcomes` | list or absent | no, ours only | outcomes of the program under several internal oracles (`llvm2lean-run --outcomes K`: the zero oracle and seeds 1..K): a non-empty list of `{verdict, value, stdout, ub_message}`, each optionally with `modes` (the runs that produced it). Entries with verdict `timeout`, `unsupported`, `crash` or `cut` produced no behaviour; a `crash` entry is reported as `ours-crash`. Used only for seeded pairs (below) |
| `outcomes_complete` | bool or absent | no, ours only | `false`: `outcomes` is a sample (what `--outcomes K` emits); absent or `true`: it is every reachable outcome. Only reported, in the evidence of a seeded pair |
| `internal_choices`, `alloc_choices`, `layout_choices` | int, null or absent | no, ours only | the run's reads of the internal oracle (`Orc.int`, docs: semantics, "Oracles") by kind: value choices (`freeze`, NaN payloads, `fmuladd`, ...), successes of built-in allocations, block placements; null if the machine never ran. `internal_choices: 0` on the `det` record means no value choice, which `compare.py` takes as evidence for seeded pairs: llubi's seeds vary only value choices, its allocations always succeed, and its layout is never ours (allowlist rule 3) |
| `races`, `races_complete`, `races_detail` | list, bool, string, or absent | no, ours only (`llvm2lean-run --races`, threads or `--launch`) | the data races of the schedules run (threaded modules), each `{first, second, occurrences, modes}` with `first`/`second` an access `{thread, access, mode, object, block, offset, size, log_pos}`; `races_complete: false`: a sample of schedules, not a proof (a module without threads: `[]`, `true`); `races_detail` when the logging run ended otherwise than the record's. Not compared |
| `race_rule`, `race_rule_outcomes` | object, list, or absent | no, ours only (`llvm2lean-run --race-rule`, threads or `--launch`) | the first schedule's run under LangRef's race rule (racing reads poisoned to a fixpoint, at most `--race-rule-rounds N` runs, default 6; each run silent: a thread silenced at its UB, the others going on, at most `--race-rule-extension N` pool steps after the first UB, default 100000; the outcome the first fault's, `stdout` up to it): `{mode, verdict, value, stdout, ub_message, detail, poisoned, racy_other, rounds, fixpoint, silenced, extension_cut}` (`extension_cut`: a run was cut at its cap after the first UB, which can only miss racing writes); with `--outcomes`, the distinct outcomes under the rule with their `modes`. A sample of schedules, not a proof. Not compared |
| `alias` | object or absent | no, ours only (the default run; absent under `--relaxed`) | the alias judgement of the run (`Interp.lean`, *The default run: exact*): `{judged, verdict, first, ub, pending, pending_count, violations, complete}`, `verdict` one of `none`, `ub`, `terminal`, `pending` or `module` (a threaded module or launch refused as a whole: `{judged, verdict, complete}` only). Not compared |
| `stage` | string or absent | ours: yes, except on `runner.py`'s `crash`/`resource` records of a dead process | the step that produced the record: `parse`, `elab`, `wf` (rejected statically; verdict `unsupported`) or `run`. `compare.py` stops on a record of ours without one (as `scripts/neg/neg.py` does) and counts `unsupported` files per stage |
| `limit` | string or null | oracle; ours for `resource` | oracle `timeout`: `max-steps`, `max-stack-depth`, `max-mem`, `wall-clock`, `rss` (killed by the watchdog) or `killed` (SIGKILL from elsewhere). Ours `resource`: `wall-clock`, `rss`, `stack` (Lean stack overflow), `memory` (Lean out of memory) or `killed` |
| `schema`, `exit_code`, `llubi_args`, `elapsed_s`, `stderr` | | oracle | schema version (1), llubi's raw rc, its flags, wall time, and the first 2000 characters of stderr (llubi's own, not the program's) |
| `ran` | string | oracle | the file llubi ran: the record's file, or its twin under `--twin-dir` |
| `elapsed_s`, `peak_rss_mb` | | ours (`runner.py`) | wall time and peak resident memory of the run |

Verdicts on our side:
- `ret`: execution reached the end of `main`, `exit` or `abort`;
- `ub`: immediate UB was reached;
- `unsupported`: a construct outside our fragment, or input our front end or elaborator rejects;
- `timeout`: fuel ran out, or a modelled resource limit (`oom`, the stack budget);
- `cut`: the run breaks a named assumption about the environment (`Outcome.cut`,
  `IR/Outcome.lean`), so it is not one of the program's runs; judged `skip-ours`;
- `launch-failure`: under `--launch`, the host's launch failed, its configuration outside PTX's
  limits or the kernel's `reqntid`/`maxntid` (`launchRecord`, `Interp.lean`; the reason in
  `detail`): no thread ran, neither a return nor UB, and llubi has no launch; judged `skip-ours`.
  A launch is one record, never an `outcomes` entry;
- `resource`: the process died of a resource limit, written by `runner.py`: killed past the
  wall-clock limit or `--max-rss-mb`, a Lean stack overflow (`Stack overflow detected`), Lean's
  out-of-memory panic, or SIGKILL from elsewhere (usually the OS's out-of-memory killer). Not a bug;
  counted as a resource death;
- `crash`: an internal error in our tool (any other death, a malformed record, an `illFormed`
  outcome). `compare.py` counts it as a bug.

`runner.py` stops with exit status 2 (no output) if `llvm2lean-run` answers for another file or mode
than requested, or prints several records for one file: the binary does not support a flag given
to it (`--oracle-seed`, `--outcomes`).

Example (oracle):

```json
{"schema": 1, "file": "corpus/stage0/fidelity/divzero.ll", "mode": "det", "verdict": "ub", "value": null, "stdout": "", "ub_message": "Division by zero.", "limit": null, "detail": null, "exit_code": 1, "elapsed_s": 0.03, "stderr": "Stacktrace:\n..."}
```

Minimal record for our side:

```json
{"file": "corpus/stage0/fidelity/printf.ll", "mode": "det", "verdict": "ret", "value": 3, "stdout": "7\n", "ub_message": null}
```

## compare.py: verdict table (docs: fidelity, "The verdict table")

One oracle record (llubi) is judged against one record of ours. "Ours ⊇ v" means some outcome in
our set is `ret` with the same `value` **and** the same `stdout`. Rows are tried in order.

| llubi | ours | verdict |
|---|---|---|
| any | `crash` | `bug` (our crash, whatever llubi did) |
| past its verifier (below) | `unsupported` at `wf`, or at `elab` not naming an `unsupported` construct | **`rejected-valid`** (we reject IR that LLVM's verifier accepted; below) |
| a file using a feature of `corpus/untestable.tsv`: an `ignored` one, or a `rejected` one that llubi rejected at parse or verify | any but `crash` and `rejected-valid` | `untestable` (LangRef at the pin has the feature, LLVM's release does not; printed with the feature, not failing) |
| `unsupported` or `crash` | any | `skip-oracle` (oracle gap; logged) |
| any | `unsupported` | `skip-ours` (coverage metric, **never a pass**) |
| any | `cut` | `skip-ours` (not one of the program's runs: it breaks a named assumption about the environment, `Outcome.cut`) |
| any | `launch-failure` | `skip-ours` (a launch whose threads never ran: its configuration is outside PTX's limits or the kernel's) |
| any | `resource` | `resource` (our process died of a resource limit; not a pass, not a bug) |
| `timeout` | any; or any / `timeout` | `inconclusive` (the reason names the side: `timeout (llubi)`, `timeout (ours)` or `timeout (both)`) |
| `ub` | some outcome is `ub` | `agree` (then the UB kinds are compared, softly) |
| `ub` | no outcome is `ub` | `allowlisted` if a rule 8 matches (a reviewed reading where llubi is stricter than LangRef), else **`critical`** (we under-approximate UB) |
| `ret v` | ours ⊇ v | `agree` |
| `ret v` (v not poison) | every outcome is `ub` or `ret poison` | `allowlisted` if an allowlist rule matches, else `bug` (over-approximation that has not been reviewed) |
| `ret "poison"` | no outcome is `ub` or `ret poison` | **`critical`** (extension: we are more defined than llubi, and poison is deferred UB) |
| `ret v` | `ret w`, w ≠ v (value or stdout) | `allowlisted` under rule 3 (layout), else `bug` (triage both sides) |

**Rejected valid IR.** llubi parses, verifies, then looks up `main`, initialises globals, builds
argv and executes. Its record shows that LLVM's verifier accepted the file (`verifier_accepted`)
when the verifier was on and llubi got past it: a `ret` or `ub`; a `timeout` on one of its own
limits (`max-steps`, `max-stack-depth`, `max-mem`); an `unsupported` other than `input rejected
(parse)` or `input rejected (verifier)` (an unrecognised instruction, a printf limitation, a
run-time `error: ...`, no `main`, globals, argv); a `crash` reading "execution failed". A watchdog
kill (`wall-clock`, `rss`, `killed`) or another crash says nothing about where llubi was and does
not count. The verifier is off when `llubi_args` has `-disable-verify` or `--disable-verify`,
bare or with `=true`/`=TRUE`/`=True`/`=1` (LLVM's boolean `cl::opt` spellings; `=false`/`=0`
leave it on). For such a file a static rejection of ours as invalid is a bug: our record at stage
`wf` (the checker), or at stage `elab` whose message does not name an `unsupported` construct, is
**`rejected-valid`** (failing), whatever llubi did after its verifier. The `unsupported` marker
is read from the message's structure: the `elaborate: ` prefix, the location segments
(`function @f`, `block %b`, `instruction %i`, `phi %x in block %b`, ...), then the first segment
must start with the word `unsupported`. The elaborator prints names unquoted, so a name holding
`: ` can forge a segment; the message counts as ambiguous, and not as an unsupported construct,
when a location segment follows that first segment or when the `.ll` file has a `%`/`@` name
containing `: `. A structured reason in our record would make this exact (an `Interp.lean`
change, not made). A rejection at `parse` (the parser covers a subset of the syntax), an `elab`
message naming an `unsupported` construct, and a run-time `unsupported` stay `skip-ours`. A file
whose verifier run is not shown (llubi rejected it at parse or verify, or ran with the verifier
off: a lit test of the verifier, `verify.r1.ll`) is `skip-oracle` or `skip-ours`.

**Pairing.** An oracle record pairs with our record of the same (file, mode), which stands for its
own outcome only (not its `outcomes` list): our `det` replays llubi's `det` choices, so a mismatch
there is a bug even if a seeded run of ours matches. A `det` record with no counterpart is
`missing-ours`. A `seed:N` record without a counterpart of ours (the normal case:
we never replay llubi's RNG) is a *seeded pair*:
1. if llubi's seeded outcome equals its own `det` outcome, it is `seed-dup` (not judged: the `det`
   pair covers it);
2. otherwise the rows above up to the `timeout` row are applied to our `det` record;
3. then llubi's outcome is judged against **our behaviour set**: the union of our `det` record,
   of every `oseed:N` record of ours for the file, and of the entries of every `outcomes` list
   among them, keeping verdicts `ret` and `ub`. A match is `agree` (or `allowlisted`, by the
   rules above);
4. if it does not match and our records hold **evidence** — an `oseed:N` record, an `outcomes`
   list, or `internal_choices: 0` on the `det` record — the result fails: **`seed-critical`** when
   llubi has UB or returns poison and our set has neither, **`seed-unmatched`** when llubi's value
   is not in our set (unless an allowlist rule matches: then `allowlisted`);
5. without evidence it stays `inconclusive` (reason `seeded choice not replayed`), counted as
   *seed-inconclusive*.

A sampled set (`oseed` runs) can miss an outcome that our semantics allows, for example one value
of a `freeze` of a wide integer: such a `seed-unmatched` is a sampling gap, to be triaged like any
failure (an `outcomes` enumeration, more seeds, or a reviewed allowlist rule), never by narrowing
the semantics.

An `oseed:N` or `sched:N` record of ours with verdict `crash`, and a `crash` entry of an
`outcomes` list (mode `outcome:I`), each give one more result, **`ours-crash`** (failing); an `oseed:N` record with
verdict `resource` is counted as a resource death.

**Failing results**: `bug`, `critical`, `seed-critical`, `seed-unmatched`, `ours-crash`,
`rejected-valid`. `compare.py` exits 1 if there is any, and on a **degenerate run**: no compared
pair, an oracle record with no record of ours (`missing-ours`), two records of one side for one
(file, mode) (an assertion), or, with `--files LIST --seeds K --oracle-seeds K`, a side without
exactly one record per listed file and mode (`det` and `seed:0..K-1` for llubi, `det` and
`oseed:0..K-1` for ours), or with a record for a file or mode that was not requested. The summary
prints a `DEGENERATE:` line per reason. A run that compares far fewer pairs than before is caught
by `expect.py diff` (LOST, below), entry by entry.

**UB kinds.** On every agreeing pair where llubi has UB, both messages are
mapped to coarse kinds: `division`, `overflow`, `poison-branch` (a branch, switch or indirectbr on
poison or to an invalid target), `bounds`, `dead-object`, `read-only`, `alignment`,
`null-provenance`, `noundef-attribute`, `free`, `unreachable-assume`, `library-call` (including
memory intrinsics), `indirect-call`, and `other` (not classified). The tables are `LLUBI_KINDS`
(the 62 `reportImmediateUB()` sites of llubi at `llvmorg-23.1.3`) and `OUR_KINDS` (our `ub` strings
in `LLVM2Lean/IR/{Sem,Memory}` and `Interp.lean`) in `compare.py`; a message may name several
kinds (ours `sdiv: divisor may be zero, or INT_MIN / -1` is `division` and `overflow`). The pair's
kinds *match* if the known kinds intersect, *mismatch* if both are known and disjoint (an
`ub-kind` line, a soft count that does not fail), and are *unknown* if a side is only `other`.
The place of the UB (llubi's stack-trace line) is not compared yet.

**Allowlist** (`corpus/allowlist.txt`). One rule per line: `ID | FILE_GLOB | REGEX | reason`.
- Rules other than 3 and 8 apply only to the over-approximation row; rule 3 (layout) only when
  both sides return a value; rule 8 (the oracle is stricter than LangRef) only to the row where
  llubi reports UB and we have none. For a seeded pair, "ours" is the behaviour set above.
- A rule 8 names one file exactly (no glob), and its `REGEX`, anchored at both ends, matches
  llubi's own `ub_message` (`load_allowlist` refuses any other rule 8): a changed llubi message
  makes it match nothing. Its reason cites the LangRef line that defines the run.
- `FILE_GLOB` is an `fnmatch` pattern over the record's `file`.
- `REGEX` is searched in our `ub_message`s and `detail`; `.*` matches anything. It cannot
  contain `|`, the field separator: write one line per alternative, under the same ID.
- The summary lists every rule line that matched nothing in the run (`allowlist_unused`): a rule
  that no longer fires should be reviewed and, if its case now agrees, removed.

Entry #1 (uninitialised memory) matches when our message contains `uninit`. If the Lean interpreter can
attribute UB or poison to uninitialised memory, it should say so, for example with
`"branch on poison [uninit]"`. Otherwise, add reviewed per-file rules under ID 1.

### Metrics

Printed after the problems, and written as JSON by `--summary-json`. Each has one meaning
(docs: fidelity, "Stored expectations and run metrics"):

| key | meaning |
|---|---|
| `oracle_records`, `ours_records` | lines read on each side |
| `judged` | oracle records that are not `seed-dup` |
| `verdicts` | results per verdict (one per oracle record, plus `ours-crash` results) |
| `compared`, `compared_by_verdict` | **compared pairs**: results `agree`, `allowlisted`, `bug`, `critical`, `seed-critical` or `seed-unmatched`, and their split |
| `compared_over_judged` | `compared / judged` |
| `files`, `files_compared` | files with an oracle record; files with at least one compared pair |
| `seed_inconclusive`, `timeout_inconclusive` | `inconclusive` results for want of seeded evidence; for a timeout |
| `ours_unsupported_by_cause`, `oracle_unsupported_by_cause` | `det` records with verdict `unsupported` (oracle: also `crash`), counted per **file** and grouped by cause (the detail with locations dropped and operands masked) |
| `ours_unsupported_by_stage` | the same files of ours per `stage` (when the records carry it) |
| `resource_deaths`, `resource_by_limit` | records of ours with verdict `resource`, per `limit` |
| `ub_kind`, `ub_kind_mismatch` | UB-kind `match`/`mismatch`/`unknown` counts over agreeing UB pairs |
| `allowlisted_by_rule` | `allowlisted` results per rule ID |
| `allowlist_unused` | allowlist lines that matched no result (candidates for removal) |
| `missing_ours`, `orphan_ours_files` | oracle records with no record of ours; files of ours with no oracle record |
| `failing` | failing results |
| `record_gaps` | with `--files`: each missing, duplicate or unrequested (file, mode) record, per side |

There is no "coverage" share of judged runs we did not skip: it would count timeouts and oracle
gaps as covered.

## expect.py: stored expectations

`corpus/expectations/expectations.tsv` (docs: fidelity, "Stored expectations and run metrics") has a
header (`llubi --version`, the date) and one tab-separated line per judged (file, mode), sorted:
`file`, `mode`, `llubi` (llubi's outcome), `ours` (our paired record: the `det` one for a seeded
pair), `verdict`, `rule` (the allowlist rule, or `-`). Outcomes are short: `ret V`, `ret V out=HASH`
(first 8 hex digits of the SHA-256 of stdout), `ub MESSAGE` (addresses masked as `0x_`),
`timeout LIMIT`, `unsupported CAUSE`, `cut CAUSE` and `launch-failure CAUSE` (ours), `resource
LIMIT`, `crash`. `seed-dup`
results are left out.

`expect.py diff EXPECTED.tsv ACTUAL.tsv` prints `NEW FAIL` (a failing verdict that the stored line
does not have), `LOST` (the stored entry was compared, `agree` or `allowlisted`, and the new one
is not: `skip-ours`, `skip-oracle`, `inconclusive`, `resource`, ...), `newly passing` (now
`agree`/`allowlisted`; an allowlisted entry that now agrees says that its rule is no longer needed
there: a newly passing allowlisted case must leave the allowlist), `changed`, `added` and
`removed`, then a `CHANGED` line per entry, among the newly passing and changed ones, whose own
outcome (the `ours` column) changed, or that was allowlisted and now agrees. It exits 1 on any NEW
FAIL, any failing entry in ACTUAL, any LOST entry (coverage lost: a parser regression, a construct
newly `unsupported`, a slowdown into timeouts; one pair that still agrees no longer carries the
run), any removed entry (results lost, or a run that produced none) or any CHANGED entry;
`--allow-lost` accepts LOST entries, for a deliberate loss of coverage, `--allow-removed` removed
entries, for a deliberate corpus shrink, and `--allow-changed` CHANGED entries, for an intended
change of our results.

The CHANGED check is strict because a verdict that still passes can hide a regression: where
llubi does not make a check (a `memory(...)` or `nofree` attribute, alias metadata, ...), or
reports UB under another message, a change of the semantics that drops or rewords our check moves
our outcome and leaves the verdict `agree` or `allowlisted`. Our own `timeout` is an outcome like
any other: it is our fuel, heap budget or stack budget running out, under the gate's fixed
`--fuel` and `--max-mem`, so it is deterministic, and a move into or out of it (a loop the
semantics now calls UB, a program that now loops forever) is CHANGED. An entry where our outcome
is a `resource` death on either side is not CHANGED: the machine killed the run (the wall clock,
the resident memory), and how far a run gets before such a kill depends on the machine, not on
what the program means; such an entry is still LOST when it was compared before. A change of
llubi's outcome alone (a new llubi) is not CHANGED either, with one exception: an allowlisted
entry that now agrees is CHANGED even when only llubi's outcome moved, since its allowlist rule
must then go. The `.ll` files of
`Tests/IR/Sem/Pairs/` are not run here: their `#guard`s already check our outcome at `lake build`.

`check.sh --update-expectations` replaces the stored file once every stage has run, and refuses
when any stage failed (so a LOST or CHANGED entry is never stored without `--allow-lost` or
`--allow-changed`) unless `--force-update`; the integrator commits it with the change that caused
it. On an LLVM bump, rerun `scripts/llvm/llubi-records.sh` with the new llubi, then check.sh: the
header's llubi line changes too.

## harness.py

`harness.py FILE.ll FUNC ARG... [-o OUT.ll] [--rename-main] [--verify]` copies the module and
appends:

```llvm
define i32 @main() {
  %r = call iN @FUNC(iN ARG, ...)
  %f = freeze iN %r
  ; printf("%lld\n", sext(%f))  -- i1 is zext'd; widths > 64 are printed as 0x + 64-bit hex chunks
  %z = xor iN %r, %r
  ret i32 trunc/zext(%z)        ; poison exactly when %r is
}
```

- An argument is a decimal or `0x` integer, `poison` or `undef`. It is reduced modulo 2^N.
- Only integer parameters are supported.
- A `void` FUNC prints nothing and returns 0.
- `--rename-main` renames an existing `@main` to `@__orig_main`; without it, an existing `main` is
  an error.
- `--verify` runs `llvm-as` on the result.

## expand_lit.py

The lit tests drive llubi through `RUN:` lines, many of the form
`sed 's/OP/x/g' %s | not llubi --verbose ...`. The script writes one file per RUN line to
`corpus/stage1/expanded/<test>[.rN].ll`. Each file has the `sed` substitutions applied and an
`; ORACLE-ARGS:` header carrying the RUN line's flags, minus `--verbose`. It also writes
`corpus/stage1/expanded/manifest.jsonl` with the outcome the lit `CHECK` lines expect, used to
validate `oracle.py`'s classifier against upstream's own expectations.
`expand_lit.py --check ORACLE.jsonl` runs that validation. It prefers `seed:0` records, because lit runs
llubi without `--deterministic`, so its default is seed 0, and it masks addresses in the UB messages.
Result: 195/195 match. Under `--deterministic`, two runs differ from the lit
expectation, because uninitialised memory reads as 0 (a null pointer), which changes a
`dereferenceable_or_null` verdict.
