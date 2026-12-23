# Validation cards (`bench/cases/`)

The LLVM2Lean validation campaign tests the semantics on small C and C++ programs. Each program has
a **card**: what the program is for, what LangRef and the C/C++ standard say it does (written, and
cited, before any run), which `llvm2lean-run` modes and which oracles judge it, and the proofs and
mutants attached to it. `scripts/cases/card.py validate` checks the cards. The campaign's runner,
which is not published, compiled them, ran them and compared the runs; each family's `summary.tsv`
records the results (*Results*).

## Layout

```
bench/cases/<family>/
  <id>.yaml               the card (one per program)
  src/<stem>.c|.cpp       the source (stem = id unless the card says `src:`)
  ll/<id>.<level>.ll      the IR of each card, written by the runner (levels O0, O1, O2, O2nv; O0nfl on request)
  ll/oracle/<id>.<level>.ll  llubi's twin of a `link_libc` card's IR that calls a built-in llubi lacks (`link_libc`)
  results/<id>.json       the last run of the card, written by the runner; not committed
```

Families: `f1`…`f9`, `pilot`, `selftest`.

## The YAML subset

Cards are read without a YAML library (`card.py` parses this subset; anything else is an error):
block mappings and block sequences indented by spaces; flow sequences `[a, b]` and flow mappings
`{k: v, k2: v2}` of scalars, on one line; scalars plain (`ret`, `42`, `-1`, `true`, `null`),
single- or double-quoted (double quotes take the escapes `\n \t \\ \"`); `|` block literals for
long text; `#` comments on their own line or after a value. Write `stdout` double-quoted:
`"g = 42\n"`. No anchors, tags, multi-document streams or multi-line flow collections.

## Fields

| field | required | value |
|---|---|---|
| `id` | yes | the file stem; `[a-z0-9_]+` |
| `family` | yes | the directory name |
| `title` | yes | one line: what the program is for |
| `src` | no | the source file name under `src/` (default `<id>.c`, else `<id>.cpp`); two cards may share a source, with different `cflags` too: the IR is named by card (`ll/<id>.<level>.ll`) |
| `aspects` | yes | non-empty list from *Aspects* below |
| `levels` | yes | non-empty subset of `O0 O0nfl O1 O2 O2nv` (*Levels*); the usual list is `[O0, O1, O2, O2nv]` |
| `cflags` | no | extra Clang flags for every level (`-fno-builtin`, `-DN=3`) |
| `module_conditions` | no | `{noTags: true\|false, noForeignLimits: true\|false, noProgressDuties: true\|false}`: what the card's concurrent proofs need of the conjuncts of `Module.SafeThreads` (`LLVM2Lean/IR/Concurrency/Safety.lean`). The runner reads them off each level's `.ll` with the front end's rules (`noTags`: no instruction that may access memory carries `!tbaa`, `!tbaa.struct`, `!alias.scope` or `!noalias` in a module with both, or `!llvm.access.group` in a module with `llvm.loop.parallel_accesses`; `@llvm.*` declarations are intrinsics, not decls; a loop counts when a block whose `!llvm.loop` lists `llvm.loop.mustprogress` ends a back edge; the runner's self-test checks the reading against seven modules evaluated in Lean), marked `approximate` (a prover confirms by `#guard`), `rejected` when the front end rejects the module, and warns where it differs from the card |
| `system_headers` | no | `true`: compile without `-nostdlibinc`, with the host's libc headers; accepted only in the families `f11` (reserved for real-world programs; this release has no card in it) and `selftest`. Elsewhere a program declares what it uses (`threads.h`) |
| `link_libc` | no | `true`: link `corpus/libc/libc.c` into each level's IR after optimisation (`llvm-link --only-needed`, as the corpus stages do, `scripts/corpus/build.py`), so every function the program declares and the file defines runs that file's plain C definition (marked `nobuiltin` in the linked IR, so that a function LLVM recognises, such as `qsort`, runs as written rather than being refused), except the functions `llvm2lean-run` has as built-ins (`strlen`, `putchar`, and `memcpy`, `memmove`, `memset` when called as functions): when the program calls one of them, the IR leaves it declared, so the built-in runs with its C17 checks, and llubi, which lacks it, runs a twin `ll/oracle/<id>.<level>.ll` that links the file's definition (`oracle.py --twin-dir`). The file is defined on inputs where C17 is not (a `qsort` comparator that is not consistent, null pointers with a zero size), so on those inputs the card reports less UB than LangRef and C17 (the row on functions defined under a C library name; docs: fidelity, "Verdicts of runners and facades"). The IR, and any proof about it, is about that implementation, not the C standard's specification, which the card's notes say |
| `inputs` | no | how the program gets values the optimiser must not fold (*Inputs*): `{mechanism, harness, note}`; absent means `constants` |
| `expected` | yes | the expected behaviour (*Expected behaviour*) |
| `modes` | yes | the `llvm2lean-run` runs (*Modes*) |
| `fuel`, `timeout` | no | `llvm2lean-run --fuel` (default 10000000) and the wall-clock limit of each run in seconds (default 120) |
| `oracles` | yes | list from `native`, `llubi`, `asan`, `ubsan`, `msan`, `tsan`, `genmc`, `dartagnan`, `herd7` |
| `proofs` | no | list of `{id, kind, level, priority, status, file}`: `kind` one of (`functional`, `ub-free`, `ub-presence`, `termination`, `non-termination`, `mustprogress`, `stack-bound`, `race-free`, `weak-outcome`, `deadlock`); `priority` `P1`/`P2`; `status` `todo`, `proved`, `proved-with-hyps`, `blocked:<reason>`. A `mustprogress` target states both violations, `¬ MPViol … ∧ ¬ LoopMPViol …`: `MPViol` counts the duties of functions and call sites only, a flagged loop's is `LoopMPViol` |
| `mutants` | no | list of `{id, change, effect}`: the edit and what it must do to the proof and to the run |
| `notes` | no | free text, written at the campaign's earlier runs: where it describes a run that `summary.tsv` records otherwise, `summary.tsv` is the recorded result (*Results*) |

## Levels

| level | Clang 23.1.6 (`--target=x86_64-unknown-linux-gnu -S -emit-llvm -fno-discard-value-names`) |
|---|---|
| `O0` | `-O0 -Xclang -disable-O0-optnone`, then `opt -S -passes=mem2reg` (as `corpus/stage2/gen.sh`) |
| `O0nfl` | `O0` plus `-fno-finite-loops`, then `mem2reg`: opt-in, never a default |
| `O1` | `-O1 -fno-unroll-loops -fno-vectorize -fno-slp-vectorize` (as `bench/b2/gen.sh`) |
| `O2` | `-O2` |
| `O2nv` | `-O2 -fno-unroll-loops -fno-vectorize -fno-slp-vectorize` |

`O0nfl` exists for proofs that go through `Module.SafeThreads`, whose conjunct
`Module.noProgressDuties` fails on any loop whose latch carries `llvm.loop.mustprogress`
(`Module.owesLoopProgress`, `LLVM2Lean/IR/Syntax/Loop.lean`; the conjunct is in
`LLVM2Lean/IR/Concurrency/Safety.lean`), which Clang emits for C11 loops with a non-constant condition
(C17 6.8.5p6 [recalled]).
`-fno-finite-loops` stops that metadata, so a threaded C module at `-O0` can meet the condition. List it in `levels` in F5 and
F7–F9 cards whose proofs use `SafeThreads`, next to `O0`, whose verdict it should share; the
runs and `module_conditions` are read as at every other level. Every other card leaves it out.

## Expected behaviour

`expected` is a mapping of **entries**, keyed by what each entry judges:

| key | judges |
|---|---|
| `ir` (required) | LangRef's behaviour of the IR, at every level of `levels` |
| `O0`, `O0nfl`, `O1`, `O2`, `O2nv` | an override of `ir` for one level, when the optimiser changes what LangRef allows (for instance `-O2` folds a poison shift into `llvm.fshl`) |
| `sc` | threaded programs: the outcomes of the sequentially consistent interleavings of the program as written, **without** LangRef's race rule. This is what `llvm2lean-run`'s plain pool modes compute (`Interp.lean`, *Threaded modules*); when present it judges `det`, `outcomes` and `sched_seeds` only. `race_rule` and the seed and list modes (`oracle_seeds`, `fail_seeds`, `layout_seeds`, `env_lists`, `oracle_lists`, `oracle_sweep`) stay judged by `ir` |
| `c` | the C or C++ abstract machine, when it differs from the IR (signed overflow is UB in C and only poison in IR until used). It judges the sanitizers; `native` at `O0` is informative |

LLVM2Lean is judged against `ir` and its level overrides, never against `c`.

An entry has:

| field | value |
|---|---|
| `verdict` | `ret` (the run ends: `main` returns, `exit`, `abort`), `ub` (immediate UB is reached on every allowed execution), `unsupported` (a construct the semantics does not cover: an expected hole), `diverges` (no execution ends; `llvm2lean-run` must run out of fuel, verdict `timeout`, or report a deadlock), `deadlock` (every execution stops with all threads blocked: `llvm2lean-run`'s `timeout` with detail `deadlock: ...`), or `outcomes` (several behaviours allowed: nondeterministic or threaded programs) |
| `value` | for `ret`: `main`'s result mod 256 (0..255; `exit(n)` gives `n & 255`), `"poison"`, `"abort"`, `any` (not compared: absent means the same), or `undef` (LangRef's `undef`, for instance a racy read returned: any 0..255; LLVM2Lean's `poison` for it is accepted with a warning, since the semantics reads some `undef` as poison; docs: readings of LangRef, "undef read as poison") |
| `stdout` | the exact standard output; absent means not compared |
| `ub_kind` | for `ub`, optional: a coarse kind of `scripts/difftest/compare.py`'s `UB_KINDS` (`division`, `bounds`, `noundef-attribute`, …), checked against our `ub_message` softly (a different kind is a warning) |
| `races` | optional: `none` or `some`, judged against `--races` (a sample of schedules: `some` not seen is a warning) |
| `outcomes` | for `verdict: outcomes`: the list of allowed behaviours, each a flow mapping `{verdict, value, stdout}` with the fields above |
| `observe_all` | for `outcomes`, optional (default `false`): every listed outcome must be seen across the sampled runs; a missing one is a mismatch, not a warning |
| `forbidden` | for `outcomes`, optional: behaviours that must never appear, for the reader (anything outside `outcomes` is already a mismatch) |
| `reason` | why, in a sentence or two |
| `cite` | non-empty list of citations: `LangRef c46feed:<line>` or `<line>-<line>` (the pinned copy that `card.py validate --refs DIR` reads), `UndefinedBehavior.md:<line>`, `Atomics.md:<line>`, a C/C++ clause (`C17 6.5p5`, `[intro.progress]`) marked `[recalled]` unless a text was opened, or, where LLVM2Lean departs from LangRef, the manual's section on it (`docs: <chapter>, "<heading>"`, the form of `docs/README.md`, *Citations in the Lean sources*), single-quoted in the flow sequence since it holds a comma |

**Holes.** `ir` states LangRef's behaviour, never LLVM2Lean's: never write `ir: unsupported` (nor a
level override) because LLVM2Lean rejects the program. An `unsupported` from `llvm2lean-run`
against a defined entry is a mismatch of class `hole`. `verdict: unsupported` is only for what
LangRef itself leaves outside the IR's meaning for this target, with its citation.

A `ub` entry means UB on every execution the entry covers. A program whose UB depends on a
nondeterministic choice is an `outcomes` entry with `{verdict: ub}` among its outcomes. `ub` and
`diverges` need no `value`.

### How a result is compared

The runner judges every run of ours and every oracle run against the entry that covers it:
- `ret`, `ub`, `unsupported`: the run's verdict must be the same, with the same `value` and
  `stdout` where the entry gives them;
- `diverges`: ours must be `timeout` (fuel, or a deadlock) or `resource` with limit `wall-clock`;
  an oracle must time out;
- `deadlock`: ours must be the deadlock record (`timeout`, detail `deadlock: ...`), a decided
  behaviour: against any other entry it is a mismatch, not inconclusive; a fuel `timeout` against
  `deadlock` is inconclusive;
- `outcomes`: every behaviour the run shows (its verdict, or each element of `outcomes` under
  `--outcomes K`) must match one listed outcome; a listed outcome no run showed is a warning, or a
  mismatch under `observe_all: true`;
- a `timeout` (other than a deadlock) or `resource` result against an entry that is not
  `diverges` is `inconclusive`, not a mismatch; a `race_rule` run of a module rejected at `parse`,
  `elab` or `wf` is recorded as not run (`skip`), since its `det` run already reports the rejection; `unsupported` against a non-`unsupported` entry is a mismatch of class `hole`.

The result is `agreement: ok` or the list of mismatches, each with the run, the expected entry and
the observed record.

## Modes

`modes` is a mapping; each key adds `llvm2lean-run` runs:

| key | value | runs |
|---|---|---|
| `det` | `true` | `llvm2lean-run` (mode `det`, the zero oracle; for threads the first-created ready thread) |
| `outcomes` | K | `--outcomes K`: the `det` record plus the outcomes of seeds 1..K (for threads, each thread at its own seeded oracle and the seed's schedule); K at most `MAX_SAMPLES` = 256 (`card.py`), as is `oracle_sweep`'s N |
| `oracle_seeds` | list | `--oracle-seed N` each (for threads, each thread at its own seeded oracle: spurious wake-ups and weak `cmpxchg` failures happen) |
| `fail_seeds` | list | `--fail-seed N` each (mode `fseed:N`): the internal oracle answers `1` at about one position in 16, so allocations and `pthread_create` fail there (*Internal choices* below); threads too |
| `layout_seeds` | list | `--layout-seed N` each (mode `lseed:N`): blocks at pseudo-random addresses in any order, for programs whose result depends on the layout |
| `env_seeds` | list | `--env-seed N` each (sequential modules only) |
| `env_lists` | list of lists | `--env-list A,B,...` each (mode `list`; for threads, the main thread's): the environment's answers in order, zero past the list |
| `oracle_lists` | list of lists | `--oracle-list A,B,...` each (mode `list`, labelled `olist:<i>`; for threads, the main thread's, the schedule `det`'s): the internal oracle's answers in the order the run reads them, zero past the list (*Internal choices* below) |
| `oracle_sweep` | N | `--oracle-list` with a single `1` at each position `0..N-1` (labelled `osweep:<i>`): every one of the run's first N internal choices (the main thread's, for threads) answered `1` once (*Internal choices*) |
| `sched_seeds` | list | `--sched-seed N` each (threaded modules; every thread at the zero oracle) |
| `races` | `true` | adds `--races` to every threaded run above (`env_seeds` does not run on a threaded module) |
| `race_rule` | `true` | one more run, `--race-rule` (with `--outcomes K` when `outcomes` is set), judged by `ir` |

Each run gets `--fuel` and a wall-clock limit (`timeout`) under `scripts/difftest/runner.py`'s
watchdog. Every run is judged. `oracle_seeds`, `fail_seeds`, `layout_seeds`, `env_seeds`,
`env_lists`, `oracle_lists` and `oracle_sweep` are judged by `ir` (or the level's override), on a
threaded card with an `sc` entry too: they change the internal or environment answers, and what
they reach (a failed allocation or `pthread_create`, a spurious wake-up, a weak `cmpxchg` failure)
is LangRef's and POSIX's behaviour, which an `outcomes` entry must list when it matters. On a
threaded module these runs use the plain pool, without the race rule. They suit race-free cards:
on a racy card a racing read returns a plain value, not LangRef's `undef`, and `ir` judges the run
as if it were LangRef's behaviour.

## Internal choices: a null `malloc`

Whether a built-in allocation succeeds is an **internal** choice of LLVM2Lean's oracle, not an
environment answer: `allocSucceeds` (`LLVM2Lean/IR/Sem/Libc/Base.lean`), answer `1` = the
allocation fails and `malloc` returns null, every other answer = success; `pthread_create`'s
`EAGAIN` and an exception allocation's failure read it the same way. So `env_seeds`, `env_lists` and
`oracle_seeds` (a full 64-bit answer, `1` once in `2^64`) never reach a null `malloc`;
`oracle_lists` and `fail_seeds` do. A run reads the internal oracle's positions once, in order
(`Interp.lean`, *Modes*; `Orc.ofList`, FVM's `FVM/Core/Effects/Oracle.lean`), and the placement of
every block is one of them: the globals', `main`'s `argv`, each `alloca`'s and each allocation's
(`layout_choices` of the `det` record). A `malloc`'s success is the read after the placements made
before it, so it is rarely position 0: in `selftest/malloc_null.c` at O0 it is position 10, where
the recorded runs `ours:olist:0` and `ours:osweep:10` of `selftest/summary.tsv` take the null path.
0.4.1's `det` record of that IR counts 15 choices (`layout_choices` 14, `alloc_choices` 1), three
of them the start link's own placements, which read none of the mode's answers (`withStart`,
`Interp.lean`), so the run reads 12 positions, as the card's comment says. Two ways to reach it:
- `oracle_sweep: N` with N the `det` record's `internal_choices + alloc_choices + layout_choices`
  flips each position once; one of the runs is the null `malloc` (the others move a block or take
  another value choice, which a correct card allows);
- once the position p is known, `oracle_lists: [[0, ..., 0, 1]]` with p zeros;
- `fail_seeds: [1, ..., 32]` answers `1` at about one position in 16 in each run, so some of the
  seeds fail the allocation, and others fail other allocations of the same run.
The card's entry must allow the null outcome (C's `malloc` may return null [recalled]), for
instance with `outcomes`; `bench/cases/f3/malloc_null.yaml` is the corpus's case, and
`selftest/malloc_null.yaml` checks the mode.

The threaded programs check `pthread_create` the same way: `threads.h` (in `f4/`, `selftest/`,
`f7/src/`, `f9/src/`) gives `create_thread`, which calls `abort` when `pthread_create` fails, so a
failed creation ends the run with `abort` instead of joining an id that was never written (UB). A
threaded card that lists `fail_seeds` or a sweep reaching `pthread_create` must allow `abort`.

## Environment answers: input lines and EOF

An external function that is declared and not defined is an environment frame, and each call to it
reads environment answers in this order (`LLVM2Lean/IR/Sem/Callback.lean:5-24,289-319`,
`IR/Sem/Havoc.lean:1-30`):
1. **havoc**: one answer per byte of every candidate block (writable and escaped: every global that
   is not constant escapes at the first call, plus pointer arguments' blocks and what escaped
   through them), `0` = keep the byte; then one per candidate heap block, `0` = keep it;
2. **action** `k`, by `k % 6`: `0` return, `1` unwind (`unsupported`), `2` exit, `3` abort, `4` spin,
   `5` callback; an action the attributes forbid falls back to return;
3. **result**, for a return: an integer or floating-point value takes the value's bits, then a
   poison answer (odd = poison, unless `noundef`); a pointer takes four answers then the poison
   answer; `void` takes none.

Past the list's end every answer is `0`: the call returns `0` and writes nothing. So a list must
spell out every call, end-of-file included. For `int input(void);` returning one character per call
and `-1` at the end, in a program with no writable global (else add one `0` per byte of them before
each action), the line `hi` and then EOF are:

```yaml
modes:
  env_lists: [[0, 104, 0,  0, 105, 0,  0, 10, 0,  0, 4294967295, 0]]   # 'h', 'i', '\n', then -1 (i32)
```

Each triple is action `0` (return), the value (`-1` is `2^32 - 1` for an `i32`), and `0` (not
poison). Without the last triple, `input()` returns `0` forever after the newline. A raw value as
the first answer of a call is read as an action: `104 % 6 = 2` is `exit` (the run then ends with an
environment exit status, not with the program's output).

## Inputs

**`volatile` is forbidden in campaign sources**: LLVM2Lean runs a volatile load or store of 1, 2,
4 or 8 bytes as the plain access, at any alignment on x86-64 (`LLVM2Lean/IR/Sem/Inst.lean`,
`volatileOk`), so a volatile read returns the stored value: `volatile` hides an input from the
compiler, not from the semantics, which still runs the one stored input. Other volatile accesses
(other types and widths, volatile `memcpy`/`memmove`/`memset`, any volatile access in a module
that may run more than one thread) are `unsupported`. `card.py validate` rejects a source that uses it.
Use one of these, named in `inputs.mechanism`:

| mechanism | how | use when |
|---|---|---|
| `constants` | values written in `main` | the optimiser may fold them and that is fine (or wanted: the card compares the levels) |
| `argc` | derive values from `argc`, which is 1 in `llvm2lean-run` (llubi's `argv`: `argc = 1`, `argv = {FILE, NULL}`, `Interp.lean:412-430`), in llubi and in a native run without arguments | one opaque integer is enough (`int n = argc + 4;`, `int zero = argc - 1;`) |
| `noinline` | `main` passes constants to an externally visible `__attribute__((noinline))` function (not `static`: IPSCCP and function specialisation rewrite only local functions) | the function under test must see unknown arguments at `-O2`; the proof is about that function |
| `harness` | the source defines the function only; the runner compiles it and wraps it with `scripts/difftest/harness.py` (`inputs.harness: {function: f, args: [1, poison]}`): a `main` that calls `f`, prints `freeze(r)` and returns poison exactly when `r` is | integer parameters and an integer or `void` result (F1), including `poison`/`undef` arguments |
| `env_list` | an external function declared and not defined (`int input(void);`), answered by the environment: `modes.env_lists` runs `--env-list A,B,...`; each call reads several answers, the action first (*Environment answers*) | sequential programs that read input; llubi and the native link reject unknown externals, so those oracles report `skip` |

## Oracles

| oracle | runs | judged by |
|---|---|---|
| `native` | the level's `.ll` linked by the campaign's Clang for the host (x86-64 Linux, with `-pthread -lm`), run once per level under the card's `timeout` | the level's entry when it is `ret` or `outcomes` of `ret`s; informative otherwise (UB has no reference value) |
| `llubi` | `scripts/difftest/oracle.py` on each level's `.ll`, mode `det` | the level's entry; `unsupported` (threads, unknown externals) is reported as `skip` |
| `asan`, `ubsan`, `msan`, `tsan` | the source compiled with `-fsanitize=…` at `-O1`, once per card, recorded at level `src` | `c` if present, else `ir`: a report against a defined entry is a mismatch; no report against a `ub` entry is `missed` (a sanitizer misses UB by design: informative). TSan's `lock-order-inversion (potential deadlock)` and `thread leak` warnings are not UB (noted in `detail`); after such a warning TSan exits with its own status 66, so the run is `masked`: informative, never judged |
| `genmc`, `dartagnan` | the source under RC11, once per card, recorded at level `src` | `c` if present, else `ir`: an error (race, assertion) where the entry allows UB, or none where it allows none, is ok; both get the card's `cflags` (GenMC on its command line, Dartagnan through `DAT3M_COMPILER_OPTIONS`, with `-DNATIVE`); both checks are bounded (`--bound`), so "no error" against a `diverges` or `deadlock` entry is informative, never a proof of termination; Dartagnan's "unknown function" is the tool's limit (`unsupported`, a skip); no error where the entry allows UB on some outcome but not on all is informative (a mismatch under `observe_all`); otherwise a mismatch |
| `herd7` | litmus programs only (`scripts/litmus/`) | by hand, for now |

An oracle whose tool is not installed is reported `skip: tool missing`, never as agreement.

The runner keeps every module: unlike `scripts/corpus/build.py`, it drops nothing llubi cannot run.
A module with threads, unknown externals or constructs llubi lacks still runs in `llvm2lean-run`, and
its `unsupported` verdict is data (real-world code, holes). llubi's own `unsupported` is a `skip` of
that oracle only. Each llubi run also carries `compare_py`, the verdict of
`scripts/difftest/compare.py`'s table (`agree`, `critical`, `bug`, `allowlisted` with the rule of
`corpus/allowlist.txt`, `skip-oracle`, ...) for llubi's det record against our `det` record:
the repository's own judgement, next to the card's.

## Results

The runner wrote one `results/<id>.json` per card: the card's id, the versions of the tools (Clang,
llubi, `llvm2lean-run`), the compile commands, every run of ours and of each oracle with its
verdict, value, stdout, exit code and judgement, and the summary `agreement: ok` or `mismatches`,
each `{run, expected, observed, why}`. Those files hold absolute paths and the host, so they are not
committed. Each family's `summary.tsv` is their committed form, host-free and path-relative: card,
level, run, verdicts, values, a digest of stdout, the run's judgement and the card's agreement. Its
header holds the Clang and llubi versions and the SHA-256 of the `llvm2lean-run` executable. F7's
model-checker runs, GenMC's and Dartagnan's, are only in `f7/summary-results-mc.tsv`, an earlier
run with Clang and llubi 23.1.5 and an earlier `llvm2lean-run`, as its header says.

## Running

`card.py` validates the cards; no compiler starts:

```sh
python3 -I scripts/cases/card.py validate bench/cases/<family>
```

The cards' runs are recorded, not rerun by the package's checks. The runner compiled each card's
source with the Clang of its `summary.tsv` header (23.1.6) at the card's levels, ran the IR in
`llvm2lean-run`'s modes and in each oracle of *Oracles*, and judged every run against the card's
`expected`; the IR it compiled is committed in `ll/`, except `f9/ll/race_counter.O0nfl.ll`, which
Clang 23.1.5 compiled and which has no row in `f9/summary.tsv`. A card added or changed, or an
LLVM bump, is rerun with that runner, which commits the new IR and `summary.tsv`; the runner is not
published, so only the maintainers can rerun a card.

## Aspects

The fixed list (`card.py` `ASPECTS`); a new aspect is added here and in `card.py` together.

- **int**: `int.overflow`, `int.division`, `int.shift`, `int.poison`, `int.undef`, `int.freeze`,
  `int.intrinsic`, `int.select`
- **memory**: `memory.bounds`, `memory.gep`, `memory.provenance`, `memory.alias`, `memory.align`,
  `memory.uninit`, `memory.padding`, `memory.punning`, `memory.intrinsic`, `memory.stack`,
  `memory.inttoptr`
- **heap**: `heap.malloc`, `heap.free`, `heap.uaf`, `heap.realloc`, `heap.null`, `heap.struct`
- **call**: `call.direct`, `call.indirect`, `call.recursion`, `call.abi`, `call.variadic`,
  `call.libc`, `call.exit`, `call.attributes`
- **cxx**: `cxx.object`, `cxx.virtual`, `cxx.exceptions`, `cxx.static_init`
- **loop**: `loop.counted`, `loop.search`, `loop.nested`
- **progress**: `progress.termination`, `progress.divergence`, `progress.mustprogress`,
  `progress.recursion`
- **fp**: `fp.arith`, `fp.nan`, `fp.convert`, `fp.fastmath`, `fp.fma`, `fp.libm`, `fp.x87`
- **thread**: `thread.create_join`, `thread.mutex`, `thread.condvar`, `thread.deadlock`,
  `thread.exit`, `thread.tls`, `thread.once`, `thread.barrier`
- **atomics**: `atomics.relaxed`, `atomics.relacq`, `atomics.seqcst`, `atomics.fence`,
  `atomics.rmw`, `atomics.cmpxchg`, `atomics.mixed_size`, `atomics.litmus`
- **race**: `race.plain`, `race.atomic_plain`, `race.free`, `race.rule`
- **gpu**: `gpu.barrier`, `gpu.shared`, `gpu.race`
- **frontend**: `frontend.rust`, `frontend.cxxstdlib`
- **opt**: `opt.levels` (the levels must agree, or the card explains why not)
