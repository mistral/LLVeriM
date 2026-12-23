# Litmus suites as LLVM programs

These scripts translate the C11 litmus suites that check FVM's model library into C programs with
POSIX threads, compile them to LLVM IR and run them in `llvm2lean-run`'s pool, under sequential
consistency and under LangRef's race rule (`LLVM2Lean/Tests/IR/Concurrency/litmus/README.md`, docs:
fidelity, "Litmus suites and threaded C programs"). The suites' Lean modules, the tools that judge
them (Dat3M, herd7) and their regeneration are FVM's
(`FVM/Validations/Memory/WeakModels/scripts/litmus/` in FVM's repository), and so are the
`research34` and `eg` suites' tests and the `rc11-cpp20.cat` model: the scripts read them from the
`fvm` package this package requires (`.lake/packages/fvm/fvm/`, fetched by `lake build`), or from
FVM's package directory given with `--fvm DIR`. This file says which suites and tool versions the
programs come from. Commands run from the package root.

| file | does |
|---|---|
| `to_c.py` | the suites as C programs with threads, their IR and SC outcomes (`LLVM2Lean/Tests/IR/Concurrency/litmus/README.md`) |
| `run_ll.py` | runs them in `llvm2lean-run` under many schedules against the SC outcomes |
| `rule.py` | the outcomes under LangRef's race rule (a racing read is poison), and the LLVM runs under the rule (`ruleRun`) checked against them (`LLVM2Lean/Tests/IR/Concurrency/litmus/README.md`) |
| `litmus_c.py` | parses a C11 litmus test, runs a thread on chosen read values (mirrors Dat3M's front end); the same file as FVM's |
| `c11_to_lean.py` | the test keys and final conditions `to_c.py` and `rule.py` use; the translator to the model library's Lean suites is FVM's copy (`FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py`) |
| `gen_diy.sh` | generates the diy families with `diycross7` |
| `results/` | the library's recorded verdicts and the `thr3` sample `to_c.py` reads, and one herd7 record: copies of FVM's (below) |

## Tool pins

| tool | version | used for |
|---|---|---|
| Dat3M (`github.com/hernanponcedeleon/Dat3M`) | `b81ec6c55503e824bb0ddc4ebac6c6f0a63d56d8` (2026-09-24) | the `dat3m` suite's tests (`to_c.py gen --dat3m`) |
| Java | OpenJDK 21 (21.0.13) | runs Dat3M |
| herdtools7 `herd7` | 7.58 | `herd-research34.tsv.gz` (FVM's record) |
| herdtools7 `diycross7` | 7.58 | `gen_diy.sh` |

At this revision Dat3M reproduces the 77 results recorded for the `research34` suite's 34
tests (FVM's `results/dat3m-research34.tsv.gz`). Build it with Maven: `mvn clean install
-DskipTests` in the checkout. That gives `dartagnan/target/dartagnan.jar` and the native solver
libraries in `dartagnan/target/libs/`.

The cat files (SHA-256, to check a checkout or an installation against):

| model | file | SHA-256 |
|---|---|---|
| Dat3M `rc11` | `cat/rc11.cat` | `f28994c92b3a20969c2df9530042e6cfb35c9470750c40d0a0efa65bc30008c3` |
| Dat3M `sc` | `cat/sc.cat` | `5386d7bccd137cef1669726691fccf07d6a87fcc73b3dfeedf0459f56f8a5c20` |
| Dat3M `c11` | `cat/c11.cat` | `3c456e3a27d44676b8731b6f0be96f67c49350d8dbf3052ca826e4484341066d` |
| `rc11-cpp20` (run with Dat3M) | FVM's `scripts/litmus/cat/rc11-cpp20.cat` | `9ecd36ef8f6c9809d7bf384cf1dbb0a7253e172e223ac216a9d72d4bb098782e` |
| herd7 `rc11` | `share/herdtools7/herd/rc11.cat` | `62a095a30700722d4cf08a5ca4ee5bf6e76466a4c056bea1047c4ea8cd4d6128` |
| herd7 `sc` | `share/herdtools7/herd/sc.cat` | `fdca7a72f4c015a9763b339ddfda789a44c2f569cb64cb84e44143406eab3dd1` |
| herd7 `c11_simp` | `share/herdtools7/herd/c11_simp.cat` | `d0c17d74e089b5910489df953f2222f332487b7702af6aa01cd844256ab3c2d4` |

`rc11-cpp20.cat` is Dat3M's `rc11.cat` with the C++20 release sequence; FVM's copy carries Dat3M's
copyright and licence notice (MIT).

## Suites and test keys

| suite | tests |
|---|---|
| `research34` | FVM's `scripts/litmus/tests/research34/{c11,relseq}/` |
| `eg` | FVM's `scripts/litmus/tests/eg/` |
| `dat3m` | Dat3M's `litmus/C11/*/` at the pinned revision |
| `diy-pod`, `diy-fence`, `diy-rmw` | `gen_diy.sh`'s `pod/`, `fence/`, `rmw/` |
| `diy-thr3s` | 240 of `gen_diy.sh`'s `thr3/`, listed in `results/thr3-sample.txt` |

A test is keyed by its path, as FVM keys it, so that the recorded results do not depend on where
the tools ran and are FVM's line for line:
- `scripts/litmus/tests/...`, its path from FVM's `FVM/Validations/Memory/WeakModels/`, for a test
  of FVM's own suites (`research34`, `eg`);
- `Dat3M:litmus/C11/...` under a Dat3M checkout;
- `diy:pod/...` under `gen_diy.sh`'s output.

`to_c.py` and `rule.py` take the two other roots as `--dat3m DIR --diy DIR`. A test is named by
its file stem, which is unique within a suite.

`results/` holds, gzipped, the model library's verdicts per suite (`lib-<suite>.tsv.gz`, the `@@`
lines FVM's probes print), which `to_c.py gen` checks its SC enumeration against (`lib_sc`).
It also has `thr3-sample.txt`, the sampled `thr3` tests (FVM's `c11_to_lean.py sample 40 2026` on
`thr3/*.litmus`; the draw does not depend on where the files are), and herd7's verdicts on the
`research34` suite (`herd-research34.tsv.gz`). Each file is a copy of the file of the same name in
FVM's `results/` at the required version.
