# Litmus suites against Dat3M and herd7

These scripts translate C11 litmus tests into the Lean modules
`FVM/Validations/Memory/WeakModels/LitmusSuite/<Suite>.lean`, which pin the weak memory models'
verdict on each test under `rc11`, `rc20`, `sc` and `coh`. They also run two independent tools on
the same tests. `FVM/Validations/Memory/WeakModels/LitmusSuite.lean` has the suites, the agreement
tables and the analysis of every disagreement. This file says which tools were used and how to
regenerate and rerun everything.

The suite is the weak memory models' validation, an experiment: `lake build` and `lake test` check
the verdicts recorded in the generated modules and run neither tool; the commands below rerun it.
Commands run from FVM's folder, `fvm/`; a path `scripts/litmus/...` in the text, in a test's key
and in the generated modules is from the library's validation, `FVM/Validations/Memory/WeakModels/`.

| file | does |
|---|---|
| `litmus_c.py` | parses a C11 litmus test, runs a thread on chosen reads (as Dat3M's front end) |
| `c11_to_lean.py` | `translate`, `probe`, `compare`, `emit`, `sample`, `key` (see its docstring) |
| `dat3m.py` | runs Dat3M (Dartagnan) under `rc11.cat`, `rc11-cpp20.cat`, `sc.cat`, `c11.cat` |
| `herd.py` | runs herd7 under `rc11.cat`, `sc.cat`, `c11_simp.cat` |
| `gen_diy.sh` | generates the diy families with `diycross7` |
| `regen.sh` | translates the seven suites, emits the modules, prints the agreement counts |
| `results/` | the recorded verdicts the modules are emitted from (below) |
| `tests/` | the `research34` and `eg` suites' litmus tests (below) |
| `cat/` | `rc11-cpp20.cat`, the cat file of the newer release sequence (below) |

## Tool pins

| tool | version | used for |
|---|---|---|
| Dat3M | `b81ec6c55503e824bb0ddc4ebac6c6f0a63d56d8` (2026-09-24) | `dat3m.py` |
| Java | OpenJDK 21 (21.0.13) | runs Dat3M |
| herdtools7 `herd7` | 7.58 | `herd.py` |
| herdtools7 `diycross7` | 7.58 | `gen_diy.sh` |

Dat3M is `github.com/hernanponcedeleon/Dat3M`. Build it with Maven:
`mvn clean install -DskipTests` in the checkout. That gives `dartagnan/target/dartagnan.jar` and
the native solver libraries in `dartagnan/target/libs/`.

The cat files, with their SHA-256, to check a checkout or an installation against:

- Dat3M `rc11`, `cat/rc11.cat`:
  `f28994c92b3a20969c2df9530042e6cfb35c9470750c40d0a0efa65bc30008c3`
- Dat3M `sc`, `cat/sc.cat`:
  `5386d7bccd137cef1669726691fccf07d6a87fcc73b3dfeedf0459f56f8a5c20`
- Dat3M `c11`, `cat/c11.cat`:
  `3c456e3a27d44676b8731b6f0be96f67c49350d8dbf3052ca826e4484341066d`
- `rc11-cpp20`, run with Dat3M, `scripts/litmus/cat/rc11-cpp20.cat`:
  `9ecd36ef8f6c9809d7bf384cf1dbb0a7253e172e223ac216a9d72d4bb098782e`
- herd7 `rc11`, `share/herdtools7/herd/rc11.cat`:
  `62a095a30700722d4cf08a5ca4ee5bf6e76466a4c056bea1047c4ea8cd4d6128`
- herd7 `sc`, `share/herdtools7/herd/sc.cat`:
  `fdca7a72f4c015a9763b339ddfda789a44c2f569cb64cb84e44143406eab3dd1`
- herd7 `c11_simp`, `share/herdtools7/herd/c11_simp.cat`:
  `d0c17d74e089b5910489df953f2222f332487b7702af6aa01cd844256ab3c2d4`

`cat/rc11-cpp20.cat` is Dat3M's `rc11.cat` with the newer release sequence, the library's
`RC11.rs20` (a release write, then updates only), where `rc11.cat` has the older one, the library's
`RC11.rs11` (same-thread writes too): only the definition of `rs` differs, and added comments
carry Dat3M's copyright and licence notice (MIT) and that of herdtools7's `rc11.cat`, Dat3M's
source (CeCILL-B).

## Suites and test keys

| suite | module | tests |
|---|---|---|
| `research34` | `Research` | `tests/research34/{c11,relseq}/` |
| `eg` | `EventGraphs` | `tests/eg/` |
| `dat3m` | `Dat3M0`–`2` | Dat3M's `litmus/C11/*/` at the pinned revision, under the CeCILL-B licence (`fvm/LICENSES/CeCILL-B.txt`) |
| `diy-pod` | `DiyPod*` | `gen_diy.sh`'s `pod/` |
| `diy-fence` | `DiyFence*` | `gen_diy.sh`'s `fence/` |
| `diy-rmw` | `DiyRmw*` | `gen_diy.sh`'s `rmw/` |
| `diy-thr3s` | `DiyThreads*` | 240 of `gen_diy.sh`'s `thr3/`, listed in `results/thr3-sample.txt` |

The `research34` suite (34 tests: coherence, load buffering through dependencies, two idioms
and release sequences) and the `eg` suite (module `EventGraphs`: 31 tests of the classic shapes
with every access order) are the repository's own tests, in `tests/`. The scripts find them there.

A test is keyed by its path, so that the recorded results do not depend on where the tools ran:
- `scripts/litmus/tests/...`, its path from `FVM/Validations/Memory/WeakModels/`, under `tests/`;
- `Dat3M:litmus/C11/...` under a Dat3M checkout;
- `diy:pod/...` under `gen_diy.sh`'s output.

The scripts take the two other directories as `--root Dat3M=DIR --root diy=DIR`. A test
is named by its file stem in the generated modules. Stems are unique within a suite; `emit` stops
if two collide.

`results/` holds, per suite, gzipped:
- `dat3m-<suite>.tsv.gz`: `dat3m.py`'s output;
- `herd-<suite>.tsv.gz`: `herd.py`'s output;
- `lib-<suite>.tsv.gz`: the library's verdicts, as the `@@` lines the probes print.
  `lib-dat3m.tsv.gz` also has `F` lines for `imm-E3.10` and `imm-E3.9`, the two tests with no
  way, which the current probe does not print; `compare` and `emit` ignore them.

It also has `thr3-sample.txt`, the sampled `thr3` tests (`c11_to_lean.py sample 40 2026` on
`thr3/*.litmus`; the draw does not depend on where the files are).

## Regenerating the modules

```
bash FVM/Validations/Memory/WeakModels/scripts/litmus/gen_diy.sh <diycross7> <diy>
bash FVM/Validations/Memory/WeakModels/scripts/litmus/regen.sh <dat3m> <diy> <work>
lake build --wfail FVM.Validations.Memory.WeakModels.LitmusSuite
```

`<dat3m>` is a Dat3M checkout at the pinned revision;
`regen.sh` only reads its tests, so it does not need a build. `<diy>` is any new directory.
`<work>` receives the translated suites (`<suite>.json`), the unpacked results and the agreement
report (`compare.txt`). `regen.sh` translates each suite, emits its modules with `--chunk 60` from
the recorded verdicts, and prints the agreement counts that `LitmusSuite.lean` reports. The build
checks every library verdict again: each `#guard` runs the decision procedure. It takes about 5
CPU-minutes (a minute on six cores).

`emit` stops when a library verdict is missing. That happens when the translator now gives a
test ways it did not have when the probes ran: rerun the probes (below).

## Rerunning the tools (about 15 minutes)

For each suite, with the suite's test files listed in `<work>/<suite>.files` (`regen.sh` writes
it):

```
python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/dat3m.py --dat3m <dat3m> \
  [--java <java21>] -j 2 -b 40 -o <work>/dat3m-<suite>.tsv $(cat <work>/<suite>.files)
python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/herd.py --herd7 <herd7> \
  --libdir <herd>/share/herdtools7/herd -j 2 \
  -o <work>/herd-<suite>.tsv $(cat <work>/<suite>.files)
```

`dat3m.py` runs one JVM per batch of 40 tests and model, 2 at a time. A test the batch leaves
unanswered is rerun alone. The TSVs name each test by the path given. `compare` and `emit` key
such paths themselves (with the same `--root`s), so the TSVs can be passed to
them as they are. To record them, key them and gzip them:

```
python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py key \
  --root Dat3M=<dat3m> --root diy=<diy> <work>/dat3m-<suite>.tsv \
  | gzip -n > FVM/Validations/Memory/WeakModels/scripts/litmus/results/dat3m-<suite>.tsv.gz
```

Do the same for `herd-<suite>.tsv`.

## Rerunning the library's probes

After `lake build FVM.Validations.Memory.WeakModels.LitmusSuite.Support`:

```
python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py probe \
  <work>/<suite>.json \
  -o '<work>/P-<suite>-{}.lean' --chunk 60
lake env lean <work>/P-<suite>-0.lean > <work>/P-<suite>-0.log     # each part
grep -h '^@@' <work>/P-<suite>-*.log > <work>/lib-<suite>.tsv
python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py key \
  <work>/lib-<suite>.tsv \
  | gzip -n > FVM/Validations/Memory/WeakModels/scripts/litmus/results/lib-<suite>.tsv.gz
```

A probe part prints one `@@` line per test and model: `@@`, test key, model, `A` / `F` / `?`.
It skips tests with no way. Run the parts one at a time: a part can take a few GB of memory.
Then run `regen.sh` again.

## Reading the output

`compare` prints, over the translated tests:
- the agreement counts per library model and tool, over the tests with a way;
- the count of `coh` verdicts F that hold only within the value domain;
- one `NOWAY` line per test with no way, with the tools' verdicts on it;
- one `DIS` line per disagreement: path, model, library, Dat3M, herd7, kind, condition.

A test with no way that a tool reaches is a `DIS` line with library `-`. What the verdicts cover
(the value domain, tests with no way) is in `c11_to_lean.py`'s docstring and in
`LitmusSuite.lean`.
