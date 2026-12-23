"""Run Dat3M (Dartagnan) on C11 litmus tests under several cat models, one TSV line per run.

usage: python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/dat3m.py --dat3m DIR \
  [--java JAVA]
           [-j N] [-b N] [-m MODEL ...] [--outdir DIR] -o OUT.tsv TEST.litmus ...

One JVM runs a batch of tests (`-b`, Dartagnan takes several programs); a test the batch leaves
unanswered is rerun alone.

Models (`-m`, default all four): `rc11` (Dat3M's `cat/rc11.cat`, the older release sequence,
the library's `RC11.rs11`), `rc11-cpp20` (`cat/rc11-cpp20.cat` beside this script: the same with the
newer release sequence, the library's `RC11.rs20`), `sc` (`cat/sc.cat`), `c11` (`cat/c11.cat`, the
C11 model with the simplified SC axiom, no no-thin-air axiom).

`--dat3m` is a Dat3M checkout built with Maven (`dartagnan/target/dartagnan.jar` and its native
libraries in `dartagnan/target/libs/`); the pinned revision and the build are in
`README.md` beside this script. `--java` is a Java 21 launcher (default `java` on the `PATH`);
`--outdir` keeps Dat3M's own output (default: a temporary directory, removed at the end).

Output columns: test path, model, specification kind (`exists`, `~exists`, `forall`), Dat3M's
raw result (PASS / FAIL / UNKNOWN / ERROR), the normalised reachability of the test's outcome
(`A` reachable, `F` unreachable, `?` otherwise), seconds (a batch's time divided among its
tests). The outcome of `exists C` and `~exists C` is `C`; that of `forall C` is `not C`. Dat3M
answers a reachability question for `exists` (PASS = reachable) and a safety question for
`~exists` and `forall` (FAIL = a violation, so the outcome is reachable):
`dartagnan/.../verification/solving/AssumeSolver.java`, "For Safety specs, we have SAT=FAIL, but
for reachability specs, we have SAT=PASS". Dat3M is under the MIT licence
(`fvm/LICENSES/Dat3M-MIT.txt`).
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

MODELS = ["rc11", "rc11-cpp20", "sc", "c11"]


def model_path(home: str, model: str) -> str:
    """the cat file of `model`: Dat3M's, or `cat/rc11-cpp20.cat` beside this script"""
    if model == "rc11-cpp20":
        return os.path.join(os.path.dirname(os.path.abspath(__file__)), "cat", "rc11-cpp20.cat")
    return os.path.join(home, "cat", f"{model}.cat")


def command(home: str, java: str) -> tuple[list[str], dict[str, str]]:
    """Dartagnan's command line and environment, without the model and the tests"""
    libs = os.path.join(home, "dartagnan", "target", "libs")
    env = dict(os.environ, DAT3M_HOME=home)
    for var in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
        env[var] = libs + (os.pathsep + env[var] if env.get(var) else "")
    jar = os.path.join(home, "dartagnan", "target", "dartagnan.jar")
    if not os.path.isfile(jar):
        raise SystemExit(f"{jar}: build Dat3M first (README.md beside this script)")
    return [java, "-Xmx1g", f"-Djava.library.path={libs}", "-jar", jar], env


def spec_kind(path: str) -> str:
    """the kind of the test's final condition"""
    with open(path) as f:
        text = f.read()
    text = re.sub(r"\(\*.*?\*\)", "", text, flags=re.S)
    if re.search(r"(^|\n)\s*~\s*exists", text):
        return "~exists"
    if re.search(r"(^|\n)\s*forall", text):
        return "forall"
    return "exists"


def reach(kind: str, raw: str) -> str:
    if raw not in ("PASS", "FAIL"):
        return "?"
    if kind == "exists":
        return "A" if raw == "PASS" else "F"
    return "A" if raw == "FAIL" else "F"


def _run(cfg: tuple, model: str, tests: list[str], outdir: str) -> dict[str, str]:
    """one JVM on several tests: realpath of each test -> Dat3M's raw result"""
    home, cmd, base_env = cfg
    out = os.path.join(outdir, f"{model}-{os.getpid()}-{abs(hash(tuple(tests)))}")
    os.makedirs(out, exist_ok=True)
    env = dict(base_env, DAT3M_OUTPUT=out)
    try:
        p = subprocess.run([*cmd, model_path(home, model), "--target=c11",
                            "--property=program_spec", *tests],
                           capture_output=True, text=True, env=env, timeout=300 + 30 * len(tests))
    except subprocess.TimeoutExpired:
        return {}
    res, cur = {}, None
    for line in (p.stdout + "\n" + p.stderr).splitlines():
        if line.startswith("Test: "):
            cur = os.path.realpath(line[6:].strip())
        elif line.startswith("Result: ") and cur is not None:
            res[cur] = line[8:].strip()
            cur = None
    return res


def run_batch(cfg: tuple, model: str, tests: list[str], outdir: str) -> list[str]:
    """TSV lines for `tests` under `model`; a test the batch did not answer is rerun alone"""
    start = time.time()
    res = _run(cfg, model, tests, outdir)
    secs = (time.time() - start) / max(len(tests), 1)
    lines = []
    for t in tests:
        raw = res.get(os.path.realpath(t))
        if raw is None:
            t0 = time.time()
            raw = _run(cfg, model, [t], outdir).get(os.path.realpath(t), "ERROR")
            sec = time.time() - t0
        else:
            sec = secs
        kind = spec_kind(t)
        lines.append("\t".join([t, model, kind, raw, reach(kind, raw), f"{sec:.1f}"]))
    return lines


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dat3m", required=True, help="a built Dat3M checkout")
    ap.add_argument("--java", default="java", help="a Java 21 launcher")
    ap.add_argument("-j", type=int, default=2, help="JVMs at a time")
    ap.add_argument("-b", type=int, default=40, help="tests per JVM")
    ap.add_argument("-m", nargs="*", default=MODELS, choices=MODELS)
    ap.add_argument("-o", required=True)
    ap.add_argument("--outdir", help="keep Dat3M's output there (default: discarded)")
    ap.add_argument("tests", nargs="+")
    a = ap.parse_args()
    home = os.path.abspath(a.dat3m)
    cfg = (home, *command(home, a.java))
    jobs = [(m, a.tests[i:i + a.b]) for m in a.m for i in range(0, len(a.tests), a.b)]
    with tempfile.TemporaryDirectory(prefix="dat3m-") as tmp, ThreadPoolExecutor(a.j) as ex, \
            open(a.o, "w") as f:
        outdir = a.outdir or tmp
        for lines in ex.map(lambda job: run_batch(cfg, job[0], job[1], outdir), jobs):
            f.write("\n".join(lines) + "\n")
            f.flush()
    print(f"{len(a.tests) * len(a.m)} runs -> {a.o}", file=sys.stderr)


if __name__ == "__main__":
    main()
