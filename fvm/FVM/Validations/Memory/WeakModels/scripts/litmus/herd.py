"""Run herd7 on C11 litmus tests under its C11 models, one TSV line per run: a second opinion.

usage: python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/herd.py --herd7 HERD7 --libdir \
  DIR
           [-j N] [-m MODEL ...] -o OUT.tsv TEST.litmus ...

Models (herdtools7 7.58's `herd/libdir`): `rc11` (`rc11.cat`, the older release sequence, the
library's `RC11.rs11`), `sc` (`sc.cat`), `c11_simp` (`c11_simp.cat`, the C11 model with the
simplified SC axiom: the model Dat3M's `c11.cat` adapts to updates of two events). herd7
represents an update as one event, as the library does.

`--herd7` is the `herd7` binary, `--libdir` its model library (`share/herdtools7/herd` of an
installation, which has the three cat files); the pinned version is in `README.md` beside this
script.

Output columns, as `dat3m.py`'s: test path, model, specification kind, herd7's observation
(`Never` / `Sometimes` / `Always` of the condition, or `ERROR`), the reachability of the test's
outcome (`A`, `F`, `?`), seconds. The outcome of `exists C` and `~exists C` is `C` (reachable
unless `Never`), that of `forall C` is `not C` (reachable unless `Always`).
"""

import argparse
import os
import re
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor

MODELS = {"rc11": "rc11.cat", "sc": "sc.cat", "c11_simp": "c11_simp.cat"}


def spec_kind(path: str) -> str:
    with open(path, errors="replace") as f:
        text = re.sub(r"\(\*.*?\*\)", "", f.read(), flags=re.S)
    if re.search(r"(^|\n)\s*~\s*exists", text):
        return "~exists"
    if re.search(r"(^|\n)\s*forall", text):
        return "forall"
    return "exists"


def run_one(herd: str, lib: str, test: str, model: str) -> str:
    kind = spec_kind(test)
    start = time.time()
    try:
        p = subprocess.run([herd, "-set-libdir", lib, "-model", MODELS[model], test],
                           capture_output=True, text=True, timeout=600)
        m = re.search(r"^Observation \S+ (Never|Sometimes|Always)", p.stdout, re.M)
        obs = m.group(1) if m else "ERROR"
    except subprocess.TimeoutExpired:
        obs = "TIMEOUT"
    if obs in ("Never", "Sometimes", "Always"):
        reach = ("A" if obs != "Always" else "F") if kind == "forall" else (
            "A" if obs != "Never" else "F")
    else:
        reach = "?"
    return "\t".join([test, model, kind, obs, reach, str(int(time.time() - start))])


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--herd7", required=True, help="the herd7 binary")
    ap.add_argument("--libdir", required=True, help="herd7's model library")
    ap.add_argument("-j", type=int, default=2)
    ap.add_argument("-m", nargs="*", default=list(MODELS), choices=list(MODELS))
    ap.add_argument("-o", required=True)
    ap.add_argument("tests", nargs="+")
    a = ap.parse_args()
    jobs = [(t, m) for t in a.tests for m in a.m]
    with ThreadPoolExecutor(a.j) as ex, open(a.o, "w") as f:
        for line in ex.map(lambda tm: run_one(a.herd7, a.libdir, *tm), jobs):
            f.write(line + "\n")
            f.flush()


if __name__ == "__main__":
    main()
