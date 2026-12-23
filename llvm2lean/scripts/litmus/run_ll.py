"""Run the litmus programs of `LLVM2Lean/Tests/IR/Concurrency/litmus/` in `llvm2lean-run` under many schedules
and check every outcome against the test's SC outcomes (`to_c.py`;
`LLVM2Lean/Tests/IR/Concurrency/litmus/README.md`).

usage (from the package root, interpreter batches through the heavy lock):
  python3 -I scripts/litmus/run_ll.py [--outcomes K] [--more K2 ...]
      [--suite S ...] [--opt O0|O2 ...] [--match REGEX] [-j N] [--fuel N] [--run EXE]
      [--jsonl OUT] [--tsv OUT]

Each translated test of `manifest.jsonl` runs at `-O0` and `-O2` as `llvm2lean-run --outcomes K`
(default 100): the pool under SC at `det` and at the seeds `oseed:1..K`, each the schedule of
`sched:i` with every thread at its own seeded oracle (`Interp.lean`, *Threaded modules*). A test
whose sampled outcomes miss some of its SC outcomes runs again with `--outcomes K2`, for each
`--more` in turn while some are missing (default 1000, 10000, then 60000; `--more 0` for none).
A module with alias metadata on an instruction (`!tbaa`, `!tbaa.struct`, `!alias.scope`, `!noalias`,
as clang's `-O2` files) runs with `--relaxed`, the metadata dropped: the default run refuses a
threaded module with metadata to judge (`Interp.lean`, *The default run: exact*; docs: fidelity,
"Litmus suites and threaded C programs").
The rarest SC outcomes so far: `IRIW+rlx`'s at `-O0`, 36 hits in 10000 schedules, and
`example1`'s (`1:r1=0 1:r2=1 2:r3=0 3:r4=2 x=1 y=1`) at `-O0`, 8 in 60000. An outcome is the
exit status and standard output; the program prints its registers and memory (`to_c.py`, *The
program*). Each sampled outcome is:
* `sc`: `ret`, status 0, and standard output one of the test's SC outcomes;
* `outside`: `ret` with another output. In a race-free test, a disagreement. In a racy test
  (`to_c.py`, *Races*) at `-O2`, a note: C makes the race undefined, so clang may compile it into
  a program with other SC outcomes;
* `racy-ub`: verdict `ub` in a racy test (LangRef makes a racing read `undef`, which the semantics
  reads as poison, `printf`'s `noundef` arguments turn it into UB; docs: memory model and atomic
  orderings, "A racing read is poison"): counted apart, not a disagreement;
* `ub`, `crash`: in a race-free test, a disagreement;
* `nobehaviour`: `timeout` (a resource limit too: out of memory, the stack budget), `unsupported`
  or `cut` (no behaviour sampled; a `cut` run breaks a named assumption about the environment,
  `Outcome.cut`, so it is not one of the program's runs), as `rule.py check` reads them.

A test **agrees** at a level when it has no disagreement, and **covers** its SC outcomes when every
one of them was sampled. `--tsv` writes one line per test and level: suite, stem, level, the
schedules of the last pass (K), the SC outcomes sampled, the SC outcomes, racy (0/1), the status.
The summary gives, per suite and level, the tests, those that agree,
those that cover, the disagreements, the racy tests, and the sampled and SC outcomes. Exit
status 1 on a disagreement.
"""

import argparse
import json
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
TDIR = os.path.join(ROOT, "LLVM2Lean", "Tests", "IR", "Concurrency", "litmus")
SUITES = ["research34", "eg", "dat3m", "diy-pod", "diy-fence", "diy-rmw", "diy-thr3s"]


# alias metadata attached to an instruction, as in `, !tbaa !7`
ALIAS_MD = re.compile(r",\s*!(?:tbaa(?:\.struct)?|alias\.scope|noalias)\s+!")


def run_one(exe: str, path: str, k: int, fuel: int) -> tuple[list[dict] | None, str | None]:
    """the sampled outcomes of `--outcomes k` (with `--relaxed` when the module has alias
    metadata, module docstring), or an error"""
    with open(path, encoding="utf-8") as f:
        relaxed = ["--relaxed"] if ALIAS_MD.search(f.read()) else []
    try:
        p = subprocess.run([exe, *relaxed, "--fuel", str(fuel), "--outcomes", str(k), path],
                           capture_output=True, text=True, timeout=1800)
    except subprocess.TimeoutExpired:
        return None, "llvm2lean-run took more than 1800 s"
    if p.returncode != 0 or not p.stdout.strip():
        return None, f"llvm2lean-run failed: {p.stderr.strip()[:300]}"
    rec = json.loads(p.stdout.strip().splitlines()[-1])
    return rec.get("outcomes") or [rec], None


def classify(o: dict, rec: dict, opt: str) -> str:
    v = o["verdict"]
    if v == "ret":
        if o["value"] == 0 and (o["stdout"] or "").rstrip("\n") in rec["sc_set"]:
            return "sc"
        return "outside"
    if v == "ub":
        return "racy-ub" if rec["racy"] else "ub"
    if v in ("timeout", "unsupported", "cut"):  # `cut`: not one of the program's runs
        return "nobehaviour"
    return "crash"


def check(rec: dict, opt: str, outs: list[dict] | None, err: str | None) -> dict:
    res: dict = {"suite": rec["suite"], "stem": rec["stem"], "key": rec["key"], "opt": opt,
                 "racy": rec["racy"], "sc": len(rec["sc"])}
    if err:
        res.update(status="error", problems=[err], reached=0, missing=rec["sc"], outcomes=[])
        return res
    kinds = Counter()
    problems, notes = [], []
    reached = set()
    for o in outs:
        c = classify(o, rec, opt)
        kinds[c] += 1
        out = (o["stdout"] or "").rstrip("\n")
        if c == "sc":
            reached.add(out)
        elif c == "outside":
            msg = f"outside SC: status {o['value']}, {out!r} ({len(o['modes'])} schedules)"
            (notes if rec["racy"] and opt == "O2" else problems).append(msg)
        elif c == "racy-ub":
            notes.append(f"racy UB: {o.get('ub_message')} ({len(o['modes'])} schedules)")
        elif c in ("ub", "crash"):
            problems.append(f"{o['verdict']}: {o.get('ub_message') or o.get('detail')}")
        else:
            notes.append(f"{o['verdict']}: {o.get('detail')}")
    missing = sorted(set(rec["sc"]) - reached)
    behaved = kinds["sc"] + kinds["outside"] + kinds["racy-ub"] + kinds["ub"]
    status = "disagree" if problems else ("nobehaviour" if not behaved else "agree")
    res.update(status=status, problems=problems, notes=notes, reached=len(reached),
               missing=missing, kinds=dict(kinds),
               outcomes=[{k: o.get(k) for k in ("verdict", "value", "stdout", "ub_message",
                                                  "detail")} | {"n": len(o.get("modes", []))}
                         for o in outs])
    return res


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--outcomes", type=int, default=100)
    ap.add_argument("--more", type=int, action="append")
    ap.add_argument("--suite", action="append", choices=SUITES)
    ap.add_argument("--opt", action="append", choices=["O0", "O2"])
    ap.add_argument("--match")
    ap.add_argument("-j", type=int, default=4)
    ap.add_argument("--fuel", type=int, default=10_000_000)
    ap.add_argument("--run", default=os.path.join(ROOT, ".lake", "build", "bin", "llvm2lean-run"))
    ap.add_argument("--jsonl")
    ap.add_argument("--tsv")
    a = ap.parse_args()
    with open(os.path.join(TDIR, "manifest.jsonl")) as f:
        recs = [json.loads(ln) for ln in f if ln.strip()]
    recs = [r for r in recs if r["status"] == "ok" and (not a.suite or r["suite"] in a.suite)
            and (not a.match or re.search(a.match, r["stem"]))]
    for r in recs:
        r["sc_set"] = set(r["sc"])
    opts = a.opt or ["O0", "O2"]
    jobs = [(r, opt) for r in recs for opt in opts]

    def go(job, k):
        r, opt = job
        path = os.path.join(TDIR, "ll", r["suite"], f"{r['stem']}.{opt}.ll")
        outs, err = run_one(a.run, path, k, a.fuel)
        return check(r, opt, outs, err)

    with ThreadPoolExecutor(a.j) as ex:
        results = list(ex.map(lambda jb: go(jb, a.outcomes), jobs))
        for res in results:
            res["k"] = a.outcomes
        for k in [k for k in (a.more or [1000, 10000, 60000]) if k > 0]:
            redo = [i for i, res in enumerate(results)
                    if res["missing"] and res["status"] != "error"]
            again = list(ex.map(lambda i: go(jobs[i], k), redo))
            for i, res in zip(redo, again):
                res["second_pass"] = True
                res["k"] = k
                results[i] = res
    if a.jsonl:
        with open(a.jsonl, "w") as f:
            for res in results:
                f.write(json.dumps(res, ensure_ascii=False) + "\n")
    if a.tsv:
        with open(a.tsv, "w") as f:
            f.write("suite\tstem\topt\tK\treached\tsc\tracy\tstatus\n")
            for res in results:
                f.write(f"{res['suite']}\t{res['stem']}\t{res['opt']}\t{res['k']}\t"
                        f"{res['reached']}\t{res['sc']}\t{int(res['racy'])}\t{res['status']}\n")
    # per test lines: disagreements, notes, missing SC outcomes
    for res in results:
        tag = {"agree": "ok", "disagree": "FAIL", "nobehaviour": "NONE", "error": "ERR"}[
            res["status"]]
        if tag == "ok" and not res["missing"] and not res.get("notes"):
            continue
        print(f"{tag:4} {res['suite']}/{res['stem']} {res['opt']}"
              f"{' racy' if res['racy'] else ''}: {res['reached']}/{res['sc']} SC outcomes "
              f"(K={res['k']})")
        for p in res["problems"]:
            print("     " + p)
        for n in res.get("notes", []):
            print("     note: " + n)
        for m in res["missing"]:
            print("     missing: " + m)
    # summary
    agg: dict = defaultdict(Counter)
    for res in results:
        for key in ((res["suite"], res["opt"]), ("all", res["opt"])):
            c = agg[key]
            c["tests"] += 1
            c[res["status"]] += 1
            c["cover"] += res["status"] == "agree" and not res["missing"]
            c["racy"] += res["racy"]
            c["racy_ub"] += res.get("kinds", {}).get("racy-ub", 0) > 0
            c["reached"] += res["reached"]
            c["sc"] += res["sc"]
            c["second"] += bool(res.get("second_pass"))
    print(f"\n{'suite':11} {'opt':3} {'tests':>5} {'agree':>5} {'cover':>5} {'disagr':>6} "
          f"{'nobeh':>5} {'err':>3} {'racy':>4} {'racyUB':>6} {'reached/SC':>11} {'K2':>4}")
    for (s, opt), c in sorted(agg.items(), key=lambda kv: ((SUITES + ["all"]).index(kv[0][0]),
                                                           kv[0][1])):
        print(f"{s:11} {opt:3} {c['tests']:5} {c['agree']:5} {c['cover']:5} {c['disagree']:6} "
              f"{c['nobehaviour']:5} {c['error']:3} {c['racy']:4} {c['racy_ub']:6} "
              f"{c['reached']:>5}/{c['sc']:<5} {c['second']:4}")
    return 1 if any(res["status"] in ("disagree", "error") for res in results) else 0


if __name__ == "__main__":
    sys.exit(main())
