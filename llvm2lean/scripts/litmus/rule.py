"""The litmus programs under LangRef's race rule: expected outcomes, and the LLVM runs checked
against them (`LLVM2Lean/Tests/IR/Concurrency/litmus/README.md`, *Under the race rule*; docs:
fidelity, "Litmus suites and threaded C programs").

usage (from the package root):
  python3 -I scripts/litmus/rule.py expect --dat3m DIR [--diy DIR] [--fvm DIR] [--suite S ...]
      [--all] [-o JSONL]
  python3 -I scripts/litmus/rule.py emit -o WORK [--outcomes K] [--per N] [--suite S ...] [--all]
  lake env lean WORK/R-<n>.lean > WORK/R-<n>.log 2>&1              # each part, in a bounded job
  python3 -I scripts/litmus/rule.py check WORK [--tsv OUT] [--rule JSONL] [-v]

**The rule** (LangRef `c46feed:4155-4162`, read as poison; docs: memory model and atomic orderings,
"A racing read is poison"): a read that races reads poison. As the bindings judge it
(`Graph.RacyRead`, FVM's `FVM/Libraries/Memory/Binding/RaceVal.lean`): a read races when two
accesses among it and the writes it may see race. A write it may see overlaps it, does not happen
after it, and no write between them in happens-before covers the read; two accesses race when they
overlap, one writes, not both are atomic, and neither happens before the other. Happens-before is
RC11's: program order, thread creation and join, and synchronises-with from a release write or
update (or a write after a release fence) to an acquire read or update that reads it (or an acquire
fence after an atomic read that reads it), through C++20's release sequence (updates). A racing read
names no source, so it synchronises with nothing: the racing reads are a fixpoint, computed by
iteration. This script reads overlap and cover as naming the same location (`_races`, `racy_reads`):
it does not model accesses of mixed sizes.

**`expect`** enumerates every sequentially consistent execution of each test (as `to_c.py`, one
event per step, each read the location's current value), with `main`'s reads of the locations
after the joins (atomic for an `_Atomic` location, plain otherwise), finds each execution's
racing reads, and writes `LLVM2Lean/Tests/IR/Concurrency/litmus/rule.jsonl`: per test, the outcomes of the
executions with no racing read (`rule_ok`), whether some execution has one (`rule_racy`: when its poison
reaches `printf`'s `noundef` arguments, through the register or the location it reads, the run is
UB; when it does not, the outcome is defined), and each such execution's SC outcome with its racing reads, `<thread>:<location>`, `main`
for `main`'s final reads (`rule_poison`). By default the racy tests of `manifest.jsonl` (`to_c.py`'s race
verdict, which a racing read implies); `--all` takes every translated test of the suites.

**`emit`** writes Lean files that run each test's `.ll` at `-O0` and `-O2` under the rule
(`ruleRun`, `IR/Concurrency/Bind/RuleRun.lean`: the pool over the poisoning heap, the run's racing
loads poisoned until they are its racing reads, with the same happens-before over the run's log)
for the schedules `0..K-1` (`porcOf`, as `llvm2lean-run`'s `det` and `sched:N`), `--per` tests per
file. **`check`** reads the logs: each run is
* `ok`: `ret`, status 0, an outcome of `rule_ok`, no read poisoned;
* `racy-ub`: `ub` with poisoned reads, in a test with `rule_racy`;
* `racy-defined`: `ret` with poisoned reads, an outcome of `rule_ok` (or, in a test with
  `rule_racy`, an SC outcome): the poison did not reach the output, a note. A racing load into a
  register the program does not print (`rseq_weak` at `-O0`), or at `-O2` a load clang speculated
  and did not use: `MP+na+rel+acq`, race-free in C, loads `x` after the acquire whatever it read
  and selects `-1` when the flag is `0`; that load races, LangRef makes it poison, the `select`
  drops it. Under "a race is UB" this `-O2` program would be UB where its source is not;
* `norace-O2`: at `-O2`, `ret` with no read poisoned and an SC outcome only racing executions of
  the source reach: clang removed the racing access (C makes the race undefined; `rseq_weak`'s
  dead load of `y`), so the LLVM program has no race, a note;
* `nobehaviour`: `timeout` (the fuel, or a resource limit: out of memory, the stack budget),
  `unsupported`, `nofixpoint`, `cut` (a run that breaks a named assumption about the environment,
  `Outcome.cut`, not one of the program's runs), as `run_ll.py` reads them;
* a disagreement otherwise: `ub` with no read poisoned or in a test without `rule_racy`, a defined
  outcome outside `rule_ok` with no read poisoned, a racing read-modify-write (`racyOther`).
A test **covers** when every outcome of `rule_ok` was printed by some run, and, when `rule_racy`,
some run had a poisoned read.
"""

import argparse
import glob as globmod
import json
import os
import sys
from collections import Counter, defaultdict

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import to_c  # noqa: E402
from litmus_c import parse  # noqa: E402
import c11_to_lean as c11  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(HERE))
TDIR = os.path.join(ROOT, "LLVM2Lean", "Tests", "IR", "Concurrency", "litmus")
RULE = os.path.join(TDIR, "rule.jsonl")
_ACQ, _REL = to_c._ACQ, to_c._REL


# ---------------------------------------------------------------------------------------------
# SC executions as traces

def traces(test):
    """every SC execution: (events, regs per thread, final memory); an event is (thread, label)"""
    n = len(test.threads)
    li = {x: i for i, x in enumerate(test.locs)}
    sims = to_c._Sims(test)
    out = []

    def dfs(ths, mem, evs):
        done = True
        for t in range(n):
            ch, pos = ths[t]
            labels, pending, _ = sims.get(t, ch)
            if pos == len(labels):
                if pending is None:
                    continue
                ch = ch + (mem[li[pending]],)
                labels, pending, _ = sims.get(t, ch)
            done = False
            lb = labels[pos]
            m = list(mem)
            if lb[0] == "wr":
                m[li[lb[2]]] = lb[3]
            elif lb[0] == "upd":
                m[li[lb[2]]] = lb[4]
            ths2 = list(ths)
            ths2[t] = (ch, pos + 1)
            dfs(tuple(ths2), tuple(m), evs + [(t, lb)])
        if done:
            regs = tuple(tuple(sorted(sims.get(t, ths[t][0])[2].items())) for t in range(n))
            out.append((evs, regs, mem))

    dfs(tuple((tuple(), 0) for _ in range(n)), tuple(test.init[x] for x in test.locs), [])
    return out


# ---------------------------------------------------------------------------------------------
# The rule on one execution

def _vjoin(a: dict, b: dict | None) -> dict:
    if not b:
        return dict(a)
    c = dict(a)
    for k, v in b.items():
        if c.get(k, 0) < v:
            c[k] = v
    return c


def accesses(evs, n, locs, atomic_locs, P):
    """the accesses of an execution with `main`'s final reads (thread `n`), each a dict with its
    index, thread, clock, kind, mode, location; reads not in `P` read the latest write"""
    clocks = {t: {} for t in range(n + 1)}
    relf: dict = {}
    pend: dict = {}
    accs: list[dict] = []

    def tick(t):
        clocks[t] = dict(clocks[t])
        clocks[t][t] = clocks[t].get(t, 0) + 1

    def access(t, kind, mo, loc):
        tick(t)
        i = len(accs)
        src = None
        if kind in ("rd", "upd") and i not in P:
            for a in reversed(accs):
                if a["kind"] in ("wr", "upd") and a["loc"] == loc:
                    src = a
                    break
        if kind == "fence":
            if mo in _REL:
                relf[t] = dict(clocks[t])
            if mo in _ACQ:
                clocks[t] = _vjoin(clocks[t], pend.get(t))
        elif src is not None and src["rel"] is not None:
            if mo in _ACQ:
                clocks[t] = _vjoin(clocks[t], src["rel"])
            elif mo != "na":
                pend[t] = _vjoin(pend.get(t, {}), src["rel"])
        c = dict(clocks[t])
        rel = None
        if kind in ("wr", "upd") and mo != "na":
            own = c if mo in _REL else relf.get(t)
            seq = src["rel"] if kind == "upd" and src is not None else None
            if own is not None and seq is not None:
                rel = _vjoin(own, seq)
            else:
                rel = own if own is not None else seq
        accs.append({"i": i, "t": t, "clock": c, "kind": kind, "mo": mo, "loc": loc, "rel": rel})

    for t, lb in evs:
        if lb[0] == "fence":
            access(t, "fence", lb[1], None)
        else:
            access(t, lb[0], lb[1], lb[2])
    # main joins every thread, then reads every location
    main = n
    for t in range(n):
        tick(main)
        clocks[main] = _vjoin(clocks[main], clocks[t])
    for x in locs:
        access(main, "rd", "sc" if x in atomic_locs else "na", x)
    return accs


def _hb(a, b) -> bool:
    return a["i"] != b["i"] and a["clock"].get(a["t"], 0) <= b["clock"].get(a["t"], 0)


def _races(a, b) -> bool:
    return (a["i"] != b["i"] and a["loc"] == b["loc"] and a["loc"] is not None and
            ("wr" in (a["kind"], b["kind"]) or "upd" in (a["kind"], b["kind"])) and
            not (a["mo"] != "na" and b["mo"] != "na") and not _hb(a, b) and not _hb(b, a))


def racy_reads(accs) -> set[int]:
    ws = [a for a in accs if a["kind"] in ("wr", "upd")]
    out = set()
    for r in accs:
        if r["kind"] not in ("rd", "upd"):
            continue
        near = [w for w in ws if w["i"] != r["i"] and w["loc"] == r["loc"]]
        may = [w for w in near if not _hb(r, w) and
               not any(_hb(w, w2) and _hb(w2, r) for w2 in near)]
        S = [r] + may
        if any(_races(a, b) for a in S for b in S):
            out.add(r["i"])
    return out


def rule_racy(evs, n, locs, atomic_locs, rounds: int = 8):
    """the racing reads of an execution, a fixpoint from none poisoned; and its accesses"""
    P: set[int] = set()
    for _ in range(rounds):
        accs = accesses(evs, n, locs, atomic_locs, P)
        R = racy_reads(accs)
        if R == P:
            return P, accs
        P = R
    raise SystemExit("no fixpoint")


def expect_test(test):
    """`rule_ok`, `rule_racy`, `rule_poison` of a test: the outcomes of the executions with no
    racing read; whether some execution has one; each such execution's outcome with its racing
    reads (`<thread>:<location>`, `main` for `main`'s final reads)"""
    n = len(test.threads)
    at, pl = to_c._access_modes(test)
    atomic_locs = at - pl
    trs = traces(test)
    observed = []
    for k in range(n):
        sets = [set(dict(regs[k])) for _, regs, _ in trs]
        common = set.intersection(*sets) if sets else set()
        observed.append([r for r in to_c.registers(test.threads[k]) if r in common])
    ok, poison = set(), set()
    ub = False
    for evs, regs, mem in trs:
        P, accs = rule_racy(evs, n, test.locs, atomic_locs)
        o = to_c.outcome_str(regs, mem, test, observed)
        if not P:
            ok.add(o)
            continue
        ub = True
        reads = sorted({f"{'main' if a['t'] == n else a['t']}:{a['loc']}"
                        for a in accs if a["i"] in P})
        poison.add(o + " | poison " + " ".join(reads))
    return sorted(ok), ub, sorted(poison)


def _manifest() -> list[dict]:
    with open(os.path.join(TDIR, "manifest.jsonl")) as f:
        return [json.loads(ln) for ln in f if ln.strip()]


def _select(a) -> list[dict]:
    recs = [r for r in _manifest() if r["status"] == "ok"]
    if a.suite:
        recs = [r for r in recs if r["suite"] in a.suite]
    if not a.all:
        recs = [r for r in recs if r["racy"]]
    return recs


def expect(a) -> int:
    roots = c11._roots(a.dat3m, a.diy, a.fvm)
    out = []
    for rec in _select(a):
        with open(c11._path(rec["key"], roots), encoding="utf-8", errors="replace") as f:
            test = parse(f.read())
        ok, ub, poison = expect_test(test)
        out.append({"key": rec["key"], "suite": rec["suite"], "stem": rec["stem"],
                    "racy": rec["racy"], "sc": rec["sc"], "racy_only": rec["racy_only"],
                    "rule_ok": ok, "rule_racy": ub, "rule_poison": poison})
    with open(a.o or RULE, "w") as f:
        for r in sorted(out, key=lambda r: (r["suite"], r["stem"])):
            f.write(json.dumps(r, sort_keys=True, ensure_ascii=False) + "\n")
    lost = sum(len(set(r["sc"]) - set(r["rule_ok"])) for r in out)
    print(f"rule.py expect: {len(out)} tests, {sum(r['rule_racy'] for r in out)} with a racing "
          f"read; SC outcomes {sum(len(r['sc']) for r in out)}, under the rule defined "
          f"{sum(len(r['rule_ok']) for r in out)} ({lost} only racing executions reach)")
    for r in out:
        if r["racy"] and not r["rule_racy"]:
            print(f"  racy, no racing read: {r['suite']} {r['stem']}")
        if set(r["racy_only"]) != set(r["sc"]) - set(r["rule_ok"]):
            print(f"  racy_only differs: {r['suite']} {r['stem']}: "
                  f"{sorted(set(r['sc']) - set(r['rule_ok']))} vs {r['racy_only']}")
    return 0


# ---------------------------------------------------------------------------------------------
# The LLVM runs

LEAN_HEAD = """import LLVM2Lean.IR.Concurrency.Bind.RuleRun
import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend

def runOne (suite stem opt path : String) (K : Nat) : IO Unit := do
  let src ← IO.FS.readFile path
  match (do
    let m ← elaborateText src
    m.wf
    let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
    pure (m, f) : Except String (Module × FnId)) with
  | .error e => IO.println s!"@@\\t{suite}\\t{stem}\\t{opt}\\t-\\terror\\t0\\t0\\ttrue\\t0\\t0\\t\\t{e}"
  | .ok (m, f) =>
    for N in List.range K do
      let o := ruleRun m f N
      let out := o.stdout.replace "\\n" ""
      IO.println s!"@@\\t{suite}\\t{stem}\\t{opt}\\t{N}\\t{o.verdict}\\t{o.value}\\t{o.poison.length}\\t{o.fixed}\\t{o.rounds}\\t{o.racyOther.length}\\t{out}\\t{o.detail}"
"""


def emit(a) -> int:
    os.makedirs(a.o, exist_ok=True)
    for old in globmod.glob(os.path.join(a.o, "R-*.lean")):
        os.remove(old)
    jobs = []
    for rec in _select(a):
        for opt in ("O0", "O2"):
            p = os.path.join(TDIR, "ll", rec["suite"], f"{rec['stem']}.{opt}.ll")
            if os.path.exists(p):
                jobs.append((rec["suite"], rec["stem"], opt, p))
    parts = [jobs[i:i + a.per] for i in range(0, len(jobs), a.per)]
    for k, part in enumerate(parts):
        with open(os.path.join(a.o, f"R-{k}.lean"), "w") as f:
            f.write(LEAN_HEAD)
            for suite, stem, opt, p in part:
                f.write(f'\n#eval runOne "{suite}" "{stem}" "{opt}" "{p}" {a.outcomes}\n')
    print(f"rule.py emit: {len(jobs)} runs of {a.outcomes} schedules in {len(parts)} parts")
    return 0


def check(a) -> int:
    with open(a.rule or RULE) as f:
        exp = {(r["suite"], r["stem"]): r for r in map(json.loads, f) if r}
    runs: dict = defaultdict(list)
    for log in sorted(globmod.glob(os.path.join(a.work, "R-*.log"))):
        with open(log, encoding="utf-8", errors="replace") as f:
            for ln in f:
                if not ln.startswith("@@\t"):
                    continue
                p = ln.rstrip("\n").split("\t")
                runs[(p[1], p[2], p[3])].append(
                    {"N": p[4], "verdict": p[5], "value": int(p[6]), "npoison": int(p[7]),
                     "fixed": p[8] == "true", "rounds": int(p[9]), "other": int(p[10]),
                     "stdout": p[11], "detail": p[12] if len(p) > 12 else ""})
    rows, summary = [], defaultdict(Counter)
    bad = 0
    for (suite, stem, opt), rs in sorted(runs.items()):
        e = exp.get((suite, stem))
        if e is None:
            continue
        kinds, problems, notes, reached = Counter(), [], [], set()
        racy_seen = False
        for r in rs:
            v = r["verdict"]
            if r["other"]:
                c = "disagree"
                problems.append(f"sched {r['N']}: a racing read-modify-write")
            elif v == "ret" and r["value"] == 0 and r["npoison"] == 0 and r["stdout"] in e["rule_ok"]:
                c = "ok"
                reached.add(r["stdout"])
            elif v == "ub" and r["npoison"] > 0 and e["rule_racy"]:
                c = "racy-ub"
            elif (v == "ret" and r["value"] == 0 and r["npoison"] > 0 and
                  (r["stdout"] in e["rule_ok"] or (e["rule_racy"] and r["stdout"] in e["sc"]))):
                c = "racy-defined"
                notes.append(f"sched {r['N']}: {r['stdout']!r} with {r['npoison']} poisoned")
            elif (v == "ret" and r["value"] == 0 and r["npoison"] == 0 and opt == "O2" and
                  r["stdout"] in e["sc"]):
                c = "norace-O2"
                notes.append(f"sched {r['N']}: {r['stdout']!r}, no racing read at -O2")
            elif v in ("timeout", "unsupported", "nofixpoint", "cut"):
                c = "nobehaviour"
                notes.append(f"sched {r['N']}: {v} {r['detail']}")
            else:
                c = "disagree"
                problems.append(f"sched {r['N']}: {v} {r['value']} {r['stdout']!r} "
                                f"({r['npoison']} poisoned) {r['detail']}")
            kinds[c] += 1
            if c in ("racy-defined", "norace-O2") and r["stdout"] in e["rule_ok"]:
                reached.add(r["stdout"])
            racy_seen = racy_seen or (r["npoison"] > 0 and c != "disagree")
        missing = sorted(set(e["rule_ok"]) - reached)
        covers = not missing and (racy_seen or not e["rule_racy"])
        status = "disagree" if problems else "agree"
        bad += bool(problems)
        rows.append((suite, stem, opt, len(rs), len(reached), len(e["rule_ok"]),
                     int(e["rule_racy"]), int(racy_seen), status, int(covers)))
        s = summary[(suite, opt)]
        s["tests"] += 1
        s["agree"] += status == "agree"
        s["covers"] += covers
        for k, v in kinds.items():
            s[k] += v
        if problems or a.verbose:
            print(f"{suite} {stem} {opt}: {status}; missing {missing}; "
                  f"racing read expected {e['rule_racy']} seen {racy_seen}")
            for p in problems[:5]:
                print("   ", p)
            for p in notes[:3] if a.verbose else []:
                print("    note:", p)
    cols = ("tests", "agree", "covers", "ok", "racy-ub", "racy-defined", "norace-O2",
            "nobehaviour", "disagree")
    print("suite opt", *cols)
    for (suite, opt), s in sorted(summary.items()):
        print(suite, opt, *(s[k] for k in cols))
    if a.tsv:
        with open(a.tsv, "w") as f:
            f.write("suite\tstem\topt\truns\treached\trule_ok\trule_racy\tracy_seen\tstatus\tcovers\n")
            for row in rows:
                f.write("\t".join(map(str, row)) + "\n")
    return 1 if bad else 0


def main() -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    e = sub.add_parser("expect")
    e.add_argument("--dat3m", required=True)
    e.add_argument("--diy", default="")
    e.add_argument("--fvm", help="FVM's package directory (default: the fvm package Lake fetched)")
    e.add_argument("--suite", action="append", choices=to_c.SUITES)
    e.add_argument("--all", action="store_true")
    e.add_argument("-o")
    m = sub.add_parser("emit")
    m.add_argument("-o", required=True)
    m.add_argument("--outcomes", type=int, default=100)
    m.add_argument("--per", type=int, default=8)
    m.add_argument("--suite", action="append", choices=to_c.SUITES)
    m.add_argument("--all", action="store_true")
    c = sub.add_parser("check")
    c.add_argument("work")
    c.add_argument("--tsv")
    c.add_argument("--rule", help="the expectations (default: rule.jsonl)")
    c.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()
    return {"expect": expect, "emit": emit, "check": check}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
