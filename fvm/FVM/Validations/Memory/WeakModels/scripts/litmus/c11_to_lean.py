"""Translate C11 litmus tests into Lean test cases for the model library's decision procedure.

usage (from FVM's folder, `fvm/`; `README.md` beside this script has the whole procedure):
  python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py translate
      [--root NAME=DIR ...] -o WAYS.json TEST.litmus ...
  python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py probe WAYS.json
      -o PROBE{}.lean [--chunk N]
  python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py compare WAYS.json ...
      --verdicts V.tsv ... --tool T.tsv ... [--herd H.tsv ...] [--root NAME=DIR ...]
  python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py emit WAYS.json
      --verdicts V.tsv ... --tool T.tsv ... [--herd H.tsv ...] [--root NAME=DIR ...]
      --module FVM.Validations.Memory.WeakModels.LitmusSuite.<Suite> [--chunk N] [--title TEXT]
      [--source TEXT]
  python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py sample N SEED
      TEST.litmus ...
  python3 -I FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py key \
    [--root NAME=DIR ...]
      RESULT.tsv

**Keys and names.** A test is keyed by `NAME:` and its path from a directory given with
`--root NAME=DIR` (`Dat3M:litmus/C11/auto/a1_reorder.litmus`,
`diy:pod/MP+porlxrlx+porlxrlx.litmus`), or, for a test of `scripts/litmus/tests/` (the
`research34` and `eg` suites, `README.md`), by its path from `FVM/Validations/Memory/WeakModels/`
(`scripts/litmus/tests/research34/c11/2+2W.litmus`). The tools' TSVs (`dat3m.py`, `herd.py`)
and the library's verdicts (`probe`) may name a test by any path of its file: `compare` and `emit`
key a path that names a file as `translate` does, and take any other string as a key already. A
test is named by its file stem, which is unique in a suite; the name in its `C` line is recorded
beside it when the two differ.

`translate` parses each test (`litmus_c.py`) and computes its **ways**: the thread label lists
(thread `0` initialises, as in `FVM/Tests/Concurrency/Model/Support.lean`) and coherence pairs
under which the test's outcome holds (`LitmusSuite/Support.lean`, `Way`). The
outcome of `exists C` and `~exists C` is `C`, that of `forall C` is `not C`.

* **Values read.** A read returns a value of its location's domain: the initial value, the
  non-negative constants of the final condition, and the values the program writes, iterated
  `W` times (`W`: the most writes a run of the program makes, over the runs of the domain so
  far). In a porf-acyclic execution (SC, RC11) a write's value depends on at most `W - 1`
  earlier writes, so the domain has every value such an execution reads, and the `rc11`, `rc20`
  and `sc` verdicts are exact. The coherence-only model (`coh`) allows cycles of dependencies,
  which can justify a value out of thin air: the condition's constants let a read return such a
  value when the condition names it, but not in general. So a `coh` verdict F (or a test with no
  way) holds **within the domain** when some write's value, or whether it happens, depends on a
  value read (`read_dependent` in `litmus_c.py`, recorded as `dependent`); without such a write
  every value written is in the domain and the `coh` verdict is exact too.
* **Combinations.** Every combination of one run per thread whose registers satisfy the outcome
  is a way, for every choice of the coherence-last write of each location the condition names
  (that write's value is the final value). A combination with a read that no write of its
  location and value can source is dropped: under `Sourceless.forbidden` no graph has it.
* **No way.** When no combination satisfies the outcome with every read sourced, the outcome
  is unreachable under every model without consulting one (under `coh` within the domain when
  the test is `dependent`). Such a test is reported by `translate` and `compare`, kept out of
  the agreement counts, and emitted with `#guard t.isEmpty` instead of the model verdicts; a
  tool that reaches it is listed as a disagreement.
* **The initial writes come first in coherence** (each way requires the pairs from an initial
  write to every other write of its location). This is the litmus semantics: herd7 and Dat3M
  put the initial write first in coherence by construction. The library derives it (the
  initialising thread's writes are before the spawns in program order, hence in happens-before),
  so the pairs do not change its verdicts; they cut the coherence orientations the checker
  judges (it enumerates an orientation of every pair of same-location writes).
* **Budget.** The checker enumerates every reads-from choice and every coherence orientation of
  a way, and judges those that orient the required pairs as required. A test is skipped when a
  way has more than `2 ^ 20` choices or more than `2 ^ 12` judged ones.
* **Skips** are counted by reason (`Skip` in `litmus_c.py`).

`probe` writes a Lean file that prints the library's verdicts on every translated test with a
way (run it with `lake env lean`, under a memory cap: a part can take a few GB); `emit` writes the
generated Lean modules, one `#guard` per test and model, with the library's verdicts and the
tools' in the docstrings; `compare` prints the agreement table, the tests with no way and the
disagreements; `sample` prints `N` tests of each family (the name before the first `+`), drawn
with the seed `SEED`; `key` prints a tool's TSV or the probes' output with each test path
replaced by its key, as `results/` records them.

Models: `rc11` (`RC11.cat11`) against Dat3M's `rc11.cat`, `rc20` (`RC11.cat20`) against
`rc11-cpp20.cat`, `sc` (`SC.cat`) against `sc.cat`, `coh` (`Coh.cat11`) against `c11.cat`; and
against herd7's `rc11.cat`, `sc.cat` and `c11_simp.cat` (`herd.py`) where given.
"""

import argparse
import csv
import itertools
import textwrap
import json
import os
import random
import sys
from collections import Counter

sys.dont_write_bytecode = True  # no __pycache__ beside the scripts
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from litmus_c import Skip, Test, parse, read_dependent, runs  # noqa: E402

MODELS = [("rc11", "rc11"), ("rc20", "rc11-cpp20"), ("sc", "sc"), ("coh", "c11")]
HERD = {"rc11": "rc11", "sc": "sc", "coh": "c11_simp"}  # herd7's model next to each library model
RUN_CAP = 4096
WAY_CAP = 512
CHOICE_CAP = 2 ** 20
JUDGE_CAP = 2 ** 12


# ---------------------------------------------------------------------------------------------
# Conditions

def _cond_consts(c: tuple) -> set[int]:
    if c[0] in ("and", "or"):
        return _cond_consts(c[1]) | _cond_consts(c[2])
    if c[0] == "not":
        return _cond_consts(c[1])
    if c[0] == "eq":
        return {c[2]} if c[2] >= 0 else set()
    return set()


def _cond_mem(c: tuple) -> set[str]:
    if c[0] in ("and", "or"):
        return _cond_mem(c[1]) | _cond_mem(c[2])
    if c[0] == "not":
        return _cond_mem(c[1])
    if c[0] == "eq" and c[1][0] == "mem":
        return {c[1][1]}
    return set()


def _holds(c: tuple, regs: list[dict[str, int]], mem: dict[str, int]) -> bool:
    tag = c[0]
    if tag == "and":
        return _holds(c[1], regs, mem) and _holds(c[2], regs, mem)
    if tag == "or":
        return _holds(c[1], regs, mem) or _holds(c[2], regs, mem)
    if tag == "not":
        return not _holds(c[1], regs, mem)
    if tag == "const":
        return c[1]
    lhs = c[1]
    if lhs[0] == "reg":
        t, r = lhs[1], lhs[2]
        if t >= len(regs):
            raise Skip(f"condition names thread {t}")
        if r not in regs[t]:
            raise Skip(f"condition register {t}:{r} unassigned on a run")
        return regs[t][r] == c[2]
    return mem[lhs[1]] == c[2]


def _cond_str(c: tuple) -> str:
    tag = c[0]
    if tag in ("and", "or"):
        op = " /\\ " if tag == "and" else " \\/ "
        return "(" + _cond_str(c[1]) + op + _cond_str(c[2]) + ")"
    if tag == "not":
        return "~" + _cond_str(c[1])
    if tag == "const":
        return "true" if c[1] else "false"
    lhs = c[1]
    name = f"{lhs[1]}:{lhs[2]}" if lhs[0] == "reg" else lhs[1]
    return f"{name}={c[2]}"


# ---------------------------------------------------------------------------------------------
# Ways

def _writes(label: tuple) -> tuple[str, int] | None:
    if label[0] == "wr":
        return label[2], label[3]
    if label[0] == "upd":
        return label[2], label[4]
    return None


def _reads(label: tuple) -> tuple[str, int] | None:
    if label[0] == "rd":
        return label[2], label[3]
    if label[0] == "upd":
        return label[2], label[3]
    return None


def ways_of(test: Test) -> tuple[list[dict], set[str], int]:
    """the ways of the test's outcome, the runs' notes, and the combinations dropped"""
    seeds = _cond_consts(test.cond)
    dom = {x: sorted({test.init[x]} | seeds) for x in test.locs}
    rs: list = []
    notes: set[str] = set()
    w_bound = 0
    k = 0
    while True:
        rs, notes = [], set()
        for th in test.threads:
            r, n = runs(test, th, dom, RUN_CAP)
            rs.append(r)
            notes |= n
        # a larger domain may open a branch with more writes, so `W` grows with it
        w_bound = max(w_bound, sum(max((sum(1 for lb in run.labels if _writes(lb)) for run in r),
                                       default=0) for r in rs))
        new = {x: set(v) for x, v in dom.items()}
        for r in rs:
            for run in r:
                for lb in run.labels:
                    w = _writes(lb)
                    if w:
                        new[w[0]].add(w[1])
        new_dom = {x: sorted(v) for x, v in new.items()}
        if new_dom == dom or k >= w_bound:
            break
        dom = new_dom
        k += 1
    if test.kind == "forall":
        outcome = ("not", test.cond)
    else:
        outcome = test.cond
    mem_locs = sorted(_cond_mem(test.cond))
    for x in mem_locs:
        if x not in test.init:
            raise Skip(f"condition names location {x} the test does not have")
    idx = {x: i for i, x in enumerate(test.locs)}
    ways: list[dict] = []
    dropped = 0
    n_combos = 1
    for r in rs:
        n_combos *= max(len(r), 1)
    if n_combos > 200000:
        raise Skip("more than 200000 combinations of runs")
    for combo in itertools.product(*rs):
        regs = [run.regs for run in combo]
        # events: thread 0 writes the initial values, then spawns
        writes: dict[str, list[tuple[tuple[int, int], int]]] = {x: [] for x in test.locs}
        for x in test.locs:
            writes[x].append(((0, idx[x]), test.init[x]))
        for t, run in enumerate(combo, start=1):
            for i, lb in enumerate(run.labels):
                w = _writes(lb)
                if w:
                    writes[w[0]].append(((t, i), w[1]))
        ok = True
        for t, run in enumerate(combo, start=1):
            for i, lb in enumerate(run.labels):
                rd = _reads(lb)
                if rd and not any(v == rd[1] and e != (t, i) for e, v in writes[rd[0]]):
                    ok = False
        if not ok:
            dropped += 1
            continue
        for lasts in itertools.product(*[writes[x] for x in mem_locs]):
            mem = {x: last[1] for x, last in zip(mem_locs, lasts)}
            if not _holds(outcome, regs, mem):
                continue
            co = [[e[0], e[1], last[0][0], last[0][1]]
                  for x, last in zip(mem_locs, lasts) for e, _ in writes[x] if e != last[0]]
            for x in test.locs:
                for e, _ in writes[x][1:]:
                    p = [0, idx[x], e[0], e[1]]
                    if p not in co:
                        co.append(p)
            thr = [[[lb[0], lb[1], idx[lb[2]] if len(lb) > 2 else None, *lb[3:]]
                    for lb in run.labels] for run in combo]
            n_rf = 1
            for t, run in enumerate(combo, start=1):
                for i, lb in enumerate(run.labels):
                    rd = _reads(lb)
                    if rd:
                        n_rf *= sum(1 for e, v in writes[rd[0]] if v == rd[1])
            n_pairs = sum(len(ws) * (len(ws) - 1) // 2 for ws in writes.values())
            fixed = {frozenset(((a, b), (c, d))) for a, b, c, d in co}
            n_judged = n_rf * 2 ** (n_pairs - len(fixed))
            if n_rf * 2 ** n_pairs > CHOICE_CAP or n_judged > JUDGE_CAP:
                raise Skip("a way with more than 2^20 choices or 2^12 judged ones")
            way = {"thr": thr, "co": co, "choices": n_rf * 2 ** n_pairs, "judged": n_judged}
            if all(w["thr"] != thr or w["co"] != co for w in ways):
                ways.append(way)
            if len(ways) > WAY_CAP:
                raise Skip(f"more than {WAY_CAP} ways")
    return ways, notes, dropped


# a test of the repository's suites: its path from the library's validation,
# FVM/Validations/Memory/WeakModels/
TESTS_KEY = "scripts/litmus/tests/"
TESTS_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tests")


def _roots(specs: list[str]) -> dict[str, str]:
    """`--root NAME=DIR` options, and the repository's tests, as a dictionary: key prefix ->
    directory"""
    out = {}
    for spec in specs:
        name, sep, d = spec.partition("=")
        if not sep or not name or not os.path.isdir(d):
            raise SystemExit(f"--root {spec}: expected NAME=DIR with an existing DIR")
        out[name + ":"] = d
    out[TESTS_KEY] = TESTS_DIR
    return out


def _display(path: str, roots: dict[str, str]) -> str:
    """the test's key: the prefix of the `--root` or of `scripts/litmus/tests/` it is under, and
    its path from there"""
    real = os.path.realpath(path)
    for prefix, root in roots.items():
        root = os.path.realpath(root)
        if real.startswith(root + os.sep):
            return prefix + os.path.relpath(real, root)
    raise SystemExit(f"{path}: under neither scripts/litmus/tests/ nor a --root")


def _key_of(path: str, roots: dict[str, str]) -> str:
    """a TSV's test column as a key: a path that names a file is keyed as `translate` keys it"""
    return _display(path, roots) if os.path.isfile(path) else path


def translate(path: str, roots: dict[str, str]) -> dict:
    stem = os.path.basename(path)
    stem = stem[:-len(".litmus")] if stem.endswith(".litmus") else stem
    rec: dict = {"path": _display(path, roots), "name": stem}
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            test = parse(f.read())
        if test.name != stem:
            rec["title"] = test.name
        ways, notes, dropped = ways_of(test)
        rec.update(status="ok", kind=test.kind, cond=_cond_str(test.cond), locs=test.locs,
                   init=[test.init[x] for x in test.locs], nthreads=len(test.threads),
                   nonatomic=sorted(test.nonatomic), ways=ways, notes=sorted(notes),
                   dropped=dropped, dependent=read_dependent(test))
    except Skip as s:
        rec.update(status="skip", reason=str(s))
    except RecursionError:
        rec.update(status="skip", reason="parsing: nesting too deep")
    return rec


# ---------------------------------------------------------------------------------------------
# Lean

def _lab(lb: list) -> str:
    if lb[0] == "fence":
        return f".fence .{lb[1]}"
    if lb[0] == "upd":
        return f".upd .{lb[1]} {lb[2]} {lb[3]} {lb[4]}"
    return f".{lb[0]} .{lb[1]} {lb[2]} {lb[3]}"


def lean_ident(name: str) -> str:
    return "«" + name.replace("«", "").replace("»", "") + "»"


def _wrap(items: list[str], first: str, indent: str, last: str, width: int = 100) -> list[str]:
    """`first` then the comma-separated `items`, broken before 100 columns, then `last`"""
    lines, cur = [], first
    for k, it in enumerate(items):
        piece = it + ("," if k + 1 < len(items) else "")
        if len(cur) + len(piece) + 1 > width and cur.strip() not in ("", first.strip()):
            lines.append(cur.rstrip())
            cur = indent
        cur += piece + " "
    lines.append(cur.rstrip() + last)
    return lines


def _ways_lean(rec: dict, ident: str) -> list[str]:
    init = "initT [" + ", ".join(map(str, rec["init"])) + f"] {rec['nthreads']}"
    lines = [f"def {ident} : List Way := ["]
    for k, w in enumerate(rec["ways"]):
        lines.append(f"  ⟨[{init},")
        for j, t in enumerate(w["thr"]):
            end = "]," if j + 1 < len(w["thr"]) else "]],"
            lines += _wrap([_lab(lb) for lb in t], "    [", "     ", end)
        co = [f"(⟨{a}, {b}⟩, ⟨{c}, {d}⟩)" for a, b, c, d in w["co"]]
        sep = "," if k + 1 < len(rec["ways"]) else ""
        lines += _wrap(co, "   [", "    ", "]⟩" + sep)
    lines.append("]")
    return lines


def _load_tool(paths: list[str], roots: dict[str, str]) -> dict[tuple[str, str], str]:
    """(test key, tool model) -> A / F / ? from the TSVs of `dat3m.py` or `herd.py`"""
    out = {}
    for path in paths:
        with open(path) as f:
            for row in csv.reader(f, delimiter="\t"):
                out[(_key_of(row[0], roots), row[1])] = row[4]
    return out


def _load_verdicts(paths: list[str], roots: dict[str, str]) -> dict[tuple[str, str], str]:
    """(test key, library model) -> A / F / ? from the `@@` lines of the probes' output"""
    out = {}
    for path in paths:
        with open(path) as f:
            for line in f:
                parts = line.rstrip("\n").split("\t")
                if len(parts) == 4 and parts[0] == "@@":
                    out[(_key_of(parts[1], roots), parts[2])] = parts[3]
    return out


def probe(recs: list[dict], out: str, chunk: int) -> None:
    """`out` with `{}` replaced by the part number, `chunk` tests per part; tests with no way
    have no verdict to probe"""
    ok = [r for r in recs if r["status"] == "ok" and r["ways"]]
    for p in range(0, max(len(ok), 1), chunk):
        _probe_part(ok[p:p + chunk], out.replace("{}", str(p // chunk)))


def _probe_part(recs: list[dict], out: str) -> None:
    lines = ["import FVM.Validations.Memory.WeakModels.LitmusSuite.Support", "",
             "open FVM.Concurrency Graph FVM.Tests.Concurrency.Model "
             "FVM.Tests.Memory.WeakModels",
             "open FVM.Validations.Memory.WeakModels.LitmusSuite", "",
             "def vstr : Option Bool → String",
             "  | some true => \"A\" | some false => \"F\" | none => \"?\"", ""]
    for n, rec in enumerate(recs):
        ident = f"t{n}"
        lines += _ways_lean(rec, ident)
        for lib, _ in MODELS:
            lines.append(f"#eval IO.println (\"@@\\t{rec['path']}\\t{lib}\\t\" ++ vstr "
                         f"(outcome {lib} {ident}))")
        lines.append("")
    with open(out, "w") as f:
        f.write("\n".join(lines))


def _verdict_row(rec: dict, tool: dict, lib: dict,
                 herd: dict) -> list[tuple[str, str, str, str]]:
    """(model, library verdict, Dat3M's, herd7's) per model; a test with no way has the library
    verdict `-`"""
    rows = []
    for libm, toolm in MODELS:
        tv = tool.get((rec["path"], toolm), "-")
        hv = herd.get((rec["path"], HERD.get(libm, "")), "-")
        lv = lib.get((rec["path"], libm), "-") if rec["ways"] else "-"
        rows.append((libm, lv, tv, hv))
    return rows


def _within_domain(rec: dict, model: str, verdict: str) -> bool:
    """the verdict holds within the value domain only (module docstring, "Values read")"""
    return model == "coh" and verdict == "F" and rec["dependent"]


def compare(recs: list[dict], tool: dict, lib: dict, herd: dict) -> None:
    """agreement counts per model against Dat3M and herd7 over the tests with a way, the tests
    with no way, then one line per disagreement with either: path, model, library, Dat3M,
    herd7, kind, condition (library `-` for a test with no way that a tool reaches)"""
    agree: Counter = Counter()
    dis = []
    ok = [r for r in recs if r["status"] == "ok"]
    noway = [r for r in ok if not r["ways"]]
    within = 0
    for rec in ok:
        rows = _verdict_row(rec, tool, lib, herd)
        if not rec["ways"]:
            for libm, _, tv, hv in rows:
                if "A" in (tv, hv):
                    dis.append((rec["path"], libm, "-", tv, hv, rec["kind"], rec["cond"]))
            continue
        for libm, lv, tv, hv in rows:
            if lv not in ("A", "F"):
                raise SystemExit(f"{rec['path']}: no library verdict under {libm} ({lv})")
            within += _within_domain(rec, libm, lv)
            for who, v in (("dat3m", tv), ("herd", hv)):
                if v in ("A", "F"):
                    agree[(libm, who, lv == v)] += 1
                elif who == "dat3m" or libm in HERD:
                    agree[(libm, who, "n/a")] += 1
            if (tv in ("A", "F") and tv != lv) or (hv in ("A", "F") and hv != lv):
                dis.append((rec["path"], libm, lv, tv, hv, rec["kind"], rec["cond"]))
    print(f"{len(ok)} translated tests: {len(ok) - len(noway)} with a way, {len(noway)} with none")
    for libm, _ in MODELS:
        for who in ("dat3m", "herd"):
            if who == "herd" and libm not in HERD:
                continue
            print(f"{libm} vs {who}: agree {agree[(libm, who, True)]}, "
                  f"disagree {agree[(libm, who, False)]}, n/a {agree[(libm, who, 'n/a')]}")
    print(f"coh F within the value domain (writes depend on values read): {within}")
    for rec in noway:
        rows = _verdict_row(rec, tool, lib, herd)
        print("NOWAY\t" + rec["path"] + "\tdependent=" + str(rec["dependent"]) + "\t" +
              " ".join(f"{m}:{tv}/{hv}" for m, _, tv, hv in rows))
    for d in dis:
        print("DIS\t" + "\t".join(map(str, d)))


def _doc(text: str) -> list[str]:
    lines = textwrap.wrap("/-- " + text + " -/", 100, break_long_words=False,
                          break_on_hyphens=False)
    return lines


def _para(text: str) -> list[str]:
    return textwrap.wrap(text, 100, break_long_words=False, break_on_hyphens=False)


def _bullet(text: str) -> list[str]:
    return textwrap.wrap(text, 100, initial_indent="* ", subsequent_indent="  ",
                         break_long_words=False, break_on_hyphens=False)


def emit(recs: list[dict], tool: dict, lib: dict, module: str, chunk: int, title: str,
         src_note: str, herd: dict) -> None:
    ok = [r for r in recs if r["status"] == "ok"]
    parts = [ok[i:i + chunk] for i in range(0, len(ok), chunk)] or [[]]
    pkg = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *[".."] * 6))
    skips = Counter(r["reason"] for r in recs if r["status"] == "skip")
    names = []
    for p, part in enumerate(parts):
        mod = module if len(parts) == 1 else f"{module}{p}"
        names.append(mod)
        path = os.path.join(pkg, *mod.split(".")) + ".lean"
        os.makedirs(os.path.dirname(path), exist_ok=True)
        ns = "FVM.Validations.Memory.WeakModels.LitmusSuite." + mod.split(".")[-1]
        dis_lines, noway_lines = [], []
        body = []
        used: set[str] = set()
        for rec in part:
            ident = lean_ident(rec["name"])
            if ident in used:
                raise SystemExit(f"two tests named {rec['name']} in {mod}: rename one file")
            used.add(ident)
            rows = _verdict_row(rec, tool, lib, herd)
            tool_txt = ", ".join(f"{t} {tv}" for (_, t), (_, _, tv, _) in zip(MODELS, rows))
            herd_txt = ", ".join(f"{HERD[m]} {hv}" for m, _, _, hv in rows if m in HERD)
            notes = ""
            if rec["notes"]:
                notes = " Notes: " + ", ".join(rec["notes"]) + "."
            title_txt = f", `C {rec['title']}` in the file" if "title" in rec else ""
            nw = len(rec["ways"])
            head_txt = (f"`{rec['name']}` (`{rec['path']}`{title_txt}): "
                        f"`{rec['kind']} {rec['cond']}`")
            if nw == 0:
                reached = [f"{who} {m}" for (m, _), (_, _, tv, hv) in zip(MODELS, rows)
                           for who, v in (("Dat3M", tv), ("herd7", hv)) if v == "A"]
                domain = ("; under `coh` within the value domain, as its writes depend on "
                          "values read" if rec["dependent"] else "")
                doc = (f"{head_txt}, **no way**: no combination of the threads' runs satisfies "
                       "the outcome with every read sourced by a write of its value, so every "
                       f"model forbids it without being consulted{domain}. Not counted in the "
                       f"agreement tables. Dat3M: {tool_txt}. herd7: {herd_txt}.{notes}")
                noway_lines.append(f"`{rec['name']}`" + (f": reached by {', '.join(reached)}"
                                                         if reached else ""))
                if reached:
                    dis_lines.append(f"`{rec['name']}` (no way): {', '.join(reached)} A")
                body += _doc(doc)
                body += _ways_lean(rec, ident)
                body.append(f"#guard {ident}.isEmpty")
                body.append("")
                continue
            within = [m for m, lv, _, _ in rows if _within_domain(rec, m, lv)]
            dep = (" Its writes depend on values read: the `coh` verdict F holds within the "
                   "value domain." if within else "")
            doc = (f"{head_txt}, {nw} way{'s' if nw != 1 else ''}. Dat3M: {tool_txt}. "
                   f"herd7: {herd_txt}.{dep}{notes}")
            body += _doc(doc)
            body += _ways_lean(rec, ident)
            for m, lv, tv, hv in rows:
                if lv not in ("A", "F"):
                    raise SystemExit(f"{rec['path']}: no library verdict under {m} ({lv}); "
                                     "run the probes")
                others = [f"{who} {v}" for who, v in (("Dat3M", tv), ("herd7", hv))
                          if v in ("A", "F") and v != lv]
                marks = others + (["within the value domain"] if m in within else [])
                mark = f"  -- {', '.join(marks)}" if marks else ""
                if others:
                    dis_lines.append(f"`{rec['name']}` under `{m}`: library {lv}, "
                                     f"{', '.join(others)}")
                body.append(f"#guard outcome {m} {ident} == some {'true' if lv == 'A' else 'false'}"
                            f"{mark}")
            body.append("")
        n_skip = sum(skips.values())
        head = ["import FVM.Validations.Memory.WeakModels.LitmusSuite.Support", "", "/-!",
                f"# {title}" + (f", part {p + 1} of {len(parts)}" if len(parts) > 1 else ""), ""]
        head += _para(
            f"Generated by `scripts/litmus/c11_to_lean.py` (do not edit; "
            f"`scripts/litmus/README.md`): {len(part)} tests of {src_note}, each named by its "
            "file. A test is the list of ways its outcome holds (`Way`, `Support.lean`). One "
            "`#guard` per model pins the library's verdict (`some true`: the outcome is "
            "reachable, `some false`: it is not) under `rc11` (`RC11.cat11`), `rc20` "
            "(`RC11.cat20`), `sc` (`SC.cat`) and `coh` (`Coh.cat11`); the docstring has Dat3M's "
            "verdicts on the same test (`A` reachable, `F` not) under `rc11.cat`, "
            "`rc11-cpp20.cat`, `sc.cat` and `c11.cat`, and herd7's under `rc11.cat`, `sc.cat` "
            "and `c11_simp.cat`.")
        head.append("")
        head += _para(
            "Reads return values of the translator's domain, which has every value a "
            "porf-acyclic execution reads: the `rc11`, `rc20` and `sc` verdicts are exact. "
            "Coherence-only executions may read values out of thin air; on a test whose writes "
            "depend on values read, a `coh` verdict F holds within the domain, and the docstring "
            "and the `#guard` say so. A test with no way is pinned by `#guard t.isEmpty` and "
            "kept out of the agreement counts.")
        head.append("")
        if p == 0 and skips:
            head.append(f"Skipped: {n_skip} test{'s' if n_skip != 1 else ''} of the suite, "
                        "by reason:")
            for reason, n in skips.most_common():
                head.append(f"* {n}: {reason}")
            head.append("")
        if noway_lines:
            head.append("No way:")
            for d in noway_lines:
                head += _bullet(d)
            head.append("")
        if dis_lines:
            head.append("Disagreements with Dat3M or herd7 (analysed in "
                        "`FVM.Validations.Memory.WeakModels.LitmusSuite`):")
            for d in dis_lines:
                head += _bullet(d)
            head.append("")
        head += ["-/", "", f"namespace {ns}", "",
                 "open FVM.Concurrency Graph FVM.Tests.Concurrency.Model "
                 "FVM.Tests.Memory.WeakModels",
                 "open FVM.Validations.Memory.WeakModels.LitmusSuite", ""]
        with open(path, "w") as f:
            f.write("\n".join(head + body + [f"end {ns}", ""]))
    print("\n".join(names))


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    roots = argparse.ArgumentParser(add_help=False)
    roots.add_argument("--root", action="append", default=[], metavar="NAME=DIR",
                       help="key the tests under DIR as `NAME:` and their path from DIR")
    t = sub.add_parser("translate", parents=[roots])
    t.add_argument("-o", required=True)
    t.add_argument("tests", nargs="+")
    ky = sub.add_parser("key", parents=[roots])
    ky.add_argument("tsv")
    sa = sub.add_parser("sample")
    sa.add_argument("n", type=int)
    sa.add_argument("seed", type=int)
    sa.add_argument("tests", nargs="+")
    pr = sub.add_parser("probe")
    pr.add_argument("ways")
    pr.add_argument("-o", required=True, help="output path; `{}` is replaced by the part number")
    pr.add_argument("--chunk", type=int, default=10 ** 6)
    for name in ("emit", "compare"):
        e = sub.add_parser(name, parents=[roots])
        e.add_argument("ways", nargs="+")
        e.add_argument("--verdicts", action="append", required=True,
                       help="the probes' output (`@@` lines); repeatable")
        e.add_argument("--tool", action="append", required=True,
                       help="Dat3M's TSV (`dat3m.py`); repeatable")
        e.add_argument("--herd", action="append", default=[],
                       help="herd7's TSV (`herd.py`); repeatable")
        if name == "emit":
            e.add_argument("--module", required=True)
            e.add_argument("--chunk", type=int, default=1000)
            e.add_argument("--title", default="Litmus tests")
            e.add_argument("--source", default="a litmus suite")
    a = ap.parse_args()
    if a.cmd == "translate":
        rs = _roots(a.root)
        recs = [translate(p, rs) for p in a.tests]
        with open(a.o, "w") as f:
            json.dump(recs, f, ensure_ascii=False)
        st = Counter(r["status"] for r in recs)
        print(f"{st['ok']} translated, {st['skip']} skipped", file=sys.stderr)
        for reason, n in Counter(r["reason"] for r in recs if r["status"] == "skip").most_common():
            print(f"  {n}\t{reason}", file=sys.stderr)
        for r in recs:
            if r["status"] == "ok" and not r["ways"]:
                print(f"  no way\t{r['path']}", file=sys.stderr)
        return
    if a.cmd == "key":
        rs = _roots(a.root)
        with open(a.tsv) as f:
            for line in f:
                parts = line.rstrip("\n").split("\t")
                col = 1 if parts[0] == "@@" else 0
                if len(parts) > col:
                    parts[col] = _key_of(parts[col], rs)
                print("\t".join(parts))
        return
    if a.cmd == "sample":
        fams: dict[str, list[str]] = {}
        for p in sorted(a.tests):
            fams.setdefault(os.path.basename(p).split("+")[0], []).append(p)
        rng = random.Random(a.seed)
        for fam in sorted(fams):
            ps = fams[fam]
            print("\n".join(sorted(rng.sample(ps, min(a.n, len(ps))))))
        return
    if a.cmd == "probe":
        with open(a.ways) as f:
            probe(json.load(f), a.o, a.chunk)
        return
    recs = []
    for w in a.ways:
        with open(w) as f:
            recs += json.load(f)
    rs = _roots(a.root)
    tool = _load_tool(a.tool, rs)
    herd = _load_tool(a.herd, rs)
    lib = _load_verdicts(a.verdicts, rs)
    if a.cmd == "compare":
        compare(recs, tool, lib, herd)
    else:
        emit(recs, tool, lib, a.module, a.chunk, a.title, a.source, herd)


if __name__ == "__main__":
    main()
