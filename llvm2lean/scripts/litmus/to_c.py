"""The C11 litmus suites as C programs with POSIX threads, compiled to LLVM IR, with each test's
sequentially consistent outcomes (`LLVM2Lean/Tests/IR/Concurrency/litmus/README.md`; docs: fidelity,
"Litmus suites and threaded C programs").

usage (from the package root):
  python3 -I scripts/litmus/to_c.py gen --dat3m DIR --diy DIR [--fvm DIR] [--suite S ...]
  python3 -I scripts/litmus/to_c.py compile [--suite S ...]
      [--llvm BINDIR] [-j N]
  python3 -I scripts/litmus/to_c.py show [--fvm DIR] TEST.litmus

`gen` translates the seven suites (`README.md`; `--dat3m` a Dat3M checkout at the pinned
revision, `--diy` the output of `gen_diy.sh`, `--fvm` FVM's package directory, by default the
`fvm` package Lake fetched) into `LLVM2Lean/Tests/IR/Concurrency/litmus/`, and
`compile` compiles the translated programs (`--llvm`, default Homebrew's clang 23.1.5):
* `src/<suite>/<stem>.c`: the program (below);
* `ll/<suite>/<stem>.O0.ll` and `.O2.ll`, compiled as `scripts/difftest/threads.py` compiles
  (`x86_64-unknown-linux-gnu`, `-O0 -Xclang -disable-O0-optnone` then `opt -passes=mem2reg`, and
  `-O2`), in that directory on relative paths, so that the files record the same `ModuleID` and
  `source_filename` (`src/<suite>/<stem>.c`; `ll/<suite>/<stem>.O0raw.ll` for `-O0`, `opt`'s
  input) from every checkout;
* `manifest.jsonl`: one record per test (translated or skipped), sorted by suite and stem, which
  `run_ll.py` reads: the key (`c11_to_lean.py`'s), the SC outcomes, the race verdict, the
  library's `sc` verdict on the condition and ours.
`show` prints one test's program and SC outcomes.

**The program.** Each location is a global: `_Atomic int` when every access to it is atomic,
`int` otherwise (its atomic accesses then use the `__atomic_*` built-ins, the others
`__c11_atomic_*`), statically initialised to its initial value. Each thread `P<k>` is a function;
its registers are locals, zero-initialised at the top (`litmus_c.py` treats them as one flat scope
per thread). Every memory access gets its own statement, in `litmus_c.py`'s evaluation order (the
operands of a store or an update before the access, left to right, `&&` and `||` short-circuit),
so that the program's accesses are the ones the library judges, in the same program order. A plain
`*x` is a plain access whatever the parameter's type, as in `litmus_c.py`; a compare-exchange's
`*expected` is a plain global. At its end a thread copies the registers it assigns in every SC
execution into globals `out_<k>_<r>`. `main` creates the threads in order, sets the start flag
`litmus_go`, joins the threads in order, and prints `<k>:<r>=<v>` for those registers, then
`<x>=<v>` for every location, space-separated: the outcome. Fences are kept: the IR has `fence`,
and under SC a fence orders nothing more.

**The start flag.** Each thread first spins until `litmus_go` is set. Without it a thread created
early runs its few accesses while `main` is still creating the next one (a `pthread_create` takes
several pool steps), and the pool's schedules almost never interleave the threads: on `SB`, 51
schedules gave one outcome of three. With it the threads start together. Its accesses are relaxed,
so it adds no happens-before, and it delays a thread without changing what it does, so the SC
outcomes are the test's.

**The SC outcomes** are enumerated here, on the test's own threads run by `litmus_c.py` (the front
end that gives the library its ways): every interleaving of the threads' events, one event per
step, each read returning the location's current value and each update reading and writing in one
step. That is the library's `SC.cat` (`acyclic (po ∪ rf ∪ co ∪ fr)` with atomic updates) on
these programs, where every access is judged alike. It is checked against the library: the test's
outcome (`exists C` and `~exists C`: `C`; `forall C`: `not C`) holds on some enumerated outcome
exactly when the library's recorded `sc` verdict (`results/lib-<suite>.tsv.gz`) is A. Each record
has both (`lib_sc`, `sc_cond`; `lib_sc` is `-` for a test the library has no verdict on); `gen`
prints the mismatches.

**Races.** The enumeration tracks happens-before with vector clocks: program order, and
synchronises-with from a release write, update or release fence to an acquire read, update or
acquire fence that reads it or reads an update of the C++20 release sequence (updates only).
Thread creation and the initial values come before every event. Two accesses of one location by
two threads, one of them a write and one of them plain, race when neither happens before the
other. A test is `racy` when some SC execution has a race; `racy_only` lists the outcomes that only
racy executions reach. SC accesses and fences add no happens-before (RC11's `psc` orders them, it
does not synchronise). Under C++11's release sequence, which also continues through later writes
of the releasing thread, some of these tests are race-free (`MP+relrs+na`, `rseq_weak`).

Skips (counted by reason): what `litmus_c.py` raises `Skip` for, a register named like a location
or a C identifier the program uses, more than `STATE_CAP` enumeration states, and a condition
register that some run does not assign (the library skips those too).
"""

import argparse
import gzip
import json
import os
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True  # no __pycache__ beside the scripts
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from litmus_c import _ORDERS, NeedValue, Skip, Test, _Runner, parse  # noqa: E402
import c11_to_lean as c11  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(HERE))  # the package root
TDIR = os.path.join(ROOT, "LLVM2Lean", "Tests", "IR", "Concurrency", "litmus")
TARGET = "--target=x86_64-unknown-linux-gnu"
STATE_CAP = 2_000_000
SUITES = ["research34", "eg", "dat3m", "diy-pod", "diy-fence", "diy-rmw", "diy-thr3s"]
C_ORDER = {"rlx": "__ATOMIC_RELAXED", "acq": "__ATOMIC_ACQUIRE", "rel": "__ATOMIC_RELEASE",
           "ar": "__ATOMIC_ACQ_REL", "sc": "__ATOMIC_SEQ_CST"}
C_RESERVED = set("""auto break case char const continue default do double else enum extern float
for goto if inline int long register restrict return short signed sizeof static struct switch
typedef union unsigned void volatile while _Bool _Atomic main printf puts arg th
litmus_go""".split())


def suite_files(suite: str, dat3m: str, diy: str, tests: str) -> list[str]:
    """the test files of a suite (`README.md`, *Suites and test keys*); `tests` is FVM's
    `scripts/litmus/tests/`"""

    def glob(d: str, pat: str = ".litmus") -> list[str]:
        return sorted(os.path.join(d, f) for f in os.listdir(d) if f.endswith(pat))
    if suite == "research34":
        return glob(os.path.join(tests, "research34/c11")) + \
            glob(os.path.join(tests, "research34/relseq"))
    if suite == "eg":
        return glob(os.path.join(tests, "eg"))
    if suite == "dat3m":
        base = os.path.join(dat3m, "litmus/C11")
        return [f for d in sorted(os.listdir(base)) if os.path.isdir(os.path.join(base, d))
                for f in glob(os.path.join(base, d))]
    if suite in ("diy-pod", "diy-fence", "diy-rmw"):
        return glob(os.path.join(diy, suite[4:]))
    if suite == "diy-thr3s":
        with open(os.path.join(HERE, "results", "thr3-sample.txt")) as f:
            return [os.path.join(diy, ln.strip()[len("diy:"):]) for ln in f if ln.strip()]
    raise SystemExit(f"unknown suite {suite}")


# ---------------------------------------------------------------------------------------------
# SC enumeration

def _join(a, b):
    if a is None:
        return b
    if b is None:
        return a
    return tuple(max(x, y) for x, y in zip(a, b))


_ACQ = {"acq", "ar", "sc"}
_REL = {"rel", "ar", "sc"}


class _Sims:
    """each thread's run on a prefix of read values, memoised: (labels, pending location, regs)"""

    def __init__(self, test: Test) -> None:
        self.test = test
        self.cache: dict = {}

    def get(self, t: int, ch: tuple):
        key = (t, ch)
        if key not in self.cache:
            th = self.test.threads[t]
            r = _Runner(self.test, th, list(ch))
            try:
                for s in th.body:
                    r.stmt(s)
                self.cache[key] = (r.labels, None, dict(r.regs))
            except NeedValue as nv:
                self.cache[key] = (r.labels, nv.loc, None)
        return self.cache[key]


def sc_outcomes(test: Test):
    """the SC executions' outcomes: a set of (regs per thread, final memory, racy) triples, and
    the number of states explored. Raises `Skip` beyond `STATE_CAP` states."""
    n = len(test.threads)
    locs = test.locs
    li = {x: i for i, x in enumerate(locs)}
    sims = _Sims(test)
    memo: dict = {}
    zero = tuple(0 for _ in range(n))

    # race state: vc (per thread), frel (per thread), pend (per thread), msg (per location),
    # last[(loc, thread, is_write, is_atomic)] = timestamp, racy
    def dfs(ths, mem, vc, frel, pend, msg, last, racy):
        key = (ths, mem, vc, frel, pend, msg, last, racy)
        if key in memo:
            return memo[key]
        if len(memo) >= STATE_CAP:
            raise Skip(f"more than {STATE_CAP} SC enumeration states")
        memo[key] = frozenset()  # no cycles: every step consumes an event
        out = set()
        all_done = True
        for t in range(n):
            ch, pos = ths[t]
            labels, pending, regs = sims.get(t, ch)
            if pos == len(labels):
                if pending is None:
                    continue  # finished
                ch = ch + (mem[li[pending]],)
                labels, pending, regs = sims.get(t, ch)
            all_done = False
            lb = labels[pos]
            m, v2, f2, p2, ms2, la2, r2 = list(mem), list(vc), list(frel), list(pend), \
                list(msg), dict(last), racy
            my = list(v2[t])
            my[t] += 1
            ts = my[t]

            def access(loc, is_write, is_read, atomic):
                nonlocal r2
                for u in range(n):
                    if u == t:
                        continue
                    kinds = [True, False] if is_write else [True]
                    for kw in kinds:
                        for ka in ([False] if atomic else [False, True]):
                            s = la2.get((loc, u, kw, ka))
                            if s is not None and s > my[u]:
                                r2 = True
                if is_write:
                    la2[(loc, t, True, atomic)] = ts
                if is_read:
                    la2[(loc, t, False, atomic)] = ts

            def acquire(mo, msg_clock):
                nonlocal my
                if msg_clock is None:
                    return
                if mo in _ACQ:
                    my = list(_join(tuple(my), msg_clock))
                else:
                    p2[t] = _join(p2[t], msg_clock)

            kind = lb[0]
            if kind == "fence":
                mo = lb[1]
                if mo in _ACQ and p2[t] is not None:
                    my = list(_join(tuple(my), p2[t]))
                if mo in _REL:
                    f2[t] = tuple(my)
            elif kind == "wr":
                _, mo, loc, val = lb
                i = li[loc]
                access(i, True, False, mo != "na")
                m[i] = val
                ms2[i] = None if mo == "na" else (tuple(my) if mo in _REL else f2[t])
            elif kind == "rd":
                _, mo, loc, val = lb
                i = li[loc]
                assert m[i] == val, "a read off the current value"
                if mo != "na":  # an acquire read happens after what its write's release covers
                    acquire(mo, ms2[i])
                access(i, False, True, mo != "na")
            else:  # upd
                _, mo, loc, old, new = lb
                i = li[loc]
                assert m[i] == old, "an update off the current value"
                prev = ms2[i]
                acquire(mo, prev)
                access(i, True, True, True)
                own = tuple(my) if mo in _REL else f2[t]
                ms2[i] = _join(own, prev)  # the release sequence continues through updates
                m[i] = new
            v2[t] = tuple(my)
            ths2 = list(ths)
            ths2[t] = (ch, pos + 1)
            out |= dfs(tuple(ths2), tuple(m), tuple(v2), tuple(f2), tuple(p2), tuple(ms2),
                       frozenset(la2.items()), r2)
        if all_done:
            regs_all = tuple(tuple(sorted(sims.get(t, ths[t][0])[2].items())) for t in range(n))
            out = {(regs_all, mem, racy)}
        memo[key] = frozenset(out)
        return memo[key]

    init = tuple((tuple(), 0) for _ in range(n))
    mem0 = tuple(test.init[x] for x in locs)
    res = dfs(init, mem0, tuple(zero for _ in range(n)), tuple(None for _ in range(n)),
              tuple(None for _ in range(n)), tuple(None for _ in locs), frozenset(), False)
    return res, len(memo)


# ---------------------------------------------------------------------------------------------
# C

class _Emit:
    """one thread's body as C statements (module docstring, *The program*)"""

    def __init__(self, test: Test, th, atomic_locs: set[str]) -> None:
        self.test, self.th, self.atomic = test, th, atomic_locs
        self.k = 0

    def tmp(self) -> str:
        self.k += 1
        return f"lt_t{self.k}"

    def loc(self, e: tuple) -> str:
        if e[0] == "var" and e[1] in self.th.params:
            return e[1]
        if e[0] == "addr" and e[1][0] == "var" and e[1][1] in self.test.locs:
            return e[1][1]
        raise Skip(f"address expression {e!r}")

    def order(self, e: tuple) -> str:
        if e[0] != "var" or e[1] not in _ORDERS or _ORDERS[e[1]] == "con":
            raise Skip(f"memory order {e!r}")
        return _ORDERS[e[1]]

    def has_access(self, e: tuple) -> bool:
        return e[0] in ("deref", "call") or any(
            isinstance(c, tuple) and self.has_access(c) for c in e[1:]) or any(
            isinstance(c, list) and any(self.has_access(a) for a in c) for c in e[1:])

    def expr(self, e: tuple, out: list[str]) -> str:
        """append the statements evaluating `e`'s accesses to `out`; the C expression of `e`"""
        tag = e[0]
        if tag == "num":
            return str(e[1])
        if tag == "var":
            if e[1] in self.th.params or e[1] in _ORDERS:
                raise Skip(f"location or order {e[1]} used as a value")
            return e[1]
        if tag == "deref":
            x = self.loc(e[1])
            if x in self.atomic:
                raise Skip("plain access to an atomic-only location")  # cannot happen
            t = self.tmp()
            out.append(f"int {t} = {x};")
            return t
        if tag == "un":
            return f"({e[1]}{self.expr(e[2], out)})"
        if tag == "bin":
            if e[1] in ("&&", "||") and self.has_access(e[3]):
                t = self.tmp()
                a = self.expr(e[2], out)
                out.append(f"int {t} = ({a} != 0);")
                inner: list[str] = []
                b = self.expr(e[3], inner)
                inner.append(f"{t} = ({b} != 0);")
                cond = t if e[1] == "&&" else f"!{t}"
                out.append(f"if ({cond}) {{ " + " ".join(inner) + " }")
                return t
            a = self.expr(e[2], out)
            b = self.expr(e[3], out)
            return f"({a} {e[1]} {b})"
        if tag == "call":
            return self.call(e[1], e[2], out)
        raise Skip(f"expression {tag}")

    def call(self, name: str, args: list, out: list[str]) -> str:
        m = re.fullmatch(r"atomic_(load|store|exchange|fetch_(add|sub|and|or|xor)|"
                         r"compare_exchange_(strong|weak)|thread_fence)(_explicit)?", name)
        if not m:
            raise Skip(f"call {name}")
        op, explicit = m.group(1), m.group(4) is not None
        if op == "thread_fence":
            out.append(f"__c11_atomic_thread_fence({C_ORDER[self.order(args[0])]});")
            return "0"
        nargs = {"load": 1, "store": 2, "exchange": 2}.get(op, 3 if op.startswith("compare") else 2)
        orders = [self.order(a) for a in args[nargs:]] if explicit else []
        mo = orders[0] if orders else "sc"
        x = self.loc(args[0])
        c11_ = x in self.atomic
        pre = "__c11_atomic_" if c11_ else "__atomic_"
        if op == "load":
            t = self.tmp()
            out.append(f"int {t} = {pre}load{'' if c11_ else '_n'}(&{x}, {C_ORDER[mo]});")
            return t
        if op == "store":
            v = self.expr(args[1], out)
            out.append(f"{pre}store{'' if c11_ else '_n'}(&{x}, {v}, {C_ORDER[mo]});")
            return "0"
        if op == "exchange" or op.startswith("fetch"):
            d = self.expr(args[1], out)
            fn = (f"{pre}exchange{'' if c11_ else '_n'}" if op == "exchange" else f"{pre}{op}")
            t = self.tmp()
            out.append(f"int {t} = {fn}(&{x}, {d}, {C_ORDER[mo]});")
            return t
        d = self.expr(args[2], out)
        ex = self.loc(args[1])
        fmo = orders[1] if len(orders) == 2 else "sc"
        if c11_:
            call = (f"__c11_atomic_compare_exchange_strong(&{x}, &{ex}, {d}, {C_ORDER[mo]}, "
                    f"{C_ORDER[fmo]})")
        else:
            call = (f"__atomic_compare_exchange_n(&{x}, &{ex}, {d}, 0, {C_ORDER[mo]}, "
                    f"{C_ORDER[fmo]})")
        t = self.tmp()
        out.append(f"int {t} = {call};")
        return t

    def stmt(self, s: tuple, out: list[str], ind: str) -> None:
        tag = s[0]
        if tag == "block":
            out.append(ind + "{")
            for x in s[1]:
                self.stmt(x, out, ind + "  ")
            out.append(ind + "}")
            return
        pre: list[str] = []
        if tag in ("decl", "assign"):
            if s[2] is not None:
                v = self.expr(s[2], pre)
                pre.append(f"{s[1]} = {v};")
        elif tag == "store_na":
            if s[1][0] != "deref":
                raise Skip("store to a non-location")
            v = self.expr(s[2], pre)
            pre.append(f"{self.loc(s[1][1])} = {v};")
        elif tag == "expr":
            v = self.expr(s[1], pre)
            if not re.fullmatch(r"lt_t\d+|\d+", v):
                pre.append(f"(void){v};")
        elif tag == "if":
            c = self.expr(s[1], pre)
            out.extend(ind + p for p in pre)
            out.append(f"{ind}if ({c})")
            self.stmt(s[2] if s[2][0] == "block" else ("block", [s[2]]), out, ind)
            out.append(f"{ind}else")
            self.stmt(s[3] if s[3][0] == "block" else ("block", [s[3]]), out, ind)
            return
        else:
            raise Skip(f"statement {tag}")
        out.extend(ind + p for p in pre)


def _walk(x):
    if isinstance(x, tuple):
        yield x
        for c in x[1:]:
            yield from _walk(c)
    elif isinstance(x, list):
        for c in x:
            yield from _walk(c)


def _access_modes(test: Test) -> tuple[set[str], set[str]]:
    """the locations with an atomic access, and those with a plain access"""
    at, pl = set(), set()
    for th in test.threads:
        def loc(e):
            if e[0] == "var" and e[1] in th.params:
                return e[1]
            if e[0] == "addr" and e[1][0] == "var":
                return e[1][1]
            return None
        for node in _walk(th.body):
            if node[0] == "deref" or node[0] == "store_na":
                x = loc(node[1][1] if node[0] == "store_na" and node[1][0] == "deref" else node[1])
                if x:
                    pl.add(x)
            elif node[0] == "call" and node[1].startswith("atomic_") and node[2] and \
                    "thread_fence" not in node[1]:
                x = loc(node[2][0])
                if x:
                    at.add(x)
                if "compare_exchange" in node[1] and len(node[2]) > 1:
                    e = loc(node[2][1])
                    if e:
                        pl.add(e)
    return at, pl


def registers(th) -> list[str]:
    """the registers a thread declares or assigns, in order of first appearance"""
    out: list[str] = []
    for node in _walk(th.body):
        if node[0] in ("decl", "assign") and node[1] not in out:
            out.append(node[1])
    return out


def to_c(test: Test, key: str, observed: list[list[str]]) -> str:
    """the C program of the test, printing `observed[k]` of thread `k` and every location"""
    at, pl = _access_modes(test)
    atomic_only = at - pl
    names = set(test.locs)
    for th in test.threads:
        for r in registers(th):
            if r in names or r in C_RESERVED or re.fullmatch(r"lt_\w+|P\d+|out_\w+", r):
                raise Skip(f"register {r} clashes with a C name of the program")
    for x in test.locs:
        if x in C_RESERVED or re.fullmatch(r"lt_\w+|P\d+|out_\w+", x):
            raise Skip(f"location {x} clashes with a C name of the program")
    lines = [f"/* Generated by scripts/litmus/to_c.py from the C11 litmus test {key}",
             f"   ({test.kind} {c11._cond_str(test.cond)}). */",
             '#include "../../../threads/threads.h"']
    for x in test.locs:
        ty = "_Atomic int" if x in atomic_only else "int"
        lines.append(f"{ty} {x} = {test.init[x]};")
    lines.append("_Atomic int litmus_go;")
    for k, regs in enumerate(observed):
        for r in regs:
            lines.append(f"int out_{k}_{r};")
    for k, th in enumerate(test.threads):
        em = _Emit(test, th, atomic_only)
        body: list[str] = []
        for s in th.body:
            em.stmt(s, body, "  ")
        lines.append(f"static void *P{k}(void *arg) {{")
        lines.append("  (void)arg;")
        lines.append("  while (!__c11_atomic_load(&litmus_go, __ATOMIC_RELAXED)) {}")
        regs = registers(th)
        if regs:
            lines.append("  int " + ", ".join(f"{r} = 0" for r in regs) + ";")
        lines.extend(body)
        for r in observed[k]:
            lines.append(f"  out_{k}_{r} = {r};")
        lines.append("  return 0;")
        lines.append("}")
    n = len(test.threads)
    fmt = " ".join([f"{k}:{r}=%d" for k, regs in enumerate(observed) for r in regs] +
                   [f"{x}=%d" for x in test.locs])
    vals = [f"out_{k}_{r}" for k, regs in enumerate(observed) for r in regs] + list(test.locs)
    lines += ["int main(void) {", f"  pthread_t th[{n}];"]
    lines += [f"  pthread_create(&th[{k}], 0, P{k}, 0);" for k in range(n)]
    lines += ["  __c11_atomic_store(&litmus_go, 1, __ATOMIC_RELAXED);"]
    lines += [f"  pthread_join(th[{k}], 0);" for k in range(n)]
    lines += [f'  printf("{fmt}\\n", {", ".join(vals)});', "  return 0;", "}"]
    return "\n".join(lines) + "\n"


def outcome_str(regs: tuple, mem: tuple, test: Test, observed: list[list[str]]) -> str:
    parts = []
    for k, rs in enumerate(observed):
        d = dict(regs[k])
        parts += [f"{k}:{r}={d[r]}" for r in rs]
    parts += [f"{x}={v}" for x, v in zip(test.locs, mem)]
    return " ".join(parts)


# ---------------------------------------------------------------------------------------------
# Translation of one test

def translate(path: str, roots: dict[str, str], lib: dict) -> tuple[dict, str | None]:
    key = c11._display(path, roots)
    stem = os.path.basename(path)[:-len(".litmus")]
    rec: dict = {"key": key, "stem": stem}
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            test = parse(f.read())
        execs, nstates = sc_outcomes(test)
        n = len(test.threads)
        # registers assigned on every run of their thread (over the SC executions)
        observed = []
        for k in range(n):
            sets = [set(dict(e[0][k])) for e in execs]
            common = set.intersection(*sets) if sets else set()
            observed.append([r for r in registers(test.threads[k]) if r in common])
        outcome = ("not", test.cond) if test.kind == "forall" else test.cond
        sc: dict[str, bool] = {}  # outcome -> reached by a race-free execution
        cond_hit = False
        for regs, mem, racy in execs:
            o = outcome_str(regs, mem, test, observed)
            sc[o] = sc.get(o, False) or not racy
            if c11._holds(outcome, [dict(r) for r in regs], dict(zip(test.locs, mem))):
                cond_hit = True
        src = to_c(test, key, observed)
        verdict = lib.get((key, "sc"), "-")
        rec.update(status="ok", kind=test.kind, cond=c11._cond_str(test.cond),
                   nthreads=n, locs=test.locs, states=nstates,
                   racy=any(e[2] for e in execs),
                   sc=sorted(sc), racy_only=sorted(o for o, free in sc.items() if not free),
                   sc_cond="A" if cond_hit else "F", lib_sc=verdict,
                   fences=any(node[0] == "call" and "fence" in node[1]
                              for th in test.threads for node in _walk(th.body)))
        return rec, src
    except Skip as s:
        rec.update(status="skip", reason=str(s))
    except RecursionError:
        rec.update(status="skip", reason="parsing: nesting too deep")
    return rec, None


def _lib_verdicts(suite: str, roots: dict[str, str]) -> dict:
    out = {}
    p = os.path.join(HERE, "results", f"lib-{suite}.tsv.gz")
    with gzip.open(p, "rt") as f:
        for line in f:
            parts = line.rstrip("\n").split("\t")
            if len(parts) == 4 and parts[0] == "@@":
                out[(parts[1], parts[2])] = parts[3]
    return out


def _compile(llvm: str, suite: str, stem: str) -> str | None:
    src = os.path.join("src", suite, stem + ".c")
    raw = os.path.join("ll", suite, stem + ".O0raw.ll")
    common = [TARGET, "-std=c11", "-nostdlibinc", "-S", "-emit-llvm", "-fno-discard-value-names"]
    cc = os.path.join(llvm, "clang")
    cmds = [[cc] + common + ["-O0", "-Xclang", "-disable-O0-optnone", src, "-o", raw],
            [os.path.join(llvm, "opt"), "-S", "-passes=mem2reg", raw, "-o",
             os.path.join("ll", suite, stem + ".O0.ll")],
            [cc] + common + ["-O2", src, "-o", os.path.join("ll", suite, stem + ".O2.ll")]]
    for c in cmds:
        p = subprocess.run(c, cwd=TDIR, capture_output=True, text=True)
        if p.returncode != 0:
            return f"{' '.join(c)}: {p.stderr.strip()[:500]}"
    os.remove(os.path.join(TDIR, raw))
    return None


def _read_manifest() -> list[dict]:
    path = os.path.join(TDIR, "manifest.jsonl")
    if not os.path.exists(path):
        return []
    with open(path) as f:
        return [json.loads(ln) for ln in f if ln.strip()]


def _write_manifest(recs: list[dict]) -> None:
    recs = sorted(recs, key=lambda r: (SUITES.index(r["suite"]), r["stem"]))
    tmp = os.path.join(TDIR, "manifest.jsonl.tmp")
    with open(tmp, "w") as f:
        for r in recs:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    os.replace(tmp, os.path.join(TDIR, "manifest.jsonl"))


def gen(a) -> int:
    roots = c11._roots(a.dat3m, a.diy, a.fvm)
    suites = a.suite or SUITES
    old = [r for r in _read_manifest() if r["suite"] not in suites]
    recs = []
    skips: Counter = Counter()
    for suite in suites:
        lib = _lib_verdicts(suite, roots)
        os.makedirs(os.path.join(TDIR, "src", suite), exist_ok=True)
        for path in suite_files(suite, a.dat3m, a.diy, roots[c11.TESTS_KEY]):
            rec, src = translate(path, roots, lib)
            rec["suite"] = suite
            if src is not None:
                cpath = os.path.join(TDIR, "src", suite, rec["stem"] + ".c")
                if not os.path.exists(cpath) or open(cpath).read() != src:
                    with open(cpath, "w") as f:
                        f.write(src)
            else:
                skips[rec["reason"]] += 1
            recs.append(rec)
    _write_manifest(old + recs)
    ok = [r for r in recs if r["status"] == "ok"]
    print(f"to_c.py: {len(recs)} tests, {len(ok)} translated, {len(recs) - len(ok)} skipped")
    for reason, k in skips.most_common():
        print(f"  skip {k:4d}  {reason}")
    nolib = [r for r in ok if r["lib_sc"] == "-"]
    mism = [r for r in ok if r["lib_sc"] != "-" and r["lib_sc"] != r["sc_cond"]]
    print(f"  SC enumeration against the library's sc verdict: "
          f"{len(ok) - len(mism) - len(nolib)} agree, {len(mism)} differ, "
          f"{len(nolib)} without a verdict (" +
          ", ".join(f"{r['stem']}: enumeration {r['sc_cond']}" for r in nolib) + ")")
    for r in mism:
        print(f"  DIFF {r['key']}: library {r['lib_sc']}, enumeration {r['sc_cond']}")
    print(f"  racy: {sum(r['racy'] for r in ok)}; with fences: {sum(r['fences'] for r in ok)}; "
          f"SC outcomes: {sum(len(r['sc']) for r in ok)}; "
          f"largest SC set: {max((len(r['sc']) for r in ok), default=0)}")
    return 1 if mism else 0


def compile_all(a) -> int:
    recs = _read_manifest()
    todo = [(r["suite"], r["stem"]) for r in recs
            if r["status"] == "ok" and (not a.suite or r["suite"] in a.suite)]
    for s in {s for s, _ in todo}:
        os.makedirs(os.path.join(TDIR, "ll", s), exist_ok=True)
    errs = []
    with ThreadPoolExecutor(a.j) as ex:
        for (s, st), err in zip(todo, ex.map(lambda p: _compile(a.llvm, *p), todo)):
            if err:
                errs.append((s, st, err))
    print(f"to_c.py compile: {len(todo)} programs, {len(errs)} rejected by clang")
    for s, st, err in errs:
        print(f"  CLANG {s}/{st}: {err}")
    return 1 if errs else 0


def show(a) -> int:
    rec, src = translate(a.test, c11._roots(None, None, a.fvm), {})
    print(json.dumps(rec, indent=1, ensure_ascii=False))
    if src:
        print(src)
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("gen")
    g.add_argument("--dat3m", required=True)
    g.add_argument("--diy", required=True)
    g.add_argument("--fvm", help="FVM's package directory (default: the fvm package Lake fetched)")
    g.add_argument("--suite", action="append", choices=SUITES)
    c = sub.add_parser("compile")
    c.add_argument("--suite", action="append", choices=SUITES)
    c.add_argument("--llvm", default="/opt/homebrew/opt/llvm/bin")
    c.add_argument("-j", type=int, default=4)
    s = sub.add_parser("show")
    s.add_argument("--fvm", help="FVM's package directory (default: the fvm package Lake fetched)")
    s.add_argument("test")
    a = ap.parse_args()
    return {"gen": gen, "compile": compile_all, "show": show}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
