#!/usr/bin/env python3
"""Stored expectations of the differential test (docs: fidelity, "Stored expectations and run
metrics").

Usage:
    python3 -I expect.py build ORACLE.jsonl OURS.jsonl RESULTS.jsonl [-o OUT.tsv]
                               [--llubi PATH | --llubi-version TEXT] [--date YYYY-MM-DD]
    python3 -I expect.py diff EXPECTED.tsv ACTUAL.tsv [--allow-removed] [--allow-lost]
                              [--allow-changed]
    python3 -I expect.py --self-test

`build` writes one tab-separated line per judged (file, mode) of compare.py's results
(`compare.py --jsonl RESULTS.jsonl`; `seed-dup` rows are left out, the det line covers them),
sorted: file, mode, llubi's outcome, ours, the comparison verdict, the allowlist rule. Outcomes
are short: `ret V`, `ret V out=HASH` (8 hex digits of the SHA-256 of stdout), `ub MESSAGE`
(addresses masked as 0x_), `timeout LIMIT`, `unsupported CAUSE`, `cut CAUSE` and
`launch-failure CAUSE` (ours), `crash`, `resource LIMIT`. The header records `llubi --version` (`--llubi-version TEXT` gives it instead of
running llubi: the gate passes the recorded results' version, `records.py version`) and the date.
Default output: corpus/expectations/expectations.tsv.

`diff` prints, per (file, mode): NEW FAIL (a failing verdict that the expectations do not
have), LOST (the entry was compared, agree or allowlisted, and is no longer compared: skip-ours,
skip-oracle, inconclusive, resource, ...), newly passing (now agree or allowlisted; an
allowlisted entry that now agrees must leave the allowlist), changed (any other column changed),
added and removed. Exit status 1 if there is a NEW FAIL, any failing verdict (bug, critical,
seed-critical, seed-unmatched, ours-crash, rejected-valid) in ACTUAL, a LOST entry (coverage
lost: a parser regression, a new `unsupported`, a slowdown into timeouts), a removed entry (a
run that lost results) or a CHANGED entry, else 0. An entry is CHANGED when it is newly passing
or changed and our own outcome changed, also where the verdict still passes (a check that llubi
does not make, removed), or when an allowlisted entry now agrees. Our `timeout` (our fuel, heap
budget or stack budget, under the gate's fixed `--fuel` and `--max-mem`) is an outcome of the
semantics, so a move into or out of it, or from one budget to another, is CHANGED. A move from or
to our `resource` (a kill that depends on the machine: the wall clock, the resident memory) is
not CHANGED, and neither is a change of llubi's outcome alone, except that an allowlisted entry
that now agrees is CHANGED even when only llubi's outcome moved; both are still printed.
`--allow-removed` accepts removed entries, for a deliberate corpus shrink; `--allow-lost` accepts
LOST entries, for a deliberate loss of coverage; `--allow-changed` accepts CHANGED entries, for
an intended change of our results.
Python 3 stdlib only.
"""

import argparse
import datetime
import hashlib
import json
import re
import subprocess
import sys
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

# `python3 -I` leaves the script's directory off sys.path; compare.py and oracle.py sit next to
# this file.
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.dont_write_bytecode = True  # no __pycache__ in the source tree
from compare import FAILING, file_key, load, mode_order, unsupported_cause  # noqa: E402
from oracle import find_llubi  # noqa: E402

COLUMNS = ("file", "mode", "llubi", "ours", "verdict", "rule")
PASSING = ("agree", "allowlisted")
# Our outcomes that the machine ended (`short`: `resource`, the wall clock or the resident memory
# that `runner.py` kills on): how far a run gets before such a kill depends on the machine, not on
# what the program means, so the strict check of `diff` (CHANGED) leaves a move from or to one out;
# a compared entry that turns into one is still LOST. Our `timeout` (the fuel, the heap or stack
# budget, under the gate's fixed `--fuel` and `--max-mem`) is deterministic, an outcome like any
# other, and is not here.
CAPPED = ("resource",)
DEFAULT_OUT = (
    Path(__file__).resolve().parents[2] / "corpus/expectations/expectations.tsv"
)
RE_ADDR = re.compile(r"0x[0-9A-Fa-f]+")


@dataclass(frozen=True)
class Entry:
    file: str
    mode: str
    llubi: str
    ours: str
    verdict: str
    rule: str

    @property
    def key(self) -> tuple[str, str]:
        return (self.file, self.mode)

    def line(self) -> str:
        return "\t".join(getattr(self, c) for c in COLUMNS)


def clean(text: str) -> str:
    """One TSV field: no tabs or newlines, addresses masked."""
    return RE_ADDR.sub("0x_", re.sub(r"\s+", " ", text).strip())


def short(rec: dict | None, side: str) -> str:
    """A short, stable form of one record's outcome."""
    if rec is None:
        return "-"
    v = rec["verdict"]
    if v == "ret":
        out = ""
        if rec["stdout"]:
            digest = hashlib.sha256(rec["stdout"].encode("utf-8")).hexdigest()[:8]
            out = f" out={digest}"
        return f"ret {rec['value']}{out}"
    if v == "ub":
        return clean(f"ub {rec['ub_message']}")
    # Our `cut` (`Outcome.cut`: the run breaks a named assumption about the environment, so it is
    # not one of the program's runs) and `launch-failure` (a launch whose threads never ran) are
    # judged `skip-ours`, as our `unsupported` is, so they take the same short form: the verdict
    # and its reason (the assumption's label and what broke it; why the launch failed).
    if v in ("unsupported", "cut", "launch-failure"):
        return clean(f"{v} {unsupported_cause(rec.get('detail'), side)}")
    if v in ("timeout", "resource"):
        limit = rec.get("limit")
        if limit is None:  # our interpreter's fuel timeout carries only a detail
            limit = re.sub(r"\d+", "N", rec.get("detail") or "")
        return clean(f"{v} {limit}")
    assert v == "crash", f"unknown verdict {v!r} in {rec['file']}"
    return "crash"


def build(orc_path: str, ours_path: str, results_path: str) -> list[Entry]:
    orc_by = {(file_key(r["file"]), r["mode"]): r for r in load(orc_path, "oracle")}
    ours_by = {(file_key(r["file"]), r["mode"]): r for r in load(ours_path, "ours")}
    entries = []
    with open(results_path, encoding="utf-8") as fh:
        for line in fh:
            res = json.loads(line)
            if res["verdict"] == "seed-dup":
                continue
            key = (res["file"], res["mode"])
            ours = ours_by.get(key) or ours_by.get((res["file"], "det"))
            entries.append(
                Entry(
                    file=res["file"],
                    mode=res["mode"],
                    llubi=short(orc_by.get(key), "oracle"),
                    # An `ours-crash` row may name an entry of an `outcomes` list.
                    ours="crash"
                    if res["verdict"] == "ours-crash"
                    else short(ours, "ours"),
                    verdict=res["verdict"],
                    rule=res["rule"] or "-",
                )
            )
    keys = [e.key for e in entries]
    assert len(keys) == len(set(keys)), "duplicate (file, mode) in the results"
    return sorted(entries, key=lambda e: (e.file, mode_order(e.mode)))


def llubi_version(path: str | None) -> str:
    p = subprocess.run(
        [find_llubi(path), "--version"], capture_output=True, text=True, check=True
    )
    return "; ".join(s.strip() for s in p.stdout.splitlines() if s.strip())


def render(entries: Iterable[Entry], version: str, date: str) -> str:
    head = [
        "# Differential-test expectations: scripts/difftest/expect.py.",
        f"# llubi: {version}",
        f"# date: {date}",
        "# " + "\t".join(COLUMNS),
    ]
    return "\n".join(head + [e.line() for e in entries]) + "\n"


def parse(text: str, name: str) -> tuple[dict[str, str], dict[tuple[str, str], Entry]]:
    """The header fields and the entries of an expectations file."""
    header: dict[str, str] = {}
    entries: dict[tuple[str, str], Entry] = {}
    for n, line in enumerate(text.splitlines(), 1):
        if line.startswith("#"):
            k, sep, v = line[1:].partition(":")
            if sep:
                header[k.strip()] = v.strip()
            continue
        fields = line.split("\t")
        assert len(fields) == len(COLUMNS), (
            f"{name}:{n}: {len(fields)} fields, expected {len(COLUMNS)}"
        )
        e = Entry(*fields)
        assert e.key not in entries, f"{name}:{n}: duplicate entry {e.key}"
        entries[e.key] = e
    return header, entries


@dataclass(frozen=True)
class Report:
    lines: list[str]
    new_fail: int
    failing: int
    removed: int  # removed entries that count as a failure (0 under --allow-removed)
    lost: int = 0  # LOST entries that count as a failure (0 under --allow-lost)
    changed: int = 0  # CHANGED entries that count as a failure (0 under --allow-changed)

    @property
    def status(self) -> int:
        return (
            1
            if self.new_fail or self.failing or self.removed or self.lost or self.changed
            else 0
        )


def ours_changed(o: Entry, n: Entry) -> bool:
    """Whether our own result moved between two entries of one (file, mode): our outcome
    changed, unless the machine killed our run on either side (`CAPPED`: a `resource` death,
    which depends on the machine, not on what the program means; our own `timeout` counts), or
    an allowlisted entry now agrees, whose rule must then leave the allowlist, even when only
    llubi's outcome moved."""
    capped = any(e.ours.split(" ", 1)[0] in CAPPED for e in (o, n))
    return (o.ours != n.ours and not capped) or (
        o.verdict == "allowlisted" and n.verdict == "agree"
    )


def diff(
    old_text: str,
    new_text: str,
    allow_removed: bool = False,
    allow_lost: bool = False,
    allow_changed: bool = False,
) -> Report:
    """Compare stored expectations with a new run. A removed entry fails unless
    `allow_removed` (a deliberate corpus shrink): otherwise a run that lost its results, or
    produced none, would pass. A LOST entry (compared before, not compared now) fails unless
    `allow_lost`: otherwise a run in which one pair still agrees would pass after a parser
    regression turned every other pair into `skip-ours`. A CHANGED entry (`ours_changed`, among
    the newly passing and changed ones) fails unless `allow_changed`: otherwise a change that
    removes a check llubi does not make, or that llubi's outcome accepts either way, would pass
    with every verdict still passing."""
    old_head, old = parse(old_text, "expected")
    new_head, new = parse(new_text, "actual")
    groups: dict[str, list[str]] = {
        "NEW FAIL": [],
        "LOST": [],
        "newly passing": [],
        "changed": [],
        "added": [],
        "removed": [],
    }
    changed: list[str] = []  # the CHANGED entries, a subset of newly passing and changed

    def show(e: Entry) -> str:
        rule = "" if e.rule == "-" else f" #{e.rule}"
        return f"{e.verdict}{rule} [llubi: {e.llubi} | ours: {e.ours}]"

    for key in sorted(old.keys() | new.keys(), key=lambda k: (k[0], mode_order(k[1]))):
        o, n = old.get(key), new.get(key)
        where = f"{key[0]} {key[1]}"
        if n is None:
            assert o is not None
            groups["removed"].append(f"{where}: {show(o)}")
        elif n.verdict in FAILING and (o is None or o.verdict != n.verdict):
            was = "absent" if o is None else show(o)
            groups["NEW FAIL"].append(f"{where}: {show(n)} (was {was})")
        elif o is None:
            groups["added"].append(f"{where}: {show(n)}")
        elif o.verdict in PASSING and n.verdict not in PASSING:
            groups["LOST"].append(f"{where}: {show(o)} -> {show(n)}")
        elif n.verdict in PASSING and (o.verdict not in PASSING or o.rule != n.rule):
            note = ""
            if o.verdict == "allowlisted" and n.verdict == "agree":
                note = f"; allowlist rule #{o.rule} no longer needed here"
            groups["newly passing"].append(f"{where}: {show(o)} -> {show(n)}{note}")
            if ours_changed(o, n):
                changed.append(where)
        elif o != n:
            groups["changed"].append(f"{where}: {show(o)} -> {show(n)}")
            if ours_changed(o, n):
                changed.append(where)

    lines = []
    if old_head.get("llubi") != new_head.get("llubi"):
        lines.append(
            f"note: llubi changed: {old_head.get('llubi')} -> {new_head.get('llubi')}"
        )
    for name, items in groups.items():
        lines += [f"{name:<13} {item}" for item in items]
    failing = sum(e.verdict in FAILING for e in new.values())
    removed = len(groups["removed"])
    lost = len(groups["LOST"])
    lines += [f"{'CHANGED':<13} {where}" for where in changed]
    lines.append(
        "== expectations: "
        + ", ".join(f"{len(items)} {name}" for name, items in groups.items())
        + f"; {len(changed)} CHANGED; {failing} failing entries in actual =="
    )
    if removed and not allow_removed:
        lines.append(
            f"FAILED: {removed} expected entries are missing from actual; pass "
            "--allow-removed if the corpus shrank on purpose"
        )
    if lost and not allow_lost:
        lines.append(
            f"FAILED: {lost} entries were compared (agree, allowlisted) and are no longer "
            "compared; pass --allow-lost if the coverage loss is deliberate"
        )
    if changed and not allow_changed:
        lines.append(
            f"FAILED: {len(changed)} entries changed our outcome, or are allowlisted and now "
            "agree; pass --allow-changed if the changes are intended"
        )
    return Report(
        lines,
        len(groups["NEW FAIL"]),
        failing,
        0 if allow_removed else removed,
        0 if allow_lost else lost,
        0 if allow_changed else len(changed),
    )


def self_test() -> int:
    head = "# llubi: test\n# date: 2026-01-01\n"
    old = head + "\n".join(
        [
            "a.ll\tdet\tret 0\tret 0\tagree\t-",
            "b.ll\tdet\tret 0\tub br on poison\tallowlisted\t1",
            "c.ll\tdet\tret 1\tret 2\tbug\t-",
            "d.ll\tdet\tub X\tub Y\tagree\t-",
            "e.ll\tdet\tret 0\tret 0\tagree\t-",
            "f.ll\tseed:0\tret 4\tret 0\tinconclusive\t-",
        ]
    )
    new = head + "\n".join(
        [
            "a.ll\tdet\tret 0\tret 1\tbug\t-",
            "b.ll\tdet\tret 0\tret 0\tagree\t-",
            "c.ll\tdet\tret 1\tret 2\tbug\t-",
            "d.ll\tdet\tub X\tub Z\tagree\t-",
            "f.ll\tseed:0\tret 4\tret 0\tseed-unmatched\t-",
            "g.ll\tdet\tret 0\tret 0\tagree\t-",
        ]
    )
    rep = diff(old, new)
    expected = {
        "NEW FAIL": 2,  # a.ll, f.ll
        "newly passing": 1,  # b.ll
        "changed": 1,  # d.ll
        "added": 1,  # g.ll
        "removed": 1,  # e.ll
    }
    errors = []
    for name, n in expected.items():
        got = sum(line.startswith(name + " ") for line in rep.lines)
        if got != n:
            errors.append(f"{name}: {got} lines, expected {n}")
    if (rep.new_fail, rep.failing, rep.status) != (2, 3, 1):  # a, c, f.ll fail
        errors.append(
            f"new_fail/failing/status {rep.new_fail}/{rep.failing}/{rep.status}"
        )
    if diff(old, old).status != 1:  # c.ll is a bug: failing even when expected
        errors.append("an expected bug must still fail")
    if not any("no longer needed" in line for line in rep.lines):
        errors.append("allowlisted -> agree not reported")
    clean_old = head + "a.ll\tdet\tret 0\tret 0\tagree\t-"
    if diff(clean_old, clean_old).status != 0:
        errors.append("an unchanged clean file must pass")
    # A run that lost results (a removed entry, or no entry at all) must fail unless the
    # shrink is declared with --allow-removed.
    shrunk = (
        head + "a.ll\tdet\tret 0\tret 0\tagree\t-\ne.ll\tdet\tret 0\tret 0\tagree\t-"
    )
    for name, actual, allow, want in (
        ("one entry removed", clean_old, False, 1),
        ("one entry removed, --allow-removed", clean_old, True, 0),
        ("every entry removed", head, False, 1),
    ):
        got = diff(shrunk, actual, allow_removed=allow).status
        if got != want:
            errors.append(f"{name}: status {got}, expected {want}")
    # An entry that was compared and no longer is (LOST) must fail unless declared with
    # --allow-lost; one still-agreeing pair must not carry the run.
    compared = head + "\n".join(
        [
            "a.ll\tdet\tret 0\tret 0\tagree\t-",
            "b.ll\tdet\tret 0\tub br on poison\tallowlisted\t1",
            "c.ll\tdet\tret 0\tret 0\tagree\t-",
            "d.ll\tdet\ttimeout max-steps\tret 0\tskip-oracle\t-",
        ]
    )
    for name, row, allow, want, want_lost in (
        (
            "agree -> skip-ours",
            "c.ll\tdet\tret 0\tunsupported parse\tskip-ours\t-",
            False,
            1,
            1,
        ),
        ("allowlisted -> inconclusive", None, False, 1, 1),
        (
            "agree -> skip-ours, --allow-lost",
            "c.ll\tdet\tret 0\tunsupported parse\tskip-ours\t-",
            True,
            0,
            1,
        ),
        (
            "agree -> resource",
            "c.ll\tdet\tret 0\tresource heap\tresource\t-",
            False,
            1,
            1,
        ),
        (
            "skip-oracle -> skip-ours (never compared; CHANGED, our outcome moved)",
            "d.ll\tdet\ttimeout max-steps\tunsupported parse\tskip-ours\t-",
            False,
            1,
            0,
        ),
    ):
        lines = compared.splitlines()
        if row is None:  # b.ll allowlisted -> inconclusive
            lines = [
                "b.ll\tdet\ttimeout N\tub br on poison\tinconclusive\t-"
                if ln.startswith("b.ll")
                else ln
                for ln in lines
            ]
        else:
            lines = [
                row if ln.startswith(row.split("\t")[0] + "\t") else ln for ln in lines
            ]
        rep2 = diff(compared, "\n".join(lines) + "\n", allow_lost=allow)
        got_lost = sum(line.startswith("LOST ") for line in rep2.lines)
        if (rep2.status, got_lost) != (want, want_lost):
            errors.append(
                f"{name}: status {rep2.status}, {got_lost} LOST lines; expected "
                f"{want}, {want_lost}"
            )
    # The strict check: any change of our own outcome fails (CHANGED) unless --allow-changed,
    # also under a verdict that still passes, and so does an allowlisted entry that now agrees;
    # a machine kill of ours (resource) on either side, and llubi's outcome alone, do not count,
    # but our own timeout does, and an allowlisted entry that now agrees counts even when only
    # llubi's outcome moved. Each case: the stored row it replaces in `compared` (None: kept), the actual
    # row, the status without and with --allow-changed, and the number of CHANGED lines.
    def replace(text: str, row: str | None) -> str:
        if row is None:
            return text
        key = row.split("\t")[0] + "\t"
        return "\n".join(row if ln.startswith(key) else ln for ln in text.splitlines())

    for name, stored, actual, want, want_allowed, want_changed in (
        ("unchanged", None, None, 0, 0, 0),
        (
            "agree -> agree, our outcome changed",
            "a.ll\tdet\tub X\tub X\tagree\t-",
            "a.ll\tdet\tub X\tub Y\tagree\t-",
            1,
            0,
            1,
        ),
        (
            "allowlisted -> agree, our outcome the same",
            None,
            "b.ll\tdet\tub br on poison\tub br on poison\tagree\t-",
            1,
            0,
            1,
        ),
        (
            "allowlisted -> allowlisted, our outcome changed",
            None,
            "b.ll\tdet\tret 0\tub load of poison\tallowlisted\t1",
            1,
            0,
            1,
        ),
        (
            "bug -> agree, our outcome changed",
            "c.ll\tdet\tret 1\tret 0\tbug\t-",
            "c.ll\tdet\tret 1\tret 1\tagree\t-",
            1,
            0,
            1,
        ),
        (
            "llubi's outcome alone changed",
            "a.ll\tdet\tub X\tub Y\tagree\t-",
            "a.ll\tdet\tub Z\tub Y\tagree\t-",
            0,
            0,
            0,
        ),
        (
            "skip-oracle, our return now a timeout",
            None,
            "d.ll\tdet\ttimeout max-steps\ttimeout fuel (N steps) exhausted\tinconclusive\t-",
            1,
            0,
            1,
        ),
        (
            "inconclusive, our fuel timeout now UB",
            "d.ll\tdet\ttimeout max-steps\ttimeout fuel (N steps) exhausted\tinconclusive\t-",
            "d.ll\tdet\ttimeout max-steps\tub br on poison\tskip-oracle\t-",
            1,
            0,
            1,
        ),
        (
            "inconclusive, our out-of-memory timeout now a stack budget",
            "d.ll\tdet\ttimeout max-steps\ttimeout out of memory\tinconclusive\t-",
            "d.ll\tdet\ttimeout max-steps\ttimeout stack budget exceeded\tinconclusive\t-",
            1,
            0,
            1,
        ),
        (
            "skip-oracle, our return now a resource death",
            None,
            "d.ll\tdet\ttimeout max-steps\tresource wall-clock\tresource\t-",
            0,
            0,
            0,
        ),
    ):
        old_text = replace(compared, stored)
        new_text = replace(old_text, actual)
        rep3 = diff(old_text, new_text)
        got = (
            rep3.status,
            diff(old_text, new_text, allow_changed=True).status,
            sum(line.startswith("CHANGED ") for line in rep3.lines),
        )
        if got != (want, want_allowed, want_changed):
            errors.append(
                f"strict, {name}: status {got[0]}, {got[1]} with --allow-changed, {got[2]} "
                f"CHANGED lines; expected {want}, {want_allowed}, {want_changed}"
            )
    # Our `cut` record (`Outcome.cut`) keeps its reason, as our `unsupported` does.
    why = "callbacks-within-attributes: a callback frees the object of a nofreeobj argument"
    try:
        got_cut = short({"file": "x.ll", "verdict": "cut", "detail": why}, "ours")
    except AssertionError as e:
        got_cut = f"refused: {e}"
    if got_cut != f"cut {why}":
        errors.append(f"short form of a cut record: {got_cut!r}")
    why = "launch failure: 2048 threads in a group, past the kernel's maxntid 1024"
    try:
        got_lf = short({"file": "k.ll", "verdict": "launch-failure", "detail": why}, "ours")
    except AssertionError as e:
        got_lf = f"refused: {e}"
    if got_lf != f"launch-failure {why}":
        errors.append(f"short form of a launch-failure record: {got_lf!r}")
    for e in errors:
        print("FAIL", e)
    print(f"expect self-test: {'FAILED' if errors else 'ok'} ({len(errors)} errors)")
    return 1 if errors else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Build or diff the stored expectations.")
    ap.add_argument("--self-test", action="store_true")
    sub = ap.add_subparsers(dest="cmd")
    b = sub.add_parser("build", help="write the expectations of one run")
    b.add_argument("oracle")
    b.add_argument("ours")
    b.add_argument("results", help="compare.py --jsonl output")
    b.add_argument("-o", "--out", default=str(DEFAULT_OUT))
    b.add_argument("--llubi", default=None)
    b.add_argument(
        "--llubi-version",
        default=None,
        help="llubi's version line, instead of running `llubi --version`",
    )
    b.add_argument("--date", default=datetime.date.today().isoformat())
    d = sub.add_parser("diff", help="compare stored expectations with a new run")
    d.add_argument("expected")
    d.add_argument("actual")
    d.add_argument(
        "--allow-removed",
        action="store_true",
        help="do not fail on removed entries (a deliberate corpus shrink)",
    )
    d.add_argument(
        "--allow-lost",
        action="store_true",
        help="do not fail on LOST entries (compared before, not compared now)",
    )
    d.add_argument(
        "--allow-changed",
        action="store_true",
        help="do not fail on CHANGED entries (our outcome changed, or allowlisted now agrees)",
    )
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    if opts.cmd == "build":
        entries = build(opts.oracle, opts.ours, opts.results)
        out = Path(opts.out)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(
            render(entries, opts.llubi_version or llubi_version(opts.llubi), opts.date),
            encoding="utf-8",
        )
        print(f"wrote {len(entries)} expectations to {out}", file=sys.stderr)
        return 0
    if opts.cmd == "diff":
        rep = diff(
            Path(opts.expected).read_text(encoding="utf-8"),
            Path(opts.actual).read_text(encoding="utf-8"),
            allow_removed=opts.allow_removed,
            allow_lost=opts.allow_lost,
            allow_changed=opts.allow_changed,
        )
        print("\n".join(rep.lines))
        return rep.status
    ap.error("expected build, diff or --self-test")
    return 2


if __name__ == "__main__":
    sys.exit(main())
