#!/usr/bin/env python3
"""Metrics of one corpus stage run, each with one meaning (docs: fidelity, "Stored expectations and
run metrics").

    python3 -I scripts/corpus/report.py STAGE_DIR [--json] [--results NAME]

Reads STAGE_DIR/ll/build.jsonl (build.py) and STAGE_DIR/results/{oracle,ours,compare}.jsonl,
summary.json (compare.py --summary-json), watchdog.log and exe.txt (run.sh); --results NAME reads
STAGE_DIR/NAME instead (run.sh's RESULTS). Prints: modules built and
dropped by reason; llubi's outcomes; the comparison verdicts; compared pairs over judged runs;
files with a compared run; `unsupported` per cause on each side; resource deaths; every failing,
inconclusive and missing pair; and compare.py's status. --json prints the counts as one JSON
object instead (for a stored metrics line), with `compare_status`.
Exit status: compare.py's, recomputed from summary.json (1 on a failing result or a degenerate
run, scripts/difftest/compare.py `exit_status`); 1 if summary.json is missing (compare.py did
not finish).
"""

import argparse
import json
import os
import re
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

PKG = Path(__file__).resolve().parent.parent.parent
# `python3 -I` leaves scripts/difftest off sys.path; compare.py owns the verdict lists.
sys.path.insert(0, str(PKG / "scripts" / "difftest"))
sys.dont_write_bytecode = True
from compare import COMPARED, FAILING, degenerate, exit_status  # noqa: E402


def provenance(res: Path) -> dict:
    """Date, LLVM version and the llvm2lean-run that ran (pins a metrics line): the SHA-256 and path
    run.sh recorded in RES/exe.txt, and the hash Lake recorded next to that executable, if any.
    Without exe.txt (a run before run.sh recorded it), the package's own executable."""
    llvm = os.environ.get("LLVM", "/opt/homebrew/opt/llvm/bin")
    out = subprocess.run(
        [os.path.join(llvm, "clang"), "--version"], capture_output=True, text=True
    )
    rec = res / "exe.txt"
    sha, exe = None, PKG / ".lake" / "build" / "bin" / "llvm2lean-run"
    if rec.exists():
        sha, path = rec.read_text().strip().split(" ", 1)
        exe = Path(path)
    h = exe.with_name(exe.name + ".hash")
    return {
        "date": time.strftime("%Y-%m-%d"),
        "llvm": out.stdout.splitlines()[0] if out.stdout else None,
        "llvm2lean_run_hash": h.read_text().strip() if h.exists() else None,
        "llvm2lean_run_sha256": sha[:16] if sha else None,
        "llvm2lean_run": str(exe),
    }


def load(path: Path) -> list[dict]:
    if not path.exists():
        return []
    with open(path, encoding="utf-8") as fh:
        return [json.loads(line) for line in fh]


def cause(detail: str | None) -> str:
    """A cause key: addresses, numbers and quoted IR shortened so that like counts with like."""
    d = (detail or "(none)").strip()
    d = re.sub(r"0x[0-9a-fA-F]+", "0x…", d)
    d = re.sub(r"%[-\w.]+", "%…", d)
    d = re.sub(r"\d+", "N", d)
    if d.startswith("unrecognized instruction:"):
        m = re.search(r"@[-\w.$]+|\basm\b", d)
        d = "unrecognized instruction: " + (
            ("call " + m.group(0)) if m else d.split(":", 1)[1].split()[0]
        )
    return d[:110]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("stage", type=Path)
    ap.add_argument("--json", action="store_true")
    ap.add_argument(
        "--results",
        default="results",
        help="results folder under STAGE_DIR (run.sh RESULTS; default results)",
    )
    ap.add_argument(
        "--note",
        default=None,
        help="free text stored in the JSON line (e.g. the sample)",
    )
    opts = ap.parse_args(argv)
    st: Path = opts.stage
    build = load(st / "ll" / "build.jsonl")
    res = st / opts.results
    oracle = load(res / "oracle.jsonl")
    ours = load(res / "ours.jsonl")
    comp = load(res / "compare.jsonl")
    summary_path = res / "summary.json"
    summary = (
        json.loads(summary_path.read_text(encoding="utf-8"))
        if summary_path.exists()
        else None
    )
    wd = res / "watchdog.log"
    kills = wd.read_text().splitlines() if wd.exists() else []

    m: dict = {"stage": str(st)}
    if opts.results != "results":
        m["results"] = opts.results
    m.update(provenance(res))
    m["note"] = opts.note
    m["programs"] = len({b["name"] for b in build})
    m["modules_built"] = len(build)
    m["modules_kept"] = sum(b["status"] == "kept" for b in build)
    m["dropped"] = dict(
        Counter(b["reason"] for b in build if b["status"] != "kept").most_common()
    )
    decl: Counter = Counter()
    for b in build:
        if b["reason"] == "declare":
            decl.update(b["detail"].split(": ", 1)[1].split())
    m["dropped_declares"] = dict(decl.most_common(20))
    comp_err = Counter(cause(b["detail"]) for b in build if b["reason"] == "compile")
    m["compile_errors"] = dict(comp_err.most_common(12))

    det = [r for r in oracle if r["mode"] == "det"]
    ov: Counter = Counter()
    for r in det:
        if r["verdict"] == "ret":
            v = r["value"]
            ov[
                "ret "
                + (
                    "0"
                    if v == 0
                    else "abort"
                    if v == "abort"
                    else "poison"
                    if v == "poison"
                    else "other"
                )
            ] += 1
        else:
            ov[r["verdict"]] += 1
    m["oracle_det"] = dict(ov.most_common())
    m["oracle_ub"] = dict(
        Counter(
            cause(r["ub_message"]) for r in det if r["verdict"] == "ub"
        ).most_common(15)
    )
    m["oracle_unsupported"] = dict(
        Counter(
            cause(r["detail"]) for r in det if r["verdict"] in ("unsupported", "crash")
        ).most_common(15)
    )
    m["oracle_timeout"] = dict(
        Counter(r["limit"] for r in det if r["verdict"] == "timeout").most_common()
    )

    vc = Counter(c["verdict"] for c in comp)
    m["compare"] = dict(vc.most_common())
    judged = len(comp) - vc["seed-dup"]
    compared = sum(vc[v] for v in COMPARED)
    m["compared_pairs"] = compared
    m["judged_runs"] = judged
    m["compared_over_judged"] = round(compared / judged, 3) if judged else None
    m["files_with_compared_run"] = len(
        {c["file"] for c in comp if c["verdict"] in COMPARED}
    )
    m["ours_verdicts"] = dict(Counter(r["verdict"] for r in ours).most_common())
    ours_by = {r["file"]: r for r in ours}
    skip_ours = Counter()
    for c in comp:
        if c["verdict"] == "skip-ours":
            r = next((o for f, o in ours_by.items() if f.endswith(c["file"])), None)
            skip_ours[cause(r["detail"] if r else None)] += 1
    m["unsupported_ours"] = dict(skip_ours.most_common(25))
    m["ours_timeouts"] = dict(
        Counter(
            cause(r["detail"]) for r in ours if r["verdict"] == "timeout"
        ).most_common(5)
    )
    m["ours_crashes"] = dict(
        Counter(
            cause(r["detail"]) for r in ours if r["verdict"] == "crash"
        ).most_common(5)
    )
    m["watchdog_kills"] = len(kills)
    # UB kind pairs (informational): llubi's message against ours, for the
    # pairs where both report UB. A mismatch in kind is not a verdict, but worth a look.
    orc_det = {r["file"]: r for r in det}
    kinds: Counter = Counter()
    for f, o in ours_by.items():
        r = orc_det.get(f)
        if r and r["verdict"] == "ub" and o["verdict"] == "ub":
            kinds[(cause(r["ub_message"])[:60], cause(o["ub_message"])[:60])] += 1
    m["ub_kind_pairs"] = {"%s => %s" % k: c for k, c in kinds.most_common(20)}
    problems = [
        c for c in comp if c["verdict"] in (*FAILING, "inconclusive", "missing-ours")
    ]
    if summary is None:
        status, why = 1, ["no summary.json: compare.py did not finish"]
    else:
        status, why = exit_status(summary), degenerate(summary)
        if summary["failing"]:
            why = [f"{summary['failing']} failing results", *why]
    m["compare_status"] = status
    m["compare_failing"] = why

    if opts.json:
        print(json.dumps(m, ensure_ascii=False))
        return status
    out = []
    out.append("== %s" % st)
    out.append(
        "build: %d programs, %d modules, %d kept; dropped %s"
        % (m["programs"], m["modules_built"], m["modules_kept"], m["dropped"])
    )
    if decl:
        out.append(
            "  unsupported declares: "
            + ", ".join("%s %d" % kv for kv in decl.most_common(20))
        )
    if comp_err:
        out.append(
            "  compile errors: "
            + "; ".join("%s (%d)" % kv for kv in comp_err.most_common(8))
        )
    out.append("llubi det: %s" % m["oracle_det"])
    for k in ("oracle_ub", "oracle_unsupported", "oracle_timeout"):
        if m[k]:
            out.append("  %s:" % k)
            out += ["    %4d  %s" % (c, d) for d, c in m[k].items()]
    out.append("compare: %s" % m["compare"])
    out.append(
        "compared pairs %d / judged %d = %s; files with a compared run: %d"
        % (compared, judged, m["compared_over_judged"], m["files_with_compared_run"])
    )
    out.append("ours: %s" % m["ours_verdicts"])
    if skip_ours:
        out.append("  unsupported (ours, skip-ours pairs):")
        out += ["    %4d  %s" % (c, d) for d, c in skip_ours.most_common(25)]
    for k in ("ours_timeouts", "ours_crashes"):
        if m[k]:
            out.append("  %s: %s" % (k, m[k]))
    if kinds:
        out.append("UB kinds, both sides UB (llubi => ours):")
        out += ["    %4d  %s => %s" % (c, a, b) for (a, b), c in kinds.most_common(20)]
    out.append("watchdog kills: %d" % len(kills))
    out += ["  " + k for k in kills]
    if problems:
        out.append("problems:")
        out += [
            "  %-12s %s: %s" % (c["verdict"], c["file"], c["reason"]) for c in problems
        ]
    out.append(
        "compare: "
        + ("ok" if status == 0 else "FAILED (%s)" % "; ".join(why) or "FAILED")
    )
    print("\n".join(out))
    return status


if __name__ == "__main__":
    sys.exit(main())
