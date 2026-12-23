#!/usr/bin/env python3
"""Check recorded sv-benchmarks verdicts against `svcomp-check` without searching.

Reads `validation/verdicts.tsv`, runs `.lake/build/bin/svcomp-check` once per row using the
recorded oracle (`seed=<n>` or `env=<n,...>`) and fuel, and verifies that:
  1. Every `.ll` file under `validation/ll/` is listed in `verdicts.tsv` and vice versa.
  2. Every task is accepted by `SvComp.admitModule` (`admitted == true`).
  3. The returned `(status, subproperty)` matches the recorded row exactly.
  4. Every `expected=false` row reports a refutation (`violation` for safety properties, or
     `bad-outcome`/`lasso` for `termination`), and no `expected=true` row does.

With `--compile <sv-benchmarks-dir>`, recompiles `validation/ll/*.ll` from a checkout of
`sosy-lab/sv-benchmarks` at the pinned commit before checking.
"""

from __future__ import annotations

import argparse
import csv
import json
import subprocess
import sys
from pathlib import Path

SV_BENCHMARKS_REV = "386399a15f904ff08c4a2d61abb06f8440838dfa"
PKG_DIR = Path(__file__).resolve().parent.parent
VALIDATION_DIR = PKG_DIR / "validation"
LL_DIR = VALIDATION_DIR / "ll"
VERDICTS_TSV = VALIDATION_DIR / "verdicts.tsv"
CHECKER = PKG_DIR / ".lake" / "build" / "bin" / "svcomp-check"


def load_rows() -> list[dict[str, str]]:
    with VERDICTS_TSV.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def compile_ll(svb: Path, rows: list[dict[str, str]]) -> None:
    rev = subprocess.check_output(
        ["git", "-C", str(svb), "rev-parse", "HEAD"], text=True
    ).strip()
    if rev != SV_BENCHMARKS_REV:
        raise SystemExit(
            f"sv-benchmarks HEAD is {rev}, expected pinned commit {SV_BENCHMARKS_REV}"
        )
    LL_DIR.mkdir(parents=True, exist_ok=True)
    seen: set[str] = set()
    for row in rows:
        ll_name = row["ll"]
        if ll_name in seen:
            continue
        seen.add(ll_name)
        src = row["source"]
        out = LL_DIR / ll_name
        subprocess.run(
            [
                "clang",
                "--target=x86_64-unknown-linux-gnu",
                "-S",
                "-emit-llvm",
                "-O0",
                "-fno-finite-loops",
                "-g0",
                src,
                "-o",
                str(out),
            ],
            cwd=svb,
            check=True,
        )


def oracle_args(spec: str) -> list[str]:
    if spec.startswith("seed="):
        return ["--seed", spec[len("seed=") :]]
    if spec.startswith("env="):
        return ["--env", spec[len("env=") :]]
    raise ValueError(f"invalid oracle spec {spec!r} (expected seed=<n> or env=<n,...>)")


def is_refutation(prop: str, status: str) -> bool:
    if prop == "termination":
        return status in ("bad-outcome", "lasso")
    return status == "violation"


def check(rows: list[dict[str, str]]) -> int:
    if not CHECKER.is_file():
        print(
            f"svcomp-verdicts: missing {CHECKER}; run `lake build svcomp-check` first",
            file=sys.stderr,
        )
        return 1

    listed = {r["ll"] for r in rows}
    on_disk = {p.name for p in LL_DIR.glob("*.ll")}
    errors: list[str] = []
    for extra in sorted(on_disk - listed):
        errors.append(f"unlisted IR file validation/ll/{extra}")
    for missing in sorted(listed - on_disk):
        errors.append(f"missing IR file validation/ll/{missing}")

    for row in rows:
        task = row["task"]
        prop = row["property"]
        expected = row["expected"]
        ll_path = LL_DIR / row["ll"]
        if not ll_path.is_file():
            continue
        cmd = [
            str(CHECKER),
            "--property",
            prop,
            "--fuel",
            row["fuel"],
            *oracle_args(row["oracle"]),
            str(ll_path),
        ]
        res = subprocess.run(cmd, capture_output=True, text=True)
        if res.returncode != 0:
            errors.append(f"{task} ({prop}): checker exited {res.returncode}: {res.stdout.strip()}")
            continue
        try:
            got = json.loads(res.stdout)
        except json.JSONDecodeError as e:
            errors.append(f"{task} ({prop}): invalid JSON ({e}): {res.stdout.strip()}")
            continue
        if not got.get("admitted"):
            errors.append(f"{task} ({prop}): not admitted ({got.get('reason', '')})")
            continue
        got_status = got.get("status", "")
        got_sub = got.get("subproperty", "")
        if got_status != row["status"] or got_sub != row["subproperty"]:
            errors.append(
                f"{task} ({prop}): got ({got_status!r}, {got_sub!r}), "
                f"recorded ({row['status']!r}, {row['subproperty']!r})"
            )
            continue
        refuted = is_refutation(prop, got_status)
        if expected == "false" and not refuted:
            errors.append(f"{task} ({prop}): expected=false but status={got_status!r}")
        elif expected == "true" and refuted:
            errors.append(f"{task} ({prop}): expected=true but status={got_status!r}")
        elif expected not in ("true", "false"):
            errors.append(f"{task} ({prop}): invalid expected verdict {expected!r}")

    if errors:
        for err in errors:
            print(f"svcomp-verdicts: FAIL: {err}", file=sys.stderr)
        return 1
    print(
        f"svcomp-verdicts: ok ({len(rows)} (task, property) pairs checked at sv-benchmarks "
        f"{SV_BENCHMARKS_REV[:11]})"
    )
    return 0


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--compile",
        type=Path,
        metavar="SV_BENCHMARKS_DIR",
        help="Recompile validation/ll/*.ll from a local sv-benchmarks checkout at the pinned commit",
    )
    args = parser.parse_args(argv)
    rows = load_rows()
    if args.compile is not None:
        compile_ll(args.compile, rows)
    return check(rows)


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
