#!/usr/bin/env python3
"""Check evidence/disagreements.tsv against an agreement table and DIFFERENCES.md.

Run from anywhere; the default paths are relative to this script's package
(applications/vellvm-equiv):

  python3 -I evidence/scripts/check_disagreements.py --self-test
  python3 -I evidence/scripts/check_disagreements.py \
      [--agreement PATH] [--disagreements PATH] [--differences PATH]

The no-flag run checks that:

- the mapping's `file` keys are exactly the `differ` rows of the agreement
  table — no differ row unmapped, no mapped row that is not a differ row, no
  duplicate key on either side;
- every `entry` id is recognized by the package's DIFFERENCES.md index, and
  the mapping's `class` column agrees with the index's class for that entry.

It exits 0 when every check passes and 1 otherwise, printing each violation.
If an input file is absent it says so and exits 1, so a caller that wants a
conditional check tests for the files first.

`--self-test` is the negative control (AGENTS.md, "A check is shown to fail"):
it runs a control the checker must accept and planted violations it must
reject, and exits 0 only if each behaves as required. It needs no agreement
table; it reads the committed DIFFERENCES.md for the entry index.
"""

import argparse
import re
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_AGREEMENT = ROOT / "evidence" / "agreement.tsv"
DEFAULT_MAPPING = ROOT / "evidence" / "disagreements.tsv"
DEFAULT_DIFFERENCES = ROOT / "DIFFERENCES.md"

MAPPING_HEADER = ["file", "entry", "class", "basis"]
ENTRY_RE = re.compile(r"^D-\d{4}$")
INDEX_ROW_RE = re.compile(r"^\| (D-\d{4}) \|")
CLASSES = ("V-deviation", "L-deviation", "both-allowed", "scope", "front-end")


def read_tsv(path):
    """Read a tab-separated file with a header row; return (header, rows)."""
    text = Path(path).read_text(encoding="utf-8")
    lines = text.splitlines()
    if not lines:
        raise ValueError(f"{path}: empty file")
    header = lines[0].split("\t")
    rows = []
    for n, line in enumerate(lines[1:], start=2):
        if line == "":
            continue
        cells = line.split("\t")
        if len(cells) != len(header):
            raise ValueError(
                f"{path}:{n}: expected {len(header)} columns, found {len(cells)}"
            )
        rows.append(dict(zip(header, cells)))
    return header, rows


def load_index(path):
    """The DIFFERENCES.md index: entry id -> class.

    Fails loudly on an index row that names no known class or more than one,
    and on a duplicate entry id, so an ambiguous index can never silently
    change what the checker accepts.
    """
    index = {}
    lines = Path(path).read_text(encoding="utf-8").splitlines()
    for n, line in enumerate(lines, start=1):
        m = INDEX_ROW_RE.match(line)
        if not m:
            continue
        found = [
            c for c in CLASSES if re.search(r"\| " + re.escape(c) + r" \|", line)
        ]
        if not found:
            raise ValueError(f"{path}:{n}: index row for {m.group(1)} has no known class")
        if len(found) > 1:
            raise ValueError(
                f"{path}:{n}: index row for {m.group(1)} names more than one "
                f"class: {', '.join(found)}"
            )
        entry = m.group(1)
        if entry in index:
            raise ValueError(f"{path}:{n}: duplicate index row for {entry}")
        index[entry] = found[0]
    if not index:
        raise ValueError(f"{path}: no index rows found")
    return index


def check(agreement_path, mapping_path, index):
    """Return (violations, stats) for one agreement table and one mapping."""
    violations = []
    stats = {}

    a_header, a_rows = read_tsv(agreement_path)
    for col in ("file", "class"):
        if col not in a_header:
            violations.append(f"{agreement_path}: no '{col}' column")
    if violations:
        return violations, stats

    differ = []
    seen = {}
    for row in a_rows:
        f = row["file"]
        if f in seen:
            violations.append(f"{agreement_path}: duplicate row for {f}")
        seen[f] = row["class"]
        if row["class"] == "differ":
            differ.append(f)
    stats["differ_rows"] = len(differ)
    stats["table_rows"] = len(a_rows)

    m_header, m_rows = read_tsv(mapping_path)
    if m_header != MAPPING_HEADER:
        violations.append(
            f"{mapping_path}: header must be {MAPPING_HEADER}, found {m_header}"
        )
        return violations, stats

    mapped = {}
    for row in m_rows:
        f, entry, cls = row["file"], row["entry"], row["class"]
        if f in mapped:
            violations.append(f"{mapping_path}: duplicate mapping for {f}")
            continue
        mapped[f] = (entry, cls)
        if not ENTRY_RE.match(entry):
            violations.append(f"{mapping_path}: {f}: bad entry id '{entry}'")
        elif entry not in index:
            violations.append(
                f"{mapping_path}: {f}: entry {entry} is not in the DIFFERENCES.md index"
            )
        elif cls != index[entry]:
            violations.append(
                f"{mapping_path}: {f}: class '{cls}' disagrees with the index "
                f"class '{index[entry]}' for {entry}"
            )
    stats["mapped_rows"] = len(mapped)
    stats["entries"] = len({e for e, _ in mapped.values()})

    for f in differ:
        if f not in mapped:
            violations.append(f"differ row of {agreement_path} is unmapped: {f}")
    for f in mapped:
        if f not in seen or seen[f] != "differ":
            violations.append(
                f"{mapping_path}: {f} is mapped but is not a differ row "
                f"of {agreement_path}"
            )
    return violations, stats


def self_test(index):
    """The negative control: one accepted control, planted violations rejected."""
    agreement = (
        "file\tcorpus\tvellvm\tvellvm_value\tllvm2lean\tllvm2lean_value\tclass\n"
        "llvm2lean/a.ll\tt\tub\t-\tret\t1\tdiffer\n"
        "llvm2lean/b.ll\tt\tret\t1\tret\t1\tagree\n"
        "third_party/vellvm/c.ll\tt\tret\t0\tub\t-\tdiffer\n"
    )
    good = (
        "file\tentry\tclass\tbasis\n"
        "llvm2lean/a.ll\tD-0001\tV-deviation\tcontrol row\n"
        "third_party/vellvm/c.ll\tD-0003\tV-deviation\tcontrol row\n"
    )
    cases = [
        ("control accepted", good, True),
        (
            "planted: unmapped differ row",
            "file\tentry\tclass\tbasis\n"
            "llvm2lean/a.ll\tD-0001\tV-deviation\tcontrol row\n",
            False,
        ),
        (
            "planted: mapped row is not a differ row",
            good + "llvm2lean/b.ll\tD-0001\tV-deviation\tcontrol row\n",
            False,
        ),
        (
            "planted: duplicate mapping",
            good + "llvm2lean/a.ll\tD-0001\tV-deviation\tcontrol row\n",
            False,
        ),
        (
            "planted: unrecognized entry",
            "file\tentry\tclass\tbasis\n"
            "llvm2lean/a.ll\tD-9999\tV-deviation\tcontrol row\n"
            "third_party/vellvm/c.ll\tD-0003\tV-deviation\tcontrol row\n",
            False,
        ),
        (
            "planted: class disagrees with the index",
            "file\tentry\tclass\tbasis\n"
            "llvm2lean/a.ll\tD-0001\tscope\tcontrol row\n"
            "third_party/vellvm/c.ll\tD-0003\tV-deviation\tcontrol row\n",
            False,
        ),
        (
            "planted: bad entry id",
            "file\tentry\tclass\tbasis\n"
            "llvm2lean/a.ll\tD-1\tV-deviation\tcontrol row\n"
            "third_party/vellvm/c.ll\tD-0003\tV-deviation\tcontrol row\n",
            False,
        ),
    ]
    failures = []
    with tempfile.TemporaryDirectory() as d:
        ap = Path(d) / "agreement.tsv"
        ap.write_text(agreement, encoding="utf-8")
        for name, mapping, expect_clean in cases:
            mp = Path(d) / "disagreements.tsv"
            mp.write_text(mapping, encoding="utf-8")
            violations, _ = check(ap, mp, index)
            clean = not violations
            if clean != expect_clean:
                failures.append(
                    f"{name}: expected {'accept' if expect_clean else 'reject'}, "
                    f"got {'accept' if clean else 'reject: ' + '; '.join(violations)}"
                )
            else:
                print(f"ok: {name}")
        index_cases = [
            (
                "control index accepted",
                "| entry | class |\n| D-0001 | V-deviation |\n| D-0002 | scope |\n",
                {"D-0001": "V-deviation", "D-0002": "scope"},
            ),
            (
                "planted: duplicate index entry id",
                "| entry | class |\n| D-0001 | V-deviation |\n| D-0001 | scope |\n",
                None,
            ),
            (
                "planted: index row names two classes",
                "| entry | class | note |\n"
                "| D-0001 | V-deviation | see also | scope | here |\n",
                None,
            ),
        ]
        for name, text, expect in index_cases:
            dp = Path(d) / "DIFFERENCES.md"
            dp.write_text(text, encoding="utf-8")
            try:
                got = load_index(dp)
                detail = ""
            except ValueError as e:
                got = None
                detail = str(e)
            if expect is not None:
                wrong = got != expect
            else:
                wrong = got is not None
            if wrong:
                failures.append(
                    f"{name}: expected "
                    f"{'accept' if expect is not None else 'reject'}, got "
                    f"{'accept' if got is not None else 'reject: ' + detail}"
                )
            else:
                print(f"ok: {name}")
    for f in failures:
        print(f"FAIL: {f}", file=sys.stderr)
    return 1 if failures else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--self-test", action="store_true",
                    help="run the negative control and exit")
    ap.add_argument("--agreement", default=str(DEFAULT_AGREEMENT))
    ap.add_argument("--disagreements", default=str(DEFAULT_MAPPING))
    ap.add_argument("--differences", default=str(DEFAULT_DIFFERENCES))
    args = ap.parse_args()

    try:
        index = load_index(args.differences)
    except (OSError, ValueError) as e:
        print(f"check_disagreements: {e}", file=sys.stderr)
        return 1

    if args.self_test:
        return self_test(index)

    for path in (args.agreement, args.disagreements):
        if not Path(path).is_file():
            print(
                f"check_disagreements: {path} not found; nothing checked "
                f"(invoke only when both tables are present, or pass --agreement/"
                f"--disagreements)",
                file=sys.stderr,
            )
            return 1

    try:
        violations, stats = check(args.agreement, args.disagreements, index)
    except (OSError, ValueError) as e:
        print(f"check_disagreements: {e}", file=sys.stderr)
        return 1

    print(
        f"agreement table: {stats['table_rows']} rows, {stats['differ_rows']} differ; "
        f"mapping: {stats['mapped_rows']} rows over {stats['entries']} entries"
    )
    if violations:
        for v in violations:
            print(f"FAIL: {v}", file=sys.stderr)
        return 1
    print("ok: mapped keys are exactly the differ rows; every entry is recognized")
    return 0


if __name__ == "__main__":
    sys.exit(main())
