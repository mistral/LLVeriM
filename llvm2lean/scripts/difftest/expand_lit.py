#!/usr/bin/env python3
"""Expand llubi lit tests into files oracle.py can run directly.

Usage:
    python3 -I expand_lit.py [SRC_DIR] [OUT_DIR]
      (defaults: corpus/stage1/upstream  corpus/stage1/expanded, relative to the package root)

Each `; RUN:` line of a test becomes one file `OUT_DIR/<test>[.rN].ll`:
- any `sed 's/A/B/g'` stages are applied to the source;
- the RUN line's llubi flags, minus --verbose, go in a leading `; ORACLE-ARGS:` line;
- the original RUN and CHECK lines are kept as comments, so the provenance stays visible.

`OUT_DIR/manifest.jsonl` records, per expanded file (its path relative to the package), the
outcome upstream's CHECK lines expect: verdict ub/ret/timeout/unsupported, the UB message, and
whether `not` was used.
`--check ORACLE.jsonl` compares an oracle run on the expanded files against that manifest.
Python 3 stdlib only.
"""

import argparse
import json
import os
import re
import sys
from collections import Counter

RE_RUN = re.compile(r"^; RUN: (.*)$", re.M)
RE_ADDR = re.compile(r"0x[0-9A-Fa-f]+")
RE_SED = re.compile(r"sed\s+'s/((?:[^/\\]|\\.)*)/((?:[^/\\]|\\.)*)/g'")


def parse_run(run: str) -> dict:
    seds = [(a, b) for a, b in RE_SED.findall(run)]
    m = re.search(r"\bllubi\b(.*?)(?:<\s*%s|\||2>&1|$)", run)
    flags = m.group(1).split() if m else []
    llubi_args = []
    i = 0
    while i < len(flags):  # "--max-steps 10" -> "--max-steps=10"
        f = flags[i]
        if (
            f.startswith("--")
            and "=" not in f
            and i + 1 < len(flags)
            and re.fullmatch(r"-?\d+", flags[i + 1])
        ):
            f = "%s=%s" % (f, flags[i + 1])
            i += 1
        if f != "--verbose":
            llubi_args.append(f)
        i += 1
    pm = re.search(r"--check-prefix[=\s]+(\S+)", run)
    return {
        "seds": seds,
        "llubi_args": llubi_args,
        "expect_fail": bool(re.search(r"\bnot\s+llubi\b", run)),
        "prefix": pm.group(1) if pm else "CHECK",
    }


def expected(src: str, prefix: str) -> dict:
    """Derive the expected oracle outcome from the CHECK lines of one prefix."""
    lines = [
        m.group(1)
        for m in re.finditer(
            r"^; %s(?:-NEXT|-SAME|-EMPTY)?:\s?(.*)$" % re.escape(prefix), src, re.M
        )
    ]
    text = "\n".join(lines)
    m = re.search(r"Immediate UB detected: (.*)", text)
    if m:
        return {"verdict": "ub", "ub_message": m.group(1).strip()}
    m = re.search(r"Error: (.*)", text)
    if m:
        e = m.group(1).strip()
        limit = any(
            k in e
            for k in (
                "maximum number of execution steps",
                "Maximum stack depth",
                "Insufficient",
            )
        )
        return {"verdict": "timeout" if limit else "unsupported", "detail": e}
    if "Unrecognized instruction" in text:
        return {"verdict": "unsupported"}
    if "resulted in poison return value" in text:
        return {"verdict": "ret", "value": "poison"}
    if "Program aborted." in text or "Program terminated." in text:
        return {"verdict": "ret", "value": "abort"}
    m = re.search(r"Program exited with code (\d+)", text)
    if m:
        return {"verdict": "ret", "value": int(m.group(1)) & 0xFF}
    if (
        re.search(r"error: .*(input module is broken|function not found)", text)
        or "error:" in text
    ):
        return {"verdict": "unsupported"}
    return {"verdict": "ret"}  # value only knowable from llubi's exit code


def expand(src_dir: str, out_dir: str, root: str) -> list[dict]:
    os.makedirs(out_dir, exist_ok=True)
    manifest = []
    for name in sorted(os.listdir(src_dir)):
        if not name.endswith(".ll"):
            continue
        with open(os.path.join(src_dir, name), encoding="utf-8") as fh:
            src = fh.read()
        runs = RE_RUN.findall(src)
        stem = name[:-3]
        for k, run in enumerate(runs):
            spec = parse_run(run)
            body = src
            for a, b in spec["seds"]:
                body = body.replace(a.replace("\\/", "/"), b.replace("\\/", "/"))
            out_name = "%s.ll" % stem if len(runs) == 1 else "%s.r%d.ll" % (stem, k)
            header = (
                "; Expanded by scripts/difftest/expand_lit.py from %s, RUN line %d.\n"
                % (name, k)
            )
            if spec["llubi_args"]:
                header = "; ORACLE-ARGS: %s\n" % " ".join(spec["llubi_args"]) + header
            with open(os.path.join(out_dir, out_name), "w", encoding="utf-8") as fh:
                fh.write(header + body)
            exp = expected(src, spec["prefix"])
            manifest.append(
                {
                    "file": os.path.relpath(os.path.join(out_dir, out_name), root),
                    "source": name,
                    "run": k,
                    "llubi_args": spec["llubi_args"],
                    "expect_nonzero": spec["expect_fail"],
                    "expected": exp,
                }
            )
    with open(os.path.join(out_dir, "manifest.jsonl"), "w", encoding="utf-8") as fh:
        for m in manifest:
            fh.write(json.dumps(m, ensure_ascii=False) + "\n")
    return manifest


def check(manifest_path: str, oracle_path: str) -> int:
    """Compare oracle det records with upstream CHECK expectations."""
    man = {}
    with open(manifest_path, encoding="utf-8") as fh:
        for line in fh:
            m = json.loads(line)
            man[os.path.basename(m["file"])] = m
    # lit runs llubi without --deterministic, i.e. with --seed=0: prefer that record.
    recs = {}
    for line in open(oracle_path, encoding="utf-8"):
        r = json.loads(line)
        key = os.path.basename(r["file"])
        if r["mode"] == "seed:0" or (r["mode"] == "det" and key not in recs):
            recs[key] = r
    res: Counter[str] = Counter()
    for key, r in sorted(recs.items()):
        m = man.get(key)
        if m is None:
            continue
        e = m["expected"]
        ok = r["verdict"] == e["verdict"]
        if ok and "value" in e:
            ok = r["value"] == e["value"]
        if ok and "ub_message" in e:
            # CHECK lines may contain {{regex}}; compare the literal prefix before the first one.
            lit = RE_ADDR.sub("0x?", e["ub_message"].split("{{")[0].strip())
            ok = RE_ADDR.sub("0x?", r["ub_message"] or "").startswith(lit)
        if ok and m["expect_nonzero"] and r["exit_code"] == 0:
            ok = False
        res["match" if ok else "differ"] += 1
        if not ok:
            print(
                "differ %-45s expected %s, oracle %s %s %s"
                % (
                    os.path.basename(r["file"]),
                    e,
                    r["verdict"],
                    r["value"],
                    r["ub_message"] or r["detail"] or "",
                )
            )
    print("lit-expectation check (seed:0 records, else det):", dict(res))
    return 1 if res["differ"] else 0


def main(argv: list[str] | None = None) -> int:
    root = os.path.normpath(
        os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
    )
    ap = argparse.ArgumentParser(
        description="Expand llubi lit tests into runnable .ll files."
    )
    ap.add_argument(
        "src", nargs="?", default=os.path.join(root, "corpus/stage1/upstream")
    )
    ap.add_argument(
        "out", nargs="?", default=os.path.join(root, "corpus/stage1/expanded")
    )
    ap.add_argument(
        "--check",
        metavar="ORACLE.jsonl",
        help="compare an oracle run with the manifest",
    )
    opts = ap.parse_args(argv)
    if opts.check:
        return check(os.path.join(opts.out, "manifest.jsonl"), opts.check)
    man = expand(opts.src, opts.out, root)
    print("expand_lit.py: %d files from %s -> %s" % (len(man), opts.src, opts.out))
    print("expected:", dict(Counter(m["expected"]["verdict"] for m in man)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
