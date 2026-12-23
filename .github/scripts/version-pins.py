#!/usr/bin/env python3
"""List every mention of an LLVM, Clang, llubi, LangRef or FVM version, and check it.

Usage:
    python3 -I .github/scripts/version-pins.py [--root DIR] [--allow FILE] [--check] [--list]
    python3 -I .github/scripts/version-pins.py --self-test

Why: the packages pin one release of each tool and text they cite, and a mention of another
release in a docstring, a test's header, a manual page or a script states a fact about a release
nobody runs any more, unless it records on purpose what an older release did. This script finds
every such mention, so that a pin bump lists every site to recite or regenerate, and a new mention
that differs from the pin fails before it spreads.

The pins, under `--root`, the top of the repository:
  - the LLVM release: `LLVM_VERSION=` in `llvm2lean/scripts/llvm-release.sh`, for every package
    (the applications run llvm2lean's tools);
  - the LangRef commit: the first 40-digit hash under `## The pinned specification` in
    `llvm2lean/AGENTS.md`;
  - the FVM version: for a package that requires FVM, the `inputRev` (`fvm-v<version>`) of the
    package `fvm` in its `lake-manifest.json`; for `fvm/` itself and every file outside a
    package, `version` in `fvm/lakefile.toml`.
A package is a folder at the top, or under `applications/`, that holds a `lakefile.toml` or
`lakefile.lean`.

The mentions, in the files git tracks (every file under `--root` outside hidden folders when it is
not a git checkout) whose suffix is one of SUFFIXES, this script aside:
  - LLVM release: `llvmorg-X`, `clang version X` (which covers `!llvm.ident`), `LLVM X`,
    `Clang X`, `clang X`, `llubi X`, `LangRef X` (X dotted for the last two: `LangRef 2966` is a
    line number);
  - LangRef commit: `LangRef H` and `LangRef-H`, H a hexadecimal prefix of 7 to 40 digits;
  - FVM: `fvm-vX`, `FVM X`, `FVM vX`.
A mention equals the pin when X is the pin or a prefix of it at a dot (`LLVM 23` for 23.1.6), or
H is a prefix of the pinned hash.

Every other mention must match a row (the first that matches classifies it) of the allowlist
(`--allow`, by default `.github/version-pins-allow.tsv`): tab-separated `path`, `text`, `class`,
`reason`, where `path` is a glob (fnmatch, `*` crosses `/`) relative to the root, `text` the
mention as `--list` prints it, or a glob of it for a file that quotes a release history, and
`class` one of
  historical  a dated fact: a changelog, a release note, a record of where or with what something
              was measured, a quotation of a specification that names when a feature came;
  generated   output of a recorded run whose generator records its source (a corpus compiled by
              an older Clang, a vendored test);
  example     a made-up or illustrative version: a self-test's fixture, the syntax of a tag;
  stale       known drift, to recite or regenerate: listed in every report until fixed.
`#` starts a comment line; blank lines are skipped.

Output: a report on stdout (and, under GitHub Actions, the same in Markdown in the job summary):
the pins, the count of mentions per class, every stale mention, every mention no row allows, and
every row that allows no mention (the file changed or the mention was fixed). `--list` prints
instead one tab-separated line per mention that differs from the pin: path, line, kind, text, the
class of its row or `-`. Exit status: 0, unless `--check` is given and a mention is not allowed or
a row allows nothing (1, each also as an error annotation in GitHub Actions); 2 on a missing pin or
a malformed allowlist.

`--self-test` writes a synthetic tree to a temporary directory (pins, packages, a mention of each
kind equal to the pin, allowed, stale and new, a stale allowlist row) and checks the classes, the
report and the exit status of `--check` on each. Python 3.11 standard library and git only; safe
under `python3 -I`.
"""

import argparse
import fnmatch
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field

SUFFIXES = (".lean", ".ll", ".md", ".py", ".sh", ".toml", ".yaml", ".yml")
SELF = ".github/scripts/version-pins.py"
DEFAULT_ALLOW = ".github/version-pins-allow.tsv"
CLASSES = ("historical", "generated", "example", "stale")

NUM = r"(\d+(?:\.\d+)*)"
DOTTED = r"(\d+(?:\.\d+)+)"
# (kind, compiled pattern): group 1 is the version or hash; group 0 the mention's text.
PATTERNS = [
    ("llvm", re.compile(r"\bllvmorg-" + NUM)),
    ("llvm", re.compile(r"\b[Cc]lang version " + NUM)),
    ("llvm", re.compile(r"\b(?:LLVM|Clang|clang) v?" + NUM + r"(?![\w-])")),
    ("llvm", re.compile(r"\b(?:llubi|LangRef) " + DOTTED)),
    ("langref", re.compile(r"\bLangRef[ -]([0-9a-f]{7,40})\b(?![.\d])")),
    ("fvm", re.compile(r"\bfvm-v" + NUM)),
    ("fvm", re.compile(r"\bFVM v?" + DOTTED)),
]


@dataclass
class Site:
    path: str
    line: int
    kind: str
    text: str
    value: str
    cls: str = "pin"
    row: int = -1


@dataclass
class Row:
    lineno: int
    path: str
    text: str
    cls: str
    reason: str
    used: int = 0


@dataclass
class Pins:
    llvm: str
    langref: str
    fvm_default: str
    fvm: dict = field(default_factory=dict)  # package folder -> FVM version

    def of(self, kind, path):
        if kind == "llvm":
            return self.llvm
        if kind == "langref":
            return self.langref
        pkg = max((p for p in self.fvm if path.startswith(p + "/")), key=len, default=None)
        return self.fvm[pkg] if pkg else self.fvm_default


class PinError(Exception):
    pass


def read(root, rel):
    try:
        with open(os.path.join(root, rel), encoding="utf-8") as f:
            return f.read()
    except OSError as e:
        raise PinError(f"cannot read {rel}: {e.strerror}") from e


def shell_var(text, name, rel):
    m = re.search(rf"^{name}=\"?([^\"\s#]+)", text, re.M)
    if not m:
        raise PinError(f"{rel}: no {name}= line")
    return m.group(1)


def packages(root):
    out = []
    for top in sorted(os.listdir(root)):
        cands = [top]
        if top == "applications" and os.path.isdir(os.path.join(root, top)):
            cands = [f"applications/{a}" for a in sorted(os.listdir(os.path.join(root, top)))]
        for c in cands:
            if c.startswith(".") or not os.path.isdir(os.path.join(root, c)):
                continue
            if any(os.path.isfile(os.path.join(root, c, f)) for f in ("lakefile.toml", "lakefile.lean")):
                out.append(c)
    return out


def read_pins(root):
    rel = "llvm2lean/scripts/llvm-release.sh"
    llvm = shell_var(read(root, rel), "LLVM_VERSION", rel)
    rel = "llvm2lean/AGENTS.md"
    text = read(root, rel)
    m = re.search(r"^## The pinned specification\n(?:(?!^## ).*\n)*?.*?\b([0-9a-f]{40})\b", text, re.M)
    if not m:
        raise PinError(f"{rel}: no 40-digit commit under '## The pinned specification'")
    langref = m.group(1)
    rel = "fvm/lakefile.toml"
    m = re.search(r'^version\s*=\s*"([^"]+)"', read(root, rel), re.M)
    if not m:
        raise PinError(f"{rel}: no version line")
    pins = Pins(llvm, langref, m.group(1))
    for pkg in packages(root):
        if pkg == "fvm":
            continue
        rel = f"{pkg}/lake-manifest.json"
        if not os.path.isfile(os.path.join(root, rel)):
            continue
        try:
            manifest = json.loads(read(root, rel))
        except json.JSONDecodeError as e:
            raise PinError(f"{rel}: not JSON ({e})") from e
        for p in manifest.get("packages", []):
            rev = p.get("inputRev") or ""
            if p.get("name") == "fvm" and rev.startswith("fvm-v"):
                pins.fvm[pkg] = rev[len("fvm-v"):]
    return pins


def files(root):
    try:
        out = subprocess.run(["git", "-C", root, "ls-files", "-z"], capture_output=True, check=True,
                             timeout=120).stdout.decode("utf-8", "surrogateescape")
        if subprocess.run(["git", "-C", root, "rev-parse", "--show-prefix"], capture_output=True,
                          text=True, check=True, timeout=30).stdout.strip() == "":
            return sorted(f for f in out.split("\0") if f.endswith(SUFFIXES) and f != SELF)
    except (OSError, subprocess.CalledProcessError):
        pass
    found = []
    for d, dirs, names in os.walk(root):
        dirs[:] = sorted(x for x in dirs if not x.startswith("."))
        for n in names:
            rel = os.path.relpath(os.path.join(d, n), root).replace(os.sep, "/")
            if n.endswith(SUFFIXES) and rel != SELF:
                found.append(rel)
    return sorted(found)


def equals(kind, value, pin):
    if kind == "langref":
        return pin.startswith(value)
    return value == pin or pin.startswith(value + ".")


def scan(root, pins):
    sites = []
    for rel in files(root):
        try:
            with open(os.path.join(root, rel), encoding="utf-8", errors="replace") as f:
                lines = f.readlines()
        except OSError:
            continue
        for i, line in enumerate(lines, 1):
            for kind, pat in PATTERNS:
                for m in pat.finditer(line):
                    s = Site(rel, i, kind, m.group(0), m.group(1))
                    if not equals(kind, s.value, pins.of(kind, rel)):
                        s.cls = "?"
                    sites.append(s)
    return sites


def read_allow(path):
    rows = []
    if not os.path.isfile(path):
        return rows
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                continue
            cols = line.split("\t")
            if len(cols) != 4 or not all(c.strip() for c in cols):
                raise PinError(f"{path}:{n}: want 4 non-empty tab-separated columns, got {len(cols)}")
            if cols[2] not in CLASSES:
                raise PinError(f"{path}:{n}: class {cols[2]!r} is not one of {', '.join(CLASSES)}")
            rows.append(Row(n, *cols))
    return rows


def classify(sites, rows):
    for s in sites:
        if s.cls == "pin":
            continue
        for r in rows:
            if fnmatch.fnmatchcase(s.text, r.text) and fnmatch.fnmatchcase(s.path, r.path):
                s.cls, s.row = r.cls, r.lineno
                r.used += 1
                break


def report(pins, sites, rows, allow_rel):
    out = []
    counts = {c: 0 for c in ("pin",) + CLASSES + ("?",)}
    for s in sites:
        counts[s.cls] += 1
    fvm = ", ".join(f"{p} {v}" for p, v in sorted(pins.fvm.items()))
    out.append(f"Pins: LLVM {pins.llvm}; LangRef {pins.langref[:12]}; "
               f"FVM {pins.fvm_default} ({fvm})")
    out.append(f"Mentions: {len(sites)}; equal to the pin {counts['pin']}; historical "
               f"{counts['historical']}; generated {counts['generated']}; example {counts['example']}; "
               f"stale {counts['stale']}; "
               f"not allowed {counts['?']}")
    out.append(f"Files with a mention that differs from the pin: "
               f"{len({s.path for s in sites if s.cls != 'pin'})}")
    for title, cls in (("Stale (known drift, to recite or regenerate)", "stale"),
                       ("Not allowed (a new mention that differs from the pin)", "?")):
        group = [s for s in sites if s.cls == cls]
        if group:
            out.append(f"\n{title}: {len(group)}")
            out += [f"  {s.path}:{s.line}: {s.text} (pin {pins.of(s.kind, s.path)})" for s in group]
    unused = [r for r in rows if not r.used]
    if unused:
        out.append(f"\nAllowlist rows that allow no mention: {len(unused)}")
        out += [f"  {allow_rel}:{r.lineno}: {r.path}\t{r.text}" for r in unused]
    return "\n".join(out), counts, unused


def run(root, allow, check, list_mode):
    try:
        pins = read_pins(root)
        rows = read_allow(allow)
    except PinError as e:
        print(f"version-pins: {e}", file=sys.stderr)
        return 2
    sites = scan(root, pins)
    classify(sites, rows)
    if list_mode:
        for s in sites:
            if s.cls != "pin":
                print(f"{s.path}\t{s.line}\t{s.kind}\t{s.text}\t{s.cls if s.cls != '?' else '-'}")
        return 0
    allow_rel = os.path.relpath(allow, root)
    text, counts, unused = report(pins, sites, rows, allow_rel)
    print(text)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as f:
            f.write("## Version pins\n\n```\n" + text + "\n```\n")
    bad = counts["?"] or unused
    if check and bad:
        if os.environ.get("GITHUB_ACTIONS"):
            for s in sites:
                if s.cls == "?":
                    print(f"::error file={s.path},line={s.line}::{s.text} differs from the pin "
                          f"{pins.of(s.kind, s.path)} and no row of {allow_rel} allows it")
            for r in unused:
                print(f"::error file={allow_rel},line={r.lineno}::this row allows no mention")
        return 1
    return 0


def self_test():
    def write(root, rel, text):
        p = os.path.join(root, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w", encoding="utf-8") as f:
            f.write(text)

    h = "ab12cd34" * 5
    fails = []
    with tempfile.TemporaryDirectory() as root:
        write(root, "llvm2lean/scripts/llvm-release.sh", "set -u\nLLVM_VERSION=30.1.2\n")
        write(root, "llvm2lean/AGENTS.md", f"# x\n\n## The pinned specification\n\nAt `{h}`.\n")
        write(root, "llvm2lean/lakefile.toml", 'name = "llvm2lean"\n')
        write(root, "llvm2lean/lake-manifest.json", json.dumps(
            {"packages": [{"name": "fvm", "inputRev": "fvm-v1.2.0"}]}))
        write(root, "fvm/lakefile.toml", 'name = "fvm"\nversion = "1.3.0"\n')
        write(root, "applications/svcomp/lakefile.lean", "")
        write(root, "applications/svcomp/lake-manifest.json", json.dumps(
            {"packages": [{"name": "fvm", "inputRev": "fvm-v1.1.0"}]}))
        # Equal to the pin: release, prefix, ident, LangRef hash prefix and FVM per package.
        write(root, "llvm2lean/A.lean",
              "/-- LLVM 30.1.2 and LLVM 30 and llvmorg-30.1.2, LangRef ab12cd34:10-12,\n"
              "LangRef 30.1.2:4, llubi 30.1.2, FVM 1.2.0, fvm-v1.2.0. LangRef 2966 is a line. -/\n")
        write(root, "llvm2lean/t.ll", '!llvm.ident = !{!0}\n!0 = !{!"clang version 30.1.2 (x)"}\n')
        write(root, "applications/svcomp/C.lean", "-- FVM 1.1.0\n")
        write(root, "fvm/CHANGELOG.md", "FVM 1.3.0\n")
        write(root, "notes.txt", "LLVM 1.0 (not a scanned suffix)\n")
        write(root, ".hidden/x.md", "LLVM 1.0 (hidden folder)\n")
        # Differ from the pin: allowed, stale, and not allowed.
        write(root, "fvm/CHANGELOG2.md", "## FVM 1.0.0\nllvmorg-29.0.0\n")
        write(root, "llvm2lean/corpus/old/a.ll", '!0 = !{!"clang version 29.0.0 (x)"}\n')
        write(root, "llvm2lean/corpus/old/b.ll", '!0 = !{!"clang version 29.0.0 (x)"}\n')
        write(root, "llvm2lean/D.lean", "/-- LLVM 30.1.1 folds this. -/\n")
        write(root, "llvm2lean/E.py", "# clang 29 and LangRef 30.1.1:5 and LangRef-ffff000\n")
        write(root, "llvm2lean/H.py", "tag = 'fvm-v9.9.9'\n")
        write(root, "applications/svcomp/G.lean", "-- FVM 1.2.0 (the app requires 1.1.0)\n")
        allow = os.path.join(root, "allow.tsv")
        rows = ["# comment", "",
                "fvm/CHANGELOG2.md\tFVM 1.0.0\thistorical\ta release note",
                "fvm/CHANGELOG2.md\tllvmorg-29.0.0\thistorical\ta release note",
                "llvm2lean/corpus/*\tclang version 29.0.0\tgenerated\tcorpus compiled by 29",
                "llvm2lean/D.lean\tLLVM 30.1.1\tstale\tcurrent behaviour",
                "llvm2lean/H.py\tfvm-v9.9.9\texample\ta fixture"]
        write(root, "allow.tsv", "\n".join(rows) + "\n")
        pins = read_pins(root)
        if (pins.llvm, pins.langref, pins.fvm_default, pins.fvm) != (
                "30.1.2", h, "1.3.0",
                {"llvm2lean": "1.2.0", "applications/svcomp": "1.1.0"}):
            fails.append(f"pins: {pins}")
        sites = scan(root, pins)
        classify(sites, read_allow(allow))
        got = {(s.path, s.text): s.cls for s in sites}
        want_pin = [("llvm2lean/A.lean", t) for t in (
            "LLVM 30.1.2", "LLVM 30", "llvmorg-30.1.2", "LangRef ab12cd34", "LangRef 30.1.2",
            "llubi 30.1.2", "FVM 1.2.0", "fvm-v1.2.0")] + [
            ("llvm2lean/t.ll", "clang version 30.1.2"),
            ("applications/svcomp/C.lean", "FVM 1.1.0"),
            ("fvm/CHANGELOG.md", "FVM 1.3.0")]
        want = {k: "pin" for k in want_pin}
        want.update({
            ("fvm/CHANGELOG2.md", "FVM 1.0.0"): "historical",
            ("fvm/CHANGELOG2.md", "llvmorg-29.0.0"): "historical",
            ("llvm2lean/corpus/old/a.ll", "clang version 29.0.0"): "generated",
            ("llvm2lean/corpus/old/b.ll", "clang version 29.0.0"): "generated",
            ("llvm2lean/D.lean", "LLVM 30.1.1"): "stale",
            ("llvm2lean/H.py", "fvm-v9.9.9"): "example",
            ("llvm2lean/E.py", "clang 29"): "?",
            ("llvm2lean/E.py", "LangRef 30.1.1"): "?",
            ("llvm2lean/E.py", "LangRef-ffff000"): "?",
            ("applications/svcomp/G.lean", "FVM 1.2.0"): "?"})
        if got != want:
            for k in sorted(set(got) | set(want)):
                if got.get(k) != want.get(k):
                    fails.append(f"{k}: got {got.get(k)}, want {want.get(k)}")
        devnull = open(os.devnull, "w")
        old = sys.stdout, sys.stderr
        sys.stdout = sys.stderr = devnull
        try:
            report_rc = run(root, allow, False, False)
            check_rc = run(root, allow, True, False)
            # Allow the new mentions: --check passes; then a row that allows nothing fails it.
            with open(allow, "a", encoding="utf-8") as f:
                f.write("llvm2lean/E.py\tclang 29\tstale\tx\nllvm2lean/E.py\tLangRef 30.1.1\tstale\tx\n"
                        "llvm2lean/E.py\tLangRef-ffff000\tstale\tx\n"
                        "applications/svcomp/G.lean\tFVM 1.2.0\tstale\tx\n")
            pass_rc = run(root, allow, True, False)
            with open(allow, "a", encoding="utf-8") as f:
                f.write("llvm2lean/gone.lean\tLLVM 1.0\thistorical\tx\n")
            unused_rc = run(root, allow, True, False)
            write(root, "bad.tsv", "a\tb\tc\n")
            bad_rc = run(root, os.path.join(root, "bad.tsv"), True, False)
            os.remove(os.path.join(root, "llvm2lean/scripts/llvm-release.sh"))
            nopin_rc = run(root, allow, False, False)
        finally:
            sys.stdout, sys.stderr = old
            devnull.close()
        for name, rc, want_rc in (("report", report_rc, 0), ("check with new mentions", check_rc, 1),
                                  ("check, all allowed", pass_rc, 0),
                                  ("check with an unused row", unused_rc, 1),
                                  ("malformed allowlist", bad_rc, 2), ("missing pin", nopin_rc, 2)):
            if rc != want_rc:
                fails.append(f"exit status of {name}: {rc}, want {want_rc}")
    for f in fails:
        print(f"version-pins self-test: {f}", file=sys.stderr)
    print(f"version-pins self-test: {'FAILED' if fails else 'ok'}")
    return 1 if fails else 0


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", default=os.path.dirname(os.path.dirname(here)))
    ap.add_argument("--allow", help=f"the allowlist (default: ROOT/{DEFAULT_ALLOW})")
    ap.add_argument("--check", action="store_true", help="fail on a mention or row not allowed")
    ap.add_argument("--list", action="store_true", help="list the mentions that differ from the pin")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args()
    if a.self_test:
        return self_test()
    root = os.path.abspath(a.root)
    return run(root, a.allow or os.path.join(root, DEFAULT_ALLOW), a.check, a.list)


if __name__ == "__main__":
    sys.exit(main())
