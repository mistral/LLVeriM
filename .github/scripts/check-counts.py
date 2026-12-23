#!/usr/bin/env python3
"""Count the checks of each package at a pull request's base and head, and name the removed ones.

Usage:
    python3 -I .github/scripts/check-counts.py --base REV --head REV [--body-file FILE]
        [--root DIR] [--summary FILE] [--fail-unnamed] [--max-list N] [--edit-ratio R]
    python3 -I .github/scripts/check-counts.py --self-test

Why: a removed check is named, and its cost alone removes none. A pull request that deletes
`#guard`s, test theorems or corpus files passes every other job, since what no
longer runs cannot fail; this script makes the removal visible. It compares the checks of the
merge base of BASE and HEAD with those of HEAD, per package (`fvm/`, `llvm2lean/`,
`applications/*`) and per kind, and lists each check the head lost by its identity, not its count:
a check that moved to another file, or whose text changed only in layout, is the same check, and
a command whose text is close to a new one in the same file (`--edit-ratio`, difflib's ratio over
tokens, 0.6 by default) is listed as edited, not removed.

Kinds, in each package's tracked files:
  - `#guard` (and `#guard_expr`), `#guard_msgs`, `#guard_case`: in every `.lean` file; identity,
    the command's text with comments removed and blanks collapsed (for `#guard_msgs`, the
    command it wraps);
  - `example`: in every `.lean` file; identity, its statement (the text before `:=`);
  - `theorem`: a target theorem, `theorem` or `lemma` in a test folder (`Tests/`, `Validations/`)
    that a bench card lists in `proofs[].id`, or that its case study's module header
    (`/-! … -/` of a `CaseStudies/` file) names in backquotes; identity, the declared name;
  - `test lemma`: every other theorem of a test folder; reported in its own group, and never
    required to be named (`--fail-unnamed` ignores it);
  - `difftest case`: llvm2lean's differential corpus, the files `scripts/difftest/corpus-files.sh`
    lists (`corpus/stage0/**.ll`, `corpus/stage1/expanded/*.ll`, `corpus/stage2/ll/*.ll`);
  - `corpus file`: the other inputs under a package's `corpus/` (not `expectations/`, nor the
    lists and notes: `.tsv`, `.txt`, `.md`, `.json`);
  - `bench card`: llvm2lean's validation cards, `bench/cases/<family>/*.yaml`;
  - `bench program`: llvm2lean's benchmarks' programs, `bench/b1/`, `bench/b2/` (`drivers/`, `ll/`,
    `src/`);
  - `neg case`: a row of llvm2lean's negative corpus, `corpus/neg/manifest.tsv` (its `file`);
  - `validation case`: an application's validation inputs, `validation/` (not its lists and notes);
  - `script self-test`: a case of a Python script's self-test, a call `helper("name", …)` in a
    function whose name holds `self_test`, of a helper defined there whose first parameter is
    `name` (identity, the script and the name).
A file's identity is its name within the kind; a renamed file with the same content is a move.

Naming a removal: a line in the pull request's body (`--body-file`) or in a commit message of the
branch, `Checks-removed: <check> — <reason>`, one per check, where <check> is one of
  - the identity the report prints (a case's file or id, a theorem's name, a command's text),
  - `<file>:<prefix>`, a file (or the end of its path) and the start of the command's text,
  - `<file>:*`, every check removed from that file.
The reason follows ` — ` or ` -- `, and is not empty.

Output: a Markdown report on stdout, appended to `--summary` (the job summary) when given. The
exit code is 0, or 1 with `--fail-unnamed` when a removed check is not named; 2 on a bad input.
"""

from __future__ import annotations

import argparse
import difflib
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[2]

TEST_DIRS = ("Tests", "Validations")
KINDS = (
    "#guard",
    "#guard_msgs",
    "#guard_case",
    "example",
    "theorem",
    "test lemma",
    "difftest case",
    "corpus file",
    "bench card",
    "script self-test",
    "neg case",
    "validation case",
    "bench program",
)
FILE_KINDS = {"difftest case", "corpus file", "bench card", "validation case", "bench program"}
STRICT_IGNORES = {"test lemma"}  # reported, never required to be named
NOT_CASE_SUFFIXES = {".tsv", ".txt", ".md", ".json", ".sh", ".py", ".toml", ".lean"}
REWRITE_KINDS = {"#guard", "#guard_msgs", "#guard_case", "example"}
REWRITE_RATIO = 0.6


class Error(Exception):
    pass


@dataclass(frozen=True)
class Check:
    kind: str
    package: str
    path: str
    line: int
    key: str  # the identity matched between base and head
    alt: str = ""  # a second identity, tried for what the key leaves unmatched (a file's content)

    def label(self) -> str:
        if self.kind in FILE_KINDS:
            return self.path
        if self.kind in ("theorem", "test lemma", "script self-test", "neg case"):
            return f"{self.path}:{self.key}"
        text = self.key if len(self.key) <= 90 else self.key[:87] + "..."
        return f"{self.path}:{self.line}: {text}"


# --- git ------------------------------------------------------------------------------------------


def git(root: Path, *args: str, data: bytes | None = None) -> bytes:
    proc = subprocess.run(
        ["git", "-C", str(root), *args], input=data, capture_output=True, check=False
    )
    if proc.returncode != 0:
        raise Error(f"git {' '.join(args)}: {proc.stderr.decode(errors='replace').strip()}")
    return proc.stdout


def tree(root: Path, rev: str) -> list[tuple[str, str]]:
    """The (blob, path) pairs of REV's tracked files."""
    out = git(root, "ls-tree", "-r", "-z", rev)
    pairs = []
    for entry in out.split(b"\0"):
        if not entry:
            continue
        meta, path = entry.split(b"\t", 1)
        _mode, typ, sha = meta.split()
        if typ == b"blob":
            pairs.append((sha.decode(), path.decode(errors="replace")))
    return pairs


def read_blobs(root: Path, shas: list[str]) -> dict[str, str]:
    if not shas:
        return {}
    out = git(root, "cat-file", "--batch", data=("\n".join(shas) + "\n").encode())
    blobs: dict[str, str] = {}
    pos = 0
    for sha in shas:
        nl = out.index(b"\n", pos)
        header = out[pos:nl].split()
        size = int(header[2])
        blobs[sha] = out[nl + 1 : nl + 1 + size].decode(errors="replace")
        pos = nl + 1 + size + 1
    return blobs


# --- where a file belongs -------------------------------------------------------------------------


def package_of(path: str) -> str | None:
    parts = path.split("/")
    if parts[0] in ("fvm", "llvm2lean") and len(parts) > 1:
        return parts[0]
    if parts[0] == "applications" and len(parts) > 2:
        return f"applications/{parts[1]}"
    return None


def file_kind(package: str, rel: str) -> str | None:
    """The kind of check a file is by itself, from its path within its package."""
    p = PurePosixPath(rel)
    if package == "llvm2lean":
        if rel.startswith("corpus/stage0/") and rel.endswith(".ll"):
            return "difftest case"
        if p.parent.as_posix() in ("corpus/stage1/expanded", "corpus/stage2/ll") and p.suffix == ".ll":
            return "difftest case"
        if p.parent.parent.as_posix() == "bench/cases" and p.suffix == ".yaml":
            return "bench card"
        if len(p.parts) == 4 and p.parts[:2] in (("bench", "b1"), ("bench", "b2")) and p.parts[2] != "out":
            return "bench program"
    if package.startswith("applications/") and p.parts[0] == "validation":
        if p.suffix not in NOT_CASE_SUFFIXES and not p.name.startswith("README"):
            return "validation case"
    if rel.startswith("corpus/") and not rel.startswith("corpus/expectations/"):
        if p.suffix not in NOT_CASE_SUFFIXES and not p.name.startswith("README"):
            return "corpus file"
    return None


def in_test_dir(rel: str) -> bool:
    return any(part in TEST_DIRS for part in PurePosixPath(rel).parts[:-1])


# --- Lean -----------------------------------------------------------------------------------------

LEAN_TOKEN = re.compile(r'/-|--|"|\'')
CHAR_LIT = re.compile(r"'(?:\\.[^']*|[^\\'\n])'")


def strip_lean_comments(text: str) -> str:
    """TEXT with its comments (nested `/- -/`, `--`) blanked out, newlines kept, strings kept."""
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        m = LEAN_TOKEN.search(text, i)
        if not m:
            out.append(text[i:])
            break
        j = m.start()
        out.append(text[i:j])
        tok = m.group()
        if tok == "--":
            k = text.find("\n", j)
            k = n if k < 0 else k
            out.append(" " * (k - j))
            i = k
        elif tok == "/-":
            depth, k = 1, j + 2
            while depth and k < n:
                a, b = text.find("/-", k), text.find("-/", k)
                if b < 0:
                    k = n
                    break
                if 0 <= a < b:
                    depth, k = depth + 1, a + 2
                else:
                    depth, k = depth - 1, b + 2
            out.append(re.sub(r"[^\n]", " ", text[j:k]))
            i = k
        elif tok == '"':
            k = j + 1
            while k < n and text[k] != '"':
                k += 2 if text[k] == "\\" else 1
            out.append(text[j : k + 1])
            i = k + 1
        else:  # a quote: a character literal, or part of a name such as `h'`
            cm = CHAR_LIT.match(text, j)
            prev = text[j - 1] if j else " "
            if cm and not (prev.isalnum() or prev in "_'.!?"):
                out.append(cm.group())
                i = cm.end()
            else:
                out.append("'")
                i = j + 1
    return "".join(out)


GUARD = re.compile(r"(?<![\w#])#guard(?:_expr)?(?![\w])")
GUARD_MSGS = re.compile(r"(?<![\w#])#guard_msgs(?![\w])")
GUARD_CASE = re.compile(r"(?<![\w#])#guard_case(?![\w])")
DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)"
    r"[ \t]+)*(example|theorem|lemma)(?![\w'])",
    re.M,
)


def norm(text: str) -> str:
    return " ".join(text.split())


def span(code: str, start: int) -> str:
    """The command at START: to the next non-blank line indented no deeper than START's line."""
    line_start = code.rfind("\n", 0, start) + 1
    indent = len(code[line_start:start]) - len(code[line_start:start].lstrip())
    pos = code.find("\n", start)
    while pos >= 0:
        nxt = code.find("\n", pos + 1)
        line = code[pos + 1 : nxt if nxt >= 0 else len(code)]
        if line.strip() and len(line) - len(line.lstrip()) <= indent:
            return code[start:pos]
        pos = nxt
    return code[start:]


def lean_checks(package: str, path: str, rel: str, text: str) -> list[Check]:
    test = in_test_dir(rel)
    wanted = ("#guard", "example") + (("theorem", "lemma") if test else ())
    if not any(w in text for w in wanted):
        return []
    code = strip_lean_comments(text)
    found: list[Check] = []
    claims: set[str] = set()  # the names a case study's module header gives as its claims
    if test and "CaseStudies" in rel:
        header = re.search(r"/-!(.*?)-/", text, re.S)
        if header:
            claims = set(re.findall(r"`([^`\s]+)`", header.group(1)))

    def line_of(pos: int) -> int:
        return code.count("\n", 0, pos) + 1

    for m in GUARD_MSGS.finditer(code):
        body = span(code, m.start())
        wrapped = re.sub(r"^#guard_msgs\s*(\([^)]*\))?\s*in\b", "", body).strip()
        if not wrapped:  # `#guard_msgs in` alone on its line: the command below it
            k = code.find("\n", m.start())
            nxt = re.compile(r"\S").search(code, k if k >= 0 else len(code))
            wrapped = span(code, nxt.start()) if nxt else ""
        found.append(Check("#guard_msgs", package, path, line_of(m.start()), norm(wrapped)))
    for regex, kind in ((GUARD, "#guard"), (GUARD_CASE, "#guard_case")):
        for m in regex.finditer(code):
            found.append(Check(kind, package, path, line_of(m.start()), norm(span(code, m.start()))))
    for m in DECL.finditer(code):
        word = m.group(1)
        if word == "example":
            stmt = norm(span(code, m.start(1)))
            stmt = re.split(r":=|\bwhere\b", stmt, maxsplit=1)[0].strip()
            found.append(Check("example", package, path, line_of(m.start(1)), stmt))
        elif test:
            nm = re.match(r"\s*([^\s:({\[⦃]+)", code[m.end(1) :])
            if nm:
                name = nm.group(1)
                target = name in claims or name.rsplit(".", 1)[-1] in claims
                found.append(Check("theorem" if target else "test lemma", package, path,
                                   line_of(m.start(1)), name))
    return found


# --- other files ----------------------------------------------------------------------------------

SELF_TEST_DEF = re.compile(r"^def (\w*self_test\w*)\(", re.M)
HELPER_DEF = re.compile(r"^\s+def (\w+)\(\s*name\b", re.M)


def python_checks(package: str, path: str, text: str) -> list[Check]:
    found: list[Check] = []
    for m in SELF_TEST_DEF.finditer(text):
        end = re.compile(r"^\S", re.M).search(text, m.end())
        body = text[m.end() : end.start() if end else len(text)]
        helpers = set(HELPER_DEF.findall(body))
        if not helpers:
            continue
        call = re.compile(r"(?<![\w.])(" + "|".join(map(re.escape, helpers)) + r')\(\s*f?"([^"\n]+)"')
        base_line = text.count("\n", 0, m.end()) + 1
        for c in call.finditer(body):
            line = base_line + body.count("\n", 0, c.start())
            found.append(Check("script self-test", package, path, line, f"{m.group(1)}:{c.group(2)}"))
    return found


def tsv_keys(kind: str, package: str, path: str, text: str) -> list[Check]:
    """A row per check, its first column the identity; `#` lines and the column header skipped."""
    found = []
    header = True
    for i, line in enumerate(text.splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        if header:
            header = False
            continue
        found.append(Check(kind, package, path, i, line.split("\t", 1)[0]))
    return found


CARD_PROOF = re.compile(r"\{\s*id:\s*([^,}\s]+)")


def card_proofs(package: str, path: str, text: str) -> list[Check]:
    """A card's `proofs[].id`s, as hidden entries: the theorems that are a target, not a lemma."""
    m = re.search(r"^proofs:\n((?:[ \t]+.*\n?)*)", text, re.M)
    return [Check("_card proof", package, path, 0, i) for i in CARD_PROOF.findall(m.group(1))] if m else []


# --- one revision ---------------------------------------------------------------------------------


@dataclass
class Snapshot:
    checks: list[Check] = field(default_factory=list)


_CACHE: dict[tuple[str, str], list[Check]] = {}


def snapshot(root: Path, rev: str) -> Snapshot:
    pending: list[tuple[str, str, str, str]] = []  # (sha, path, package, how)
    snap = Snapshot()
    for sha, path in tree(root, rev):
        package = package_of(path)
        if package is None:
            continue
        rel = path[len(package) + 1 :]
        kind = file_kind(package, rel)
        if kind:
            name = PurePosixPath(rel).name if kind != "bench card" else "/".join(PurePosixPath(rel).parts[-2:])
            snap.checks.append(Check(kind, package, path, 0, name, alt=sha))
            if kind != "bench card":
                continue
        if (sha, path) in _CACHE:
            snap.checks.extend(_CACHE[(sha, path)])
            continue
        if kind == "bench card":
            pending.append((sha, path, package, "card"))
        elif path.endswith(".lean"):
            pending.append((sha, path, package, "lean"))
        elif path.endswith(".py"):
            pending.append((sha, path, package, "py"))
        elif package == "llvm2lean" and rel == "corpus/neg/manifest.tsv":
            pending.append((sha, path, package, "neg"))
    blobs = read_blobs(root, sorted({sha for sha, *_ in pending}))
    for sha, path, package, how in pending:
        text = blobs[sha]
        rel = path[len(package) + 1 :]
        if how == "lean":
            got = lean_checks(package, path, rel, text)
        elif how == "py":
            got = python_checks(package, path, text) if "self_test" in text else []
        elif how == "card":
            got = card_proofs(package, path, text)
        else:
            got = tsv_keys("neg case", package, path, text)
        _CACHE[(sha, path)] = got
        snap.checks.extend(got)
    # A test theorem a card lists among its proofs is a target theorem, as one its case study's header
    # names as its claim; the other test theorems are lemmas.
    targets = {c.key for c in snap.checks if c.kind == "_card proof"}
    snap.checks = [
        Check("theorem", c.package, c.path, c.line, c.key)
        if c.kind == "test lemma" and (c.key in targets or c.key.rsplit(".", 1)[-1] in targets) else c
        for c in snap.checks if c.kind != "_card proof"
    ]
    return snap


# --- the comparison -------------------------------------------------------------------------------


def lost_and_gained(base: list[Check], head: list[Check], ratio: float = REWRITE_RATIO) -> tuple[list[Check], list[Check], list[Check]]:
    """The checks of BASE that HEAD lacks and those of HEAD that BASE lacks, matched by identity
    across files (a move is no loss), then by the second identity (a file renamed unchanged)."""

    def by_key(items: list[Check], key) -> dict:
        groups: dict = defaultdict(list)
        for c in items:
            groups[key(c)].append(c)
        return groups

    def unmatched(a: list[Check], b: list[Check], key) -> tuple[list[Check], list[Check]]:
        ga, gb = by_key(a, key), by_key(b, key)
        out_a: list[Check] = []
        out_b: list[Check] = []
        for k in set(ga) | set(gb):
            xs, ys = ga.get(k, []), gb.get(k, [])
            if len(xs) == len(ys):
                continue
            # Prefer reporting instances from files whose own count of this check changed.
            cx = Counter(c.path for c in xs)
            cy = Counter(c.path for c in ys)
            if len(xs) > len(ys):
                out_a.extend(pick(xs, cx, cy, len(xs) - len(ys)))
            else:
                out_b.extend(pick(ys, cy, cx, len(ys) - len(xs)))
        return out_a, out_b

    def pick(items: list[Check], mine: Counter, theirs: Counter, count: int) -> list[Check]:
        surplus = {p: mine[p] - theirs.get(p, 0) for p in mine}
        chosen: list[Check] = []
        for c in reversed(items):  # the last instances in a file are the ones taken
            if len(chosen) < count and surplus.get(c.path, 0) > 0:
                chosen.append(c)
                surplus[c.path] -= 1
        for c in items:
            if len(chosen) < count and c not in chosen:
                chosen.append(c)
        return sorted(chosen, key=lambda c: (c.path, c.line))

    lost, gained = unmatched(base, head, lambda c: (c.kind, c.key))
    with_alt_lost = [c for c in lost if c.alt]
    with_alt_gained = [c for c in gained if c.alt]
    l2, g2 = unmatched(with_alt_lost, with_alt_gained, lambda c: (c.kind, c.alt))
    lost = [c for c in lost if not c.alt] + l2
    gained = [c for c in gained if not c.alt] + g2
    lost, gained, changed = rewrites(lost, gained, ratio)
    return sorted(lost, key=lambda c: (c.package, c.kind, c.path, c.line)), gained, changed




TOKEN = re.compile(r"[\w.'«»]+|[^\w\s]+")


def tokens(text: str) -> list[str]:
    """TEXT's tokens without its leading command word (`#guard`, `example`): what tells checks apart."""
    return TOKEN.findall(text)[1:]


def rewrites(lost: list[Check], gained: list[Check],
             ratio: float = REWRITE_RATIO) -> tuple[list[Check], list[Check], list[Check]]:
    """Split off the lost commands that were edited rather than removed: each paired with a gained
    command of the same kind in the same file whose text is close (difflib's ratio over their
    tokens at least RATIO), best pair first, each gained command absorbing at most one lost one,
    so that a deletion beside a similar new check stays a removal. Returns (removed, added, edited)."""
    pool: dict = defaultdict(list)
    for g in gained:
        if g.kind in REWRITE_KINDS:
            pool[(g.kind, g.path)].append(g)
    pairs = []
    for i, c in enumerate(lost):
        if c.kind not in REWRITE_KINDS:
            continue
        ct = tokens(c.key)
        for j, g in enumerate(pool.get((c.kind, c.path), [])):
            sm = difflib.SequenceMatcher(None, ct, tokens(g.key), autojunk=False)
            if sm.real_quick_ratio() >= ratio and sm.quick_ratio() >= ratio:
                r = sm.ratio()
                if r >= ratio:
                    pairs.append((-r, i, j, c, g))
    used_l: set = set()
    used_g: set = set()
    for _r, _i, _j, c, g in sorted(pairs, key=lambda p: p[:3]):
        if id(c) not in used_l and id(g) not in used_g:
            used_l.add(id(c))
            used_g.add(id(g))
    return ([c for c in lost if id(c) not in used_l], [g for g in gained if id(g) not in used_g],
            [c for c in lost if id(c) in used_l])


NAMED = re.compile(r"^\s*Checks-removed:\s*(.+?)\s+(?:—|--)\s+(\S.*)$", re.M)


def named_tokens(text: str) -> list[str]:
    return [m.group(1).strip().strip("`").strip() for m in NAMED.finditer(text)]


def is_named(c: Check, tokens: list[str]) -> bool:
    for t in tokens:
        if t in (c.key, c.path, c.label(), f"{c.path}:{c.key}"):
            return True
        if c.kind in FILE_KINDS and (c.path.endswith("/" + t) or c.key == t):
            return True
        if ":" in t:
            p, pre = t.split(":", 1)
            pre = norm(pre)
            if p and (c.path == p or c.path.endswith("/" + p)) and (pre == "*" or (pre and c.key.startswith(pre))):
                return True
    return False


def report(base_rev: str, head_rev: str, base: list[Check], head: list[Check], lost: list[Check],
           gained: list[Check], edited: list[Check], tokens: list[str], max_list: int) -> tuple[str, int]:
    cb = Counter((c.package, c.kind) for c in base)
    ch = Counter((c.package, c.kind) for c in head)
    cl = Counter((c.package, c.kind) for c in lost)
    cg = Counter((c.package, c.kind) for c in gained)
    ce = Counter((c.package, c.kind) for c in edited)
    named = [c for c in lost if is_named(c, tokens)]
    cn = Counter((c.package, c.kind) for c in named)
    unnamed = [c for c in lost if not is_named(c, tokens) and c.kind not in STRICT_IGNORES]
    lemmas = [c for c in lost if c.kind in STRICT_IGNORES]
    required = [c for c in lost if c.kind not in STRICT_IGNORES]
    keys = sorted(set(cb) | set(ch), key=lambda k: (k[0], KINDS.index(k[1])))
    head_line = (f"## Checks per package: {len(base)} at the base `{base_rev[:10]}`, "
                 f"{len(head)} at the head `{head_rev[:10]}`")
    lines = [head_line, ""]
    if lemmas:
        lines.append(f"{len(lemmas)} test lemmas removed (theorems no card or case-study header names as a "
                     "claim; listed below, never required to be named).")
        lines.append("")
    if required:
        lines.append(f"**{len(required)} checks removed, {len(unnamed)} of them not named** "
                     "(a `Checks-removed: <check> — <reason>` line in the PR body or a commit message names one).")
    else:
        lines.append("No check removed.")
    lines.append("")

    def table(rows) -> list[str]:
        out = ["| Package | Kind | Base | Head | Change | Removed | Named | Edited | Added |",
               "|---|---|---:|---:|---:|---:|---:|---:|---:|"]
        for k in rows:
            d = ch[k] - cb[k]
            out.append(f"| {k[0]} | `{k[1]}` | {cb[k]} | {ch[k]} | {d:+d} | {cl[k]} | {cn[k]} | {ce[k]} | {cg[k]} |")
        return out

    moved = [k for k in keys if cb[k] != ch[k] or cl[k] or cg[k] or ce[k]]
    if moved:
        lines += table(moved) + [""]
    lines += ["<details><summary>Every package and kind</summary>", ""] + table(keys) + ["", "</details>", ""]
    if required:
        lines.append("### Removed checks" + (f" (the first {max_list})" if len(required) > max_list else ""))
        lines.append("")
        for c in required[:max_list]:
            mark = "named" if c in named else "**not named**"
            label = c.label().replace("|", "\\|").replace("`", "'")
            lines.append(f"- {mark}: `{c.kind}` {label}")
        lines.append("")
    if lemmas:
        lines += [f"<details><summary>{len(lemmas)} test lemmas removed</summary>", ""]
        lines += [f"- `{c.kind}` " + c.label().replace("|", "\\|").replace("`", "'") for c in lemmas[:max_list]]
        lines += ["", "</details>", ""]
    if edited:
        lines += [f"<details><summary>{len(edited)} checks edited in place (text close to a new one in the "
                  "same file; no name needed)</summary>", ""]
        lines += [f"- `{c.kind}` " + c.label().replace("|", "\\|").replace("`", "'") for c in edited[:max_list]]
        lines += ["", "</details>", ""]
    return "\n".join(lines) + "\n", len(unnamed)


def run(root: Path, base: str, head: str, body: str, max_list: int, ratio: float = REWRITE_RATIO) -> tuple[str, int, list[Check]]:
    merge_base = git(root, "merge-base", base, head).decode().strip()
    head_sha = git(root, "rev-parse", head).decode().strip()
    messages = git(root, "log", "--format=%B", f"{merge_base}..{head_sha}").decode(errors="replace")
    sb, sh = snapshot(root, merge_base), snapshot(root, head_sha)
    lost, gained, edited = lost_and_gained(sb.checks, sh.checks, ratio)
    text, unnamed = report(merge_base, head_sha, sb.checks, sh.checks, lost, gained, edited,
                           named_tokens(body + "\n" + messages), max_list)
    return text, unnamed, lost


# --- self-test ------------------------------------------------------------------------------------


def self_test() -> int:
    errors: list[str] = []
    checks = 0

    def expect(name: str, got: object, want: object) -> None:
        nonlocal checks
        checks += 1
        if got != want:
            errors.append(f"{name}: got {got!r}, expected {want!r}")

    base_files = {
        "applications/app/App/Tests/A.lean": (
            "/-! `#guard` in a comment is no check -/\n"
            "#guard f 1 = 2\n#guard g 2 =\n  3\n"
            "-- #guard commented = out\n"
            "#guard heavy 20000 = true\n"
            "#guard evaluate (a0 + 6) == some plain\n"
            "theorem t_kept : True := trivial\n"
            "theorem t_gone : True := trivial\n"
            "theorem t_card : True := trivial\n"
            "example : 1 + 1 = 2 := rfl\n"
            "/-- info: 3 -/\n#guard_msgs in\n#eval 1 + 2\n"
            'def s := "-- not a comment"\n#guard s.length = 16\n'
        ),
        "applications/app/App/Tests/B.lean": "#guard moved 1 = 1\n#guard named 7 = 7\n",
        "applications/app/App/Tests/D.lean": "#guard fam 1 2 3 = ok\n#guard fam 1 9 9 = ok\n",
        "applications/app/App/Tests/CaseStudies/K.lean": (
            "/-! The claim: `K.cs_claim`. -/\ntheorem K.cs_claim : True := trivial\ntheorem cs_step : True := trivial\n"
        ),
        "llvm2lean/corpus/neg/manifest.tsv": "# built\nfile\tsha\ncorpus/neg/x.ll\t1\ncorpus/neg/y.ll\t2\n",
        "applications/svcomp/validation/ll/v.ll": "define void @v() { ret void }\n",
        "applications/svcomp/validation/verdicts.tsv": "name\tverdict\n",
        "llvm2lean/bench/b1/drivers/d.ll": "define void @d() { ret void }\n",
        "llvm2lean/corpus/stage0/a.ll": "define void @a() { ret void }\n",
        "llvm2lean/corpus/stage0/b.ll": "define void @b() { ret void }\n",
        "llvm2lean/corpus/stage1/expanded/c.ll": "define void @c() { ret void }\n",
        "llvm2lean/bench/cases/f1/gcd.yaml": (
            "name: gcd\nproofs:\n  - {id: t_card, kind: functional, status: proved}\nmutants:\n  - id: not_a_proof\n"
        ),
        "llvm2lean/LLVM2Lean/Lib.lean": "theorem lib_thm : True := trivial\n",
        "fvm/scripts/s.py": (
            "def self_test():\n    def expect(name, got, want):\n        pass\n"
            '    expect("one", 1, 1)\n    expect("two", 2, 2)\n'
        ),
    }
    head_files = dict(base_files)
    head_files["applications/app/App/Tests/A.lean"] = (
        "#guard f 1 = 2\n#guard   g 2 = 3\n"  # rewritten in layout only
        "theorem t_kept : True := by trivial\n"  # proof rewritten
        "example : 1 + 1 = 2 := by decide\n"
        "/-- info: 3 -/\n#guard_msgs in\n#eval 1 + 2\n"
        "#guard extra 0 = 0\n"  # added
        "#guard evaluate (a0 + 7) == some plain\n"  # edited
        'def s := "-- not a comment"\n#guard s.length = 16\n'
    )
    del head_files["applications/app/App/Tests/B.lean"]
    # One new check close to both old ones absorbs the closer only: the other stays removed.
    head_files["applications/app/App/Tests/D.lean"] = "#guard fam 1 2 4 = ok\n"
    head_files["applications/app/App/Tests/CaseStudies/K.lean"] = "/-! The claim: `K.cs_claim`. -/\n"
    head_files["llvm2lean/corpus/neg/manifest.tsv"] = "# built\nfile\tsha\ncorpus/neg/x.ll\t1\n"
    del head_files["applications/svcomp/validation/ll/v.ll"]
    del head_files["llvm2lean/bench/b1/drivers/d.ll"]
    head_files["applications/app/App/Tests/C.lean"] = "#guard moved 1 = 1\n"  # moved from B
    del head_files["llvm2lean/corpus/stage0/a.ll"]
    head_files["llvm2lean/corpus/stage0/sub/a2.ll"] = base_files["llvm2lean/corpus/stage0/a.ll"]  # renamed
    del head_files["llvm2lean/corpus/stage0/b.ll"]  # removed
    head_files["llvm2lean/corpus/stage1/expanded/c.ll"] = "define void @c() { unreachable }\n"  # changed
    head_files["fvm/scripts/s.py"] = (
        "def self_test():\n    def expect(name, got, want):\n        pass\n" '    expect("one", 1, 1)\n'
    )

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
                   GIT_COMMITTER_EMAIL="t@t")

        def commit(files: dict[str, str], message: str) -> str:
            for p in root.rglob("*"):
                if p.is_file() and ".git" not in p.parts:
                    p.unlink()
            for p, text in files.items():
                (root / p).parent.mkdir(parents=True, exist_ok=True)
                (root / p).write_text(text)
            for args in (["add", "-A"], ["-c", "commit.gpgsign=false", "commit", "-q", "-m", message]):
                subprocess.run(["git", "-C", tmp, *args], check=True, env=env, capture_output=True)
            return git(root, "rev-parse", "HEAD").decode().strip()

        subprocess.run(["git", "-C", tmp, "init", "-q"], check=True, capture_output=True)
        b = commit(base_files, "base")
        h = commit(head_files, "head\n\nChecks-removed: applications/app/App/Tests/B.lean:#guard named — replaced by C\n")
        body = ("Checks-removed: t_gone — duplicate of t_kept\n"
                "Checks-removed: b.ll — superseded\n"
                "Checks-removed: Tests/A.lean:#guard heavy - no reason separator, so not a naming line\n")
        text, unnamed, lost = run(root, b, h, body, 50)
        got = sorted((c.kind, c.key) for c in lost)
        expect("removed", got, sorted([
            ("#guard", "#guard heavy 20000 = true"),
            ("#guard", "#guard named 7 = 7"),
            ("test lemma", "t_gone"),
            ("theorem", "t_card"),
            ("theorem", "K.cs_claim"),
            ("test lemma", "cs_step"),
            ("#guard", "#guard fam 1 9 9 = ok"),
            ("neg case", "corpus/neg/y.ll"),
            ("validation case", "v.ll"),
            ("bench program", "d.ll"),
            ("difftest case", "b.ll"),
            ("script self-test", "self_test:two"),
        ]))
        expect("unnamed", unnamed, 8)
        expect("lemmas apart", "2 test lemmas removed" in text, True)
        expect("table", "| applications/app | `#guard` | 9 | 7 | -2 | 3 | 1 | 2 | 1 |" in text, True)
        expect("moved file", "a.ll" in text or "a2.ll" in text, False)
        sb = snapshot(root, b)
        expect("comments skipped", sum(c.kind == "#guard" for c in sb.checks), 9)
        expect("guard_msgs wraps", [c.key for c in sb.checks if c.kind == "#guard_msgs"], ["#eval 1 + 2"])
        expect("theorems outside tests", sorted(c.key for c in sb.checks if c.kind == "theorem"), ["K.cs_claim", "t_card"])
        expect("named by file:*", is_named(lost[0], [lost[0].path + ":*"]), True)
        expect("strip", strip_lean_comments("a /- b /- c -/ d -/ e -- f\n'\"' g"), "a                   e     \n'\"' g")
        expect("naming lines", named_tokens("Checks-removed: `x` — why\nChecks-removed: y — \n"), ["x"])

    for e in errors:
        print(f"check-counts self-test: {e}", file=sys.stderr)
    print(f"check-counts self-test: {checks - len(errors)}/{checks} passed")
    return 1 if errors else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", type=Path, default=ROOT)
    ap.add_argument("--base")
    ap.add_argument("--head")
    ap.add_argument("--body-file", type=Path)
    ap.add_argument("--summary", type=Path)
    ap.add_argument("--fail-unnamed", action="store_true")
    ap.add_argument("--max-list", type=int, default=300)
    ap.add_argument("--edit-ratio", type=float, default=REWRITE_RATIO)
    ap.add_argument("--self-test", action="store_true")
    opts = ap.parse_args()
    if opts.self_test:
        return self_test()
    if not (opts.base and opts.head):
        ap.error("--base and --head are required")
    try:
        body = opts.body_file.read_text(errors="replace") if opts.body_file else ""
        text, unnamed, _lost = run(opts.root, opts.base, opts.head, body, opts.max_list, opts.edit_ratio)
    except (Error, OSError) as e:
        print(f"check-counts: {e}", file=sys.stderr)
        return 2
    sys.stdout.write(text)
    if opts.summary:
        with opts.summary.open("a") as f:
            f.write(text)
    if opts.fail_unnamed and unnamed:
        print(f"check-counts: {unnamed} removed checks are not named", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
