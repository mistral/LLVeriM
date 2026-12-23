#!/usr/bin/env python3
"""List the texts that name each Lean declaration a change alters, and which of them it left alone.

Usage:
    python3 -I .github/scripts/texts-named.py --base REV [--head REV] [--root DIR]
        [--json FILE] [--summary FILE] [--pr-event FILE] [--reviewed FILE] [--fail-unreviewed]
    python3 -I .github/scripts/texts-named.py --self-test

Why: a claim says what its theorem proves, and its restatements move with it. A docstring, a
module header, a manual chapter or a guide that names a declaration restates part of what it
says; when a change alters the declaration's statement or definition, renames it or deletes it,
each of those texts may now be wrong, and the compiler checks none of them. This script lists
them on each pull request, so that the author reads each one.

What it compares: the files at `--head` (by default `HEAD`) against those at the merge base of
`--base` and `--head`, as `git diff BASE...HEAD` does.
  - The declarations: in each package's Lean sources (every `.lean` file outside a `docs/`
    folder and `.lake/`), each named `theorem`, `lemma`, `def`, `abbrev`, `instance`,
    `structure`, `inductive`, `class` (`class inductive`), `opaque` and `axiom`, with its name
    qualified by the enclosing `namespace`s. Its *statement* is its text up to the `:=`, `where`
    or first `|` at the top level (a `structure`, `class`, `inductive` or `axiom` is all
    statement); the rest is its *body*. Comments and the amount of white space do not count.
  - A change, for each declaration of a changed `.lean` file: *statement* (the statement
    differs), *definition* (a definition's body differs), *proof* (a theorem's proof differs
    only: listed, collapsed, since a proof says nothing a text restates), *renamed* (gone under
    its old name, and a declaration of the same statement and body appeared under a new one) and
    *deleted*, and *hypothesis* (the statement differs only by binders `(h : P := by tac)` it
    gained, a hypothesis with a default proof: listed last, collapsed). A declaration that moves
    file keeps its name and is not a change.
  - The texts, at `--head`: every comment of the Lean sources (docstrings, module headers,
    `--` and `/- -/` comments, one text per comment block); every paragraph of each file under a
    `docs/` folder (the manuals, Verso sources included); every paragraph of each `*.md` file
    (READMEs, `AGENTS.md`, `CONTRIBUTING.md`, bench cards and provenance notes). A text was
    *touched* when the change edits a line of it.
  - Naming: a whole identifier in the text equal to the declaration's qualified name or to one
    of its dotted suffixes (`Gep.gep` names `LLVM2Lean.IR.Gep.gep`); a dotted identifier that
    is some other declaration's name does not name this one. The last component alone (`gep`)
    names the declaration only when no other declaration of the repository ends with it, it has
    at least `MIN_BARE` characters and is not in `IGNORE`, and it is set as code (inside
    backquotes) or looks like an identifier, not a word (an underscore, a digit, a prime or a
    capital after the first letter). A possessive (`gep's`) counts.
  - A statement or definition change also lists the declaration's own docstring when the change
    left it alone: the first restatement to check.

Reviewed pairs: a line `Texts-reviewed: NAME [PATH[:LINE] ...]` in the pull request's body
(`--pr-event`, the event file GitHub Actions gives), in a commit message of the change, or in the
file `--reviewed`, records that the author read the texts that name `NAME` (a qualified name or a
dotted suffix of one; `NS.*`, every declaration of a namespace `NS`, for a change that alters many
statements alike; `*`, every declaration) and found them right: all of them, or those of the paths
given (a path alone covers each text of that file; `PATH:LINE`, the text that starts or holds that
line).

Output: a Markdown report on stdout, or appended to `--summary` (the job summary,
`$GITHUB_STEP_SUMMARY`), grouped by declaration; with `--json`, the same as JSON. Exits 0, unless
`--fail-unreviewed` is set and a declaration whose statement changed, or that was renamed or
deleted, is named by a text the change left alone and no reviewed pair covers: then 1. That strict
mode leaves out the *hypothesis* changes (the default proof discharges the new hypothesis at every
use) and the types (`structure`, `inductive`, `class`), whose texts mostly mention them in
passing. Exits 2 on an error (git failing, a revision missing), with the reason on stderr.

`--self-test` builds a two-commit repository in a temporary directory (a changed statement, a
changed definition, a proof-only change, a rename, a deletion, a short name, a docstring, a
manual and a README naming them, a touched text, a reviewed pair) and checks the result. Python
3.11 standard library and git only; safe under `python3 -I`.
"""

import sys

if sys.version_info < (3, 11):
    sys.exit(f"texts-named: needs Python 3.11 or later, not {sys.version.split()[0]}")

import argparse  # noqa: E402
import bisect  # noqa: E402
import json  # noqa: E402
import os  # noqa: E402
import re  # noqa: E402
import subprocess  # noqa: E402
import tempfile  # noqa: E402
from dataclasses import dataclass, field  # noqa: E402
from pathlib import Path  # noqa: E402

TOP = Path(__file__).resolve().parents[2]
# A last component alone names a declaration only from this many characters on.
MIN_BARE = 4
# Last components too generic to name one declaration on their own, whatever their spelling.
IGNORE = frozenset(
    """default instance toString repr ext mk map bind pure run step eval init get set size length
    apply simp decide refl trans symm comm assoc zero succ pred add sub mul div mod neg true false
    none some error val mem load store read write empty insert erase find lookup update
    induction cases left right base next prev push pop exit main test spec impl proof lemma
    theorem fold foldl foldr filter state value result valid inv wf sound complete""".split()
)
# The longest list of texts the report shows for one declaration; the JSON has them all.
MAX_SHOWN = 25
# GitHub truncates a job summary past 1 MiB.
MAX_SUMMARY = 900_000

KINDS = (
    r"theorem|lemma|def|abbrev|instance|structure|inductive|class(?:[ \t]+inductive)?|opaque|axiom"
)
MODIFIERS = (
    r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local|public|meta)[ \t]+)*"
)
ATTRS = r"(?:@\[[^\]]*\][ \t\n]*)*"
HEADER = re.compile(
    rf"^[ \t]*{ATTRS}{MODIFIERS}(?P<kind>{KINDS})\b[ \t]*(?:\(priority[^)]*\)[ \t]*)?"
    r"(?P<name>«[^»]+»|[^\W\d][\w'!?.«»]*)?",
    re.M,
)
# Commands that end the declaration before them, at the start of a line.
COMMAND = re.compile(
    r"^(?:@\[|namespace\b|end\b|section\b|open\b|variable\b|universe\b|set_option\b|attribute\b|"
    r"#|macro\b|macro_rules\b|syntax\b|elab\b|notation\b|infixl?r?\b|prefix\b|postfix\b|mutual\b|"
    r"import\b|deriving\b|initialize\b|add_decl_doc\b|example\b|"
    r"(?:noncomputable|public|private|protected|scoped|local|meta)\b)",
    re.M,
)
SCOPE = re.compile(
    r"^[ \t]*(?:(?P<ns>namespace)[ \t]+(?P<nsname>\S+)|"
    r"(?:(?:noncomputable|public|private|@\[[^\]]*\])[ \t]+)*(?P<sec>section|mutual)\b|"
    r"(?P<end>end)\b)",
    re.M,
)
WHOLE = ("structure", "inductive", "class", "axiom")
PROOFS = ("theorem", "lemma")
TYPES = ("structure", "inductive", "class")
# The changes the report shows collapsed, and those the strict mode checks.
COLLAPSED = ("proof", "hypothesis")
STRICT = ("statement", "renamed", "deleted")
IDENT = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
CODE_SPAN = re.compile(r"`[^`\n]*`")
REVIEWED = re.compile(r"^[ \t>*-]*Texts-reviewed:[ \t]*(\S+)(.*)$", re.M)


class GitError(Exception):
    pass


def git(root: Path, *args: str, data: bytes | None = None) -> bytes:
    proc = subprocess.run(
        ["git", "-C", str(root), *args], input=data, capture_output=True, check=False
    )
    if proc.returncode != 0:
        raise GitError(f"git {' '.join(args)}: {proc.stderr.decode(errors='replace').strip()}")
    return proc.stdout


def is_doc(path: str) -> bool:
    return "/docs/" in f"/{path}"


def is_source(path: str) -> bool:
    return path.endswith(".lean") and not is_doc(path) and "/.lake/" not in f"/{path}"


def is_text(path: str) -> bool:
    if "/.lake/" in f"/{path}":
        return False
    return path.endswith(".lean") or path.endswith(".md") or is_doc(path)


def read_tree(root: Path, rev: str, want) -> dict[str, str]:
    """The files of `rev` whose path `want` accepts, decoded, read through one `cat-file`."""
    entries = []
    for rec in git(root, "ls-tree", "-r", "-z", rev).split(b"\0"):
        if not rec:
            continue
        meta, path = rec.split(b"\t", 1)
        _mode, kind, sha = meta.split()
        p = path.decode()
        if kind == b"blob" and want(p):
            entries.append((p, sha))
    if not entries:
        return {}
    out = git(root, "cat-file", "--batch", data=b"\n".join(s for _, s in entries) + b"\n")
    files, pos = {}, 0
    for p, _ in entries:
        nl = out.index(b"\n", pos)
        size = int(out[pos:nl].split()[2])
        content = out[nl + 1 : nl + 1 + size]
        pos = nl + 1 + size + 1
        if b"\0" in content[:8000]:
            continue
        files[p] = content.decode("utf-8", errors="replace")
    return files


# ---------------------------------------------------------------------------------------------
# Lean sources: comments, code and declarations


@dataclass
class Unit:
    """A text: a comment block of a Lean source or a paragraph of a document."""

    path: str
    start: int  # first line, 1-based
    end: int  # last line
    kind: str  # docstring, module doc, comment, paragraph
    text: str
    owner: str | None = None  # the declaration a docstring documents


@dataclass
class Decl:
    qname: str
    kind: str
    path: str
    line: int
    stmt: str
    body: str
    doc: Unit | None = None


def line_starts(text: str) -> list[int]:
    return [0] + [m.end() for m in re.finditer("\n", text)]


def split_comments(path: str, text: str) -> tuple[str, list[Unit]]:
    """The code of a Lean file, comments blanked (newlines kept), and its comment blocks."""
    starts = line_starts(text)
    lineno = lambda off: bisect.bisect_right(starts, off)  # noqa: E731
    code = list(text)
    units: list[Unit] = []
    scan = re.compile(r"/-|--|\"|'\"'")
    block = re.compile(r"/-|-/")
    pos, last_line_comment = 0, None
    while True:
        m = scan.search(text, pos)
        if not m:
            break
        tok, s = m.group(), m.start()
        if tok == "'\"'":
            pos = m.end()
            continue
        if tok == '"':
            e = re.compile(r'(?:[^"\\]|\\.)*"', re.S).match(text, s + 1)
            pos = e.end() if e else len(text)
            continue
        if tok == "--":
            e = text.find("\n", s)
            e = len(text) if e < 0 else e
            ln = lineno(s)
            if last_line_comment is not None and last_line_comment.end == ln - 1:
                last_line_comment.end = ln
                last_line_comment.text += "\n" + text[s + 2 : e]
            else:
                last_line_comment = Unit(path, ln, ln, "comment", text[s + 2 : e])
                units.append(last_line_comment)
        else:
            depth, q = 1, s + 2
            while depth:
                b = block.search(text, q)
                if not b:
                    q = len(text)
                    break
                depth += 1 if b.group() == "/-" else -1
                q = b.end()
            e = q
            kind = {"-": "docstring", "!": "module doc"}.get(text[s + 2 : s + 3], "comment")
            units.append(Unit(path, lineno(s), lineno(max(s, e - 1)), kind, text[s:e]))
        for i in range(s, e):
            if code[i] != "\n":
                code[i] = " "
        pos = e
    return "".join(code), units


def split_statement(kind: str, rest: str) -> tuple[str, str]:
    """A declaration's text after its name, cut at its top-level `:=`, `where` or `|`."""
    if kind.split()[0] in WHOLE:
        return rest, ""
    depth = 0
    i, n = 0, len(rest)
    while i < n:
        c = rest[i]
        if c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth -= 1
        elif depth <= 0:
            if rest.startswith(":=", i):
                return rest[:i], rest[i + 2 :]
            if c == "|" and rest[:i].rstrip(" \t").endswith("\n"):
                return rest[:i], rest[i:]
            if (
                rest.startswith("where", i)
                and (i == 0 or not (rest[i - 1].isalnum() or rest[i - 1] in "_'."))
                and (i + 5 == n or not (rest[i + 5].isalnum() or rest[i + 5] in "_'"))
            ):
                return rest[:i], rest[i + 5 :]
        i += 1
    return rest, ""


def norm(s: str) -> str:
    return " ".join(s.split())


def without_autoparams(stmt: str) -> str:
    """A statement without its binders `(h : P := by tac)`: hypotheses with a default proof."""
    out, i, n = [], 0, len(stmt)
    while i < n:
        if stmt[i] != "(":
            out.append(stmt[i])
            i += 1
            continue
        depth, j = 0, i
        while j < n:
            depth += stmt[j] in "([{⟨⦃"
            depth -= stmt[j] in ")]}⟩⦄"
            j += 1
            if depth == 0:
                break
        group = stmt[i:j]
        if not re.search(r":=\s*by\b", group):
            out.append(group)
        i = j
    return norm("".join(out))


def parse_lean(path: str, text: str) -> tuple[list[Decl], list[Unit]]:
    code, units = split_comments(path, text)
    starts = line_starts(code)
    lineno = lambda off: bisect.bisect_right(starts, off)  # noqa: E731
    heads = list(HEADER.finditer(code))
    bounds = sorted({m.start() for m in heads} | {m.start() for m in COMMAND.finditer(code)})
    scopes = sorted(SCOPE.finditer(code), key=lambda m: m.start())
    stack: list[list[str] | None] = []
    si = 0
    decls: list[Decl] = []
    docs = sorted((u for u in units if u.kind == "docstring"), key=lambda u: u.end)
    for m in heads:
        while si < len(scopes) and scopes[si].start() < m.start():
            sc = scopes[si]
            si += 1
            if sc.group("ns"):
                stack.append(sc.group("nsname").split("."))
            elif sc.group("sec"):
                stack.append(None)
            elif sc.group("end") and stack:
                stack.pop()
        name, kind = m.group("name"), m.group("kind")
        if not name:
            continue
        name = name.rstrip(".")
        if kind == "instance" and name in ("priority",):
            continue
        k = bisect.bisect_right(bounds, m.end())
        stop = bounds[k] if k < len(bounds) else len(code)
        stmt, body = split_statement(kind, code[m.end() : stop])
        if name.startswith("_root_."):
            qname = name[len("_root_.") :]
        else:
            qname = ".".join([c for part in stack if part for c in part] + [name])
        decls.append(Decl(qname, kind, path, lineno(m.start("kind")), norm(stmt), norm(body)))
    # A docstring documents the declaration whose header follows it with only attributes between.
    hstarts = [m.start() for m in heads]
    by_start = {}
    di = 0
    for m in heads:
        if m.group("name"):
            by_start[m.start()] = (
                decls[di] if di < len(decls) and decls[di].line == lineno(m.start("kind")) else None
            )
            if by_start[m.start()] is not None:
                di += 1
    for u in docs:
        off = starts[u.end - 1] if u.end - 1 < len(starts) else len(code)
        k = bisect.bisect_left(hstarts, off)
        if k < len(hstarts):
            d = by_start.get(hstarts[k])
            between = code[off : heads[k].start("kind")]
            if d is not None and re.fullmatch(rf"[\s]*{ATTRS}{MODIFIERS}[\s]*", between):
                d.doc = u
                u.owner = d.qname
    return decls, units


def paragraphs(path: str, text: str) -> list[Unit]:
    """The paragraphs of a document. In a Verso source (a `.lean` file under `docs/`), the code
    blocks are Lean that the manual's build checks: only their `--` comments are text."""
    lines = text.split("\n")
    if path.endswith(".lean"):
        fence = False
        for i, line in enumerate(lines):
            if line.lstrip().startswith("```"):
                fence = not fence
                lines[i] = ""
            elif fence:
                c = line.find("--")
                lines[i] = line[c:] if c >= 0 else ""
    units, cur, start = [], [], 0
    for i, line in enumerate(lines, 1):
        if line.strip():
            if not cur:
                start = i
            cur.append(line)
        elif cur:
            units.append(Unit(path, start, i - 1, "paragraph", "\n".join(cur)))
            cur = []
    if cur:
        units.append(Unit(path, start, start + len(cur) - 1, "paragraph", "\n".join(cur)))
    return units


# ---------------------------------------------------------------------------------------------
# Naming


def suffixes(qname: str) -> list[str]:
    parts = qname.split(".")
    return [".".join(parts[i:]) for i in range(len(parts))]


def looks_like_identifier(name: str) -> bool:
    return (
        "_" in name
        or "'" in name
        or any(c.isdigit() for c in name)
        or any(c.isupper() for c in name[1:])
        or not name.isascii()
    )


class Index:
    """Every declaration name of the head, by dotted suffix, to tell one name from another."""

    def __init__(self, qnames):
        self.by_suffix: dict[str, set[str]] = {}
        for q in qnames:
            for s in suffixes(q):
                self.by_suffix.setdefault(s, set()).add(q)

    def resolves(self, token: str) -> bool:
        return token in self.by_suffix

    def unique_last(self, last: str) -> bool:
        return len(self.by_suffix.get(last, ())) <= 1


@dataclass
class Occurrence:
    unit: int
    token: str
    line: int
    code: bool


def occurrences(units: list[Unit]) -> dict[str, list[Occurrence]]:
    """Each identifier of each text, by its last component (and that of its possessive form)."""
    occ: dict[str, list[Occurrence]] = {}
    for ui, u in enumerate(units):
        for li, line in enumerate(u.text.split("\n")):
            spans = [(c.start(), c.end()) for c in CODE_SPAN.finditer(line)]
            for m in IDENT.finditer(line):
                tok = m.group()
                # A command-line flag (`--assumptions`) or a part of a path (`IR/Sem/Gep.lean`).
                if (
                    line[m.start() - 1 : m.start()] in ("-", "/")
                    or line[m.end() : m.end() + 1] == "/"
                ):
                    continue
                code = any(a < m.start() < b for a, b in spans)
                o = Occurrence(ui, tok, u.start + li, code)
                for form in {tok, strip_possessive(tok)}:
                    occ.setdefault(form.rsplit(".", 1)[-1], []).append(o)
    return occ


def strip_possessive(tok: str) -> str:
    if tok.endswith("'s"):
        return tok[:-2]
    return tok.rstrip("'")


def names(q: str, o: Occurrence, index: Index) -> bool:
    """Whether the identifier `o` names the declaration `q`."""
    forms = [o.token]
    if not index.resolves(o.token) and strip_possessive(o.token) != o.token:
        forms.append(strip_possessive(o.token))
    last = q.rsplit(".", 1)[-1]
    for f in forms:
        if "." in f:
            if q == f or q.endswith("." + f):
                return True
            qual = f.rsplit(".", 1)[0]
            if (
                index.resolves(f)
                or f.rsplit(".", 1)[-1] != last
                or "." in qual
                or not qual[0].islower()
            ):
                continue
            # A field of a variable (`s.mem`): judge the last component alone. A qualifier that
            # is a namespace or module (`Value.PVal`) names something else.
        elif f != last:
            continue
        if (
            len(last) >= MIN_BARE
            and last not in IGNORE
            and index.unique_last(last)
            and (o.code or looks_like_identifier(last))
        ):
            return True
    return False


# ---------------------------------------------------------------------------------------------
# The comparison


@dataclass
class Change:
    decl: Decl  # the base's declaration (the head's for a statement, definition or proof change)
    change: str  # statement, definition, proof, renamed, deleted, hypothesis
    new_name: str | None = None
    texts: list[dict] = field(default_factory=list)


def changed_lines(root: Path, base: str, head: str) -> dict[str, set[int]]:
    out = git(root, "diff", "-U0", "--no-color", "--no-renames", base, head).decode(
        errors="replace"
    )
    lines: dict[str, set[int]] = {}
    path = None
    for ln in out.split("\n"):
        if ln.startswith("+++ "):
            path = ln[6:] if ln.startswith("+++ b/") else None
        elif ln.startswith("@@") and path:
            m = re.match(r"@@ -\S+ \+(\d+)(?:,(\d+))? @@", ln)
            c, d = int(m.group(1)), int(m.group(2) if m.group(2) is not None else 1)
            s = lines.setdefault(path, set())
            s.update(range(c, c + d) if d else (c, c + 1))
    return lines


def parse_reviewed(text: str) -> list[tuple[str, list[str]]]:
    return [(m.group(1), m.group(2).split()) for m in REVIEWED.finditer(text)]


def is_reviewed(pairs, qname: str, unit: Unit) -> bool:
    for name, paths in pairs:
        if name == "*" or name.endswith(".*"):
            prefix = name[:-1]
            if not (name == "*" or qname.startswith(prefix) or ("." + prefix) in qname):
                continue
        elif not (qname == name or qname.endswith("." + name)):
            continue
        if not paths:
            return True
        for p in paths:
            path, _, line = p.partition(":")
            if path == unit.path and (
                not line or (line.isdigit() and unit.start <= int(line) <= unit.end)
            ):
                return True
    return False


def analyse(root: Path, base: str, head: str, reviewed_text: str = "") -> list[Change]:
    old = git(root, "merge-base", base, head).decode().strip()
    diff_names = (
        git(root, "diff", "--name-only", "--no-renames", "-z", old, head).decode().split("\0")
    )
    changed = {p for p in diff_names if p and is_source(p)}
    old_files = read_tree(root, old, lambda p: p in changed)
    head_files = read_tree(root, head, is_text)

    def decls_of(files):
        out = {}
        for p, t in files.items():
            for d in parse_lean(p, t)[0]:
                out.setdefault(d.qname, d)
        return out

    olds = decls_of(old_files)
    units: list[Unit] = []
    head_decls: dict[str, Decl] = {}
    for p, t in sorted(head_files.items()):
        if is_source(p):
            ds, us = parse_lean(p, t)
            units.extend(us)
            for d in ds:
                head_decls.setdefault(d.qname, d)
        else:
            units.extend(paragraphs(p, t))
    news = {q: d for q, d in head_decls.items() if d.path in changed}

    changes: list[Change] = []
    added = {q: d for q, d in news.items() if q not in olds}
    sig = lambda d: (d.kind, d.stmt.replace(d.qname.rsplit(".", 1)[-1], "\0"), d.body)  # noqa: E731
    added_by_sig: dict = {}
    for d in added.values():
        added_by_sig.setdefault(sig(d), []).append(d)
    for q, d in olds.items():
        n = head_decls.get(q)
        if n is not None:
            if n.stmt != d.stmt:
                same = without_autoparams(n.stmt) == without_autoparams(d.stmt)
                changes.append(
                    Change(n, "hypothesis" if same and n.body == d.body else "statement")
                )
            elif n.body != d.body:
                changes.append(Change(n, "proof" if n.kind in PROOFS else "definition"))
            continue
        twins = added_by_sig.get(sig(d))
        if twins:
            changes.append(Change(d, "renamed", twins.pop(0).qname))
        else:
            changes.append(Change(d, "deleted"))

    index = Index(list(head_decls) + [c.decl.qname for c in changes])
    occ = occurrences(units)
    touched = changed_lines(root, old, head)
    commits = git(root, "log", "--format=%B", f"{old}..{head}").decode(errors="replace")
    pairs = parse_reviewed(reviewed_text + "\n" + commits)
    for c in changes:
        q = c.decl.qname
        seen: dict[int, int] = {}
        own = (
            head_decls.get(q).doc
            if c.change in ("statement", "definition", "hypothesis") and q in head_decls
            else None
        )
        for o in occ.get(q.rsplit(".", 1)[-1], ()):
            u = units[o.unit]
            if (
                o.unit in seen
                or u is own
                or (u.owner is None and u.path == c.decl.path and c.change == "proof")
            ):
                continue
            if names(q, o, index):
                seen[o.unit] = o.line
        hits = [(own, own.start)] if own is not None else []
        hits += [(units[i], ln) for i, ln in seen.items()]
        for u, ln in hits:
            t = touched.get(u.path, set())
            c.texts.append(
                {
                    "path": u.path,
                    "line": ln,
                    "start": u.start,
                    "end": u.end,
                    "kind": "own docstring" if u is own else u.kind,
                    "owner": u.owner,
                    "touched": any(u.start <= x <= u.end for x in t),
                    "reviewed": is_reviewed(pairs, q, u),
                    "_unit": u,
                }
            )
        c.texts.sort(key=lambda x: (x["kind"] != "own docstring", x["path"], x["line"]))
    order = {"statement": 0, "renamed": 1, "deleted": 2, "definition": 3, "proof": 4}
    order["hypothesis"] = 5
    changes.sort(key=lambda c: (order[c.change], c.decl.path, c.decl.line))
    return changes


def failing(changes: list[Change]) -> list[tuple[Change, dict]]:
    return [
        (c, t)
        for c in changes
        if c.change in STRICT and c.decl.kind.split()[0] not in TYPES
        for t in c.texts
        if not t["touched"] and not t["reviewed"]
    ]


# ---------------------------------------------------------------------------------------------
# Output


def snippet(t: dict, width: int = 110) -> str:
    u: Unit = t["_unit"]
    line = (
        u.text.split("\n")[t["line"] - u.start]
        if 0 <= t["line"] - u.start < u.text.count("\n") + 1
        else ""
    )
    line = " ".join(line.replace("|", "\\|").replace("`", "'").split())
    return line if len(line) <= width else line[: width - 1] + "…"


def describe(t: dict) -> str:
    where = f"`{t['path']}:{t['line']}`"
    if t["kind"] == "docstring" and t["owner"]:
        return f"docstring of `{t['owner']}`, {where}"
    return f"{t['kind']}, {where}"


def report(changes: list[Change], base: str, head: str) -> str:
    named = [c for c in changes if c.texts]
    out = ["## Texts that name a changed declaration", ""]
    counts = {}
    for c in changes:
        counts[c.change] = counts.get(c.change, 0) + 1
    untouched = sum(
        1 for c in changes if c.change not in COLLAPSED for t in c.texts if not t["touched"]
    )
    out.append(
        f"Between `{base[:12]}` and `{head[:12]}`: "
        + (", ".join(f"{n} {k}" for k, n in counts.items()) or "no declaration changed")
        + f". {untouched} texts the change left alone name a declaration whose statement or "
        "definition changed, or that was renamed or deleted: check that each still says what "
        "the declaration does, or record it as reviewed with a line "
        "`Texts-reviewed: NAME [PATH[:LINE] ...]` in the pull request's body."
    )
    heads = {
        "statement": "statement changed",
        "renamed": "renamed",
        "deleted": "deleted",
        "definition": "definition changed",
        "proof": "proof changed only",
        "hypothesis": "hypothesis added with a default proof",
    }
    for c in named:
        left = [t for t in c.texts if not t["touched"]]
        n_touched = len(c.texts) - len(left)
        title = (
            f"`{c.decl.qname}` ({c.decl.kind}, `{c.decl.path}:{c.decl.line}`): {heads[c.change]}"
        )
        if c.new_name:
            title += f" to `{c.new_name}`"
        title += f"; {len(c.texts)} texts name it, {len(left)} untouched"
        if n_touched:
            title += f", {n_touched} touched"
        body = []
        for t in left[:MAX_SHOWN]:
            mark = " (reviewed)" if t["reviewed"] else ""
            body.append(f"- {describe(t)}{mark}: {snippet(t)}")
        if len(left) > MAX_SHOWN:
            body.append(f"- … and {len(left) - MAX_SHOWN} more")
        if c.change in COLLAPSED or not left:
            out += ["", f"<details><summary>{title}</summary>", "", *body, "", "</details>"]
        else:
            out += ["", f"### {title}", "", *body]
    text = "\n".join(out) + "\n"
    if len(text) > MAX_SUMMARY:
        text = text[:MAX_SUMMARY] + "\n\n(truncated: the full list is in the job's JSON)\n"
    return text


def as_json(changes: list[Change]) -> list[dict]:
    return [
        {
            "name": c.decl.qname,
            "kind": c.decl.kind,
            "path": c.decl.path,
            "line": c.decl.line,
            "change": c.change,
            "new_name": c.new_name,
            "texts": [{k: v for k, v in t.items() if not k.startswith("_")} for t in c.texts],
        }
        for c in changes
    ]


# ---------------------------------------------------------------------------------------------
# Self-test


SELF_BASE = {
    "fvm/FVM/A.lean": """namespace FVM
/-- `foo_stmt` says one is one. -/
theorem foo_stmt : 1 = 1 := rfl
/-- The base value. -/
@[simp] def barBody : Nat := 1
theorem oldName_x : 2 = 2 := rfl
def gone_decl : Nat := 3
theorem proofOnly : 3 = 3 := rfl
/-- `withScope_x` holds. -/
theorem withScope_x (n : Nat) : n = n := rfl
def run : Nat := 0
def uniq_helper : Nat := 0
structure Shape where
  width : Nat
end FVM
""",
    "fvm/FVM/B.lean": """/-!
# B
Uses `FVM.foo_stmt` and `barBody`; the run of `proofOnly`.
-/
namespace FVM
/-- Like `foo_stmt`, but run twice; see `Other.uniq_helper`, and `Shape`'s width. -/
theorem uses : True := trivial
-- run once more: uniq_helper is not the word here, and `run` is too generic.
end FVM
""",
    "fvm/FVM/C.lean": """namespace Other
def uniq_helper : Nat := 7
end Other
""",
    "fvm/docs/Manual.lean": """#doc (Manual) "M" =>

The theorem `oldName_x` states that two is two.

Then {name}`foo_stmt` follows.

```lean
-- barBody's value, checked:
#guard foo_stmt = foo_stmt
```
""",
    "README.md": """# Readme

gone_decl is the third. `Value.foo_stmt`, `--foo_stmt` and `A/foo_stmt/x` are not it.

`FVM.uniq_helper` is zero; barBody is one.
""",
}
SELF_HEAD = {
    **SELF_BASE,
    "fvm/FVM/A.lean": """namespace FVM
/-- `foo_stmt` says one is one. -/
theorem foo_stmt : 1 + 0 = 1 := rfl
/-- The base value. -/
@[simp] def barBody : Nat :=
  2
theorem newName_x : 2 = 2 := rfl
theorem proofOnly : 3 = 3 := by decide
/-- `withScope_x` holds. -/
theorem withScope_x (n : Nat) (_ : 0 < 1 := by decide) : n = n := rfl
def run : Nat := 1
def uniq_helper : Nat := 1
structure Shape where
  width : Nat
  height : Nat
end FVM
""",
    "README.md": """# Readme

gone_decl was the third; it is gone. `Value.foo_stmt`, `--foo_stmt` and `A/foo_stmt/x` are not it.

`FVM.uniq_helper` is zero; barBody is one.
""",
}


def self_test() -> int:
    failures = []

    def check(what, got, want):
        if got != want:
            failures.append(f"{what}: got {got!r}, want {want!r}")

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        g = lambda *a: git(  # noqa: E731
            root,
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@t",
            "-c",
            "commit.gpgsign=false",
            "-c",
            "core.hooksPath=/dev/null",
            *a,
        )
        g("init", "-q", "-b", "main")
        for files, msg in (
            (SELF_BASE, "base"),
            (SELF_HEAD, "head\n\nTexts-reviewed: oldName_x fvm/docs/Manual.lean:3\n"),
        ):
            for p, t in files.items():
                (root / p).parent.mkdir(parents=True, exist_ok=True)
                (root / p).write_text(t)
            g("add", "-A")
            g("commit", "-q", "-m", msg)
        changes = analyse(root, "HEAD~1", "HEAD")
        got = {
            c.decl.qname: (
                c.change,
                c.new_name,
                sorted(
                    (t["path"], t["start"], t["kind"], t["touched"], t["reviewed"]) for t in c.texts
                ),
            )
            for c in changes
        }
        A, B, M, R = "fvm/FVM/A.lean", "fvm/FVM/B.lean", "fvm/docs/Manual.lean", "README.md"
        want = {
            "FVM.foo_stmt": (
                "statement",
                None,
                sorted(
                    [
                        (A, 2, "own docstring", False, False),
                        (B, 1, "module doc", False, False),
                        (B, 6, "docstring", False, False),
                        (M, 5, "paragraph", False, False),
                    ]
                ),
            ),
            "FVM.barBody": (
                "definition",
                None,
                sorted(
                    [
                        (A, 4, "own docstring", False, False),
                        (B, 1, "module doc", False, False),
                        (M, 8, "paragraph", False, False),
                        (R, 5, "paragraph", False, False),
                    ]
                ),
            ),
            "FVM.oldName_x": ("renamed", "FVM.newName_x", [(M, 3, "paragraph", False, True)]),
            "FVM.gone_decl": ("deleted", None, [(R, 3, "paragraph", True, False)]),
            "FVM.proofOnly": ("proof", None, [(B, 1, "module doc", False, False)]),
            "FVM.run": ("definition", None, []),
            "FVM.uniq_helper": ("definition", None, [(R, 5, "paragraph", False, False)]),
            "FVM.Shape": ("statement", None, [(B, 6, "docstring", False, False)]),
            "FVM.withScope_x": ("hypothesis", None, [(A, 9, "own docstring", False, False)]),
        }
        check("changes", sorted(got), sorted(want))
        for q in want:
            check(q, got.get(q), want[q])
        fail = failing(changes)
        check("unreviewed", sorted({c.decl.qname for c, _ in fail}), ["FVM.foo_stmt"])
        reviewed = analyse(
            root,
            "HEAD~1",
            "HEAD",
            "Texts-reviewed: foo_stmt\n- Texts-reviewed: Shape fvm/FVM/B.lean\n",
        )
        check("unreviewed with the PR body's pairs", failing(reviewed), [])
        by_ns = analyse(root, "HEAD~1", "HEAD", "Texts-reviewed: FVM.*\n")
        check("unreviewed with a namespace's pair", failing(by_ns), [])
        other_ns = analyse(root, "HEAD~1", "HEAD", "Texts-reviewed: Other.*\n")
        check("unreviewed with another namespace's pair", len(failing(other_ns)), len(fail))
        md = report(changes, "a" * 40, "b" * 40)
        check(
            "report heads",
            "### `FVM.foo_stmt` (theorem, `fvm/FVM/A.lean:3`): statement changed" in md,
            True,
        )
        check("proof collapsed", "<details><summary>`FVM.proofOnly`" in md, True)
        check(
            "hypothesis collapsed",
            "<details><summary>`FVM.withScope_x` (theorem, `fvm/FVM/A.lean:10`): hypothesis added"
            in md,
            True,
        )
        check("hypothesis last", md.rfind("withScope_x") > md.rfind("proofOnly"), True)
        check(
            "without_autoparams",
            without_autoparams("(a : T) (_ : P (x) := by simp) : Q"),
            "(a : T) : Q",
        )
        # A comment block, a docstring's owner, a statement split.
        _code, units = split_comments("x.lean", 's := "/- not -/" -- c\n/-- d -/ def f : T := v\n')
        check("comments", [(u.kind, u.start) for u in units], [("comment", 1), ("docstring", 2)])
        decls, units = parse_lean(
            "x.lean",
            "namespace N\n/-- d -/\n@[simp]\ntheorem t (h : a := b) : P where\n  x := 1\nend N\n",
        )
        check(
            "parse",
            [(d.qname, d.stmt, d.body, d.doc is not None) for d in decls],
            [("N.t", "(h : a := b) : P", "x := 1", True)],
        )
    for f in failures:
        print(f"self-test: {f}", file=sys.stderr)
    print("self-test: " + ("ok" if not failures else f"{len(failures)} failures"))
    return 1 if failures else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--root", type=Path, default=TOP)
    ap.add_argument("--base")
    ap.add_argument("--head", default="HEAD")
    ap.add_argument("--json", type=Path)
    ap.add_argument("--summary", type=Path, help="append the report to this file")
    ap.add_argument("--pr-event", type=Path, help="GitHub's event file, for the PR body's pairs")
    ap.add_argument("--reviewed", type=Path, help="a file of Texts-reviewed lines")
    ap.add_argument("--fail-unreviewed", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args(argv)
    if a.self_test:
        return self_test()
    if not a.base:
        ap.error("--base is required")
    reviewed = ""
    if a.pr_event and a.pr_event.is_file():
        reviewed += (json.loads(a.pr_event.read_text()).get("pull_request") or {}).get("body") or ""
    if a.reviewed and a.reviewed.is_file():
        reviewed += "\n" + a.reviewed.read_text()
    try:
        changes = analyse(a.root, a.base, a.head, reviewed)
        base = git(a.root, "rev-parse", a.base).decode().strip()
        head = git(a.root, "rev-parse", a.head).decode().strip()
    except GitError as e:
        print(f"texts-named: {e}", file=sys.stderr)
        return 2
    md = report(changes, base, head)
    if a.summary:
        with a.summary.open("a") as f:
            f.write(md)
    else:
        sys.stdout.write(md)
    if a.json:
        a.json.write_text(json.dumps(as_json(changes), indent=1) + "\n")
    fail = failing(changes)
    if fail and a.fail_unreviewed:
        for c, t in fail:
            msg = (
                f"{t['path']}:{t['line']} names {c.decl.qname}, "
                f"whose {c.change} change it does not follow"
            )
            if os.environ.get("GITHUB_ACTIONS"):
                print(f"::error file={t['path']},line={t['line']}::{msg}")
            print(f"texts-named: {msg}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
