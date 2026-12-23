#!/usr/bin/env python3
"""Check that every citation of a manual names a chapter and a heading that exist.

Usage:
    python3 -I scripts/citations.py [--root DIR]
    python3 -I scripts/citations.py --self-test

Why: comments cite a manual as `(docs: <chapter>, "<heading>")`, and Lean does not read
comments, so a renamed heading leaves every citation of it pointing nowhere, silently. This script
makes the citations a check (docs: working on FVM, "Docstrings and citations").

Two forms, by the manual they cite. DIR is the package checked: by default FVM's, the parent of
scripts/; a language runs the script of the FVM it requires from its own folder,
`python3 -I .lake/packages/fvm/fvm/scripts/citations.py --root .`.
- `(docs: <chapter>, "<heading>")` cites DIR's own manual, in `DIR/docs/`.
- `(<package> docs: <chapter>, "<heading>")` cites the manual of `<package>`, a package that
  DIR's `lakefile.toml` requires (`[[require]]`), such as `(fvm docs: <chapter>, "<heading>")` in
  a language built on FVM. That manual is the folder `docs/` of the copy of the package that Lake
  builds DIR against: the folder that `DIR/.lake/package-overrides.json` gives the package, if
  that file overrides it with a path; else the require's `path`; else Lake's checkout,
  `DIR/.lake/packages/<name>/` and the require's `subDir`, such as `.lake/packages/fvm/fvm/docs/`.
  So the citations are checked against the release that DIR requires, or the local copy that it
  builds against, never against another copy that merely sits beside it.
A manual is read only if a citation cites it, so a language with no manual of its own still
checks its citations of FVM's.

Chapters: the citation names are the rows of the table in a manual's `README.md` whose header is
`| citation name | file |`. Each row maps a name to the chapter's file, relative to the manual's
folder. The table is the list of chapters, so a new chapter needs a row there before it can be
cited.

Headings: in a chapter's file, its title (`#doc (Manual) "Title" =>`) and every line `# H` to
`###### H` after the title, outside code blocks. Backquotes are dropped, so the heading
``## `FVM.Core.Machine.Frame` `` is cited as "FVM.Core.Machine.Frame". A chapter may keep some of
its sections in section modules, which it includes with a line `{include N Module}`: their headings
are the chapter's too, recursively. A module that is itself a chapter of the table, such as a
chapter that a part includes, keeps its headings to its own name.

Scanned: every `.lean`, `.md`, `.py`, `.sh` and `.toml` file of DIR outside DIR/docs/ (the
manual's own package) and hidden folders such as .lake/: for FVM, the core and the libraries with
their tests, scripts/, CONTRIBUTING.md and README.md, so a new library needs no change here. Every
occurrence of the word `docs` followed by a colon starts a citation, which runs to its closing
parenthesis, across lines if it wraps (a comment's leading `--` or `#` is dropped). A name right
before the word, separated from it by spaces or by a line break, makes it a citation of that
package's manual; otherwise it cites DIR's own, so neither form is read as the other. A citation
lists targets separated by `;`. A target is a chapter, optionally followed by `, "<heading>"`,
optionally followed by a rule number `, rule N`. A target whose chapter is in angle brackets, such
as `<chapter>`, is a template and is skipped.

Output: one line per problem, `FILE:LINE: message`: a target that does not parse, an unknown
chapter, a heading missing from its chapter, a citation with no closing parenthesis, a package
that lakefile.toml does not require, a chapter file or an included module that does not exist.
Then a count. Exits 1 on a problem; 2 if an input that a citation needs cannot be read (a cited
manual whose `README.md` has no table of citation names, such as the copy of a required package
that Lake has not checked out yet, or a `lakefile.toml` or `.lake/package-overrides.json` that
does not parse); 0 otherwise. `--self-test` writes small packages to a temporary directory, plants
bad citations next to good ones, and checks the verdicts. Python 3 stdlib only (`tomllib`); safe
under `python3 -I` (no import from the script's directory).
"""

import argparse
import contextlib
import io
import json
import os
import re
import sys
import tempfile
import tomllib
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

PKG = Path(__file__).resolve().parents[1]
README = "README.md"
# Top-level folders not scanned, besides the hidden ones.
SKIP = ("docs",)
SUFFIXES = {".lean", ".md", ".py", ".sh", ".toml"}
LAKEFILE = "lakefile.toml"
OVERRIDES = ".lake/package-overrides.json"

RE_ROW = re.compile(r"^\|(.*)\|\s*$")
RE_TITLE = re.compile(r'^#doc \(Manual\) "(.*)" =>')
RE_HEADING = re.compile(r"^#{1,6} (.*)$")
RE_INCLUDE = re.compile(r"^\{include (?:\d+ )?([\w.]+)\}\s*$")
RE_FENCE = re.compile(r"^(`{3,})")
# A citation: the word `docs` and a colon, after a package's name and spaces, or a line break and
# the next line's comment leader, when it cites a required package's manual. One pattern for both
# forms, so that a match is of one form only.
RE_CITE = re.compile(
    r"(?:\b(?P<package>[A-Za-z_][\w-]*)(?:[ \t]+|[ \t]*\n[ \t]*(?:--|#+)?[ \t]*))?\bdocs:"
)
# A citation's body: up to the first `)` outside a quoted heading.
RE_BODY = re.compile(r'((?:[^)"]|"[^"]*")*)\)')
# A line break inside a citation, with the next line's comment leader.
RE_BREAK = re.compile(r"\s*\n\s*(?:--|#+)?\s*")
RE_TARGET = re.compile(r'(?P<chapter>[^,"]+?)(?:, "(?P<heading>[^"]*)")?(?:, rule \d+)?')


class Unreadable(Exception):
    """An input that a citation needs and that cannot be read: the check cannot run (exit 2)."""


# --- the chapters ----------------------------------------------------------------------------


def cells(line: str) -> list[str] | None:
    """The cells of a Markdown table row, stripped of spaces and backquotes; None otherwise."""
    m = RE_ROW.match(line)
    if not m:
        return None
    return [c.strip().replace("`", "") for c in m.group(1).split("|")]


def chapter_table(folder: Path) -> list[tuple[int, str, str]] | None:
    """The `(line, citation name, file)` rows of the table of citation names in the README of the
    manual in `folder`, or None if the README or the table is missing."""
    path = folder / README
    if not path.is_file():
        return None
    lines = path.read_text(encoding="utf-8").split("\n")
    for i, line in enumerate(lines):
        if cells(line) == ["citation name", "file"]:
            rows = []
            for j in range(i + 2, len(lines)):  # skip the header and the |---| row
                row = cells(lines[j])
                if row is None:
                    break
                if len(row) >= 2:
                    rows.append((j + 1, row[0], row[1]))
            return rows
    return None


def prose(text: str) -> list[tuple[int, str]]:
    """The lines of a chapter's file outside code blocks, with their numbers."""
    out: list[tuple[int, str]] = []
    fence = ""
    for i, line in enumerate(text.split("\n"), 1):
        m = RE_FENCE.match(line)
        if fence:
            if m and len(m.group(1)) >= len(fence) and not line[len(m.group(1)) :].strip():
                fence = ""
            continue
        if m:
            fence = m.group(1)
            continue
        out.append((i, line))
    return out


def headings(text: str) -> set[str]:
    """A chapter's title and its section headings, outside code blocks, without backquotes."""
    out: set[str] = set()
    started = False
    for _, line in prose(text):
        m = RE_TITLE.match(line)
        if m:
            started = True
            out.add(m.group(1).strip().replace("`", ""))
            continue
        m = RE_HEADING.match(line)
        if started and m:
            out.add(m.group(1).strip().replace("`", ""))
    return out


def includes(text: str) -> list[tuple[int, str]]:
    """The modules that a chapter's file includes (`{include N Module}`) outside code blocks, with
    the line of each."""
    return [(i, m.group(1)) for i, line in prose(text) if (m := RE_INCLUDE.match(line))]


def chapter_headings(
    base: Path, label: str, rel: str, chapters: set[str], problems: list[str]
) -> set[str]:
    """The headings of the chapter file `rel` (relative to `base`, the manual's folder, which
    messages call `label`) and of the section modules it includes, recursively, except a module
    that is a chapter of the table (a file in `chapters`)."""
    out: set[str] = set()
    todo, seen = [rel], {rel}
    while todo:
        cur = todo.pop()
        text = (base / cur).read_text(encoding="utf-8")
        out |= headings(text)
        for i, mod in includes(text):
            sub = mod.replace(".", "/") + ".lean"
            if sub in chapters or sub in seen:
                continue
            seen.add(sub)
            if (base / sub).is_file():
                todo.append(sub)
            else:
                problems.append(
                    f"{label}/{cur}:{i}: includes {mod}, which has no file {label}/{sub}"
                )
    return out


@dataclass
class Manual:
    """A manual's chapters, each citation name with its headings; `readme`, its table's path for
    messages; `of`, what messages add after a chapter's name ("" for the package's own)."""

    readme: str
    of: str
    chapters: dict[str, set[str]]


def read_manual(folder: Path, label: str, of: str, problems: list[str]) -> Manual | None:
    """The manual in `folder`, which messages call `label`, or None if its README has no table of
    citation names."""
    table = chapter_table(folder)
    if not table:
        return None
    manual = Manual(f"{label}/{README}", of, {})
    files = {rel for _, _, rel in table}
    for line, name, rel in table:
        if (folder / rel).is_file():
            manual.chapters[name] = chapter_headings(folder, label, rel, files, problems)
        else:
            problems.append(
                f"{manual.readme}:{line}: the chapter {name!r} has no file {label}/{rel}"
            )
            manual.chapters[name] = set()
    return manual


def load(path: Path, parse: Callable[[str], Any]) -> Any:
    """The file `path` read by `parse` (TOML or JSON); raises Unreadable if it cannot be."""
    try:
        return parse(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as e:  # decoding, TOML and JSON errors are ValueErrors
        raise Unreadable(f"cannot read {path}: {e}") from e


def required(root: Path) -> dict[str, Path]:
    """The packages that `root`'s lakefile.toml requires, each with the folder of the copy that
    Lake builds `root` against: an override's path, the require's `path`, or Lake's checkout."""
    cfg = load(root / LAKEFILE, tomllib.loads)
    overrides: dict[str, str] = {}
    if (root / OVERRIDES).is_file():
        data = load(root / OVERRIDES, json.loads)
        for p in data.get("packages", []) if isinstance(data, dict) else []:
            if isinstance(p, dict) and p.get("type") == "path" and "name" in p and "dir" in p:
                overrides[str(p["name"])] = str(p["dir"])
    packages = root / str(cfg.get("packagesDir", ".lake/packages"))
    out: dict[str, Path] = {}
    for req in cfg.get("require", []):
        name = req.get("name") if isinstance(req, dict) else None
        if not isinstance(name, str):
            continue
        if name in overrides:
            out[name] = root / overrides[name]
        elif "path" in req:
            out[name] = root / str(req["path"])
        else:
            out[name] = packages / name / str(req.get("subDir", ""))
    return out


# --- the check -------------------------------------------------------------------------------


@dataclass
class Result:
    problems: list[str]
    citations: int = 0
    targets: int = 0
    files: int = 0
    # The chapters of each manual read: None for the package's own, else the package's name.
    chapters: dict[str | None, int] = field(default_factory=dict)


@dataclass
class Citation:
    """A citation at `where` (FILE:LINE) of the manual of `package` (None: the package's own),
    with its targets other than templates, or the problem that keeps it from being read."""

    where: str
    package: str | None
    targets: list[str]
    problem: str | None = None


def scanned(root: Path) -> list[Path]:
    """The files whose citations are checked."""
    files: list[Path] = []
    for d, dirs, names in os.walk(root):
        here = Path(d)
        dirs[:] = [x for x in dirs if not x.startswith(".") and not (here == root and x in SKIP)]
        files += [here / n for n in names if Path(n).suffix in SUFFIXES and n[0] != "."]
    return sorted(files)


def shorten(text: str, width: int = 60) -> str:
    return text if len(text) <= width else text[: width - 3] + "..."


def check_target(part: str, manual: Manual) -> str | None:
    """The problem with one target of a citation of `manual`, or None."""
    m = RE_TARGET.fullmatch(part)
    if not m:
        return f"cannot parse the citation target {shorten(part)!r}"
    chapter, heading = m.group("chapter"), m.group("heading")
    if chapter not in manual.chapters:
        return f"unknown chapter {chapter!r}{manual.of} (the names are in {manual.readme})"
    if heading is not None and heading not in manual.chapters[chapter]:
        return f"no heading {heading!r} in the chapter {chapter!r}{manual.of}"
    return None


def find(root: Path, res: Result) -> list[Citation]:
    """The citations of the scanned files, in order, but those whose targets are all templates."""
    out: list[Citation] = []
    for f in scanned(root):
        res.files += 1
        text = f.read_text(encoding="utf-8")
        rel = f.relative_to(root).as_posix()
        for c in RE_CITE.finditer(text):
            res.citations += 1
            where = f"{rel}:{text.count(chr(10), 0, c.start()) + 1}"
            m = RE_BODY.match(text, c.end())
            if not m:
                out.append(Citation(where, None, [], "a citation with no closing parenthesis"))
                continue
            parts = [p.strip() for p in RE_BREAK.sub(" ", m.group(1)).split(";")]
            targets = [p for p in parts if not p.startswith("<")]
            if targets:
                out.append(Citation(where, c.group("package"), targets))
    return out


def manuals(root: Path, cites: list[Citation], res: Result) -> dict[str | None, Manual]:
    """The manuals that `cites` cite, read; raises Unreadable if one cannot be. A package that
    lakefile.toml does not require has none."""
    out: dict[str | None, Manual] = {}
    packages: dict[str, Path] | None = None
    for c in cites:
        if c.package in out or not c.targets:
            continue
        if c.package is None:
            manual = read_manual(root / "docs", "docs", "", res.problems)
            if manual is None:
                raise Unreadable(f"no table of citation names in {root / 'docs' / README}")
        else:
            if packages is None:
                try:
                    packages = required(root)
                except Unreadable as e:
                    raise Unreadable(f"{e}; {c.where} cites the manual of {c.package}") from e
            if c.package not in packages:
                continue
            copy = packages[c.package]
            label = Path(os.path.relpath(copy / "docs", root)).as_posix()
            whose = f"the manual of {c.package}, which {c.where} cites"
            if not copy.is_dir():
                raise Unreadable(
                    f"no copy of {c.package} at {copy} for {whose}: Lake checks out a required "
                    f"package when it first builds {root}"
                )
            manual = read_manual(copy / "docs", label, f" of {c.package}'s manual", res.problems)
            if manual is None:
                raise Unreadable(f"no table of citation names in {copy / 'docs' / README}, {whose}")
        out[c.package] = manual
        res.chapters[c.package] = len(manual.chapters)
    return out


def check(root: Path) -> Result:
    res = Result([])
    cites = find(root, res)
    # The manuals' problems first, then the citations', in the order of the files.
    read = manuals(root, cites, res)
    for c in cites:
        if c.problem or c.package not in read:
            why = c.problem or f"{c.package!r} is not a package that {LAKEFILE} requires"
            res.problems.append(f"{c.where}: {why}")
            continue
        for part in c.targets:
            res.targets += 1
            problem = check_target(part, read[c.package])
            if problem:
                res.problems.append(f"{c.where}: {problem}")
    return res


def run(root: Path) -> int:
    try:
        res = check(root)
    except Unreadable as e:
        print(f"citations: {e}", file=sys.stderr)
        return 2
    for p in res.problems:
        print(p)
    status = "FAILED" if res.problems else "ok"
    chapters = ", ".join(
        f"{n} chapters" + ("" if pkg is None else f" of {pkg}'s manual")
        for pkg, n in res.chapters.items()
    )
    print(
        f"citations: {status} ({len(res.problems)} problems; {res.targets} targets in "
        f"{res.citations} citations, {res.files} files, {chapters or 'no manual read'})"
    )
    return 1 if res.problems else 0


# --- self-test -------------------------------------------------------------------------------

# Citations are spelled `DOCS:` in the test files below, so that this script, which scans
# scripts/, does not read them as its own; `plant` turns them into real ones.
TABLE = (
    "# The manual\n\n| citation name | file |\n|---|---|\n"
    "| `machine layer` | `FVMManual/Machine.lean` |\n| `credits` | `FVMManual/Credits.lean` |\n"
    "| `core` | `FVMManual/Core.lean` |\n"
)

CLEAN = {
    "docs/README.md": TABLE + "\nText after the table, (DOCS: not scanned).\n",
    "docs/FVMManual/Machine.lean": (
        "import VersoManual\n# Before the title\n\n"
        '#doc (Manual) "The machine layer" =>\n\n'
        "# Frame semantics\n\nText.\n\n## Three rules for a frame semantics\n\n"
        "```lean\n# Inside a code block\n{include 0 FVMManual.Nowhere}\n```\n\n"
        "````\n```\n# Inside a longer fence\n````\n\n"
        "## Budgets (and limits)\n\n## `FVM.Machine.Frame`\n\n"
        "# Reference\n\n{include 2 FVMManual.Machine.Reference.SmallStep}\n"
    ),
    # A section module of the chapter.
    "docs/FVMManual/Machine/Reference/SmallStep.lean": (
        '#doc (Manual) "`FVM.Machine.SmallStep`" =>\n\n# One step at a time\n'
    ),
    "docs/FVMManual/Credits.lean": '#doc (Manual) "Credits" =>\n\n# Lean\n',
    # A part that includes a chapter, which keeps its headings to its own name.
    "docs/FVMManual/Core.lean": '#doc (Manual) "The core" =>\n\n{include 0 FVMManual.Machine}\n',
    "FVM.lean": '/-! The machine (DOCS: machine layer, "FVM.Machine.Frame"). -/\nimport FVM.A\n',
    "FVM/A.lean": (
        "/-- One target (DOCS: machine layer); a rule (DOCS: machine layer,\n"
        '"Three rules for a frame semantics", rule 2); two targets (DOCS: machine layer,\n'
        '"Frame semantics"; credits, "Lean"); a heading with parentheses\n'
        '(DOCS: machine layer, "Budgets (and limits)"); the title (DOCS: machine layer,\n'
        '"The machine layer"). -/\ndef a := 1\n'
        '-- A wrapped line comment (DOCS: credits,\n-- "Lean").\n'
    ),
    "FVMTests/A.lean": (
        '-- (DOCS: credits, "Lean")\n-- Headings of a section module (DOCS: machine layer,\n'
        '-- "FVM.Machine.SmallStep"; machine layer, "One step at a time"; core).\n'
    ),
    "scripts/check.sh": '# A gate (CONTRIBUTING.md, "Rules"; DOCS: credits, "Lean").\n',
    # Templates of both forms, which need neither a lakefile.toml nor a required package.
    "CONTRIBUTING.md": (
        'Cite as `(DOCS: <chapter>, "<heading>")`, or `(fvm DOCS: <chapter>, "<heading>")`.\n'
    ),
    # A library in a group folder, and the tests of another.
    "Memory/Models/A.lean": '/-- (DOCS: machine layer, "Frame semantics") -/\n',
    "FloatsTests/A.lean": '-- (DOCS: credits)\n',
    # Not scanned: a hidden folder, the manual's package, or another suffix.
    ".work/Other.lean": "(DOCS: nowhere)\n",
    "docs/Other.lean": "(DOCS: nowhere)\n",
    "FVM/notes.txt": "(DOCS: nowhere)\n",
}
CLEAN_TARGETS = 15

# Planted problems: (path, text, the expected problems as "FILE:LINE: message prefix").
PLANTED = [
    (
        "FVM/B.lean",
        '/-- (DOCS: machine layer, "Frame semantic") -/\n',
        ["FVM/B.lean:1: no heading 'Frame semantic'"],
    ),
    (
        "FVMTests/B.lean",
        '\n-- (DOCS: machine layers, "Frame semantics")\n',
        ["FVMTests/B.lean:2: unknown chapter 'machine layers'"],
    ),
    # One bad target among good ones, on a wrapped line.
    (
        "FVM/C.lean",
        '/-- x (DOCS: machine layer, "Frame semantics";\ncredits, "Coq"; credits, "Lean") -/\n',
        ["FVM/C.lean:1: no heading 'Coq'"],
    ),
    (
        "scripts/x.py",
        '# (DOCS: machine layer, Frame semantics)\n# (DOCS: credits, "Lean", rule two)\n',
        [
            "scripts/x.py:1: cannot parse the citation target 'machine layer, Frame semantics'",
            "scripts/x.py:2: cannot parse the citation target 'credits, \"Lean\", rule two'",
        ],
    ),
    # Lines that look like headings but are not: in a code block, before the title.
    (
        "CONTRIBUTING.md",
        '(DOCS: machine layer, "Inside a code block")\n'
        '(DOCS: machine layer, "Inside a longer fence")\n'
        '(DOCS: machine layer, "Before the title")\n',
        [
            "CONTRIBUTING.md:1: no heading 'Inside a code block'",
            "CONTRIBUTING.md:2: no heading 'Inside a longer fence'",
            "CONTRIBUTING.md:3: no heading 'Before the title'",
        ],
    ),
    ("FVM/D.lean", '-- (DOCS: credits, "Lean"\n', ["FVM/D.lean:1: a citation with no closing"]),
    # A library's file, outside the core's folders.
    (
        "Memory/Models/B.lean",
        '/-- (DOCS: machine layer, "Frame") -/\n',
        ["Memory/Models/B.lean:1: no heading 'Frame'"],
    ),
    # A chapter whose file is missing.
    (
        "docs/README.md",
        TABLE + "| `glossary` | `FVMManual/Glossary.lean` |\n",
        ["docs/README.md:8: the chapter 'glossary' has no file docs/FVMManual/Glossary.lean"],
    ),
    # A part does not take the headings of the chapter it includes.
    (
        "FVM/E.lean",
        '-- (DOCS: core, "Frame semantics")\n',
        ["FVM/E.lean:1: no heading 'Frame semantics' in the chapter 'core'"],
    ),
    # A section module that includes a module with no file.
    (
        "docs/FVMManual/Machine/Reference/SmallStep.lean",
        '#doc (Manual) "`FVM.Machine.SmallStep`" =>\n\n# One step at a time\n\n'
        "{include 1 FVMManual.Machine.Gone}\n",
        [
            "docs/FVMManual/Machine/Reference/SmallStep.lean:5: includes FVMManual.Machine.Gone, "
            "which has no file docs/FVMManual/Machine/Gone.lean"
        ],
    ),
]

# A language package that requires `fvm` from Git (and `verso`, whose manual it never cites), with
# a manual of its own; Lake's copy of FVM holds the manual of CLEAN.
FVM_COPY = ".lake/packages/fvm/fvm/"
LANG = {
    "lakefile.toml": (
        'name = "lang"\n\n[[require]]\nname = "fvm"\ngit = "https://example.org/fvm.git"\n'
        'rev = "fvm-v0.3.0"\nsubDir = "fvm"\n\n[[require]]\nname = "verso"\n'
        'git = "https://example.org/verso.git"\nrev = "v1"\n'
    ),
    "docs/README.md": (
        "| citation name | file |\n|---|---|\n| `semantics` | `LangManual/Semantics.lean` |\n"
    ),
    "docs/LangManual/Semantics.lean": '#doc (Manual) "The semantics" =>\n\n# Loads and stores\n',
    # Each citation exists in its own manual only, so that reading it as the other form fails.
    "Lang/A.lean": (
        '/-- A load (DOCS: semantics, "Loads and stores"), on frames (fvm DOCS: machine layer,\n'
        '"Frame semantics"; credits, "Lean"). Wrapped before the word (CONTRIBUTING.md, "Rules";\n'
        "fvm\nDOCS: core). -/\ndef a := 1\n"
        '-- A line comment (fvm\n-- DOCS: machine layer, "FVM.Machine.SmallStep").\n'
    ),
    "CONTRIBUTING.md": 'Cite FVM as `(fvm DOCS: <chapter>, "<heading>")`.\n',
} | {FVM_COPY + k: v for k, v in CLEAN.items() if k.startswith("docs/")}
LANG_TARGETS = 5
LANG_COPY_README = FVM_COPY + "docs/README.md"

# Planted problems in LANG: (path, text, the exact expected problems).
LANG_PLANTED = [
    (
        "Lang/B.lean",
        '-- (fvm DOCS: machine layer, "Frame semantic")\n',
        [
            "Lang/B.lean:1: no heading 'Frame semantic' in the chapter 'machine layer' of fvm's "
            "manual"
        ],
    ),
    (
        "Lang/C.lean",
        "\n-- (fvm DOCS: machine layers)\n",
        [
            f"Lang/C.lean:2: unknown chapter 'machine layers' of fvm's manual (the names are in "
            f"{LANG_COPY_README})"
        ],
    ),
    (
        "Lang/D.lean",
        '-- (DOCS: semantics, "Loads")\n',
        ["Lang/D.lean:1: no heading 'Loads' in the chapter 'semantics'"],
    ),
    (
        "Lang/E.lean",
        "-- (DOCS: semantic)\n",
        ["Lang/E.lean:1: unknown chapter 'semantic' (the names are in docs/README.md)"],
    ),
    # Neither form is checked against the other's manual, where each target exists.
    (
        "Lang/F.lean",
        '-- (fvm DOCS: semantics, "Loads and stores")\n'
        '-- (DOCS: machine layer, "Frame semantics")\n',
        [
            f"Lang/F.lean:1: unknown chapter 'semantics' of fvm's manual (the names are in "
            f"{LANG_COPY_README})",
            "Lang/F.lean:2: unknown chapter 'machine layer' (the names are in docs/README.md)",
        ],
    ),
    # A package that lakefile.toml does not require.
    (
        "Lang/G.lean",
        "-- (fmv DOCS: core)\n",
        ["Lang/G.lean:1: 'fmv' is not a package that lakefile.toml requires"],
    ),
    # A chapter of the copy whose file is missing.
    (
        LANG_COPY_README,
        TABLE + "| `glossary` | `FVMManual/Glossary.lean` |\n",
        [
            f"{LANG_COPY_README}:8: the chapter 'glossary' has no file "
            f"{FVM_COPY}docs/FVMManual/Glossary.lean"
        ],
    ),
]


def plant(text: str) -> str:
    return text.replace("DOCS:", "DOCS:".lower())


def write_tree(root: Path, files: dict[str, str]) -> None:
    for rel, text in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(plant(text), encoding="utf-8")


def run_quiet(root: Path) -> tuple[int, str]:
    """`run`'s exit code and what it writes to stderr."""
    err = io.StringIO()
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
        return run(root), err.getvalue()


def self_test() -> int:
    errors: list[str] = []
    checks = 0

    def expect(name: str, got: object, want: object) -> None:
        nonlocal checks
        checks += 1
        if got != want:
            errors.append(f"{name}: got {got!r}, expected {want!r}")

    def checked(root: Path) -> Result:
        """`check`'s result, with an input it cannot read as its one problem."""
        try:
            return check(root)
        except Unreadable as e:
            return Result([f"cannot run: {e}"])

    expect(
        "headings",
        headings(plant(CLEAN["docs/FVMManual/Machine.lean"])),
        {
            "The machine layer",
            "Frame semantics",
            "Three rules for a frame semantics",
            "Budgets (and limits)",
            "FVM.Machine.Frame",
            "Reference",
        },
    )

    with tempfile.TemporaryDirectory() as tmp:
        clean = Path(tmp) / "clean"
        write_tree(clean, CLEAN)
        table = chapter_table(clean / "docs") or []
        expect("table", [(n, f) for _, n, f in table], [
            ("machine layer", "FVMManual/Machine.lean"),
            ("credits", "FVMManual/Credits.lean"),
            ("core", "FVMManual/Core.lean"),
        ])
        res = checked(clean)
        expect("clean: problems", res.problems, [])
        expect("clean: targets", res.targets, CLEAN_TARGETS)
        expect("clean: files", res.files, 7)
        expect("clean: exit", run_quiet(clean)[0], 0)

        # Each planted file alone: exactly its problems, with their lines.
        for i, (rel, text, want) in enumerate(PLANTED):
            root = Path(tmp) / f"bad{i}"
            write_tree(root, CLEAN | {rel: text})
            got = checked(root).problems
            # Each message starts with its expected prefix.
            trimmed = [g[: len(w)] for g, w in zip(got, want)] + got[len(want) :]
            expect(f"planted {rel}", trimmed, want)
            expect(f"planted {rel}: exit", run_quiet(root)[0], 1)

        # No table: the check cannot run.
        root = Path(tmp) / "notable"
        write_tree(root, CLEAN | {"docs/README.md": "# The manual\n"})
        expect("no table: exit", run_quiet(root)[0], 2)

        # A language: each form checked against its own manual, the copy that Lake checked out.
        lang = Path(tmp) / "lang"
        write_tree(lang, LANG)
        res = checked(lang)
        expect("lang: problems", res.problems, [])
        expect("lang: targets", res.targets, LANG_TARGETS)
        expect("lang: chapters", res.chapters, {None: 1, "fvm": 3})
        expect("lang: exit", run_quiet(lang)[0], 0)

        for i, (rel, text, want) in enumerate(LANG_PLANTED):
            root = Path(tmp) / f"langbad{i}"
            write_tree(root, LANG | {rel: text})
            expect(f"lang planted {rel}", checked(root).problems, want)
            expect(f"lang planted {rel}: exit", run_quiet(root)[0], 1)

        # No copy of FVM: the check cannot run, and says where it looked.
        root = Path(tmp) / "nocopy"
        write_tree(root, {k: v for k, v in LANG.items() if not k.startswith(FVM_COPY)})
        code, err = run_quiet(root)
        expect("no copy: exit", code, 2)
        expect("no copy: message", f"no copy of fvm at {root / FVM_COPY}" in err, True)

        # No manual of its own: its citations of FVM's manual are still checked.
        root = Path(tmp) / "nomanual"
        write_tree(root, {k: v for k, v in LANG.items() if not k.startswith("docs/")}
                   | {"Lang/A.lean": '-- (fvm DOCS: credits, "Lean")\n'})
        res = checked(root)
        expect("no manual: problems and targets", (res.problems, res.targets), ([], 1))

        # An override: the local FVM beside the language, not Lake's checkout, which is absent.
        root = Path(tmp) / "repo"
        write_tree(root / "lang", {k: v for k, v in LANG.items() if not k.startswith(FVM_COPY)})
        write_tree(root / "fvm", {k: v for k, v in CLEAN.items() if k.startswith("docs/")})
        write_tree(root / "lang", {
            OVERRIDES: '{"schemaVersion": "1.3.0", "packages": [{"type": "path", "name": "fvm", '
            '"dir": "../fvm", "inherited": false}]}\n',
            "Lang/B.lean": '-- (fvm DOCS: credits, "Coq")\n',
        })
        expect(
            "override: problems",
            checked(root / "lang").problems,
            ["Lang/B.lean:1: no heading 'Coq' in the chapter 'credits' of fvm's manual"],
        )

    for e in errors:
        print("FAIL", e)
    status = "FAILED" if errors else "ok"
    print(f"citations self-test: {status} ({len(errors)} errors, {checks} checks)")
    return 1 if errors else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--root", type=Path, default=PKG, help="package root (default: %(default)s)")
    ap.add_argument("--self-test", action="store_true")
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    return run(opts.root)


if __name__ == "__main__":
    sys.exit(main())
