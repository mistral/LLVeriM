#!/usr/bin/env python3
"""Check the whitespace and line endings of FVM's text files and of the repository's own, the
manual's toolchain, the versions that FVM's texts name, and the proof escapes of Lean sources.

Usage:
    python3 -I scripts/hygiene.py [--root DIR]
    python3 -I scripts/hygiene.py --language FILE [--root DIR]
    python3 -I scripts/hygiene.py --self-test

Why: Lean does not see trailing whitespace, a missing final newline, CRLF line endings or tabs,
and Lake does not compare the toolchains of two packages, yet each shows up later as noise in a
diff or as a manual built against another Lean. A text that shows a language how to require FVM
goes stale silently when FVM's version moves, and a language that copies it requires an older
release. And the axiom gate (`scripts/axioms.sh`) checks the axioms of every constant, but an
`example`, a `#guard` or an `#eval` leaves no constant: a `native_decide` inside one passes it
unseen, and so does a `sorry` whose warning a `#guard_msgs` consumes. This script makes each a
check.

Files: the tracked files (`git ls-files`) whose suffix is `.lean`, `.md`, `.toml`, `.py`, `.sh`,
`.yml`, `.yaml` or `.json`, among the package's, under `--root` (by default FVM's folder, the
parent of `scripts/`), and the repository's own: those at the top of the repository and under its
hidden folders, such as `.github/`. Another package's folder beside it is left to that package's
checks. A tracked file deleted from the working tree is skipped. Each must have:
  - no trailing whitespace on any line;
  - a final newline, unless the file is empty;
  - LF line endings: no carriage return;
  - in a `.lean` file, no tab character, and no proof escape (below): FVM allows none
    (CONTRIBUTING, "Rules for every change").
And the package's `docs/lean-toolchain` is identical to its `lean-toolchain`: the manual is built
with the Lean that FVM is built with. And every `rev = "fvm-v<X>"` and `FVM.version = "<X>"` in the
repository's `README.md`, the package's `README.md` and `CONTRIBUTING.md`, and the manual's `.lean`
and `.md` files under `docs/` names the version of the package's `lakefile.toml`: these are the
lines that a language copies to require FVM and to state the release it requires. An X that is no
version, such as the placeholder `<version>`, passes.

Proof escapes: what makes Lean accept a proof that the kernel did not check, or checked only by
trusting compiled code. They are `native_decide`; a `decide` whose configuration turns on native
evaluation or may: `+native`, an item `native` whose value is not `false` (`(native := true)`,
`(native := Bool.true)`, inside `(config := { ... })` too), or a `config` whose value is not a
literal of DecideConfig's fields and Booleans, such as a name (`«native»` counts as `native`); the
axioms that native evaluation adds, `Lean.ofReduceBool`, `Lean.ofReduceNat` and
`Lean.trustCompiler`, named by their last component, so `ofReduceBool` under `open Lean` too; the
option `debug.skipKernelTC`; the `bv_decide` family, `bv_decide`, `bv_decide?` and `bv_check`, whose
proof trusts a SAT certificate checked in compiled code; and the ways to a `sorry` that a
`#guard_msgs` can hide from the build: the tactic `admit`, the axiom `sorryAx` and the option
`debug.byAsSorry` (by their last component), and a `#guard_msgs` that expects the warning
``declaration uses `sorry` `` (in either quote form) or whose specification drops warnings, errors
or all messages (`drop warning`, `drop error`, `drop all`). The term `sorry` alone is no escape:
the build fails on its warning, and a test that expects a tactic's error may pass `sorry` to the
tactic. Not caught: a `#guard_msgs (substring := true)` whose expected text is a part of that
warning without those words; a lexical check does not see which messages a command gives. A name
counts as a whole Lean identifier only (letters, digits, `_`, `'`, `!`, `?` and subscripts, its
components joined by dots), never inside a comment (`--` to the end of the line; `/- -/`, nested,
which covers docstrings and module docs), a string literal (`"..."`, `r"..."`, `r#"..."#`) or a char
literal (`'"'`); the `#guard_msgs` forms are read in comments and docstrings too, since the
expected message is a docstring. A Verso file, such as a chapter of the manual, has a `#doc`
command at the start of a line, outside comments and string literals, which makes the rest of the
file a document: its Lean is what comes before `#doc` and the code blocks whose first word is
`lean`, which the manual's build elaborates and no gate imports; its prose names the escapes
freely. A `#doc` line inside a comment, a docstring or a string of an ordinary file is no command.

A language's run, `--language FILE`, where FILE is the language's row of the layer gate
(`layers.toml`; `scripts/layers.py`, "Languages"), checks the proof escapes only, in the `.lean`
files on disk of the language's modules: those under the module roots of the keys `roots` and
`tests`, where module `A.B` is the file `A/B.lean` and every `.lean` file under the folder `A/B/`,
hidden folders aside, relative to `--root`, by default the folder of FILE. The `bv_decide` family is
allowed in the modules under the roots of the key `bv_decide` (none by default), each under a root
or a root of the tests; the other escapes are allowed nowhere. The row's other keys belong to the
layer gate and the axiom gate, and are not read here. The axiom gate's own `--language` run calls
this one, as `python3 -I <FVM>/scripts/hygiene.py --language <package>/layers.toml`.

Output: one line per problem, `FILE:LINE: message`, the file relative to the top of the
repository, or in a language's run to its root (a carriage return is reported once per file, at
its first line; a proof escape says which roots may use it); then a one-line verdict with a count.
Exits 1 on a problem; 2 if git cannot list the files or does not track the package's
`lakefile.toml` (a copy of the package inside another repository, untracked or ignored, whose
files git does not list) or, in a language's run, if FILE cannot be read, a key that it reads is not
a list of names, `roots` is empty, a root of `bv_decide` is under no root of the row, or none of the
row's modules has a file; 0 otherwise. `--self-test` writes small git repositories and a language's
package to a temporary directory, plants one violation of each kind, and checks that each is found,
at its line, that the same names inside comments, strings and char literals are not, that a `#doc`
inside a comment, a docstring or a string does not make a file a Verso document, that a clean tree
passes, that a package in a folder of its repository is checked with the repository's own files
but not with another package's, and that an untracked copy of a package is not run. Python 3.11
stdlib and git only; safe under `python3 -I` (no import from the script's directory).
"""

import argparse
import contextlib
import io
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]
SUFFIXES = {".lean", ".md", ".toml", ".py", ".sh", ".yml", ".yaml", ".json"}
TOOLCHAIN, DOCS_TOOLCHAIN = "lean-toolchain", "docs/lean-toolchain"


def git(root: Path, args: list[str], env: dict[str, str] | None) -> bytes | None:
    """The output of `git -C root ARGS`, or None if git fails."""
    try:
        return subprocess.run(
            ["git", "-C", str(root), *args], capture_output=True, check=True, env=env
        ).stdout
    except (OSError, subprocess.CalledProcessError):
        return None


def locate(root: Path, env: dict[str, str] | None = None) -> tuple[Path, str] | None:
    """The top of the repository that holds the package at `root`, and the package's folder in it,
    `""` at the top or a path ending in `/`; None if git fails."""
    out = git(root, ["rev-parse", "--show-toplevel", "--show-prefix"], env)
    if out is None:
        return None
    top, prefix = (out.decode("utf-8").split("\n") + [""])[:2]
    return Path(top), prefix


def own(name: str, prefix: str) -> bool:
    """Whether the tracked file `name` is checked: the package's, under `prefix`, or the
    repository's own, at its top or under a hidden folder."""
    first, sep, _ = name.partition("/")
    return name.startswith(prefix) or not sep or first.startswith(".")


def tracked(root: Path, env: dict[str, str] | None = None) -> list[str] | None:
    """The tracked files to check, relative to the top of the repository, or None if git fails."""
    where = locate(root, env)
    out = where and git(where[0], ["ls-files", "-z"], env)
    if where is None or out is None:
        return None
    top, prefix = where
    names = [n for n in out.decode("utf-8").split("\0") if n]
    return sorted(
        n
        for n in names
        if own(n, prefix) and Path(n).suffix in SUFFIXES and (top / n).is_file()
    )


# --- proof escapes ---------------------------------------------------------------------------

# What each kind of escape does, which is why a proof that uses it shows less than the kernel's
# check of it.
NATIVE = "evaluates the proposition in compiled code, through the axiom Lean.ofReduceBool"
AXIOM = "names an axiom that trusts compiled code"
SKIP = "turns off the kernel's check of a declaration"
BV = "trusts a SAT certificate checked in compiled code, through an axiom of its own"
SORRY = "closes the goal with the axiom sorryAx, whose warning a #guard_msgs can hide"
HIDDEN = "hides the warning of a sorry from the build, through #guard_msgs"
# The tactics, by their whole name; the axioms and the options, by their last component.
TACTICS = {
    "native_decide": NATIVE,
    "bv_decide": BV,
    "bv_decide?": BV,
    "bv_check": BV,
    "admit": SORRY,
}
LAST = {
    "ofReduceBool": AXIOM,
    "ofReduceNat": AXIOM,
    "trustCompiler": AXIOM,
    "skipKernelTC": SKIP,
    "sorryAx": SORRY,
    "byAsSorry": SORRY,
}

# Lean's identifiers (its `isIdFirst` and `isIdRest`): a component starts with an ASCII letter, `_`
# or a letter-like character (Greek but λ, Π and Σ; Coptic; polytonic Greek; the letter-like
# block; mathematical script, double-struck and Fraktur), and goes on with those, digits, `'`,
# `!`, `?` and subscripts; `«»` escapes a component; dots join components.
ID_FIRST = (
    "A-Za-z_\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9\u03ca-\u03fb"
    "\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
)
ID_REST = ID_FIRST + "0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
PART = f"(?:«[^»]*»|[{ID_FIRST}][{ID_REST}]*)"
RE_IDENT = re.compile(rf"{PART}(?:\.{PART})*")
RE_NUMBER = re.compile(r"[0-9][0-9A-Za-z_]*")
# A char literal; a `'` that starts none is a symbol (a `'` that ends an identifier is the
# identifier's).
RE_CHAR = re.compile(r"'(?:\\(?:x[0-9A-Fa-f]{2}|u\{[0-9A-Fa-f]+\}|.)|[^\\'\n])'")
# The start of a raw string literal, with its hashes.
RE_RAW = re.compile(r'r(#*)"')
# A Verso file's `#doc` command, and a fence of its code blocks with the block's first word.
RE_DOC = re.compile(r"^#doc\b", re.M)
RE_FENCE = re.compile(r"[ \t]*(`{3,})[ \t]*(\S*)")


def lean_tokens(text: str, first: int = 1) -> list[tuple[int, str]]:
    """The tokens of Lean source `text`, with their lines counted from `first`: identifiers with
    their dots, numbers, `:=` and single symbols. Comments, string literals and char literals are
    skipped, so a name inside one is no token."""
    out: list[tuple[int, str]] = []
    i, n, line, seen = 0, len(text), first, 0
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        elif raw := RE_RAW.match(text, i):
            j = text.find('"' + raw.group(1), raw.end())
            i = n if j < 0 else j + 1 + len(raw.group(1))
        elif c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
        elif c == "'" and (char := RE_CHAR.match(text, i)):
            i = char.end()
        else:
            m = RE_IDENT.match(text, i) or RE_NUMBER.match(text, i)
            tok = m.group(0) if m else ":=" if text.startswith(":=", i) else c
            line += text.count("\n", seen, i)
            seen = i
            out.append((line, tok))
            i += len(tok)
    return out


def doc_command(text: str) -> "re.Match[str] | None":
    """The `#doc` command of a Verso file: the first `#doc` at the start of a line that is a token
    of the Lean before it, outside its comments and string literals; None in an ordinary file."""
    for m in RE_DOC.finditer(text):
        before = text[: m.start()]
        if len(lean_tokens(before + "#doc")) == len(lean_tokens(before)) + 2:
            return m
    return None


def lean_parts(text: str) -> list[tuple[int, str]]:
    """The Lean of a `.lean` file, as parts, each with its first line: the whole file, or in a
    Verso file the Lean before `#doc` and each code block whose first word is `lean`."""
    doc = doc_command(text)
    if doc is None:
        return [(1, text)]
    parts = [(1, text[: doc.start()])]
    fence, lean, start, body = "", False, 0, []
    first = text.count("\n", 0, doc.start()) + 1
    for k, line in enumerate(text[doc.start() :].split("\n"), first):
        m = RE_FENCE.match(line)
        if not fence:
            if m:
                fence, lean, start, body = m.group(1), m.group(2) == "lean", k + 1, []
        elif m and len(m.group(1)) >= len(fence) and line.strip() == m.group(1):
            if lean:
                parts.append((start, "\n".join(body)))
            fence = ""
        else:
            body.append(line)
    return parts


# The tokens of a literal `decide` configuration: DecideConfig's fields, Booleans, braces.
CONFIG_LITERAL = {"{", "}", ",", ":=", "true", "false", "kernel", "native", "zetaReduce", "revert"}


def native_config(toks: list[tuple[int, str]], j: int) -> str | None:
    """`decide +native`, `decide (native := true)` or `decide (config := …)` if the configuration
    that follows a `decide`, from token `j` on, turns on native evaluation or may: `+native`, an
    item `native` whose value is not `false`, or a `config` whose value is not a literal of
    DecideConfig's fields and Booleans (a name, which may set `native`); `«native»` is `native`.
    None otherwise. Its items are `+opt`, `-opt` and parenthesised, `(opt := v)` or `(config := {
    opt := v, ... })`."""
    while j < len(toks):
        tok = toks[j][1]
        if tok in ("+", "-") and j + 1 < len(toks):
            if tok == "+" and toks[j + 1][1].replace("«", "").replace("»", "") == "native":
                return "decide +native"
            j += 2
        elif tok == "(":
            depth, k = 0, j
            while k < len(toks):
                depth += {"(": 1, ")": -1}.get(toks[k][1], 0)
                if depth == 0:
                    break
                k += 1
            inner = [t.replace("«", "").replace("»", "") for _, t in toks[j + 1 : k]]
            if any(
                t == "native" and inner[a + 1 : a + 3] != [":=", "false"]
                for a, t in enumerate(inner)
            ):
                return "decide (native := true)"
            if inner[:2] == ["config", ":="] and not set(inner[2:]) <= CONFIG_LITERAL:
                return "decide (config := …)"
            j = k + 1
        else:
            return None
    return None


# A `#guard_msgs` that hides the warning of a `sorry`: an expected message that is that warning,
# in either quote form (Lean v4.35 writes backticks), or a specification that drops warnings,
# errors or all messages. Searched in the Lean's text, its comments and docstrings included: the
# expected message is a docstring.
RE_HIDDEN_SORRY = re.compile(
    r"declaration\s+uses\s+[`']sorry[`']|#guard_msgs\s*\([^)]*\bdrop\s+(?:warning|error|all)\b"
)


def escapes(text: str) -> list[tuple[int, str, str]]:
    """The proof escapes of the `.lean` file `text`, in line order: their line, the escape as
    written (a configured `decide` or a `#guard_msgs` that drops messages in a fixed form), and
    what it does (a kind's text, such as `BV`)."""
    out: list[tuple[int, str, str]] = []
    for first, code in lean_parts(text):
        toks = lean_tokens(code, first)
        for m in RE_HIDDEN_SORRY.finditer(code):
            hit = m.group(0)
            form = "#guard_msgs (drop …)" if hit.startswith("#") else " ".join(hit.split())
            out.append((first + code.count("\n", 0, m.start()), form, HIDDEN))
        for k, (line, tok) in enumerate(toks):
            last = tok.replace("«", "").replace("»", "").rsplit(".", 1)[-1]
            if tok in TACTICS:
                out.append((line, tok, TACTICS[tok]))
            elif last in LAST:
                out.append((line, tok, LAST[last]))
            elif tok == "decide" and (form := native_config(toks, k + 1)):
                out.append((line, form, NATIVE))
    out.sort(key=lambda e: e[0])
    return out


def escape_problems(text: str, bv: str | None) -> list[tuple[int, str]]:
    """The proof escapes of the `.lean` file `text` that it may not use, as (line, message): all
    of them but the `bv_decide` family when `bv` is None; else `bv` says which roots may use it."""
    return [
        (line, f"{tok} is outside the roots allowed to use it ({allowed}): it {why}")
        for line, tok, why in escapes(text)
        if why != BV or bv is not None
        for allowed in [bv if why == BV else "none"]
    ]


# --- version texts ---------------------------------------------------------------------------

# A text that names FVM's version: a `rev` of a requirement on FVM, or a check of `FVM.version`.
RE_VERSION_TEXT = re.compile(r'rev\s*=\s*"fvm-v([^"\n]*)"|FVM\.version\s*=\s*"([^"\n]*)"')
# A version, as opposed to a placeholder such as `<version>`.
RE_VERSION = re.compile(r"[0-9]+(?:\.[0-9]+)*(?:-[0-9A-Za-z.]+)?")


def version_texts(prefix: str, files: list[str]) -> list[str]:
    """The files, among `files`, whose versions are checked: the repository's README, the
    package's README and CONTRIBUTING, and the manual's `.lean` and `.md` files."""
    tops = {"README.md", prefix + "README.md", prefix + "CONTRIBUTING.md"}
    docs = prefix + "docs/"
    return [
        f for f in files if f in tops or f.startswith(docs) and Path(f).suffix in (".lean", ".md")
    ]


def check_versions(top: Path, prefix: str, files: list[str]) -> list[str]:
    """The texts that name a version of FVM other than the one of the package's lakefile.toml."""
    lakefile = prefix + "lakefile.toml"
    try:
        version = tomllib.loads((top / lakefile).read_text(encoding="utf-8")).get("version")
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError):
        version = None
    if not isinstance(version, str):
        return [f"{lakefile}: no version, which the texts that require FVM must name"]
    out: list[str] = []
    for rel in version_texts(prefix, files):
        text = (top / rel).read_text(encoding="utf-8", errors="replace")
        for m in RE_VERSION_TEXT.finditer(text):
            named = m.group(1) if m.group(1) is not None else m.group(2)
            if RE_VERSION.fullmatch(named) and named != version:
                line = text.count("\n", 0, m.start()) + 1
                out.append(f"{rel}:{line}: names version {named}, lakefile.toml's is {version}")
    return out


# --- FVM's run -------------------------------------------------------------------------------


def check_file(rel: str, data: bytes) -> list[str]:
    """The problems of one file, in line order."""
    found: list[tuple[int, str]] = []
    if b"\r" in data:
        first = data[: data.index(b"\r")].count(b"\n") + 1
        n = data.count(b"\r")
        found.append((first, f"carriage return: CRLF or CR line endings ({n})"))
    if data and not data.endswith(b"\n"):
        found.append((data.count(b"\n") + 1, "no newline at the end of the file"))
    lean = rel.endswith(".lean")
    for i, line in enumerate(data.split(b"\n"), 1):
        line = line.rstrip(b"\r")
        if line != line.rstrip():
            found.append((i, "trailing whitespace"))
        if lean and b"\t" in line:
            found.append((i, "tab character"))
    if lean:
        found += escape_problems(data.decode("utf-8", errors="replace"), "none in FVM")
    found.sort(key=lambda p: p[0])
    return [f"{rel}:{line}: {msg}" for line, msg in found]


def check_toolchains(top: Path, prefix: str) -> list[str]:
    """The problem with the package's two toolchain files, under `prefix` in the repository."""
    tc, docs_tc = prefix + TOOLCHAIN, prefix + DOCS_TOOLCHAIN
    main, docs = top / tc, top / docs_tc
    if not main.is_file() or not docs.is_file():
        missing = tc if not main.is_file() else docs_tc
        return [f"{missing}: missing (the two toolchain files must be identical)"]
    if main.read_bytes() != docs.read_bytes():
        a, b = main.read_text(encoding="utf-8").strip(), docs.read_text(encoding="utf-8").strip()
        return [f"{docs_tc}: {b!r} differs from {tc}: {a!r}"]
    return []


def check(top: Path, prefix: str, files: list[str]) -> list[str]:
    """The problems of the package under `prefix` in the repository at `top`, whose files to check
    are `files`."""
    problems: list[str] = []
    for rel in files:
        problems += check_file(rel, (top / rel).read_bytes())
    return problems + check_toolchains(top, prefix) + check_versions(top, prefix, files)


def run(root: Path, env: dict[str, str] | None = None) -> int:
    """FVM's run, on the package at `root`."""
    where = locate(root, env)
    files = tracked(root, env)
    if where is None or files is None:
        # The verdict line, so that check.sh's summary shows why: a copy of the package without
        # `.git` has no tracked files to check.
        print(
            f"hygiene: NOT RUN: git cannot list the tracked files of {root} (no .git: a copy "
            "without the repository?); run it in a clone"
        )
        return 2
    if where[1] + "lakefile.toml" not in files:
        # A copy of the package inside another repository, untracked or ignored: git lists that
        # repository's files, none of the package's.
        print(
            f"hygiene: NOT RUN: git tracks no {where[1]}lakefile.toml in {where[0]} (a copy of the "
            "package that its repository does not track?); run it in a clone"
        )
        return 2
    problems = check(*where, files)
    for p in problems:
        print(p)
    status = "FAILED" if problems else "ok"
    print(f"hygiene: {status} ({len(problems)} problems; {len(files)} files)")
    return 1 if problems else 0


# --- a language's run ------------------------------------------------------------------------

# The keys of a language's row that this script reads, each a list of module names.
ROW_KEYS = ("roots", "tests", "bv_decide")


def within(name: str, root: str) -> bool:
    """Whether module `name` is `root` or under it."""
    return name == root or name.startswith(root + ".")


def load_row(path: Path) -> tuple[dict[str, list[str]], list[str]]:
    """The keys of ROW_KEYS of a language's row in its file `path`, and why the row cannot be
    used, one message each."""
    try:
        cfg = tomllib.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
        return {}, [f"{path}: {e}"]
    row: dict[str, list[str]] = {}
    for k in ROW_KEYS:
        v = cfg.get(k, [])
        if not isinstance(v, list) or not all(isinstance(x, str) for x in v):
            return {}, [f"{path}: {k} is not a list of module names"]
        row[k] = v
    if not row["roots"]:
        return {}, [f"{path}: no roots, the root modules of the language"]
    mine = row["roots"] + row["tests"]
    bad = [r for r in row["bv_decide"] if not any(within(r, m) for m in mine)]
    return row, [f"{path}: bv_decide root {r} is under no root of the row" for r in bad]


def lean_files(base: Path, modules: list[str]) -> list[Path]:
    """The `.lean` files on disk of the modules under `modules`, relative to `base`: module `A.B`
    is the file `A/B.lean` and every `.lean` file under the folder `A/B/`, hidden folders aside."""
    found: set[Path] = set()
    for m in modules:
        path = base.joinpath(*m.replace("«", "").replace("»", "").split("."))
        if path.with_name(path.name + ".lean").is_file():
            found.add(path.with_name(path.name + ".lean"))
        if path.is_dir():
            found.update(
                f
                for f in path.rglob("*.lean")
                if f.is_file() and not any(p.startswith(".") for p in f.relative_to(base).parts)
            )
    return sorted(found)


def run_language(path: Path, root: Path | None) -> int:
    """A language's run: the proof escapes of the modules of the row in the file `path`, under
    `root`, by default the folder of `path`."""
    row, bad = load_row(path)
    base = root or path.resolve().parent
    files = [] if bad else lean_files(base, row["roots"] + row["tests"])
    if not bad and not files:
        bad = [f"{base}: no .lean file of the modules of {path}"]
    if bad:
        for line in bad:
            print(line)
        print(f"hygiene: FAILED (no row of a language to check in {path})")
        return 2
    allowed = f"bv_decide in {path}: {', '.join(row['bv_decide']) or 'none'}"
    problems: list[str] = []
    for f in files:
        rel = f.relative_to(base).as_posix()
        name = rel.removesuffix(".lean").replace("/", ".")
        bv = None if any(within(name, r) for r in row["bv_decide"]) else allowed
        text = f.read_text(encoding="utf-8", errors="replace")
        problems += [f"{rel}:{line}: {msg}" for line, msg in escape_problems(text, bv)]
    for p in problems:
        print(p)
    status = "FAILED" if problems else "ok"
    lang = row["roots"][0]
    print(f"hygiene: {status} (language {lang}: {len(problems)} proof escapes; {len(files)} files)")
    return 1 if problems else 0


# --- self-test -------------------------------------------------------------------------------

TC = "leanprover/lean4:v4.35.0\n"
# A chapter of a manual in Verso: its prose and a block that is not Lean name the escapes freely.
VERSO_CLEAN = (
    "import VersoManual\n"
    '#doc (Manual) "Title" =>\n'
    "No `native_decide`, no `bv_decide`: they trust compiled code.\n"
    "```lean\n"
    "-- `native_decide` in a comment\n"
    "example : True := trivial\n"
    "```\n"
    "```\n"
    'rev = "fvm-v0.2.0"\n'
    "set_option debug.skipKernelTC true\n"
    "```\n"
)
CLEAN = {
    TOOLCHAIN: TC,
    DOCS_TOOLCHAIN: TC,
    "lakefile.toml": 'name = "x"\nversion = "0.2.0"\n',
    "A.lean": "def a : Nat := 1\n\n-- a comment\n",
    "C.lean": '/-- Never `native_decide`. -/\ndef c : String := "bv_decide" -- bv_check\n',
    "README.md": "# Title\n\nText\twith a tab, allowed outside Lean.\n",
    "CONTRIBUTING.md": 'Require `rev = "fvm-v<version>"`;\ncheck `FVM.version = "0.2.0"`.\n',
    "docs/Manual.lean": VERSO_CLEAN,
    "x.py": "x = 1\n",
    "s.sh": "#!/bin/sh\necho ok\n",
    "c.toml": 'name = "x"\n',
    "w.yml": "a: 1\n",
    "d.json": "{}\n",
    "empty.md": "",
    # Not checked: another suffix.
    "Makefile": "all:\n\techo ok \n",
    "notes.txt": "trailing \n",
}
# Present but untracked: not checked.
UNTRACKED = {"Scratch.lean": "def\tx := 1 \r\n"}


def escape(rel: str, line: int, tok: str, why: str, allowed: str = "none") -> str:
    """The problem line of a proof escape, for the expected results."""
    return f"{rel}:{line}: {tok} is outside the roots allowed to use it ({allowed}): it {why}"


# Planted problems: (path, text, the expected problems).
PLANTED = [
    ("A.lean", "def a : Nat := 1 \n\n-- ok\n", ["A.lean:1: trailing whitespace"]),
    ("README.md", "# Title\n\nText\t\n", ["README.md:3: trailing whitespace"]),
    ("x.py", "x = 1\ny = 2", ["x.py:2: no newline at the end of the file"]),
    (
        "w.yml",
        "a: 1\nb: 2\r\nc: 3\r\n",
        ["w.yml:2: carriage return: CRLF or CR line endings (2)"],
    ),
    ("B.lean", "def b : Nat :=\n\t1\n", ["B.lean:2: tab character"]),
    (
        DOCS_TOOLCHAIN,
        "leanprover/lean4:v4.36.0\n",
        [
            "docs/lean-toolchain: 'leanprover/lean4:v4.36.0' differs from lean-toolchain: "
            "'leanprover/lean4:v4.35.0'"
        ],
    ),
    # Proof escapes: an example leaves no constant for the axiom gate; FVM allows the `bv_decide`
    # family nowhere either; in a Verso file, its Lean blocks are checked.
    (
        "E.lean",
        "example : 2 + 2 = 4 := by\n  native_decide\n",
        [escape("E.lean", 2, "native_decide", NATIVE)],
    ),
    (
        "E.lean",
        "theorem t (x : BitVec 8) : x &&& x = x := by\n  bv_decide\n",
        [escape("E.lean", 2, "bv_decide", BV, "none in FVM")],
    ),
    (
        "docs/Manual.lean",
        VERSO_CLEAN.replace("trivial\n", "by\n  decide +native\n"),
        [escape("docs/Manual.lean", 7, "decide +native", NATIVE)],
    ),
    # Version texts: a `rev` and an `FVM.version` that name another version than lakefile.toml's.
    (
        "README.md",
        '# Title\n\n```toml\nrev = "fvm-v0.1.0"\n```\n',
        ["README.md:4: names version 0.1.0, lakefile.toml's is 0.2.0"],
    ),
    (
        "docs/Manual.lean",
        VERSO_CLEAN + '\n`example : FVM.version = "0.1.0" := rfl`\n',
        ["docs/Manual.lean:13: names version 0.1.0, lakefile.toml's is 0.2.0"],
    ),
    (
        "lakefile.toml",
        'name = "x"\n',
        ["lakefile.toml: no version, which the texts that require FVM must name"],
    ),
]

# Lean sources and the proof escapes found in them, (line, escape): each kind at its line, and the
# same names inside a comment, a docstring, a string, a char literal or a longer name, never.
ESCAPE_CASES = [
    (
        "native_decide in an example",
        "example : 2 + 2 = 4 := by\n  native_decide\n",
        [(2, "native_decide")],
    ),
    ("decide +native", "theorem t : 2 + 2 = 4 := by decide +native\n", [(1, "decide +native")]),
    (
        "decide (config := ...)",
        "example : 1 = 1 := by\n  decide (config := { kernel := false, native := true })\n",
        [(2, "decide (native := true)")],
    ),
    (
        "decide (native := true)",
        "example : 1 = 1 := by decide +kernel (native := true)\n",
        [(1, "decide (native := true)")],
    ),
    (
        "decide without native",
        "example : 1 = 1 := by decide\nexample : 1 = 1 := by decide -native\n"
        "example : decide (1 = 1) = true := rfl\n",
        [],
    ),
    (
        "debug.skipKernelTC",
        "set_option debug.skipKernelTC true in\ntheorem t : True := trivial\n",
        [(1, "debug.skipKernelTC")],
    ),
    (
        "the axioms",
        "#print axioms Lean.ofReduceBool\nopen Lean in\n#check @ofReduceNat\n"
        "#check Lean.trustCompiler\n",
        [(1, "Lean.ofReduceBool"), (3, "ofReduceNat"), (4, "Lean.trustCompiler")],
    ),
    (
        "the bv_decide family",
        "example (x : BitVec 8) : x &&& x = x := by\n  bv_decide\n"
        'example : True := by bv_decide?\nexample : True := by bv_check "t.lrat"\n',
        [(2, "bv_decide"), (3, "bv_decide?"), (4, "bv_check")],
    ),
    ("a line comment", "def x := 1 -- native_decide, bv_decide\n", []),
    (
        "a nested block comment",
        "/- outer /- inner -/ native_decide\n  debug.skipKernelTC -/\ndef x := 1\n",
        [],
    ),
    (
        "a docstring and a module doc",
        "/-! Never `bv_decide`. -/\n/-- Not `native_decide`. -/\ndef x := 1\n",
        [],
    ),
    (
        "string literals",
        'def s := "native_decide \\" bv_decide"\ndef r := r"native_decide"\n'
        'def q := r#"a "bv_decide" b"#\n',
        [],
    ),
    (
        "longer names",
        "def native_decide' := 1\ndef my_bv_decide := native_decide'\n"
        "theorem bv_decide_ok : True := trivial\n#check Lean.ofReduceBool_eq\n",
        [],
    ),
    (
        "char literals and primes",
        "def c : Char := '\"'\ndef e : Char := '\\''\ndef h (f' : Nat) := (c, native_decide)\n",
        [(3, "native_decide")],
    ),
    (
        "after a block comment",
        "/- a\n-/ example : True := by native_decide\n",
        [(2, "native_decide")],
    ),
    (
        "a Verso file",
        VERSO_CLEAN.replace("trivial\n", "by native_decide\n")
        + "```lean -show\nexample : True := by\n  bv_decide\n```\n",
        [(6, "native_decide"), (14, "bv_decide")],
    ),
    # A `#doc` line that is no command leaves the file an ordinary one, checked to its end.
    (
        "#doc in a comment",
        "/-\n#doc\n-/\nexample : 2 + 2 = 4 := by native_decide\n",
        [(4, "native_decide")],
    ),
    (
        "#doc in a docstring",
        "/-- A doc.\n#doc\n-/\ndef x := 1\nexample : True := by native_decide\n",
        [(5, "native_decide")],
    ),
    (
        "#doc in a string",
        'def s := "a\n#doc (Manual) \\"T\\" =>\n"\nexample : True := by native_decide\n',
        [(4, "native_decide")],
    ),
    # Every form of `decide` that may evaluate natively.
    (
        "decide's native forms",
        "example : 1 = 1 := by decide (native := Bool.true)\n"
        "example : 1 = 1 := by decide +«native»\n"
        "example : 1 = 1 := by decide (config := { native := Bool.true })\n"
        "example : 1 = 1 := by decide (native := (true))\n"
        "example : 1 = 1 := by decide (native := !false)\n"
        "example : 1 = 1 := by decide (config := cfg)\n"
        "example : 1 = 1 := by decide («native» := true)\n",
        [
            (1, "decide (native := true)"),
            (2, "decide +native"),
            (3, "decide (native := true)"),
            (4, "decide (native := true)"),
            (5, "decide (native := true)"),
            (6, "decide (config := …)"),
            (7, "decide (native := true)"),
        ],
    ),
    (
        "decide's literal configurations",
        "example : 1 = 1 := by decide (native := false)\n"
        "example : 1 = 1 := by decide (config := { kernel := true, native := false })\n"
        "example : 1 = 1 := by decide (config := {})\n",
        [],
    ),
    # A `sorry` that a `#guard_msgs` hides: the ways to one that name no `sorry`, and the
    # `#guard_msgs` that expects its warning, in either quote form, or drops it.
    (
        "admit, sorryAx, debug.byAsSorry",
        "example : False := by admit\n#check @sorryAx\n"
        "set_option debug.byAsSorry true in\nexample : False := by trivial\n",
        [(1, "admit"), (2, "sorryAx"), (3, "debug.byAsSorry")],
    ),
    (
        "#guard_msgs expecting a sorry's warning",
        "/-- warning: declaration uses `sorry` -/\n#guard_msgs in\nexample : False := sorry\n"
        "/--\nwarning: declaration uses\n'sorry'\n-/\n#guard_msgs in\nexample : False := sorry\n",
        [(1, "declaration uses `sorry`"), (5, "declaration uses 'sorry'")],
    ),
    (
        "#guard_msgs dropping warnings or errors",
        "#guard_msgs (drop warning) in\nexample : False := sorry\n"
        "#guard_msgs(info, drop all) in\nexample : False := sorry\n"
        "#guard_msgs (drop error) in\nexample : False := sorry\n",
        [(line, "#guard_msgs (drop …)") for line in (1, 3, 5)],
    ),
    (
        "a sorry that fails the build or a tactic",
        "example : True := sorry\n"
        "/-- error: the tactic failed -/\n#guard_msgs in\nexample : True := by my_tac [sorry]\n"
        "/-- info: 1 -/\n#guard_msgs (drop info) in\n#eval 1\n",
        [],
    ),
]

# A language's package: its row, with keys that this script does not read, modules under its
# roots and the roots of its tests, and a module outside them, which is not checked.
LANG_ROW = (
    'roots = ["Toy", "Main"]\ntests = ["Toy.Tests"]\nexternal = ["Init"]\n'
    'bv_decide = ["Toy.Tests.Bv"]\nbv_decide_certificates = ["Toy.Tests.Bv"]\n'
)
LANG_TREE = {
    "layers.toml": LANG_ROW,
    "Toy.lean": "import Toy.A\n",
    "Toy/A.lean": "/-- Not `bv_decide`. -/\ndef a := 1\n",
    "Main.lean": "def main : IO Unit := pure ()\n",
    "Toy/Tests/Bv.lean": "example (x : BitVec 8) : x &&& x = x := by bv_decide\n",
    "Toy/Tests/Bv/Wide.lean": "example (x : BitVec 64) : x ||| x = x := by\n  bv_decide\n",
    "Other.lean": "example : True := by native_decide\n",
    "Toy/.hidden/H.lean": "example : True := by native_decide\n",
}
# Planted in the language's package: (path, text, the expected `FILE:LINE: escape` of each line).
LANG_PLANTED = [
    (
        "Toy/Tests/Other.lean",
        "example : True := by\n  bv_decide\n",
        ["Toy/Tests/Other.lean:2: bv_decide"],
    ),
    ("Toy/A.lean", "theorem a : True := by\n  bv_decide\n", ["Toy/A.lean:2: bv_decide"]),
    (
        "Toy/Tests/Bv/Nat.lean",
        "example : 2 + 2 = 4 := by native_decide\n",
        ["Toy/Tests/Bv/Nat.lean:1: native_decide"],
    ),
    (
        "Main.lean",
        "set_option debug.skipKernelTC true in\ndef main : IO Unit := pure ()\n",
        ["Main.lean:1: debug.skipKernelTC"],
    ),
    (
        "Toy/Tests/Bv.lean",
        "example : 1 = 1 := by decide +native\n",
        ["Toy/Tests/Bv.lean:1: decide +native"],
    ),
    (
        "Toy/Tests/Bv/Hidden.lean",
        "#guard_msgs (drop warning) in\nexample : False := by admit\n",
        ["Toy/Tests/Bv/Hidden.lean:1: #guard_msgs (drop …)", "Toy/Tests/Bv/Hidden.lean:2: admit"],
    ),
]
# Rows that cannot be used: (name, text of layers.toml).
LANG_BAD_ROWS = [
    ("a bv_decide root under no root", 'roots = ["Toy"]\nbv_decide = ["Elsewhere"]\n'),
    ("no roots", 'tests = ["Toy.Tests"]\n'),
    ("roots not a list", 'roots = "Toy"\n'),
    ("not TOML", 'roots = ["Toy"\n'),
    ("no file", 'roots = ["Nothing"]\n'),
]


def git_env() -> dict[str, str]:
    """An environment in which git ignores the user's and the system's configuration."""
    return os.environ | {"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}


def write_tree(root: Path, files: dict[str, str]) -> None:
    """The files `files` under `root`."""
    for rel, text in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(text.encode("utf-8"))


def write_repo(root: Path, files: dict[str, str]) -> None:
    """A git repository at `root` that tracks `files`, with the untracked files beside them."""
    write_tree(root, files | UNTRACKED)
    env = git_env()
    subprocess.run(["git", "init", "-q", str(root)], check=True, env=env)
    subprocess.run(["git", "-C", str(root), "add", "--", *files], check=True, env=env)


def run_quiet(root: Path) -> int:
    """FVM's run on `root`, its output dropped."""
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        return run(root, git_env())


def main_lines(argv: list[str]) -> tuple[int, list[str]]:
    """The exit code and the output lines of the command line `argv`."""
    out = io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
        code = main(argv)
    return code, out.getvalue().splitlines()


def self_test() -> int:
    """Plant each problem and check that it is found, at its line, and that clean trees pass."""
    errors: list[str] = []
    checks = 0

    def expect(name: str, got: object, want: object) -> None:
        nonlocal checks
        checks += 1
        if got != want:
            errors.append(f"{name}: got {got!r}, expected {want!r}")

    for name, text, want in ESCAPE_CASES:
        expect(f"escapes: {name}", [(line, tok) for line, tok, _ in escapes(text)], want)

    with tempfile.TemporaryDirectory() as tmp:
        clean = Path(tmp) / "clean"
        write_repo(clean, CLEAN)
        files = tracked(clean, git_env())
        want = sorted(f for f in CLEAN if Path(f).suffix in SUFFIXES)
        expect("clean: files", files, want)
        expect("clean: problems", check(clean, "", files or []), [])
        expect("clean: exit", run_quiet(clean), 0)

        # Each planted file alone: exactly its problems, with their lines.
        for i, (rel, text, want) in enumerate(PLANTED):
            root = Path(tmp) / f"bad{i}"
            write_repo(root, CLEAN | {rel: text})
            expect(f"planted {rel}", check(root, "", tracked(root, git_env()) or []), want)
            expect(f"planted {rel}: exit", run_quiet(root), 1)

        # A missing toolchain file.
        root = Path(tmp) / "notoolchain"
        write_repo(root, {k: v for k, v in CLEAN.items() if k != DOCS_TOOLCHAIN})
        expect("no docs toolchain: exit", run_quiet(root), 1)

        # A package in a folder of its repository: its files and the repository's own, at the
        # top and under a hidden folder, are checked, named from the top; another package's are
        # not, nor its toolchain, its version or its proof escapes.
        root = Path(tmp) / "repo"
        pkg = root / "pkg"
        write_repo(
            root,
            {f"pkg/{k}": v for k, v in CLEAN.items()}
            | {
                "README.md": "# The repository \n",
                ".github/w.yml": "a: 1 \n",
                "lang/C.lean": "def c := 1 \nexample : True := by native_decide\n",
                "lang/lean-toolchain": "leanprover/lean4:v4.36.0\n",
                "lang/README.md": 'rev = "fvm-v0.1.0"\n',
            },
        )
        files = tracked(pkg, git_env())
        want = [f"pkg/{f}" for f in CLEAN if Path(f).suffix in SUFFIXES]
        expect("in a folder: files", files, sorted(want + ["README.md", ".github/w.yml"]))
        top, prefix = locate(pkg, git_env()) or (root, "")
        expect("in a folder: prefix", prefix, "pkg/")
        expect(
            "in a folder: problems",
            check(top, prefix, files or []),
            [".github/w.yml:1: trailing whitespace", "README.md:1: trailing whitespace"],
        )
        expect("in a folder: exit", run_quiet(pkg), 1)
        # The repository's README names FVM's version too.
        write_repo(root, {"README.md": '# The repository\n\nrev = "fvm-v0.1.0"\n'})
        expect(
            "in a folder: the repository's README",
            check_versions(top, prefix, files or []),
            ["README.md:3: names version 0.1.0, lakefile.toml's is 0.2.0"],
        )

        # Not a git repository: the check cannot run.
        root = Path(tmp) / "nogit"
        root.mkdir()
        expect("no git: exit", run_quiet(root), 2)

        # A copy of the package inside another repository, untracked or under an ignored hidden
        # folder: git lists none of its files, so the check cannot run, whatever the copy holds.
        outer = Path(tmp) / "outer"
        write_repo(outer, {"README.md": "# Another repository\n", ".gitignore": ".work/\n"})
        for sub in ("sub/pkg", ".work/pkg"):
            copy = outer / sub
            write_tree(copy, CLEAN | {"E.lean": "example : True := by native_decide\n"})
            expect(f"an untracked copy at {sub}: exit", run_quiet(copy), 2)

        # A language's run: only the proof escapes, in its modules on disk, git or not; the
        # `bv_decide` family under the roots of its key `bv_decide` only.
        lang = Path(tmp) / "lang"
        write_tree(lang, LANG_TREE)
        row = str(lang / "layers.toml")
        code, out = main_lines(["--language", row])
        expect(
            "language: clean",
            (code, out),
            (0, ["hygiene: ok (language Toy: 0 proof escapes; 5 files)"]),
        )
        for i, (rel, text, want) in enumerate(LANG_PLANTED):
            root = Path(tmp) / f"lang{i}"
            write_tree(root, LANG_TREE | {rel: text})
            code, out = main_lines(["--language", str(root / "layers.toml")])
            got = [line.split(" is outside")[0] for line in out[:-1]]
            expect(f"language planted {rel}", (code, got), (1, want))
            expect(f"language planted {rel}: verdict", out[-1].startswith("hygiene: FAILED"), True)
        # The message names the roots that may use it.
        code, out = main_lines(["--language", str(Path(tmp) / "lang0" / "layers.toml")])
        path = Path(tmp) / "lang0" / "layers.toml"
        expect(
            "language: message",
            out[0],
            escape(
                "Toy/Tests/Other.lean", 2, "bv_decide", BV, f"bv_decide in {path}: Toy.Tests.Bv"
            ),
        )
        # Rows that cannot be used, and a file that does not exist.
        for i, (name, text) in enumerate(LANG_BAD_ROWS):
            root = Path(tmp) / f"langbad{i}"
            write_tree(root, LANG_TREE | {"layers.toml": text})
            expect(f"language: {name}", main_lines(["--language", str(root / "layers.toml")])[0], 2)
        expect("language: no file", main_lines(["--language", str(lang / "none.toml")])[0], 2)
        # `--root` names the package when the row's file is elsewhere.
        elsewhere = Path(tmp) / "elsewhere"
        write_tree(elsewhere, {"row.toml": LANG_ROW})
        row = str(elsewhere / "row.toml")
        expect("language: --root", main_lines(["--language", row, "--root", str(lang)])[0], 0)
        expect("language: the row's folder", main_lines(["--language", row])[0], 2)

    for e in errors:
        print("FAIL", e)
    status = "FAILED" if errors else "ok"
    print(f"hygiene self-test: {status} ({len(errors)} errors, {checks} checks)")
    return 1 if errors else 0


def main(argv: list[str] | None = None) -> int:
    """The command line."""
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument(
        "--root",
        type=Path,
        help=f"package root (default: {PKG}, or the folder of the file of --language)",
    )
    ap.add_argument(
        "--language",
        type=Path,
        metavar="FILE",
        help="check the proof escapes of the language whose row FILE holds, not FVM's package",
    )
    ap.add_argument("--self-test", action="store_true")
    opts = ap.parse_args(argv)
    if opts.self_test:
        return self_test()
    if opts.language is not None:
        return run_language(opts.language, opts.root)
    return run(opts.root or PKG)


if __name__ == "__main__":
    sys.exit(main())
