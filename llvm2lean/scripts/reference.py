#!/usr/bin/env python3
"""Write `docs/LLVM2LeanManual/Reference/Modules.lean` and the files of
`docs/LLVM2LeanManual/Reference/Modules/`, the manual's list of modules.

Usage (from the package root):
    python3 -I scripts/reference.py            # write the list
    python3 -I scripts/reference.py --check    # fail (exit 1) if the list or a home is stale

Why: the manual's chapters follow LLVM's Language Reference, not the code, so a reader who meets a
module needs a way back from it to the chapter that explains it. Written by hand, a list of
hundreds of modules falls behind the code with the first new module; this script reads the modules
and their docstrings off the code, so the list cannot, and `--check` fails until a new module has a
docstring and a home.

Inputs:
- the modules: every `.lean` file at the package root (the library's root `LLVM2Lean` and the
  executables' roots) and under `LLVM2Lean/`, except the tests and the validations
  (`LLVM2Lean/Tests/`, `LLVM2Lean/Validations/` and their roots `LLVM2Lean/Tests.lean`,
  `LLVM2Lean/Validations.lean`), which the manual names by library, not module by module;
- their module docstrings: the first `/-!` block of each module. An entry shows its title (the
  block's first paragraph, when it is a `#` heading) or else its first sentence, without the
  parenthesised citations it holds (of LangRef, LLVM's parser, C, POSIX, the manual or other
  documents): the entry links its chapter instead, and the list does not change when a citation
  does;
- `scripts/reference/homes.tsv`: one row per module, `module` (its Lean name) and `chapter` (the
  tag of the manual's chapter that explains it), sorted by module;
- the manual (`docs/LLVM2LeanManual.lean` and the files it includes): the chapters' tags, titles
  and order. A file included with `{include 0 …}` that includes others so is a part, any other
  such file a chapter; only a chapter can be a home.

The output has a section per chapter that is a home, in the manual's order, headed by the
chapter's title (tag `reference-<chapter tag>`), and in it a section per module, in the order of
their names, headed by the module's name (tag `reference-` and the name in lower case without its
dots, as the house rule for a section's tag gives), holding the title, a link to the chapter and,
when there is one, the module's test, `LLVM2Lean.Tests.X` for `LLVM2Lean.X`.

Each chapter's section is a document of its own, `Reference/Modules/<Chapter>.lean` (the chapter's
tag in upper camel case), which `Reference/Modules.lean` includes with `{include 0 …}`. Lean
compiles a `#doc` document into one definition, and the compiler needs a recursion depth that grows
with the number of the document's sections: at Lean's floor for the compiler, 8192, a single
document fails past about 480 sections, and `set_option maxRecDepth` below that floor changes
nothing. A document per chapter keeps each definition to one chapter's modules, so the list grows
with the code; `--check` fails when a chapter holds more than MAX_SECTIONS modules.

`--check` regenerates in memory and exits 1 on a stale or missing file, a file in
`Reference/Modules/` it does not generate, a chapter with more than MAX_SECTIONS modules, a module
without a home row, a row naming no module or naming a module twice, a home that is not a chapter's
tag, a module without a docstring, a title that still cites once its parenthesised citations are
dropped (`§`, or `docs` and a colon), markup outside a title's code spans, two sections with one
tag, two chapters with one file, and a line over 100 characters. Standard library only.
"""

from __future__ import annotations

import argparse
import difflib
import re
import sys
import textwrap
from pathlib import Path

PKG = Path(__file__).resolve().parent.parent
SRC = PKG / "LLVM2Lean"
HOMES = PKG / "scripts" / "reference" / "homes.tsv"
DOCS = PKG / "docs"
FRONT = DOCS / "LLVM2LeanManual.lean"
OUT = DOCS / "LLVM2LeanManual" / "Reference" / "Modules.lean"
OUT_DIR = OUT.with_suffix("")  # one file per chapter, `Reference/Modules/<Chapter>.lean`
MOD = OUT.relative_to(DOCS).with_suffix("").as_posix().replace("/", ".")  # OUT's Lean name
MAX_SECTIONS = 300  # a chapter's modules per file; a single file failed at about 480 sections
WIDTH = 100
EXCLUDED = ("Tests", "Validations")  # libraries of `LLVM2Lean/` the list leaves out

TITLE = "Modules by chapter"
TAG = "reference-modules-by-chapter"
INTRO = ("Every module of the libraries `LLVM2Lean`, `LLVMKit` and `ProofKit` and of the "
         "executables, grouped by the chapter that explains it, in the manual's order, each with "
         "the title of its module docstring and a link to that chapter. Generated from the code by "
         "`llvm2lean/scripts/reference.py`, whose `--check` fails when it is stale.")


# ---------------------------------------------------------------------------------------------
# The modules and their titles


def module_files() -> dict:
    """Lean name -> path, for every module the list holds."""
    out = {}
    for p in sorted(PKG.glob("*.lean")):
        out[p.stem] = p
    for p in sorted(SRC.rglob("*.lean")):
        rel = p.relative_to(SRC)
        if rel.parts[0] in EXCLUDED or rel.with_suffix("").as_posix() in EXCLUDED:
            continue
        out["LLVM2Lean." + ".".join(rel.with_suffix("").parts)] = p
    return out


def outside_code(s: str):
    """Yield (index, char, in_code) for each character of `s`, code spans being backquoted."""
    code = False
    for i, c in enumerate(s):
        if c == "`":
            code = not code
        yield i, c, code


CITATION = re.compile(r"§|\bdocs:|\bnotes? [A-Z]\d|\bLangRef\b|LLParser::|"
                      r"\bC(?:11|17|99|23)\b|\bPOSIX\b")
# What a title may not hold once its parenthesised citations are gone.
CITES = re.compile(r"§|\bdocs:")


def strip_citations(s: str) -> str:
    """`s` without its parenthesised citations: a top-level parenthetical (outside code spans) whose
    text names a section (`§`), the manual (`docs` and a colon), a note, LangRef, LLVM's
    parser (`LLParser::`), C or POSIX."""
    spans, depth, start = [], 0, 0
    for i, c, code in outside_code(s):
        if code:
            continue
        if c == "(":
            if depth == 0:
                start = i
            depth += 1
        elif c == ")" and depth:
            depth -= 1
            if depth == 0:
                spans.append((start, i + 1))
    for a, b in reversed(spans):
        if CITATION.search(s[a:b]):
            s = s[:a].rstrip() + s[b:]
    return " ".join(s.split()).rstrip(" ,;:")


def first_sentence(par: str) -> str:
    """The text of `par` up to its first full stop outside code spans."""
    for i, c, code in outside_code(par):
        if c == "." and not code and (i + 1 == len(par) or par[i + 1].isspace()):
            return par[:i]
    return par


def title_of(path: Path) -> str | None:
    """The module docstring's title: its `#` heading (its first paragraph, which may wrap), else its
    first sentence, without its citations."""
    m = re.search(r"/-!(.*?)-/", path.read_text(encoding="utf-8"), re.S)
    if not m or not m.group(1).strip():
        return None
    par = " ".join(re.split(r"\n\s*\n", m.group(1).strip())[0].split())
    text = par.lstrip("#") if par.startswith("#") else first_sentence(par)
    return strip_citations(text) or None


# ---------------------------------------------------------------------------------------------
# The manual's chapters


def doc_header(path: Path) -> tuple:
    src = path.read_text(encoding="utf-8")
    t = re.search(r'^#doc \(Manual\) "((?:[^"\\]|\\.)*)" =>', src, re.M)
    g = re.search(r'^tag := "([^"]+)"', src, re.M)
    return (t.group(1) if t else path.stem), (g.group(1) if g else "")


def chapters(path: Path = FRONT, out: list | None = None) -> list:
    """(tag, title) of each chapter, in the manual's order, following `{include 0 …}`."""
    out = [] if out is None else out
    for mod in re.findall(r"^\{include 0 ([\w.]+)\}", path.read_text(encoding="utf-8"), re.M):
        f = DOCS / (mod.replace(".", "/") + ".lean")
        if not f.exists():
            continue
        if f != OUT and re.search(r"^\{include 0 ", f.read_text(encoding="utf-8"), re.M):
            chapters(f, out)
        else:
            title, tag = doc_header(f)
            if tag:
                out.append((tag, title))
    return out


# ---------------------------------------------------------------------------------------------
# The homes


def read_homes(errs: list) -> dict:
    """Module -> chapter tag, from `homes.tsv`; a malformed, repeated or unsorted row is a problem."""
    rel = HOMES.relative_to(PKG)
    homes = {}
    lines = HOMES.read_text(encoding="utf-8").splitlines() if HOMES.exists() else []
    if not lines or lines[0].split("\t") != ["module", "chapter"]:
        errs.append(f"{rel}: the first line is not the header `module<TAB>chapter`")
    for n, line in enumerate(lines[1:], 2):
        cols = line.split("\t")
        if len(cols) != 2 or not all(cols):
            errs.append(f"{rel}:{n}: not `module<TAB>chapter`")
            continue
        if cols[0] in homes:
            errs.append(f"{rel}:{n}: {cols[0]} has a second row")
        homes[cols[0]] = cols[1]
    names = [ln.split("\t")[0] for ln in lines[1:]]
    if names != sorted(names):
        errs.append(f"{rel}: the rows are not sorted by module")
    return homes


# ---------------------------------------------------------------------------------------------
# Rendering


def section_tag(name: str) -> str:
    return "reference-" + re.sub(r"[^a-z0-9]", "", name.lower())


def wrap(text: str) -> str:
    """`text` wrapped at WIDTH columns; a code span or a link's `{ref "…"}[…]` is never broken."""
    keep = re.sub(r"`[^`]*`", lambda m: m.group(0).replace(" ", "\x00"), text)
    keep = re.sub(r'\{ref "[^"]*"\}\[[^\]]*\]', lambda m: m.group(0).replace(" ", "\x00"), keep)
    lines = textwrap.wrap(keep, WIDTH, break_long_words=False, break_on_hyphens=False)
    return "\n".join(lines).replace("\x00", " ") + "\n"


def sentence(title: str) -> str:
    return title if title[-1] in ".?!" else title + "."


def test_of(name: str, path: Path) -> str | None:
    """The module's test: `LLVM2Lean/Tests/X.lean` tests `LLVM2Lean/X.lean` (`lakefile.toml`)."""
    if not name.startswith("LLVM2Lean."):
        return None
    t = SRC / "Tests" / path.relative_to(SRC)
    return "LLVM2Lean.Tests." + name.removeprefix("LLVM2Lean.") if t.exists() else None


def file_stem(tag: str) -> str:
    """The file of a chapter's section: its tag in upper camel case, `kits` -> `Kits`."""
    return "".join(w[:1].upper() + w[1:] for w in re.split(r"[^A-Za-z0-9]+", tag) if w)


HEAD = "import VersoManual\n"
GENERATED = "-- Generated by `llvm2lean/scripts/reference.py`: do not edit by hand.\n\n"


def doc(title: str, tag: str) -> str:
    return f'#doc (Manual) "{title}" =>\n%%%\ntag := "{tag}"\n%%%\n\n'


def render(groups: list) -> dict:
    """Path -> text of each generated file: the list, which includes a document per chapter."""
    stems = [file_stem(tag) for tag, _, _ in groups]
    top = [HEAD, *(f"import {MOD}.{st}\n" for st in stems), "\nopen Verso.Genre Manual\n\n",
           GENERATED, doc(TITLE, TAG), wrap(INTRO)]
    files = {}
    for st, (tag, ctitle, mods) in zip(stems, groups):
        top.append(f"\n{{include 0 {MOD}.{st}}}\n")
        sections = []
        for name, title, test in mods:
            tested = f" Tested in `{test}`." if test else ""
            sections.append(f'# `{name}`\n%%%\ntag := "{section_tag(name)}"\n%%%\n\n' + wrap(
                f'{sentence(title)} Explained in {{ref "{tag}"}}[{ctitle}].{tested}'))
        files[OUT_DIR / f"{st}.lean"] = (HEAD + "\nopen Verso.Genre Manual\n\n" + GENERATED
                                        + doc(ctitle, f"reference-{tag}") + "\n".join(sections))
    return {OUT: "".join(top), **files}


def build() -> tuple:
    errs = []
    files = module_files()
    homes = read_homes(errs)
    chaps = chapters()
    known = dict(chaps)
    titles = {}
    for name, path in files.items():
        rel = path.relative_to(PKG)
        t = title_of(path)
        if t is None:
            errs.append(f"{rel}: no module docstring (a `/-!` block)")
            continue
        if CITES.search(t):
            errs.append(f"{rel}: the title still cites: {t}")
        if re.search(r"[*_\[\]{}<>\\|#^$]", re.sub(r"`[^`]*`", "", t)):
            errs.append(f"{rel}: the title has markup outside its code spans: {t}")
        titles[name] = t
        if name not in homes:
            errs.append(f"{rel}: {name} has no row in {HOMES.relative_to(PKG)}")
    for name, tag in homes.items():
        if name not in files:
            errs.append(f"{HOMES.relative_to(PKG)}: {name} names no module")
        elif tag not in known:
            errs.append(f"{HOMES.relative_to(PKG)}: {name}: `{tag}` is not a chapter's tag")
    tags = [section_tag(n) for n in files] + [f"reference-{t}" for t, _ in chaps]
    for t in sorted({t for t in tags if tags.count(t) > 1}):
        errs.append(f"two sections would have the tag {t}")
    groups = []
    for tag, ctitle in chaps:
        mods = [(n, titles[n], test_of(n, files[n])) for n in sorted(files)
                if homes.get(n) == tag and n in titles]
        if mods:
            groups.append((tag, ctitle, mods))
    stems = [file_stem(tag) for tag, _, _ in groups]
    for st in sorted({st for st in stems if stems.count(st) > 1}):
        errs.append(f"two chapters would have the file {st}.lean")
    for tag, _, mods in groups:
        if len(mods) > MAX_SECTIONS:
            errs.append(f"the chapter {tag} has {len(mods)} modules, more than {MAX_SECTIONS}: "
                        "split it in the manual, or split its file here")
    out = render(groups)
    for path, text in out.items():
        for n, line in enumerate(text.splitlines(), 1):
            if len(line) > WIDTH:
                errs.append(f"{path.relative_to(PKG)}:{n}: {len(line)} characters")
    return out, errs, files, groups


def extra_files(out: dict) -> list:
    """The `.lean` files of OUT_DIR that the script does not generate."""
    return sorted(p for p in OUT_DIR.glob("*.lean") if p not in out) if OUT_DIR.is_dir() else []


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args(argv)
    out, errs, files, groups = build()
    if a.check:
        shown = 0
        for path, text in out.items():
            old = path.read_text(encoding="utf-8") if path.exists() else ""
            if not path.exists():
                errs.append(f"{path.relative_to(PKG)} is missing (rerun without --check)")
            elif old != text:
                diff = list(difflib.unified_diff(old.splitlines(), text.splitlines(), "committed",
                                                 "generated", lineterm="", n=1))
                errs.append(f"{path.relative_to(PKG)} is stale ({len(diff)} diff lines; "
                            "rerun without --check)")
                print("\n".join(diff[:max(0, 40 - shown)]), file=sys.stderr)
                shown += len(diff)
        for p in extra_files(out):
            errs.append(f"{p.relative_to(PKG)} is not generated (rerun without --check)")
        for e in errs:
            print(f"reference.py: {e}", file=sys.stderr)
        print(f"reference.py --check: {len(files)} modules, {len(groups)} chapters, "
              f"{len(errs)} problems")
        return 1 if errs else 0
    for e in errs:
        print(f"reference.py: warning: {e}", file=sys.stderr)
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    for p in extra_files(out):
        p.unlink()
    for path, text in out.items():
        path.write_text(text, encoding="utf-8")
    print(f"reference.py: wrote {OUT.relative_to(PKG)} and {len(out) - 1} files in "
          f"{OUT_DIR.relative_to(PKG)}: {len(files)} modules, {len(groups)} chapters, "
          f"{len(errs)} problems")
    return 0


if __name__ == "__main__":
    sys.exit(main())
