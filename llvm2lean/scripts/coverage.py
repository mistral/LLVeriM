#!/usr/bin/env python3
"""Write `docs/LLVM2LeanManual/Semantics/CoverageTable.lean`, the manual's coverage table.

Usage (from the package root):
    python3 -I scripts/coverage.py                  # write the table
    python3 -I scripts/coverage.py --check          # fail (exit 1) if the table or a site is stale
    python3 -I scripts/coverage.py --closings       # compare the chapters' closing sections with it
    python3 -I scripts/coverage.py --propose        # print `sites.tsv` rows for the unplaced sites
    python3 -I scripts/coverage.py --evidence [ID]  # print each row's status and its sources
    python3 -I scripts/coverage.py --chapters       # per chapter: its sub-tables and exceptions
    python3 -I scripts/coverage.py skeleton --langref F --ub F --atomics F

Why: the table says, for each construct of LLVM's Language Reference at the pin (`c46feed`,
`AGENTS.md`, "The pinned specification"), whether the semantics models it, the front end refuses
it, the run answers `unsupported`, elaboration drops it after its checks, or it is not about
semantics. Written by hand, such a table goes stale with the first refusal someone adds; this
script reads the statuses off the code, so the gate can fail when the two disagree.

Inputs:
- `scripts/coverage/headings.tsv`: the rows. One per `##` to `#####` heading of `LangRef.md` (the
  `#####` labels Syntax, Overview, Arguments, Semantics and Example left out), per definition
  term of the headings that list constructs so (`TERM_HEADINGS`), per heading of
  `UndefinedBehavior.md` and `Atomics.md`, and per C library function the semantics runs. Columns:
  `id` (`LR:<line>`, `LR:<line>/<term line>`, `UB:<line>`, `AT:<line>`, `C:<name>`, `X:<name>` for
  a row LangRef lacks), `level` (2 to 5, or `term`), `title`, `first`, `last` (the row's lines,
  cut at the next heading, term or `(anchor)=` line), all written by `skeleton`; then the hand
  columns `chapter` (the manual chapter's tag that explains the row, or the tag of the section that
  does, which the row then links; `-` when none does; empty: the parent's), `status` (empty
  unless no code table decides: prose headings, the parts not about semantics) and `note` (words
  for the cases cell).
- `scripts/coverage/sites.tsv`: one row per refusal or `unsupported` site of the code (below):
  `file`, `decl` (the enclosing declaration), `key` (the message, interpolations written `{}`, at
  most 60 characters; for a call of an attribute helper, the helper and its argument), `row` (ids
  of `headings.tsv`, separated by commas, or a pseudo-row: `invalid`, a message for invalid IR;
  `limit`, a limit of the interpreter, not a construct; `helper`, a helper's own message, whose
  calls are the sites; `unreached`, a site no caller reaches), `case` (the table's words; `(all)`:
  the whole construct; `(table)`: the site enacts a code table's verdict and adds no words) and
  `mode` (`GPU mode`, or empty). Keyed by declaration and message, never by line, so that an edit
  elsewhere leaves it current; a renamed declaration or a reworded message makes `--check` fail
  until someone places it again.
- the code under `LLVM2Lean/` (tests, validations, `IR/Sound/` and theorems left out). A refusal
  site is a string literal of `Frontend/` that the front end's classifier reads as a refusal (a
  part of it after `: ` starts with `unsupported`, as `Elab.ErrKind.of` reads a message) or that
  says "not supported",
  and a call of `rejectAttr`, `guarantee` or `pendingAttr`. An `unsupported` site is a literal of
  `IR/` passed to `unsupported`/`.unsupported`, to the address-capture verdict
  (`capBreach`/`capBreachOut`, `unsupported` after a first argument), or to a `.refused` that the
  step answers `unsupported` (`ArgPre`, `VaPrep`); returned by a reason function (`…Refusal?`,
  `…Refused?`, `…Unsupported?`, `…Why?`, `…why?`, or a `…Why` that returns an `Option`); or the
  body of a message function (`…Why`, `…Msg`, qualified or not) that the code passes to
  `unsupported`/`.unsupported`/`capBreach`/`.refused`, notes for the end of a step
  (`StG.deferNote`) or keeps as a registry doubt (`Reg.doubts`). A message built otherwise is not
  read: one a function of another name returns (`failedStore`, `threadPending`, `Libc.pending`),
  or one joined to a prefix where it is raised. The code tables: `Elab.intrinsicBases`,
  `Elab.noopIntrinsics` and `llvm.prefetch` (intrinsics); the opcodes of `Parser.parseOp`
  (instructions); the parser's `attrTable`, `Elab.fnAttrsDropped`, `Elab.paramAttrsDropped`,
  `Elab.abiAttr` and the string arms of `Elab.applyFnAttr` and `Elab.applyParamAttr`
  (attributes); `Elab.interposable`
  (linkages); `Elab.linkerGlobals` (`llvm.used`); `Elab.mdKindsDropped`, `mdKindsValue`,
  `mdKindsAccess` (metadata kinds attached to instructions); `IR.Libc.Fn.ofName?`,
  `IR.LibmFn.names`, `IR.ThreadFn.name`, `IR.Eh.Fn.ofName?` and `IR.Eh.unmodelled?` (the C and
  C++ libraries);
- `corpus/untestable.tsv`: the features LLVM's newest release lacks, marked "untestable";
- the manual (`docs/LLVM2LeanManual/**/*.lean`): the sections that cite a heading as LangRef
  `c46feed`, "<heading>", or several headings, `"A", "B"`. A row is explained in the first such
  section of its chapter; a construct, else in one of another chapter, else where its heading is;
  a heading, else in its chapter. A row whose `chapter` is a section's tag is explained there.
  Closing sections ("Coverage and readings") are never linked.

A row's status, in order: the hand `status`; an `(all)` site's kind; the code table's verdict;
else, for a construct, its parent's, and for a heading, its parent's when that is not modelled
and the heading has no chapter of its own; else modelled. A heading with constructs below it
counts them, and the manual shows a construct only when its status, cases or note differ from the
most common one under its heading (consecutive siblings of one status, mode and cases merged).
The cases cell leaves out an `unsupported` case that repeats a refused one: the front end refuses
it first, and the run-time check only guards modules built otherwise.

`--check` regenerates in memory and exits 1 on a stale table, an unplaced site, a `sites.tsv`
row that matches no site, an unknown row id or chapter tag, or a built-in, intrinsic base or
opcode without a row. `--closings` reports, per chapter, the entries of the table (as the manual
shows them) that are not modelled or have cases and that the chapter's section "Coverage and
readings" does not name (a report: exit 0).
`skeleton` rewrites `headings.tsv`'s generated columns from the pinned texts, keeping the hand
columns by id, then by title; it is run when the pin moves. Standard library only.
"""

from __future__ import annotations

import argparse
import bisect
import difflib
import re
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

PKG = Path(__file__).resolve().parent.parent
SRC = PKG / "LLVM2Lean"
DATA = PKG / "scripts" / "coverage"
HEADINGS = DATA / "headings.tsv"
SITES = DATA / "sites.tsv"
DOCS = PKG / "docs" / "LLVM2LeanManual"
OUT = DOCS / "Semantics" / "CoverageTable.lean"
UNTESTABLE = PKG / "corpus" / "untestable.tsv"

STATUSES = ("modelled", "refused", "unsupported", "dropped", "not about semantics")
PSEUDO_ROWS = ("invalid", "limit", "helper", "unreached")
HEAD_COLS = ["id", "level", "title", "first", "last", "chapter", "status", "note"]
SITE_COLS = ["file", "decl", "key", "row", "case", "mode"]
# The headings whose constructs LangRef lists as definition terms: a code span on its own line,
# followed by a line starting `:   `.
TERM_HEADINGS = {"Linkage Types", "Calling Conventions", "Visibility Styles", "DLL Storage Classes",
                 "Thread Local Storage Models", "Runtime Preemption Specifiers",
                 "Parameter Attributes", "Function Attributes", "Call Site Attributes",
                 "Global Attributes", "Fast-Math Flags", "Atomic Memory Ordering Constraints"}
LABELS = re.compile(r"^(Syntax|Overview|Arguments|Semantics|Examples?|Example usage)\s*:?\s*$")
# The words a release of LLVM lacks (`corpus/untestable.tsv`).
RELEASE = "LLVM 23.1.6"


# ---------------------------------------------------------------------------------------------
# Reading Lean


@dataclass
class Lit:
    start: int
    line: int
    value: str  # interpolations as `{}`
    raw: str  # the source text of the interpolations' expressions, for the reason functions


@dataclass
class Decl:
    start: int
    line: int
    kw: str
    name: str
    doc: str


@dataclass
class LeanFile:
    rel: str
    src: str
    code: str  # comments and string contents blanked
    lits: list
    decls: list
    moddoc: str
    lines: list = field(default_factory=list)

    def decl_at(self, off: int):
        """The declaration whose text holds offset `off`."""
        k = bisect.bisect_right([d.start for d in self.decls], off)
        return self.decls[k - 1] if k else None


DECL_RE = re.compile(
    r"(?m)^(?:@\[[^\]\n]*\][ \t]*\n?)?[ \t]*(?:(?:private|protected|noncomputable|partial|unsafe|"
    r"nonrec)\s+)*(?P<kw>def|theorem|lemma|abbrev|instance|structure|inductive|opaque|axiom)\b"
    r"[ \t]*(?P<name>[^\s:({\[⦃]*)")


def scan_lean(rel: str, src: str) -> LeanFile:
    """A Lean file's string literals, docstrings and declarations; comments and strings blanked in
    `code`. Block comments nest; `s!` interpolations may hold strings; a character literal (`'"'`)
    is not a string."""
    out = list(src)
    lits, docs = [], []
    i, n = 0, len(src)
    line_of = _line_index(src)

    def blank(a, b):
        for k in range(a, b):
            if out[k] != "\n":
                out[k] = " "

    def read_string(i, interp):
        """From the opening quote at `i`: (index past the closing quote, value, raw)."""
        j, val, raw = i + 1, [], []
        while j < n and src[j] != '"':
            c = src[j]
            if c == "\\" and j + 1 < n:
                if src[j + 1] == "\n":  # a line continuation: the next line's indent is dropped
                    j += 2
                    while j < n and src[j] in " \t":
                        j += 1
                    continue
                val.append({"n": "\n", "t": "\t", '"': '"', "\\": "\\", "{": "{"}.get(src[j + 1], src[j + 1]))
                j += 2
                continue
            if interp and c == "{":
                depth, k = 1, j + 1
                while k < n and depth:
                    if src[k] == '"':
                        k, _, _ = read_string(k, False)
                        continue
                    depth += {"{": 1, "}": -1}.get(src[k], 0)
                    k += 1
                raw.append(src[j + 1:k - 1])
                val.append("{}")
                j = k
                continue
            val.append(c)
            j += 1
        return j + 1, "".join(val), " ".join(raw)

    special = re.compile(r"--|/-|[\"']")
    while i < n:
        m = special.search(src, i)
        if m is None:
            break
        i = m.start()
        c = src[i]
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            blank(i, j)
            i = j
        elif src.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif src.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            kind = "doc" if src.startswith("/--", i) else "mod" if src.startswith("/-!", i) else ""
            if kind:
                docs.append((i, j, kind, src[i + 3:j - 2]))
            blank(i, j)
            i = j
        elif c == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'.!?₀₁₂₃₄₅₆₇₈₉")):
            m = re.match(r"'(?:\\.|[^\\'\n])'", src[i:i + 8])
            if m:
                blank(i, i + m.end())
                i += m.end()
            else:
                i += 1
        elif c == '"':
            interp = src[max(0, i - 2):i] in ("s!", "m!", "f!")
            j, val, raw = read_string(i, interp)
            lits.append(Lit(i, line_of(i), val, raw))
            blank(i + 1, j - 1)
            i = j
        else:
            i += 1
    code = "".join(out)
    decls = []
    ends = [b for (_, b, kind, _) in docs]
    for m in DECL_RE.finditer(code):
        start = m.start("kw")
        doc = ""
        k = bisect.bisect_right(ends, m.start()) - 1
        if k >= 0 and docs[k][2] == "doc" and re.fullmatch(r"\s*(?:@\[[^\]]*\]\s*)?",
                                                           code[docs[k][1]:m.start()]):
            doc = docs[k][3]
        decls.append(Decl(start, line_of(start), m.group("kw"), m.group("name"), doc))
    moddoc = "\n".join(t for (_, _, k, t) in docs if k == "mod")
    return LeanFile(rel, src, code, lits, decls, moddoc, src.splitlines())


def _line_index(src: str):
    starts = [0] + [k + 1 for k, ch in enumerate(src) if ch == "\n"]

    def line_of(off: int) -> int:
        lo, hi = 0, len(starts) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if starts[mid] <= off:
                lo = mid
            else:
                hi = mid - 1
        return lo + 1
    return line_of


def lean_files():
    """The package's sources, as `LeanFile`s, by path relative to the package root."""
    out = {}
    for f in sorted(SRC.rglob("*.lean")):
        rel = f.relative_to(PKG).as_posix()
        if rel.startswith(("LLVM2Lean/Tests/", "LLVM2Lean/Validations/", "LLVM2Lean/IR/Sound/")):
            continue
        out[rel] = scan_lean(rel, f.read_text(encoding="utf-8"))
    return out


# ---------------------------------------------------------------------------------------------
# Sites


@dataclass
class Site:
    file: str
    line: int
    decl: str
    key: str
    kind: str  # "refused" or "unsupported"
    doc: str  # the declaration's docstring
    moddoc: str


HELPERS = ("rejectAttr", "guarantee", "pendingAttr")
REASON_FN = re.compile(r"(?:(?:Refusal|Refused|Unsupported|[Ww]hy)\?|Why)$")
IR_LIT_BEFORE = re.compile(r"(?:(?:\.|\b)unsupported|\.refused)\s*(?:\(\s*)?(?:s!)?$")
SOME_BEFORE = re.compile(r"\bsome\s*\(?\s*(?:s!)?$")
# The address-capture verdict (`capBreach`, `capBreachOut`: `unsupported`, `IR/Sem/Operand.lean`)
# takes whether the check was exact first, then the message.
CAP_ARG = r"\bcapBreach(?:Out)?\s+(?:\((?:[^()]|\([^()]*\))*\)|[\w.]+)\s+"
CAP_LIT_BEFORE = re.compile(CAP_ARG + r"(?:s!)?$")
WHY_CALL = re.compile(r"(?:(?:(?:\.|\b)unsupported|\bdeferNote|\.refused|\(\s*self\s*,)\s*\(?\s*"
                      r"|" + CAP_ARG + r")(?:\w+\.)*(\w+(?:Why|Msg))\b")


def key_of(text: str) -> str:
    return " ".join(text.split())[:60]


def find_sites(files: dict) -> list:
    """Every refusal site of the front end and every `unsupported` site of the semantics."""
    sites = []
    why = {m.group(1) for rel, lf in files.items() if rel.startswith("LLVM2Lean/IR/")
           for m in WHY_CALL.finditer(lf.code)}
    for rel, lf in files.items():
        front = rel.startswith("LLVM2Lean/Frontend/")
        ir = rel.startswith("LLVM2Lean/IR/")
        if not (front or ir):
            continue
        for lit in lf.lits:
            d = lf.decl_at(lit.start)
            if d is None or d.kw in ("theorem", "lemma"):
                continue
            before = lf.code[max(0, lit.start - 40):lit.start]
            if front:
                ok = (any(part.startswith("unsupported") for part in lit.value.split(": "))
                      or "not supported" in lit.value)
            else:
                ok = bool(IR_LIT_BEFORE.search(before)) or bool(
                    CAP_LIT_BEFORE.search(lf.code[max(0, lit.start - 120):lit.start])) or (
                    bool(REASON_FN.search(d.name)) and SOME_BEFORE.search(before)) or (
                    d.name in why and bool(re.search(r":=\s*(?:s!)?$", before)))
            if ok:
                sites.append(Site(rel, lit.line, d.name, key_of(lit.value),
                                  "refused" if front else "unsupported", d.doc, lf.moddoc))
        if front:
            for m in re.finditer(r"\b(rejectAttr|guarantee|pendingAttr)\b[ \t]+([^\n]*)", lf.code):
                d = lf.decl_at(m.start())
                if d is None or d.name in HELPERS:
                    continue
                arg = lf.src[m.start(2):m.end(2)]
                arg = re.sub(r"^site\s+", "", arg)
                arg = re.split(r"\s+(?:a|keep|;)\b|;", arg)[0].strip()
                sites.append(Site(rel, lf.code.count("\n", 0, m.start()) + 1, d.name,
                                  key_of(f"{m.group(1)} {arg}"), "refused", d.doc, lf.moddoc))
    return sites


# ---------------------------------------------------------------------------------------------
# Code tables


def decl_text(lf: LeanFile, name: str) -> str:
    """The source of declaration `name` (to the next declaration)."""
    for k, d in enumerate(lf.decls):
        if d.name == name or d.name.endswith("." + name):
            end = lf.decls[k + 1].start if k + 1 < len(lf.decls) else len(lf.src)
            return lf.src[d.start:end]
    raise SystemExit(f"coverage.py: no declaration {name} in {lf.rel}")


def code_tables(files: dict) -> dict:
    """The code's own lists, as sets of names, each with its source (`file:decl`)."""
    def f(rel):
        return files["LLVM2Lean/" + rel]
    t = {}
    intr = f("Frontend/Elab/Intrinsics.lean")
    t["intrinsics"] = set(re.findall(r'\("(llvm\.[A-Za-z0-9_.]+)",', decl_text(intr, "intrinsicBases")))
    consts = f("Frontend/Elab/Consts.lean")
    t["noop"] = set(re.findall(r'"(llvm\.[A-Za-z0-9_.]+)"', decl_text(consts, "noopIntrinsics")))
    if '"llvm.prefetch"' in decl_text(consts, "intrinsicSym?"):
        t["noop"].add("llvm.prefetch")
    t["opcodes"] = set()
    parse_op = decl_text(f("Frontend/Parser/Instructions.lean"), "parseOp")
    for m in re.finditer(r'(?m)^\s*\|((?:\s*"[a-z_]+"\s*\|?)+)\s*=>', parse_op):
        t["opcodes"] |= set(re.findall(r'"([a-z_]+)"', m.group(1)))
    pattrs = decl_text(f("Frontend/Parser/Attributes.lean"), "attrTable")
    t["parsed"] = dict(re.findall(r'\("([a-z_0-9]+)", \.(\w+)', pattrs))
    attrs = f("Frontend/Elab/Attrs.lean")
    t["fnDropped"] = set(re.findall(r'"([a-z_0-9]+)"', decl_text(attrs, "fnAttrsDropped")))
    t["paramDropped"] = set(re.findall(r'"([a-z_0-9]+)"', decl_text(attrs, "paramAttrsDropped")))
    t["abi"] = set(re.findall(r'\|\s*"([a-z_0-9]+)"\s*=>', decl_text(attrs, "abiAttr")))
    t["guarantee"] = set(re.findall(r'"([a-z_0-9]+)"', decl_text(attrs, "paramAttrsGuarantee")))
    t["fnArms"] = set(re.findall(r'(?m)^\s*\|\s*"([a-z_0-9]+)"\s*=>', decl_text(attrs, "applyFnAttr")))
    t["paramArms"] = set(re.findall(r'(?m)^\s*\|\s*"([a-z_0-9]+)"\s*=>', decl_text(attrs, "applyParamAttr")))
    t["paramTyped"] = set(re.findall(r'\.(?:type|bytes)\s+"([a-z_0-9]+)"', decl_text(attrs, "applyParamAttr")))
    t["mdDropped"] = set(re.findall(r'"([A-Za-z_.0-9-]+)"', decl_text(attrs, "mdKindsDropped")))
    t["mdRead"] = set(re.findall(r'"([A-Za-z_.0-9-]+)"', decl_text(attrs, "mdKindsValue")))
    t["mdRead"] |= set(re.findall(r'"([A-Za-z_.0-9-]+)"', decl_text(attrs, "mdKindsAccess")))
    mod = f("Frontend/Elab/Module.lean")
    t["interposable"] = set(re.findall(r'some "([a-z_]+)"', decl_text(mod, "interposable")))
    t["linkerGlobals"] = set(re.findall(r'"(llvm\.[a-z_.]+)"', decl_text(mod, "linkerGlobals")))
    builtin = f("IR/Syntax/Builtin.lean")
    names = set(re.findall(r'(?m)^\s*\|\s*"([A-Za-z_0-9]+)"\s*=>', decl_text(builtin, "Fn.ofName?")))
    libm = re.findall(r'\("([a-z]+)", \.', decl_text(f("IR/Value/Float/Ops.lean"), "LibmFn.names"))
    names |= set(libm) | {x + "f" for x in libm}
    t["builtins"] = names
    t["threads"] = set(re.findall(r'=>\s*"([A-Za-z_0-9]+)"',
                                  decl_text(f("IR/Concurrency/ThreadLib.lean"), "name")))
    eh = f("IR/Sem/Eh.lean")
    t["cxx"] = set(re.findall(r'(?m)^\s*\|\s*"([A-Za-z_0-9]+)"\s*=>', decl_text(eh, "Fn.ofName?")))
    t["cxxUnmodelled"] = set(re.findall(r'"(__cxa_[a-z_]+)"', decl_text(eh, "unmodelled?")))
    return t


# Attribute forms of the parser (`Parser.AttrForm`) that the elaborator keeps at a function or at
# a parameter by a constructor arm, not a string arm (`Elab.applyFnAttr`, `Elab.applyParamAttr`).
FORM_FN = {"memory": "modelled", "allocSize": "modelled", "allocKind": "modelled",
           "uwtable": "dropped", "alignStack": "dropped", "vscaleRange": "dropped",
           "denormalFPEnv": "dropped", "align": "dropped"}
FORM_PARAM = {"align": "modelled", "captures": "modelled", "range": "modelled",
              "initializes": "modelled", "noFPClass": "modelled", "alignStack": "modelled"}


def attr_status(name: str, heading: str, t: dict):
    """The status of attribute `name` under LangRef heading `heading`, and the code's reason."""
    if name not in t["parsed"]:
        return "refused", "not in the parser's `attrTable`"
    form = t["parsed"][name]
    param = heading == "Parameter Attributes"
    if param:
        if name in t["paramDropped"]:
            return "dropped", "`paramAttrsDropped`"
        if name in t["paramArms"] or name in t["abi"] or name in t["paramTyped"]:
            return "modelled", "an arm of `applyParamAttr`"
        if name in t["guarantee"]:
            return "modelled", "`paramAttrsGuarantee`"
        if form in FORM_PARAM:
            return FORM_PARAM[form], f"the `{form}` arm of `applyParamAttr`"
        return "refused", "`rejectAttr` in `applyParamAttr`"
    if name in t["fnDropped"]:
        return "dropped", "`fnAttrsDropped`"
    if name in t["fnArms"]:
        return "modelled", "an arm of `applyFnAttr`"
    if form in FORM_FN:
        return FORM_FN[form], f"the `{form}` arm of `applyFnAttr`"
    if name in t["paramArms"] or name in t["abi"] or name in t["paramTyped"]:
        return "modelled", "an arm of `applyParamAttr`"
    return "refused", "`rejectAttr` in `applyFnAttr`"


# ---------------------------------------------------------------------------------------------
# Rows


@dataclass
class Row:
    id: str
    level: str
    title: str
    first: int
    last: int
    chapter: str
    hand_status: str
    note: str
    parent: "Row | None" = None
    head: "Row | None" = None  # the `##`/`###` heading it is counted under
    group: str = ""
    status: str = ""
    why: str = ""
    mode: str = ""
    cases: list = field(default_factory=list)  # [(kind, words, mode, site)]
    untestable: str = ""  # "" / "row" / the feature
    children: list = field(default_factory=list)
    section: str = ""  # the section that explains it, when `chapter` names one

    @property
    def is_heading(self) -> bool:
        """A row of its own in the manual: a `##` or `###` heading, a section of UB.md or
        Atomics.md, the C library's row."""
        return self.level in ("2", "3") or self.id == "C:" or self.id.startswith(("UB:", "AT:"))

    def chap(self) -> str:
        r = self
        while r is not None:
            if r.chapter:
                return r.chapter
            r = r.parent
        return "-"


GROUPS = {"UB": "Undefined behaviour", "AT": "Atomics", "C": "C library functions"}


def read_tsv(path: Path, cols: list) -> list:
    rows = []
    lines = path.read_text(encoding="utf-8").splitlines()
    if not lines or lines[0].split("\t") != cols:
        raise SystemExit(f"coverage.py: {path.name}: the header is not {' '.join(cols)}")
    for k, ln in enumerate(lines[1:], 2):
        if not ln.strip() or ln.startswith("#"):
            continue
        f = ln.split("\t")
        if len(f) != len(cols):
            raise SystemExit(f"coverage.py: {path.name}:{k}: {len(f)} fields, not {len(cols)}")
        rows.append(dict(zip(cols, f)))
    return rows


def load_rows() -> list:
    rows = []
    for d in read_tsv(HEADINGS, HEAD_COLS):
        rows.append(Row(d["id"], d["level"], d["title"], int(d["first"] or 0), int(d["last"] or 0),
                        d["chapter"], d["status"], d["note"]))
    lr = [r for r in rows if r.id.startswith(("LR:", "X:"))]
    has_kids = set()
    for k, r in enumerate(lr):
        if r.level == "2":
            nxt = next((q for q in lr[k + 1:] if q.level in ("2", "3")), None)
            if nxt is not None and nxt.level == "3":
                has_kids.add(r.id)
    stack, prev, head, group, pending = [], None, None, None, []
    for r in rows:
        src = "LR" if r.id.startswith("X:") else r.id.split(":")[0]
        if src != prev:
            stack, prev, head = [], src, None
        lv = 6 if r.level == "term" else int(r.level)
        while stack and stack[-1][0] >= lv:
            stack.pop()
        r.parent = stack[-1][1] if stack else None
        if r.parent:
            r.parent.children.append(r)
        stack.append((lv, r))
        if src == "LR":
            if r.level == "2" and r.id in has_kids:
                group = r.title
                for q in pending:
                    q.group = group
                pending = []
            if group is None:
                pending.append(r)
            r.group = group or ""
        else:
            r.group = GROUPS[src]
        if r.is_heading:
            head = r
        else:
            r.head = head
    return rows


# ---------------------------------------------------------------------------------------------
# Statuses

INTR_RE = re.compile(r"'`(llvm\.[^`]+)`'")
INSTR_RE = re.compile(r"^'`([a-z_]+)(?: \.\. to)?`' Instruction$")
MD_RE = re.compile(r"^'`([A-Za-z_.0-9-]+)`'(?: and '`[^`]+`')?(?: (?:Named )?Metadata)?$")
LINKER_RE = re.compile(r"^The '`(llvm\.[a-z_.]+)`' Global Variable$")


def term_name(title: str) -> str:
    m = re.search(r"`([^`]*)`", title)
    s = m.group(1) if m else title
    m = re.match(r"[A-Za-z_][A-Za-z0-9_.]*", s.strip('"'))
    return m.group(0) if m else s


def table_status(r: Row, t: dict):
    """The code table's verdict on row `r`: (status, reason, mode) or None."""
    ttl = r.title
    names = [n.replace(".*", "").rstrip(".") for n in INTR_RE.findall(ttl)]
    if names and r.level in ("4", "5") and r.group == "Intrinsic Functions":
        for n in names:
            if n in t["intrinsics"]:
                return "modelled", "`Elab.intrinsicBases`", ""
        for n in names:
            if n in t["noop"]:
                return "dropped", "`Elab.noopIntrinsics`, `llvm.prefetch`", ""
        return "refused", "not in `Elab.intrinsicBases` (a declaration is accepted, a call refused)", ""
    m = INSTR_RE.match(ttl)
    if m and r.level == "4":
        if m.group(1) in t["opcodes"]:
            return "modelled", "an arm of `Parser.parseOp`", ""
        return "refused", "no arm of `Parser.parseOp`", ""
    m = MD_RE.match(ttl)
    if m and r.level in ("4", "5") and r.group == "Metadata":
        k = m.group(1)
        if k in t["mdRead"]:
            return "modelled", "`Elab.mdKindsValue`, `mdKindsAccess`", ""
        if k in t["mdDropped"] or any(k.startswith(d + ".") for d in t["mdDropped"]):
            return "dropped", "`Elab.mdKindsDropped`", ""
        return "refused", "not in `Elab.mdKindsDropped`, `mdKindsValue`, `mdKindsAccess` (`checkMdKinds`)", ""
    m = LINKER_RE.match(ttl)
    if m and m.group(1) in t["linkerGlobals"]:
        return "dropped", "`Elab.linkerGlobals`", ""
    if r.level == "term" and r.parent is not None:
        a = r.parent
        while a.parent is not None and a.level not in ("2", "3"):
            a = a.parent
        h = a.title
        n = term_name(ttl)
        if h in ("Parameter Attributes", "Function Attributes", "Call Site Attributes") and \
                re.match(r'^"?`"', ttl):
            # a string attribute: the `.str` arms of `applyFnAttr` and `applyParamAttr` keep
            # `alloc-family` at an environment site and drop the others
            if n == "alloc" and "alloc-family" in ttl and h != "Parameter Attributes":
                return "modelled", "the `.str \"alloc-family\"` arm of `applyFnAttr`", ""
            return "dropped", "the `.str` arms of `applyFnAttr`, `applyParamAttr`", ""
        if h in ("Parameter Attributes", "Function Attributes", "Call Site Attributes"):
            s, why = attr_status(n, h, t)
            return s, why, ""
        if h == "Linkage Types":
            if n in t["interposable"]:
                return "refused", "`Elab.interposable`", ""
            return None
    if r.id.startswith("C:") and r.id not in ("C:", "C:other", "C:stdlib"):
        n = r.id[2:]
        if n in t["builtins"]:
            return "modelled", "`IR.Libc.Fn.ofName?`", ""
        if n in t["threads"]:
            return "modelled", "`IR.ThreadFn.name`", ""
        if n in t["cxx"]:
            return "modelled", "`IR.Eh.Fn.ofName?`", ""
        if n in t["cxxUnmodelled"]:
            return "unsupported", "`IR.Eh.unmodelled?`", ""
    return None


def assign(rows: list, sites: list, placed: dict, t: dict, untestable: list):
    """Fill each row's status, cases and untestable mark."""
    by_id = {r.id: r for r in rows}
    for s in sites:
        pl = placed.get(site_key(s))
        if not pl:
            continue
        for rid in pl["row"].split(","):
            if rid in by_id:
                by_id[rid].cases.append((s.kind, pl["case"], pl["mode"], s))
    for r in rows:
        whole = [c for c in r.cases if c[1] == "(all)"]
        tab = table_status(r, t)
        if r.hand_status:
            r.status, r.why = r.hand_status, "hand (`headings.tsv`)"
        elif whole:
            r.status, r.why, r.mode = whole[0][0], "an `(all)` site", whole[0][2]
        elif tab:
            r.status, r.why, r.mode = tab
        elif r.parent is not None and r.parent.status and (not r.is_heading or (
                r.parent.status != "modelled" and r.chapter in ("", "-"))):
            r.status, r.why, r.mode = r.parent.status, "its heading's", r.parent.mode
        else:
            r.status, r.why = "modelled", "default"
        for (feat, ranges) in untestable:
            if r.first == 0 or r.status != "modelled":
                continue
            span = range(r.first, r.last + 1)
            cov = sum(1 for k in span if any(a <= k <= b for a, b in ranges))
            if cov and cov * 2 >= len(span):
                r.untestable = "row"
            elif cov and not r.untestable:
                r.untestable = feat


def read_untestable() -> list:
    out = []
    for ln in UNTESTABLE.read_text(encoding="utf-8").splitlines():
        if ln.startswith("#") or not ln.strip():
            continue
        feat, _, _, where = ln.split("\t")
        ranges = [(int(a), int(b or a)) for a, b in re.findall(r"(\d+)(?:-(\d+))?", where.split(":", 1)[1])]
        out.append((feat, ranges))
    return out


# ---------------------------------------------------------------------------------------------
# Placing


def site_key(s) -> tuple:
    if isinstance(s, Site):
        return (s.file, s.decl, s.key)
    return (s["file"], s["decl"], s["key"])


def load_placed(sites_rows: list) -> dict:
    return {site_key(d): d for d in sites_rows}


CIT_LINE = re.compile(r"LangRef c46feed:(\d+)")
# A citation names one heading or several: `LangRef c46feed, "A", "B"` cites A and B.
CIT_HEAD = re.compile(r'LangRef `?c46feed`?,?\s*("[^"]+"(?:\s*,\s*"[^"]+")*)')
CIT_TITLE = re.compile(r'"([^"]+)"')


def norm_title(s: str) -> str:
    s = re.sub(r"[`'\"]", "", s).lower()
    s = re.sub(r"\s+(instruction|intrinsics?|metadata|named metadata)$", "", " ".join(s.split()))
    return s


def row_at_line(rows: list, ln: int):
    best = None
    for r in rows:
        if r.id.startswith("LR:") and r.first <= ln <= r.last:
            best = r
    return best


def propose(s: Site, rows: list) -> str:
    """A row for an unplaced site: the first LangRef citation of its declaration, a construct its
    message names, the module docstring's first citation, else none."""
    for text in (s.doc,):
        m = CIT_LINE.search(text)
        if m:
            r = row_at_line(rows, int(m.group(1)))
            if r:
                return r.id
    words = re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", s.key.replace("unsupported", ""))
    for w in words[:3]:
        for r in rows:
            if r.level in ("4", "5", "term") and (term_name(r.title) == w or
                                                  re.search(r"`" + re.escape(w) + r"(\.\*)?`", r.title)):
                return r.id
    m = CIT_LINE.search(s.moddoc)
    if m:
        r = row_at_line(rows, int(m.group(1)))
        if r:
            return r.id
    return "?"


# ---------------------------------------------------------------------------------------------
# The manual's sections


@dataclass
class Section:
    file: str
    tag: str
    title: str
    chapter: str
    text: str


HEAD_RE = re.compile(r'^(#+) (.*)$|^#doc \(Manual\) "(.*)" =>')
TAG_RE = re.compile(r'^\s*tag\s*:=\s*"([^"]+)"')


def manual_sections() -> list:
    """Every tagged part of the manual, with its chapter (the file's top tag) and its text."""
    out = []
    for f in sorted(DOCS.rglob("*.lean")):
        if f == OUT:
            continue
        lines = f.read_text(encoding="utf-8").splitlines()
        cur, chapter, buf = None, None, []
        fence = False
        for i, ln in enumerate(lines):
            if ln.startswith("```"):
                fence = not fence
            m = None if fence else HEAD_RE.match(ln)
            if m:
                tag = None
                if i + 1 < len(lines) and lines[i + 1].strip() == "%%%":
                    for u in lines[i + 2:i + 10]:
                        if u.strip() == "%%%":
                            break
                        tm = TAG_RE.match(u)
                        if tm:
                            tag = tm.group(1)
                if cur:
                    cur.text = " ".join(buf)
                    out.append(cur)
                buf = []
                title = m.group(2) if m.group(2) is not None else m.group(3)
                if chapter is None:
                    chapter = tag
                cur = Section(f.relative_to(PKG).as_posix(), tag or (cur.tag if cur else ""), title, chapter or "",
                              "") if (tag or cur) else None
                continue
            buf.append(ln)
        if cur:
            cur.text = " ".join(buf)
            out.append(cur)
    return out


def explained_in(rows: list, secs: list):
    """Each row's section: the first section of its chapter citing its heading, else of any
    chapter (closing sections left out), else its parent's, else its chapter."""
    cites = defaultdict(list)
    for s in secs:
        if s.tag.endswith("-coverage-and-readings"):
            continue
        for m in CIT_HEAD.finditer(" ".join(s.text.split())):
            for t in CIT_TITLE.findall(m.group(1)):
                cites[norm_title(t)].append(s)
    tags = {s.tag: s for s in secs}
    links = {}
    for r in rows:
        if r.section:
            links[r.id] = (r.section, next(s.title for s in secs if s.tag == r.section))
            continue
        ch = r.chap()
        hits = cites.get(norm_title(r.title), [])
        pick = next((s for s in hits if s.chapter == ch), None)
        if pick is None and not r.is_heading and hits:
            pick = hits[0]
        if pick is None and r.parent is not None and r.parent.id in links and not r.is_heading:
            links[r.id] = links[r.parent.id]
            continue
        if pick is None and ch in tags:
            pick = tags[ch]
        if pick is None and hits:
            pick = hits[0]
        links[r.id] = (pick.tag, pick.title) if pick else None
    return links


# ---------------------------------------------------------------------------------------------
# The table


def verso_text(s: str) -> str:
    """A heading or a term as Verso inline text: an instruction's, intrinsic's or metadata kind's
    heading as its code span; a title with markup characters outside its code spans as code."""
    m = re.match(r"^(?:The )?'`([^`]+)`'", s)
    if m:
        return f"`{m.group(1)}`"
    s = s.replace('"`', "`").replace('`"', "`")
    if re.search(r"[*_\[\]{}<>\\|#^$]", re.sub(r"`[^`]*`", "", s)):
        return "`" + s.replace("`", "") + "`"
    return s


def status_words(r: Row) -> str:
    st = "`unsupported`" if r.status == "unsupported" else r.status
    if r.mode:
        st += f" ({r.mode})"
    if r.untestable == "row":
        st += f", untestable on {RELEASE}"
    return st


def case_words(r: Row) -> str:
    """The cases cell: the hand note, the untestable feature, then the refused and the
    `unsupported` cases (an `unsupported` case that repeats a refused one is left out: the front end
    refuses it first)."""
    parts = []
    if r.note:
        parts.append(r.note)
    if r.status == "refused" and "parser's" in r.why:
        parts.append("not parsed")
    if r.untestable and r.untestable != "row":
        parts.append(f"untestable on {RELEASE}: {r.untestable}")
    refused = set()
    for kind in ("refused", "unsupported"):
        ws = []
        for (k, words, mode, _) in r.cases:
            if k != kind or words in ("(all)", "(table)", ""):
                continue
            w = words + (f" ({mode})" if mode else "")
            if w not in ws and not (kind == "unsupported" and w in refused):
                ws.append(w)
        refused |= set(ws)
        if ws and not (r.status == kind and not ws):
            label = "`unsupported`" if kind == "unsupported" else "refused"
            parts.append(f"{label}: " + "; ".join(ws))
    return ". ".join(parts)


def shown(rows: list) -> list:
    """The rows the manual shows (module docstring): [([rows], counts)], `counts` the statuses of a
    heading's constructs; consecutive sibling constructs of one status, mode and cases share an
    entry."""
    out = []
    by_head = defaultdict(list)
    for r in rows:
        if r.head is not None and not r.is_heading:
            by_head[r.head.id].append(r)
    for r in rows:
        if r.is_heading:
            cons = by_head.get(r.id, [])
            counts = Counter(c.status for c in cons)
            out.append(([r], counts))
            if not cons:
                continue
            dom = counts.most_common(1)[0][0] if r.group != "C library functions" else None
            run = []
            for c in cons:
                differs = c.status != dom or c.cases and case_words(c) or c.note or c.untestable
                if not differs:
                    if run:
                        out.append((run, None))
                        run = []
                    continue
                q = run[-1] if run else None
                if q is not None and q.status == c.status and q.parent is c.parent and \
                        q.mode == c.mode and q.untestable == c.untestable and \
                        q.section == c.section and case_words(q) == case_words(c):
                    run.append(c)
                else:
                    if run:
                        out.append((run, None))
                    run = [c]
            if run:
                out.append((run, None))
    return out


def wrap_cell(text: str, first: str, width: int = 100) -> str:
    """A Verso table cell wrapped at `width` columns, continuation lines aligned with the cell's
    text; a `{ref "…"}` or a code span is never broken, a link's title only past `width`."""
    import textwrap
    keep = re.sub(r"`[^`]*`", lambda m: m.group(0).replace(" ", "\x00"),
                  text.replace('{ref "', '{ref\x00"'))
    keep = re.sub(r"\]\[[^\]]*\]", lambda m: m.group(0).replace(" ", "\x00"), keep)
    kept = re.sub(r"\}\[[^\]]*\]", lambda m: m.group(0).replace(" ", "\x00"), keep)
    lines = textwrap.wrap(kept, width, initial_indent=first, subsequent_indent=" " * len(first),
                          break_long_words=False, break_on_hyphens=False)
    if any(len(ln) > width for ln in lines):  # a link's title too long for one line: break it
        lines = textwrap.wrap(keep, width, initial_indent=first, subsequent_indent=" " * len(first),
                              break_long_words=False, break_on_hyphens=False)
    return "\n".join(lines).replace("\x00", " ") + "\n"


def group_tag(name: str) -> str:
    t = re.sub(r"[^a-z0-9 -]", "", name.lower())
    return "coverage-" + "-".join(t.split())


INTRO = ("One row per heading of LangRef at commit `c46feed`, of `UndefinedBehavior.md` and "
         "`Atomics.md`, then the C and C++ library functions the semantics runs; the chapter's "
         'section {ref "coverage-how-to-read-the-table"}[How to read the table] gives the legend. '
         "Generated from the code by `llvm2lean/scripts/coverage.py`, whose `--check` fails when "
         "it is stale.")


def render(rows: list, links: dict) -> str:
    out = ["import VersoManual\n\nopen Verso.Genre Manual\n\n",
           "-- Generated by `llvm2lean/scripts/coverage.py`: do not edit by hand.\n\n",
           '#doc (Manual) "The table" =>\n%%%\ntag := "coverage-the-table"\n%%%\n\n',
           wrap_cell(INTRO, ""), "\n"]
    group = None
    for item, counts in shown(rows):
        r0 = item[0]
        if r0.group != group:
            if group is not None:
                out.append(":::\n\n")
            group = r0.group
            out.append(f"# {verso_text(group)}\n%%%\ntag := \"{group_tag(group)}\"\n%%%\n\n")
            out.append(":::table +header\n*\n  * heading or construct\n  * status\n  * cases\n"
                       "  * explained in\n")
        if len(item) == 1:
            name = verso_text(r0.title)
        elif len(item) <= 4:
            name = ", ".join(verso_text(c.title) for c in item)
        else:
            name = f"{verso_text(item[0].title)} to {verso_text(item[-1].title)} ({len(item)})"
        if not r0.is_heading:
            name = "↳ " + name
        if counts:
            st = ", ".join(f"{n} {'`unsupported`' if s == 'unsupported' else s}"
                           for s, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])))
            if r0.status != "modelled" or r0.hand_status:
                st = status_words(r0) + "; constructs: " + st
        else:
            st = status_words(r0)
        cw = case_words(r0) or "none"
        link = links.get(r0.id)
        ln = f'{{ref "{link[0]}"}}[{link[1].replace("`", "")}]' if link else "none"
        out.append("*\n" + wrap_cell(name, "  * ") + wrap_cell(st, "  * ") + wrap_cell(cw, "  * ")
                   + wrap_cell(ln, "  * "))
    if group is not None:
        out.append(":::\n")
    return "".join(out)


# ---------------------------------------------------------------------------------------------
# The skeleton


def md_headings(path: Path, prefix: str, terms: bool):
    """(id, level, title, first, last) for each heading of a pinned Markdown text, and each
    definition term under `TERM_HEADINGS` (terms only when `terms`)."""
    lines = path.read_text(encoding="utf-8").splitlines()
    marks = []  # (line, kind, level, title): kind "h", "t" (term), "cut" (an anchor or a label)
    fence, h3 = False, ""
    for i, ln in enumerate(lines, 1):
        if ln.startswith("```"):
            fence = not fence
            continue
        if fence:
            continue
        m = re.match(r"^(#{2,6}) (.+?)\s*$", ln)
        if m:
            lv = len(m.group(1))
            if lv == 5 and LABELS.match(m.group(2)) or lv == 6:
                continue
            marks.append((i, "h", lv, m.group(2)))
            if lv <= 3:
                h3 = m.group(2)
        elif re.match(r"^\([A-Za-z0-9_.:-]+\)=$", ln):
            marks.append((i, "cut", 0, ""))
        elif terms and h3 in TERM_HEADINGS and re.match(r'^"?`[^`]+`', ln) and i < len(lines) \
                and lines[i].startswith(":   "):
            marks.append((i, "t", 9, ln.strip()))
    out = []
    head_line = 0
    for k, (ln, kind, lv, title) in enumerate(marks):
        if kind == "cut":
            continue
        nxt = marks[k + 1][0] - 1 if k + 1 < len(marks) else len(lines)
        if kind == "h":
            head_line = ln
            out.append((f"{prefix}:{ln}", str(lv), title, ln, nxt))
        else:
            out.append((f"{prefix}:{head_line}/{ln}", "term", title, ln, nxt))
    return out


def skeleton(args, t: dict):
    old = read_tsv(HEADINGS, HEAD_COLS) if HEADINGS.exists() else []
    by_id = {d["id"]: d for d in old}
    by_title = {}
    for d in old:
        by_title.setdefault((d["level"], d["title"]), d)
    gen = md_headings(Path(args.langref), "LR", True)
    gen += md_headings(Path(args.ub), "UB", False)
    gen += md_headings(Path(args.atomics), "AT", False)
    gen.append(("C:", "2", "C library functions", 0, 0))
    for n in sorted(t["builtins"] | t["threads"] | t["cxx"] | t["cxxUnmodelled"],
                    key=lambda x: (x in t["threads"], x.startswith("__cxa"), x)):
        gen.append((f"C:{n}", "term", f"`{n}`", 0, 0))
    gen.append(("C:stdlib", "term", "other functions of the C and C++ libraries", 0, 0))
    gen.append(("C:other", "term", "other external functions", 0, 0))
    after = defaultdict(list)  # the `X:` rows, kept after the row they followed
    for k, d in enumerate(old):
        if d["id"].startswith("X:"):
            p = next((q["id"] for q in reversed(old[:k]) if not q["id"].startswith("X:")), "")
            after[p].append(d)
    w = ["\t".join(HEAD_COLS)]
    for (rid, lv, title, a, b) in gen:
        h = by_id.get(rid) or by_title.get((lv, title)) or {}
        w.append("\t".join([rid, lv, title, str(a), str(b), h.get("chapter", ""), h.get("status", ""),
                            h.get("note", "")]))
        w += ["\t".join(d[c] for c in HEAD_COLS) for d in after.get(rid, [])]
    HEADINGS.write_text("\n".join(w) + "\n", encoding="utf-8")
    print(f"coverage.py: wrote {HEADINGS.relative_to(PKG)}: {len(w) - 1} rows")


# ---------------------------------------------------------------------------------------------
# Main


def build():
    files = lean_files()
    t = code_tables(files)
    rows = load_rows()
    secs = manual_sections()
    by_tag = {}
    for s in secs:
        by_tag.setdefault(s.tag, s)
    for r in rows:  # a section's tag in `chapter`: the row's section, and its chapter's tag
        s = by_tag.get(r.chapter)
        if s is not None and s.tag != s.chapter:
            r.section, r.chapter = s.tag, s.chapter
    sites = find_sites(files)
    srows = read_tsv(SITES, SITE_COLS) if SITES.exists() else []
    placed = load_placed(srows)
    assign(rows, sites, placed, t, read_untestable())
    links = explained_in(rows, secs)
    return files, t, rows, sites, srows, placed, secs, links


def problems(t, rows, sites, srows, placed, secs) -> list:
    errs = []
    ids = {r.id for r in rows}
    keys = Counter(site_key(s) for s in sites)
    for s in sites:
        pl = placed.get(site_key(s))
        if pl is None:
            errs.append(f"unplaced site {s.file}:{s.line} ({s.decl}): {s.key!r} (--propose)")
    for d in srows:
        if site_key(d) not in keys:
            errs.append(f"sites.tsv: no site {d['file']} {d['decl']} {d['key']!r}")
        for rid in d["row"].split(","):
            if rid not in ids and rid not in PSEUDO_ROWS:
                errs.append(f"sites.tsv: unknown row {rid!r} ({d['key']!r})")
        if d["case"] == "" and d["row"] not in PSEUDO_ROWS:
            errs.append(f"sites.tsv: no case for {d['key']!r} (words, `(all)` or `(table)`)")
    tags = {s.tag for s in secs} | {"-"}
    for r in rows:
        if r.chapter and r.chapter not in tags:
            errs.append(f"headings.tsv: {r.id}: no chapter tagged {r.chapter!r}")
        if r.hand_status and r.hand_status not in STATUSES:
            errs.append(f"headings.tsv: {r.id}: status {r.hand_status!r} is not one of {STATUSES}")
    cnames = {r.id[2:] for r in rows if r.id.startswith("C:")}
    for n in sorted((t["builtins"] | t["threads"] | t["cxx"] | t["cxxUnmodelled"]) - cnames):
        errs.append(f"headings.tsv: no row C:{n} for a built-in")
    intr_titles = " ".join(r.title for r in rows if r.level in ("4", "5"))
    for b in sorted(t["intrinsics"] | t["noop"]):
        if f"`{b}`" not in intr_titles and f"`{b}.*`" not in intr_titles and \
                not any(r.id.startswith("X:") and b in r.title for r in rows) and b not in KNOWN_HEADLESS:
            errs.append(f"no LangRef heading names the intrinsic {b} (add an X: row or KNOWN_HEADLESS)")
    instr = {m.group(1) for r in rows for m in [INSTR_RE.match(r.title)] if m}
    for op in sorted(t["opcodes"] - instr - OPCODE_WORDS):
        errs.append(f"no LangRef heading names the opcode {op}")
    return errs


# Intrinsics the code models that LangRef has no heading for, with where they are described.
KNOWN_HEADLESS = {
    "llvm.eh.typeid.for": "ExceptionHandling.md; placed under Exception Handling Intrinsics",
    "llvm.memset.inline": "LangRef's `llvm.memset.inline` heading names it with its suffix",
    "llvm.dbg.declare": "Debugger Intrinsics points to SourceLevelDebugging.md",
    "llvm.dbg.value": "as llvm.dbg.declare", "llvm.dbg.assign": "as llvm.dbg.declare",
    "llvm.dbg.label": "as llvm.dbg.declare",
}
# Words of `parseOp` that are not instructions: the call's markers.
OPCODE_WORDS = {"tail", "musttail", "notail"}


def closings(rows: list, secs: list) -> list:
    """Per chapter, the entries of the table (as the manual shows them) that are not modelled or
    have cases, and that the chapter's section "Coverage and readings" does not name: by a code
    span of the construct or by the heading's words, a merged entry by any of its constructs or by
    its heading."""
    close = {s.chapter: s for s in secs if s.tag.endswith("-coverage-and-readings")}

    def named(r: Row, text: str) -> bool:
        if r is None:
            return False
        cs = [c.replace(".*", "") for c in re.findall(r"`([^`]+)`", r.title)]
        if any(f"`{c}" in text for c in cs if len(c) > 2):
            return True
        if r.level == "term" and f"`{term_name(r.title)}" in text:
            return True
        return norm_title(r.title) in norm_title(text)
    out = []
    for item, counts in shown(rows):
        r0 = item[0]
        if r0.status == "not about semantics" or counts and r0.status == "modelled" and not r0.cases:
            continue
        if all(r.status == "modelled" and not case_words(r) for r in item):
            continue
        s = close.get(r0.chap())
        if s is None:
            continue
        if not any(named(r, s.text) for r in item) and not named(r0.parent if not r0.is_heading else None, s.text):
            out.append((r0.chap(), item))
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", nargs="?", choices=["skeleton"])
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--closings", action="store_true")
    ap.add_argument("--propose", action="store_true")
    ap.add_argument("--evidence", nargs="?", const="", default=None, metavar="ID")
    ap.add_argument("--chapters", action="store_true")
    ap.add_argument("--langref")
    ap.add_argument("--ub")
    ap.add_argument("--atomics")
    a = ap.parse_args(argv)
    if a.cmd == "skeleton":
        if not (a.langref and a.ub and a.atomics):
            ap.error("skeleton needs --langref, --ub and --atomics")
        skeleton(a, code_tables(lean_files()))
        return 0
    files, t, rows, sites, srows, placed, secs, links = build()
    if a.propose:
        for s in sites:
            if site_key(s) not in placed:
                print(f"{s.file}:{s.line}: {s.kind}", file=sys.stderr)
                print("\t".join([s.file, s.decl, s.key, propose(s, rows), "", ""]))
        return 0
    if a.evidence is not None:
        for r in rows:
            if a.evidence and r.id != a.evidence:
                continue
            print(f"{r.id}\t{r.title}\t{r.status} ({r.why}){' ' + r.mode if r.mode else ''}"
                  f"{' untestable' if r.untestable else ''}\t{r.chap()}")
            for (k, w, m, s) in r.cases:
                print(f"    {k}: {w} {m}\t{s.file}:{s.line} {s.decl}")
        return 0
    if a.chapters:
        by = defaultdict(lambda: (set(), []))
        for r in rows:
            g, ex = by[r.chap()]
            g.add(group_tag(r.group))
            if r.status != "modelled" or r.cases:
                ex.append(r)
        for ch in sorted(by):
            g, ex = by[ch]
            print(f"{ch}: sub-tables {', '.join(sorted(g))}; {len(ex)} rows not modelled or with cases")
            for r in ex:
                print(f"    {r.id}\t{r.title}\t{status_words(r)}\t{case_words(r)}")
        return 0
    if a.closings:
        miss = closings(rows, secs)
        for ch, item in miss:
            r = item[0]
            more = f" and {len(item) - 1} more" if len(item) > 1 else ""
            print(f"{ch}-coverage-and-readings: does not name {r.title}{more} ({status_words(r)}; {r.id})")
        print(f"coverage.py --closings: {len(miss)} entries not named (a report until the gate uses it)")
        return 0
    text = render(rows, links)
    errs = problems(t, rows, sites, srows, placed, secs)
    if a.check:
        old = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        if old != text:
            diff = list(difflib.unified_diff(old.splitlines(), text.splitlines(), "committed", "generated",
                                             lineterm="", n=1))
            errs.append(f"{OUT.relative_to(PKG)} is stale ({len(diff)} diff lines; rerun without --check)")
            print("\n".join(diff[:40]), file=sys.stderr)
        for e in errs:
            print(f"coverage.py: {e}", file=sys.stderr)
        print(f"coverage.py --check: {len(sites)} sites, {len(rows)} rows, {len(errs)} problems")
        return 1 if errs else 0
    for e in errs:
        print(f"coverage.py: warning: {e}", file=sys.stderr)
    OUT.write_text(text, encoding="utf-8")
    c = Counter(r.status for r in rows)
    print(f"coverage.py: wrote {OUT.relative_to(PKG)}: {len(rows)} rows ({dict(c)}), "
          f"{len(sites)} sites, {len(errs)} problems")
    return 0


if __name__ == "__main__":
    sys.exit(main())
