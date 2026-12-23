#!/usr/bin/env python3
"""Check that the language-free libraries name no LLVM or C vocabulary in their code.

Usage:
    python3 -I scripts/vocab.py [--root DIR] [--all]
    python3 -I scripts/vocab.py --self-test

Why: the proof kit (ProofKit) and the staged libraries, code in FVM's terms that the LLVM instance
holds until it moves to FVM (scripts/layers.py, SIDE_LIBS rows with `staged`), are written in FVM's
terms, so that they move to FVM as they are, with their tests, which become FVM's tests at the
move; the core, the float library and the GPU kit are FVM's already (package `fvm`), where FVM's own
check reads them. A name such as `poison`, `noalias` or `malloc` in
its code means an LLVM or C notion has leaked in: the piece is not generic, or it is generic
but named after the LLVM instance. Lake and the layers check (scripts/layers.py) do not see it,
since such a name imports nothing. This script makes it a check.

What it reads: the code of every `.lean` file under the CHECKED directories, and of the umbrella
module beside each (`LLVM2Lean/ProofKit.lean` for `LLVM2Lean/ProofKit`), not its comments
(line comments, block comments, doc and module-doc comments are skipped, nested ones too); the
contents of string literals count as code, since they reach the user. Each identifier is split
into words (at `.`, `_`, digits and lower-to-upper case changes, so `noaliasArgs` gives
`noalias`, `Args`; `LLVMValue` gives `LLVM`, `Value`; the package's own name `LLVM2Lean`, as a
component of a dotted name, is skipped: it changes at the move to FVM), and a word is a hit when,
lowercased, it is a DENY token, or a DENY token followed by `s`, `es` or `ed`; so is a run of up
to four adjacent words between two `_` or `.` (`MustProgress`, `NoAlias`, `GetElementPtr`; not
`mem_setBar`). Each part between two `_` or `.` is also looked up with its digits kept, its words
carrying their trailing digits, so that a DENY token with a digit is found (`alive2`,
`checkAlive2`, `alive2_refines`). Separately, a C or C++ standard section number (`7.22.3p2`, `§5.1.2.4`, or
`7_22_3p2` inside a name) anywhere in the code is a hit. The C and POSIX runtime's library
(FVM's SyncObjects, with the allocator's synchronisation) and the LLVM instance are not checked:
naming C and LLVM is their job.

The allowlist (scripts/vocab-allow.txt) holds the justified hits, one per line:
    <path glob> <identifier glob>  # <reason>
The path glob is relative to the root (fnmatch, `*` crosses `/`), the identifier glob matches the
whole identifier (or the whole word of a string literal, or the section number) as written. A
line without a reason is an error, and so is a line that matches no hit (a stale entry), so the
list shrinks as the hits are fixed.

Exit status: 1 if a hit is not allowlisted or the allowlist has an error or a stale line, 0
otherwise. `--all` prints the allowlisted hits too. `--self-test` checks the scanner, the
splitter and the allowlist on synthetic files in a temporary directory.
"""

from __future__ import annotations

import argparse
import fnmatch
import os
import re
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

# Directories (relative to the package root) whose code must stay free of LLVM and C words: the
# proof kit, and each staged library (scripts/layers.py, SIDE_LIBS) with its tests' folder.
CHECKED = [
    "LLVM2Lean/ProofKit",
    "LLVM2Lean/FrameWrap",
    "LLVM2Lean/Tests/FrameWrap",
]

ALLOW_FILE = "scripts/vocab-allow.txt"

# LLVM and C vocabulary, lowercase. Words that are also ordinary English or generic computing
# terms (align, cold, range, memory, free, fence, freeze, unreachable, invoke, phi, trunc,
# monotonic, unordered, volatile) are left out: they would flag generic code.
DENY = {
    # names of the languages and their tools
    "llvm", "clang", "langref", "libc", "libcxx", "glibc", "stdlib", "llubi", "alive2",
    # LLVM's deferred undefined behaviour
    "poison", "undef", "noundef", "freezepoison",
    # LLVM instructions and IR words
    "alloca", "getelementptr", "gep", "inbounds", "icmp", "fcmp", "zext", "sext", "bitcast",
    "inttoptr", "ptrtoint", "addrspacecast", "insertvalue", "extractvalue", "insertelement",
    "extractelement", "shufflevector", "atomicrmw", "cmpxchg", "landingpad", "datalayout",
    "nsw", "nuw", "nnan", "ninf", "nsz", "arcp", "afn", "reassoc",
    # attribute names (functions, parameters, returns)
    "noalias", "nocapture", "nofree", "nosync", "nounwind", "noreturn", "nonnull",
    "dereferenceable", "readnone", "readonly", "writeonly", "argmemonly", "inaccessiblemem",
    "inaccessiblememonly", "willreturn", "mustprogress", "speculatable", "byval", "byref",
    "sret", "inalloca", "preallocated", "inreg", "zeroext", "signext", "immarg", "allocsize",
    "allockind", "allocalign", "allocptr", "alwaysinline", "noinline", "optnone", "norecurse",
    "nocallback", "strictfp", "uwtable", "nofpclass", "noduplicate", "nomerge",
    # the C library's allocation and memory routines, and its allocator (whose synchronisation
    # rule is the C runtime's: SyncObjects/Allocator.lean)
    "malloc", "calloc", "realloc", "memcpy", "memmove", "memset", "memcmp", "strlen", "errno",
    "printf", "allocator",
    # the C library's non-local jumps: a generic jump says `jump`, its C entry points are the
    # instance's
    "setjmp", "longjmp", "sigsetjmp", "siglongjmp",
}

# A C or C++ standard section number: 7.22.3p2, 6.5p7, §5.1.2.4, 7_22_3p2 inside a name.
SECTION = re.compile(
    r"(?:§\s*\d+(?:\.\d+)+(?:p\d+)?)"
    r"|(?<![\w.])\d+(?:\.\d+)+p\d+\b"
    r"|(?<![A-Za-z0-9])\d+(?:_\d+)+p\d+(?![A-Za-z0-9])"
)

IDENT = re.compile(r"«[^»]*»|[A-Za-z_Ͱ-Ͽἀ-῿][\w'!?₀-ₜ]*")
WORD_SPLIT = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+|[a-z]+")
# The same split with each word's trailing digits kept (`checkAlive2` gives `check`, `Alive2`).
WORD_SPLIT_DIGITS = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+[0-9]*|[A-Z]+[0-9]*|[0-9]+")


@dataclass(frozen=True)
class Hit:
    path: str  # relative to the root, with `/`
    line: int
    ident: str  # the identifier, string word or section number as written
    token: str  # the DENY token, or "section"

    def show(self) -> str:
        return f"{self.path}:{self.line}: {self.ident} ({self.token})"


def code_segments(text: str) -> list[tuple[str, str, int]]:
    """Split Lean source into ("code" | "string", text, first line) segments, comments dropped."""
    out: list[tuple[str, str, int]] = []
    i, n, line = 0, len(text), 1
    buf: list[str] = []
    buf_line = 1

    def flush(kind: str) -> None:
        nonlocal buf, buf_line
        if buf:
            out.append((kind, "".join(buf), buf_line))
        buf = []
        buf_line = line

    while i < n:
        c = text[i]
        if text.startswith("--", i):  # line comment
            j = text.find("\n", i)
            j = n if j < 0 else j
            i = j
            continue
        if text.startswith("/-", i):  # block comment, nested
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    if text[i] == "\n":
                        line += 1
                        buf.append("\n")  # keep line numbers of the code after it
                    i += 1
            continue
        m = re.match(r'r(#*)"', text[i:i + 40]) if c == "r" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'.")) else None
        if m:  # raw string r"..." / r#"..."#
            flush("code")
            close = '"' + m.group(1)
            j = text.find(close, i + len(m.group(0)))
            j = n if j < 0 else j
            s = text[i + len(m.group(0)):j]
            out.append(("string", s, line))
            line += s.count("\n")
            i = j + len(close)
            buf_line = line
            continue
        if c == '"':  # string literal
            flush("code")
            j, s = i + 1, []
            while j < n and text[j] != '"':
                if text[j] == "\\" and j + 1 < n:
                    s.append(" ")
                    j += 2
                    continue
                s.append(text[j])
                j += 1
            st = "".join(s)
            out.append(("string", st, line))
            line += st.count("\n")
            i = j + 1
            buf_line = line
            continue
        if c == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!?")):
            m = re.match(r"'(\\.[^']*|[^\\'])'", text[i:i + 12])
            if m:  # character literal
                buf.append(" ")
                i += len(m.group(0))
                continue
        if c == "\n":
            line += 1
        if not buf:
            buf_line = line if c != "\n" else line - 1
        buf.append(c)
        i += 1
    flush("code")
    return out


# Name components that are not vocabulary: the package's own name, which every module path and
# namespace carries; it changes when the libraries move to FVM, not module by module.
IGNORE = {"LLVM2Lean", "LLVM2LeanTests"}


def segments(ident: str) -> list[list[str]]:
    """The identifier's segments (between `.`, `_`, digits and marks), each split into words."""
    comps = [c for c in ident.strip("«»").split(".") if c not in IGNORE]
    parts = [q for c in comps for q in re.split(r"[_0-9'!?«»\s]+", c)]
    return [ws for p in parts if (ws := WORD_SPLIT.findall(p))]


def digit_segments(ident: str) -> list[list[str]]:
    """The identifier's parts (between `.`, `_` and marks, digits kept), each split into words that
    keep their trailing digits: the lookup of DENY tokens with a digit (`alive2`)."""
    comps = [c for c in ident.strip("«»").split(".") if c not in IGNORE]
    parts = [q for c in comps for q in re.split(r"[_'!?«»\s]+", c)]
    return [ws for p in parts if (ws := WORD_SPLIT_DIGITS.findall(p))]


def words(ident: str) -> list[str]:
    return [w for seg in segments(ident) for w in seg]


def deny_token(word: str) -> str | None:
    w = word.lower()
    if w in DENY:
        return w
    for suf in ("s", "es", "ed"):
        if w.endswith(suf) and w[: -len(suf)] in DENY:
            return w[: -len(suf)]
    return None


def ident_token(ident: str) -> str | None:
    """The first DENY token among the identifier's words and runs of up to four adjacent words
    within one segment (so `MustProgress`, `NoAlias` and `GetElementPtr` are found as well as
    `noalias`, but `mem_setBar` is not `memset`); then the same over its parts with their digits
    kept (`digit_segments`), so that `alive2` is found."""
    for ws in segments(ident) + digit_segments(ident):
        for i in range(len(ws)):
            for j in range(i + 1, min(i + 4, len(ws)) + 1):
                tok = deny_token("".join(ws[i:j]))
                if tok:
                    return tok
    return None


def scan_text(rel: str, text: str) -> list[Hit]:
    hits: list[Hit] = []
    for kind, seg, first in code_segments(text):
        for k, ln in enumerate(seg.split("\n")):
            lineno = first + k
            for m in SECTION.finditer(ln):
                hits.append(Hit(rel, lineno, m.group(0), "section"))
            if kind == "string":
                cands = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", ln)
            else:
                cands = [m.group(0) for m in IDENT.finditer(ln)]
            for ident in cands:
                tok = ident_token(ident)
                if tok:
                    hits.append(Hit(rel, lineno, ident.strip("«»"), tok))
    # one hit per (line, identifier)
    seen, uniq = set(), []
    for h in hits:
        key = (h.line, h.ident)
        if key not in seen:
            seen.add(key)
            uniq.append(h)
    return uniq


def scan(root: Path, checked: list[str] = CHECKED) -> list[Hit]:
    hits: list[Hit] = []
    for d in checked:
        base = root / d
        umbrella = base.with_name(base.name + ".lean")
        files = [umbrella] if umbrella.is_file() else []
        if base.is_dir():
            files += sorted(base.rglob("*.lean"))
        for p in files:
            rel = p.relative_to(root).as_posix()
            hits.extend(scan_text(rel, p.read_text(encoding="utf-8")))
    return hits


@dataclass
class Allow:
    lineno: int
    path: str
    ident: str
    reason: str
    used: int = 0


def read_allow(path: Path) -> tuple[list[Allow], list[str]]:
    rows, errs = [], []
    if not path.exists():
        return rows, errs
    for k, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        body, _, reason = s.partition("#")
        fields = body.split()
        if len(fields) != 2 or not reason.strip():
            errs.append(f"{path.name}:{k}: want `<path glob> <identifier glob>  # <reason>`: {raw}")
            continue
        rows.append(Allow(k, fields[0], fields[1], reason.strip()))
    return rows, errs


def check(root: Path, show_all: bool = False, out=sys.stdout) -> int:
    hits = scan(root)
    allow, errs = read_allow(root / ALLOW_FILE)
    bad = []
    for h in hits:
        rows = [a for a in allow if fnmatch.fnmatchcase(h.path, a.path) and fnmatch.fnmatchcase(h.ident, a.ident)]
        for a in rows:
            a.used += 1
        if not rows:
            bad.append(h)
        elif show_all:
            print(f"allowed  {h.show()}  # {rows[0].reason}", file=out)
    for h in bad:
        print(f"vocab: {h.show()}", file=out)
    for a in allow:
        if not a.used:
            errs.append(f"{ALLOW_FILE}:{a.lineno}: stale, matches no hit: {a.path} {a.ident}")
    for e in errs:
        print(f"vocab: {e}", file=out)
    n_ok = len(hits) - len(bad)
    print(f"vocab: {len(hits)} hits in {', '.join(CHECKED)}; {n_ok} allowlisted, "
          f"{len(bad)} not; {len(errs)} allowlist errors", file=out)
    return 1 if bad or errs else 0


def self_test() -> int:
    fails = []

    def expect(cond: bool, what: str) -> None:
        if not cond:
            fails.append(what)

    src = '''/-! module doc: poison noalias 7.22.3p2 -/
-- line comment: malloc
def okName := 1 -- trailing: undef
/-- doc: alloca
  /- nested: memcpy -/ still comment: nofree -/
def noaliasArgs := "a poison value"
theorem LLVMValue_ok : True := trivial
def c11_7_22_3p2 := 'x'
def undefined := 2
def poisons (x : Nat) := x
def isMallocd := s!"{x}" ++ r#"memset "here""#
def notAComment := "-- llvm in a string"
def ok' := 0
structure MustProgress where
theorem mem_setBar : True := trivial
def alive2Agrees := "checked against Alive2"
def c11Fence := 0
'''
    hits = scan_text("LLVM2Lean/ProofKit/X.lean", src)
    got = {(h.line, h.ident, h.token) for h in hits}
    want = {
        (6, "noaliasArgs", "noalias"),
        (6, "poison", "poison"),
        (7, "LLVMValue_ok", "llvm"),
        (8, "7_22_3p2", "section"),
        (10, "poisons", "poison"),
        (11, "memset", "memset"),
        (12, "llvm", "llvm"),
        (14, "MustProgress", "mustprogress"),
        (16, "alive2Agrees", "alive2"),
        (16, "Alive2", "alive2"),
    }
    expect(got == want, f"scan: got {sorted(got)}, want {sorted(want)}")
    expect(words("AllocatorSync") == ["Allocator", "Sync"], f"words AllocatorSync: {words('AllocatorSync')}")
    expect(words("LLVMValue") == ["LLVM", "Value"], f"words LLVMValue: {words('LLVMValue')}")
    expect(words("Mem.noaliasArgs_ok") == ["Mem", "noalias", "Args", "ok"],
           f"words Mem.noaliasArgs_ok: {words('Mem.noaliasArgs_ok')}")
    for ident in ("alive2", "Alive2", "checkAlive2", "alive2_refines", "Mem.alive2Agrees"):
        expect(ident_token(ident) == "alive2", f"digit-bearing token in {ident}: {ident_token(ident)}")
    expect(ident_token("alive") is None and ident_token("alive3") is None, "alive, alive3 are not alive2")
    expect(digit_segments("checkAlive2_ok") == [["check", "Alive2"], ["ok"]],
           f"digit_segments: {digit_segments('checkAlive2_ok')}")
    expect(words("LLVM2Lean.IR.Memory") == ["IR", "Memory"], "the package name is not a hit")
    expect(deny_token("Undefined") is None, "undefined is not undef")
    expect(deny_token("Memsets") == "memset", "plural")

    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "LLVM2Lean/ProofKit").mkdir(parents=True)
        (root / "scripts").mkdir()
        (root / "LLVM2Lean/ProofKit/A.lean").write_text(
            "def poisonFree := 0\ndef ok := 1\n", encoding="utf-8")
        (root / "LLVM2Lean/IR").mkdir(parents=True, exist_ok=True)
        (root / "LLVM2Lean/IR/B.lean").write_text("def poison := 0\n", encoding="utf-8")  # not checked
        sink = open(os.devnull, "w")
        expect(check(root, out=sink) == 1, "unlisted hit fails")
        (root / ALLOW_FILE).write_text(
            "LLVM2Lean/ProofKit/* poisonFree  # test reason\n", encoding="utf-8")
        expect(check(root, out=sink) == 0, "allowlisted hit passes")
        (root / ALLOW_FILE).write_text("LLVM2Lean/ProofKit/* poisonFree\n", encoding="utf-8")
        expect(check(root, out=sink) == 1, "row without a reason fails")
        (root / ALLOW_FILE).write_text(
            "LLVM2Lean/ProofKit/* poisonFree  # test reason\nLLVM2Lean/ProofKit/* gone  # stale\n",
            encoding="utf-8")
        expect(check(root, out=sink) == 1, "stale row fails")
        sink.close()
        # A staged library's folder, its umbrella beside it and its tests' folder.
        (root / "LLVM2Lean/Wrap").mkdir(parents=True)
        (root / "LLVM2Lean/Tests/Wrap").mkdir(parents=True)
        (root / "LLVM2Lean/Wrap.lean").write_text("def setjmpTarget := 0\n", encoding="utf-8")
        (root / "LLVM2Lean/Wrap/Jump.lean").write_text(
            "def jumpTarget := 0 -- not setjmp\ndef sigLongjmp := 1\n", encoding="utf-8")
        (root / "LLVM2Lean/Tests/Wrap/Toy.lean").write_text(
            "def toyMalloc := 0\n", encoding="utf-8")
        got = sorted((h.path, h.ident, h.token)
                     for h in scan(root, ["LLVM2Lean/Wrap", "LLVM2Lean/Tests/Wrap"]))
        expect(got == [("LLVM2Lean/Tests/Wrap/Toy.lean", "toyMalloc", "malloc"),
                       ("LLVM2Lean/Wrap.lean", "setjmpTarget", "setjmp"),
                       ("LLVM2Lean/Wrap/Jump.lean", "sigLongjmp", "siglongjmp")],
               f"a staged library's folder, umbrella and tests: {got}")

    for f in fails:
        print(f"vocab self-test: FAIL {f}")
    print(f"vocab self-test: {'ok' if not fails else f'{len(fails)} failures'}")
    return 1 if fails else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    ap.add_argument("--all", action="store_true", help="also print the allowlisted hits")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args(argv)
    if a.self_test:
        return self_test()
    return check(Path(a.root), show_all=a.all)


if __name__ == "__main__":
    sys.exit(main())
