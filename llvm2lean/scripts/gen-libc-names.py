"""Write `LLVM2Lean/IR/Syntax/StdLib/Names.lean`, the names behind the standard-library guard.

Usage (from the package root):
    python3 -I scripts/gen-libc-names.py           # write the file
    python3 -I scripts/gen-libc-names.py --check   # fail (exit 1) if the file differs

Inputs, in `scripts/libc-names/`:
- `glibc-2.39.tsv`, `musl-1.2.5.tsv`, `runtimes.tsv`: `nm` dumps of the libraries' defined global
  symbols, one `library<TAB>type<TAB>name` row each, made on the toolchain image (Ubuntu glibc
  2.39-0ubuntu8.9; musl 1.2.5; the compiler runtimes libatomic, libgcc_s, libmvec, libstdc++ and
  glibc's `libc_nonshared.a`) by `nm -D --defined-only` on a shared object (version suffixes
  dropped) and `nm -g --defined-only` on an archive;
- `hand.tsv`: function names no dumped library exports that the guard still covers, one
  `name<TAB>reason` row each;
- `prefixes.tsv`: name prefixes, one `prefix<TAB>source<TAB>reason` row each: mangled libraries,
  the families POSIX, C and glibc reserve, and the compiler runtimes no dump holds; `source` is
  `c` for a C library's family (POSIX's, C23's, glibc's, Linux's system-call wrappers) and
  `runtime` for the others (C++, Rust, the compiler runtimes, OpenMP, the sanitizers).

Each name is tagged with its source: a dumped name by the library that exports it, a hand-listed
name as a C library's (the hand list holds C library functions only; a runtime's family gets a
prefix row), a prefix by its `source` column. The output has five lists, one name per line and
nothing else inside a list:
- `functions`: every function the libraries export (`nm` types T, W, i) and every hand-listed
  name, minus the names a prefix covers;
- `dataSymbols`: the data-only symbols (types D, B, R, V, never a function) of the C libraries
  (glibc's `libc.so.6`, `libm.so.6`, `libresolv.so.2` and musl's `libc.a`);
- `prefixes`: the prefixes;
- `runtimeFunctions`: the names of `functions` that no C library exports (`C_FUNCTION_LIBRARIES`)
  and the hand list does not hold: the runtimes' own;
- `cPrefixes`: the prefixes whose source is `c`.
`StdLib.isCName` reads the last two: a C library name is one of `functions` that is not a
runtime's, one under a C prefix, or a fortify variant (`--assumptions`' `libc_definitions`).
Both modes also check that every name the semantics' own tables answer to (the built-ins, the C++
runtime, the thread library: `TABLES`) is a function a dumped library exports or a hand-listed
one, so a misspelt table entry fails even where a prefix would cover it. The gate runs `--check`,
so the committed file is always this script's output. A library bump is a new dump and a
regeneration, reviewed as a diff.
"""

import difflib
import re
import sys
from pathlib import Path

PKG = Path(__file__).resolve().parent.parent
DATA = PKG / "scripts" / "libc-names"
OUT = PKG / "LLVM2Lean" / "IR" / "Syntax" / "StdLib" / "Names.lean"
DUMPS = ["glibc-2.39.tsv", "musl-1.2.5.tsv", "runtimes.tsv"]
FUNC_TYPES = {"T", "W", "i"}
DATA_TYPES = {"D", "B", "R", "V"}
C_LIBRARIES = {"libc.so.6", "libm.so.6", "libresolv.so.2", "libc.a"}
# The libraries whose functions are C library functions: the C libraries and glibc's static part.
C_FUNCTION_LIBRARIES = C_LIBRARIES | {"libc_nonshared.a"}
PREFIX_SOURCES = {"c", "runtime"}
# A symbol name the Lean string literal holds as is: no quote, backslash, brace or blank.
NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_.$]*$")
# The Lean definitions whose quoted names are library functions the semantics answers to, and the
# `<math.h>` built-ins' roots (each also at `float`, with `f`).
TABLES = [
    ("LLVM2Lean/IR/Syntax/Builtin.lean", "def Fn.ofName?"),
    ("LLVM2Lean/IR/Sem/Eh.lean", "def Fn.ofName? : String"),
    ("LLVM2Lean/IR/Sem/Eh.lean", "def unmodelled?"),
    ("LLVM2Lean/IR/Concurrency/ThreadLib.lean", "def name : ThreadFn"),
]
LIBM_ROOTS = ("LLVM2Lean/IR/Value/Float/Ops.lean", "def LibmFn.names")


def fail(msg: str) -> None:
    print(f"gen-libc-names: {msg}", file=sys.stderr)
    sys.exit(2)


def read_rows(path: Path, width: int) -> list[list[str]]:
    rows = []
    for i, line in enumerate(path.read_text().splitlines(), 1):
        cols = line.split("\t")
        if len(cols) != width or not all(c.strip() for c in cols):
            fail(f"{path.name}:{i}: expected {width} non-empty tab-separated columns")
        rows.append(cols)
    return rows


def block(path: str, header: str) -> str:
    """The lines of the Lean definition starting at `header`, up to the next blank line."""
    text = (PKG / path).read_text()
    i = text.find(header)
    if i < 0:
        fail(f"{path}: `{header}` not found")
    j = text.find("\n\n", i)
    return text[i : j if j >= 0 else len(text)]


def table_names() -> list[str]:
    """The names the semantics' tables answer to (`TABLES`, `LIBM_ROOTS`)."""
    names = []
    for path, header in TABLES:
        names += re.findall(r'"([^"\s]+)"', block(path, header))
    for root in re.findall(r'\("(\w+)",', block(*LIBM_ROOTS)):
        names += [root, root + "f"]
    return names


def lists() -> tuple[list[str], list[str], list[str], list[str], list[str], dict[str, int]]:
    funcs: set[str] = set()
    cfuncs: set[str] = set()
    cdata: set[str] = set()
    per_lib: dict[str, int] = {}
    for dump in DUMPS:
        for lib, typ, name in read_rows(DATA / dump, 3):
            if typ in FUNC_TYPES:
                funcs.add(name)
                if lib in C_FUNCTION_LIBRARIES:
                    cfuncs.add(name)
                per_lib[lib] = per_lib.get(lib, 0) + 1
            elif typ in DATA_TYPES and lib in C_LIBRARIES:
                cdata.add(name)
    hand = read_rows(DATA / "hand.tsv", 2)
    prefix_rows = read_rows(DATA / "prefixes.tsv", 3)
    for p, source, _ in prefix_rows:
        if source not in PREFIX_SOURCES:
            fail(f"prefixes.tsv: {p}: source {source!r} is not one of {sorted(PREFIX_SOURCES)}")
    prefixes = [p for p, _, _ in prefix_rows]
    cprefixes = [p for p, source, _ in prefix_rows if source == "c"]
    for name, _ in hand:
        if name in funcs:
            fail(f"hand.tsv: {name} is exported by a dumped library; drop its row")
    if len(set(prefixes)) != len(prefixes):
        fail("prefixes.tsv: a prefix is listed twice")
    names = funcs | {n for n, _ in hand}
    unknown = sorted({n for n in table_names() if n not in names})
    if unknown:
        fail(f"the semantics' tables name {unknown}, which no dumped library exports and "
             "hand.tsv does not list")
    for n in names | cdata | set(prefixes):
        if not NAME.match(n):
            fail(f"{n!r} is not a plain symbol name")
    covered = lambda n: any(n.startswith(p) for p in prefixes)
    functions = sorted(n for n in names if not covered(n))
    data = sorted(cdata - funcs)
    hand_names = {n for n, _ in hand}
    runtime = [n for n in functions if n not in cfuncs and n not in hand_names]
    return functions, data, prefixes, runtime, cprefixes, per_lib


def render(functions: list[str], data: list[str], prefixes: list[str], runtime: list[str],
           cprefixes: list[str]) -> str:
    def literal(names: list[str]) -> str:
        return '"\n' + "".join(n + "\n" for n in names) + '"'

    return f"""/-!
# The names of the C library and the compiler runtimes (generated: do not edit)

Written by `scripts/gen-libc-names.py` from the symbol dumps in `scripts/libc-names/` (glibc 2.39,
musl 1.2.5, libatomic, libgcc_s, libmvec, libstdc++ and glibc's `libc_nonshared.a`), its hand
list `hand.tsv` and its prefixes `prefixes.tsv`; the gate fails when this file differs from the
script's output. `Decl.isStdLib` and `StdLib.isCName` (`IR/Syntax/StdLib.lean`) read it. Each list
holds one name per line and nothing else.
-/

namespace LLVM2Lean.IR.StdLib.Generated

/-- The functions the libraries export and the hand-listed names, minus those a prefix covers
({len(functions)} names). -/
def functions : String := {literal(functions)}

/-- The data-only symbols the C libraries (glibc 2.39, musl 1.2.5) export ({len(data)} names). -/
def dataSymbols : String := {literal(data)}

/-- Name prefixes: mangled libraries, reserved families, compiler runtimes ({len(prefixes)}
prefixes). -/
def prefixes : String := {literal(prefixes)}

/-- The names of `functions` that no C library exports (glibc's `libc.so.6`, `libm.so.6`,
`libresolv.so.2`, `libc_nonshared.a`; musl's `libc.a`) and the hand list does not hold: the
runtimes' own ({len(runtime)} names). -/
def runtimeFunctions : String := {literal(runtime)}

/-- The prefixes of the C libraries' families: POSIX's, C23's, glibc's and Linux's system-call
wrappers ({len(cprefixes)} prefixes). -/
def cPrefixes : String := {literal(cprefixes)}

end LLVM2Lean.IR.StdLib.Generated
"""


def main() -> None:
    args = sys.argv[1:]
    if args not in ([], ["--check"]):
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    functions, data, prefixes, runtime, cprefixes, per_lib = lists()
    text = render(functions, data, prefixes, runtime, cprefixes)
    if args == ["--check"]:
        old = OUT.read_text() if OUT.exists() else ""
        if old == text:
            print(f"gen-libc-names: {OUT.relative_to(PKG)} is up to date "
                  f"({len(functions)} functions, {len(data)} data symbols, {len(prefixes)} prefixes)")
            return
        diff = difflib.unified_diff(old.splitlines(), text.splitlines(), "committed", "generated",
                                    lineterm="", n=1)
        for i, line in enumerate(diff):
            if i == 60:
                print("...", file=sys.stderr)
                break
            print(line, file=sys.stderr)
        print(f"gen-libc-names: {OUT.relative_to(PKG)} differs from the generator's output; "
              "run python3 -I scripts/gen-libc-names.py", file=sys.stderr)
        sys.exit(1)
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(text)
    print(f"gen-libc-names: wrote {OUT.relative_to(PKG)}: {len(functions)} functions, "
          f"{len(data)} data symbols, {len(prefixes)} prefixes, {text.count(chr(10))} lines")
    print("  exported functions per library (before prefixes): "
          + ", ".join(f"{k} {v}" for k, v in sorted(per_lib.items())))


if __name__ == "__main__":
    main()
