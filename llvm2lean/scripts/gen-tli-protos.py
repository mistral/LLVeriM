"""Write `LLVM2Lean/IR/Syntax/StdLib/Tli.lean`, the library functions LLVM recognises, with their
prototypes.

Usage (from the package root):
    python3 -I scripts/gen-tli-protos.py                     # write the file
    python3 -I scripts/gen-tli-protos.py --check             # fail (exit 1) if the file differs
    python3 -I scripts/gen-tli-protos.py --from-td TD        # rewrite the pinned table from LLVM's
                                                             # TargetLibraryInfo.td, then the file

Input: `scripts/libc-names/tli.tsv`, one `name<TAB>return<TAB>arguments` row per function
TargetLibraryInfo knows (`llvm/include/llvm/Analysis/TargetLibraryInfo.td` at the LangRef pin,
llvm-project `c46feed91da4`), the types as TableGen names them (`Int`, `Long`, `SizeT`, `Ptr`,
`Dbl`, `Ellip`, `Same`, ...; arguments space-separated, empty for none; `?` for the functions
whose prototype TargetLibraryInfo checks by hand, `cabs` and `__size_returning_new` among them).
The comment lines (`#`) say where it comes from. `--from-td` parses the `TargetLibCall<...>`
definitions of the given file into that table. The gate may run `--check`, so the committed file
is always this script's output.
"""
from __future__ import annotations

import difflib
import re
import sys
from pathlib import Path

PKG = Path(__file__).resolve().parent.parent
DATA = PKG / "scripts" / "libc-names" / "tli.tsv"
OUT = PKG / "LLVM2Lean" / "IR" / "Syntax" / "StdLib" / "Tli.lean"
TYPES = {"Void", "Bool", "Int16", "Int32", "Int", "IntPlus", "Long", "IntX", "Int64", "LLong",
         "SizeT", "SSizeT", "Flt", "Dbl", "LDbl", "Floating", "Ptr", "Struct", "Ellip", "Same", "?"}
SOURCE = "llvm-project c46feed91da4bfa391118cbb7ad2a85f351f5fde"


def fail(msg: str) -> None:
    print(f"gen-tli-protos: {msg}", file=sys.stderr)
    sys.exit(2)


def from_td(td: Path) -> None:
    src = re.sub(r"//[^\n]*", "", td.read_text())
    src = re.sub(r"/\*.*?\*/", "", src, flags=re.S)
    pat = re.compile(r'def\s+\w+\s*:\s*TargetLibCall<\s*"([^"]+)"\s*,\s*([\w?]+)\s*'
                     r'(?:,\s*\[([^\]]*)\])?\s*>\s*;', re.S)
    rows = []
    for m in pat.finditer(src):
        args = [a.strip() for a in (m.group(3) or "").split(",") if a.strip()]
        rows.append((m.group(1), m.group(2), " ".join(args)))
    total = len(re.findall(r"TargetLibCall<", src))
    if len(rows) != total:
        fail(f"{td}: parsed {len(rows)} of {total} TargetLibCall definitions")
    DATA.write_text(f"# TargetLibraryInfo.td at {SOURCE}: name, return type, argument types\n"
                    + "".join("\t".join(r) + "\n" for r in rows))
    print(f"gen-tli-protos: wrote {DATA.relative_to(PKG)}: {len(rows)} functions")


def rows() -> list[tuple[str, str, str]]:
    out = []
    for i, line in enumerate(DATA.read_text().splitlines(), 1):
        if line.startswith("#"):
            continue
        cols = line.split("\t")
        if len(cols) != 3 or not cols[0] or " " in cols[0]:
            fail(f"tli.tsv:{i}: expected name, return type and arguments")
        for t in [cols[1]] + cols[2].split():
            if t not in TYPES:
                fail(f"tli.tsv:{i}: unknown type {t!r}")
        out.append((cols[0], cols[1], cols[2]))
    if len({r[0] for r in out}) != len(out):
        fail("tli.tsv: a name is listed twice")
    return out


def render(rs: list[tuple[str, str, str]]) -> str:
    body = "".join(" ".join([n, r] + a.split()) + "\n" for n, r, a in sorted(rs))
    return f"""/-!
# The library functions LLVM recognises, with their prototypes (generated: do not edit)

Written by `scripts/gen-tli-protos.py` from `scripts/libc-names/tli.tsv`, TargetLibraryInfo's
table (`llvm/include/llvm/Analysis/TargetLibraryInfo.td`, {SOURCE.split()[0]} `{SOURCE.split()[1][:12]}`, the
LangRef pin). `StdLib.tliProto?` and `StdLib.tliRecognises` (`IR/Syntax/StdLib.lean`) read it. One
function per line: its name, its return type, then its argument types, as TableGen names them;
`?` for a prototype TargetLibraryInfo checks by hand.
-/

namespace LLVM2Lean.IR.StdLib.Generated

/-- TargetLibraryInfo's functions ({len(rs)} names). -/
def tliProtos : String := "
{body}"

end LLVM2Lean.IR.StdLib.Generated
"""


def main() -> None:
    args = sys.argv[1:]
    if len(args) == 2 and args[0] == "--from-td":
        from_td(Path(args[1]))
        args = []
    if args not in ([], ["--check"]):
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    rs = rows()
    text = render(rs)
    if args == ["--check"]:
        old = OUT.read_text() if OUT.exists() else ""
        if old == text:
            print(f"gen-tli-protos: {OUT.relative_to(PKG)} is up to date ({len(rs)} functions)")
            return
        for line in list(difflib.unified_diff(old.splitlines(), text.splitlines(), "committed",
                                              "generated", lineterm="", n=1))[:60]:
            print(line, file=sys.stderr)
        print(f"gen-tli-protos: {OUT.relative_to(PKG)} differs from the generator's output; "
              "run python3 -I scripts/gen-tli-protos.py", file=sys.stderr)
        sys.exit(1)
    OUT.write_text(text)
    print(f"gen-tli-protos: wrote {OUT.relative_to(PKG)}: {len(rs)} functions")


if __name__ == "__main__":
    main()
