#!/usr/bin/env python3
"""Generate the llubi-checked table of `LLVM2Lean/Validations/Value/Llubi.lean`.

Each case is one integer instruction on constant operands. Cases are batched into `.ll`
functions and run through llubi (LLVM's UB-aware interpreter, `--verbose` prints every result);
when llubi reports immediate UB at an instruction, that case is recorded as `ub` and the batch is
resumed after it. The verdicts become a text table, one case per line:

    <family> <op> <flags> <width> [<width'>] <operands...> <result>

`<width'>` is the result width of conversions and of the three-way comparisons (`cmp3`);
operands and results are signed decimals, `P` (poison), `ub`, or `;`-separated lanes. The Lean
side (`Llubi.lean`) evaluates every line with the value layer and `#guard`s that none disagrees.

Usage: python3 llubi_gen.py <llubi> <workdir> <out.lean>
"""

import random
import re
import subprocess
import sys
from collections.abc import Iterable
from pathlib import Path

LLUBI, WORK, OUT = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
WORK.mkdir(parents=True, exist_ok=True)
rng = random.Random(20261026)

P = "P"


def norm(w: int, n: int) -> int:
    """Signed representative of n modulo 2^w."""
    n %= 1 << w
    return n - (1 << w) if w > 0 and n >= 1 << (w - 1) else n


def ll_opnd(w: int, x: int | str) -> str:
    if x == P:
        return "poison"
    assert isinstance(x, int), f"operand {x!r} is neither an integer nor {P}"
    if w == 1:
        return "true" if norm(1, x) != 0 else "false"
    return str(norm(w, x))


def interesting(w: int, k: int) -> list:
    """`k` operand values for width `w`: corners first, then pseudo-random, then poison."""
    corners = [
        0,
        1,
        -1,
        -(1 << (w - 1)),
        (1 << (w - 1)) - 1,
        2,
        -2,
        w,
        w - 1,
        3,
        1 << (w // 2),
    ]
    out: list = []
    for c in corners:
        c = norm(w, c)
        if c not in out:
            out.append(c)
    while len(out) < k - 1 and len(out) < (1 << w):
        c = norm(w, rng.getrandbits(w))
        if c not in out:
            out.append(c)
    return out[: k - 1] + [P]


# A case: (table line prefix, ll instruction text with `{r}` for the result name, declarations,
# result kind: "int" (width), "vec", "ovf").
cases: list[tuple[str, str, set, str]] = []


def add(
    prefix: str, inst: str, decls: Iterable[str] = frozenset(), kind: str = "int"
) -> None:
    cases.append((prefix, inst, set(decls), kind))


def tbl(x: int | str) -> str:
    return P if x == P else str(x)


BIN_FLAGS: dict[str, list[list[str]]] = {
    "add": [[], ["nsw"], ["nuw"], ["nuw", "nsw"]],
    "sub": [[], ["nsw"], ["nuw"], ["nuw", "nsw"]],
    "mul": [[], ["nsw"], ["nuw"], ["nuw", "nsw"]],
    "udiv": [[], ["exact"]],
    "sdiv": [[], ["exact"]],
    "urem": [[]],
    "srem": [[]],
    "shl": [[], ["nsw"], ["nuw"], ["nuw", "nsw"]],
    "lshr": [[], ["exact"]],
    "ashr": [[], ["exact"]],
    "and": [[]],
    "or": [[], ["disjoint"]],
    "xor": [[]],
}


def flags_tbl(fl: list) -> str:
    return ",".join(fl) if fl else "-"


# Binary operations: every op and flag set, widths 1, 8, 32, 64 (full grid), 5 and 128 (sampled).
for w, k in [(1, 3), (8, 9), (32, 9), (64, 9), (5, 6), (128, 6)]:
    vals = interesting(w, k)
    for op, fls in BIN_FLAGS.items():
        for fl in fls:
            for a in vals:
                for b in vals:
                    inst = f"{op} {' '.join(fl)} i{w} {ll_opnd(w, a)}, {ll_opnd(w, b)}"
                    add(f"bin {op} {flags_tbl(fl)} {w} {tbl(a)} {tbl(b)}", inst)

# icmp, with and without samesign.
PREDS = ["eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle"]
for w, k in [(1, 3), (8, 6), (32, 6), (64, 6)]:
    vals = interesting(w, k)
    for p in PREDS:
        for ss in [False, True]:
            for a in vals:
                for b in vals:
                    inst = f"icmp {'samesign ' if ss else ''}{p} i{w} {ll_opnd(w, a)}, {ll_opnd(w, b)}"
                    add(
                        f"icmp {p} {'samesign' if ss else '-'} {w} {tbl(a)} {tbl(b)}",
                        inst,
                    )

# Conversions.
for w, v in [(8, 1), (16, 8), (32, 8), (64, 32), (128, 64), (32, 31)]:
    for fl in [[], ["nuw"], ["nsw"], ["nuw", "nsw"]]:
        for a in interesting(w, 12):
            add(
                f"cast trunc {flags_tbl(fl)} {w} {v} {tbl(a)}",
                f"trunc {' '.join(fl)} i{w} {ll_opnd(w, a)} to i{v}",
            )
EXT_FLAGS: dict[str, list[list[str]]] = {"zext": [[], ["nneg"]], "sext": [[]]}
for w, v in [(1, 8), (8, 16), (8, 32), (32, 64), (64, 128), (5, 7)]:
    for op, fls in EXT_FLAGS.items():
        for fl in fls:
            for a in interesting(w, 10):
                add(
                    f"cast {op} {flags_tbl(fl)} {w} {v} {tbl(a)}",
                    f"{op} {' '.join(fl)} i{w} {ll_opnd(w, a)} to i{v}",
                )

# select with an i1 condition.
for w in [1, 8, 32, 64]:
    vals = interesting(w, 4)
    for c in (0, 1, P):
        for a in vals:
            for b in vals:
                add(
                    f"sel - - {w} {tbl(c)} {tbl(a)} {tbl(b)}",
                    f"select i1 {ll_opnd(1, c)}, i{w} {ll_opnd(w, a)}, i{w} {ll_opnd(w, b)}",
                )


def intr(name: str, w: int) -> str:
    return f"@llvm.{name}.i{w}"


# Unary intrinsics.
for w in [1, 8, 16, 32, 64, 5]:
    vals = interesting(w, 10)
    for name, flv in (
        ("ctlz", [False, True]),
        ("cttz", [False, True]),
        ("abs", [False, True]),
        ("ctpop", [None]),
        ("bitreverse", [None]),
        ("bswap", [None]),
    ):
        if name == "bswap" and w % 16 != 0:
            continue
        for f in flv:
            for a in vals:
                if f is None:
                    decl = f"declare i{w} {intr(name, w)}(i{w})"
                    inst = f"call i{w} {intr(name, w)}(i{w} {ll_opnd(w, a)})"
                    ftbl = "-"
                else:
                    decl = f"declare i{w} {intr(name, w)}(i{w}, i1)"
                    inst = f"call i{w} {intr(name, w)}(i{w} {ll_opnd(w, a)}, i1 {'true' if f else 'false'})"
                    ftbl = "poison" if f else "-"
                add(f"un {name} {ftbl} {w} {tbl(a)}", inst, {decl})

# Binary intrinsics.
for w in [1, 4, 8, 32, 64]:
    vals = interesting(w, 8)
    for name in [
        "umin",
        "umax",
        "smin",
        "smax",
        "uadd.sat",
        "usub.sat",
        "sadd.sat",
        "ssub.sat",
        "ushl.sat",
        "sshl.sat",
    ]:
        for a in vals:
            for b in vals:
                decl = f"declare i{w} {intr(name, w)}(i{w}, i{w})"
                add(
                    f"ib {name} - {w} {tbl(a)} {tbl(b)}",
                    f"call i{w} {intr(name, w)}(i{w} {ll_opnd(w, a)}, i{w} {ll_opnd(w, b)})",
                    {decl},
                )

# Funnel shifts.
for w in [8, 32, 5]:
    vals = interesting(w, 5)
    for name in ["fshl", "fshr"]:
        for a in vals:
            for b in vals:
                for c in vals:
                    decl = f"declare i{w} {intr(name, w)}(i{w}, i{w}, i{w})"
                    add(
                        f"fsh {name} - {w} {tbl(a)} {tbl(b)} {tbl(c)}",
                        f"call i{w} {intr(name, w)}(i{w} {ll_opnd(w, a)}, i{w} {ll_opnd(w, b)}, i{w} {ll_opnd(w, c)})",
                        {decl},
                    )

# Arithmetic with overflow.
for w in [8, 32, 64]:
    vals = interesting(w, 7)
    for name in ["sadd", "uadd", "ssub", "usub", "smul", "umul"]:
        for a in vals:
            for b in vals:
                full = f"{name}.with.overflow"
                decl = f"declare {{i{w}, i1}} {intr(full, w)}(i{w}, i{w})"
                add(
                    f"ovf {name} - {w} {tbl(a)} {tbl(b)}",
                    f"call {{i{w}, i1}} {intr(full, w)}(i{w} {ll_opnd(w, a)}, i{w} {ll_opnd(w, b)})",
                    {decl},
                    kind="ovf",
                )


# Vectors: lane-wise ops, any lane UB => UB.
def vlit(w: int, xs: list) -> str:
    return "<" + ", ".join(f"i{w} {ll_opnd(w, x)}" for x in xs) + ">"


def vtbl(xs: list) -> str:
    return ";".join(tbl(x) for x in xs)


for w in [8, 32]:
    vals = interesting(w, 9)
    for op, fls in BIN_FLAGS.items():
        for fl in fls:
            for _ in range(12):
                n = rng.choice([2, 4])
                xs = [rng.choice(vals) for _ in range(n)]
                ys = [rng.choice(vals) for _ in range(n)]
                add(
                    f"vbin {op} {flags_tbl(fl)} {w} {vtbl(xs)} {vtbl(ys)}",
                    f"{op} {' '.join(fl)} <{n} x i{w}> {vlit(w, xs)}, {vlit(w, ys)}",
                    kind="vec",
                )
    for p in PREDS:
        for _ in range(4):
            xs = [rng.choice(vals) for _ in range(4)]
            ys = [rng.choice(vals) for _ in range(4)]
            ss = rng.choice([False, True])
            add(
                f"vicmp {p} {'samesign' if ss else '-'} {w} {vtbl(xs)} {vtbl(ys)}",
                f"icmp {'samesign ' if ss else ''}{p} <4 x i{w}> {vlit(w, xs)}, {vlit(w, ys)}",
                kind="vec",
            )
    for _ in range(20):
        cs = [rng.choice([0, 1, P]) for _ in range(4)]
        xs = [rng.choice(vals) for _ in range(4)]
        ys = [rng.choice(vals) for _ in range(4)]
        add(
            f"vsel - - {w} {vtbl(cs)} {vtbl(xs)} {vtbl(ys)}",
            f"select <4 x i1> {vlit(1, cs)}, <4 x i{w}> {vlit(w, xs)}, <4 x i{w}> {vlit(w, ys)}",
            kind="vec",
        )
for w, v, op, fl in [
    (16, 8, "trunc", ["nsw"]),
    (16, 8, "trunc", ["nuw"]),
    (8, 32, "zext", ["nneg"]),
    (8, 32, "sext", []),
]:
    vals = interesting(w, 9)
    for _ in range(10):
        xs = [rng.choice(vals) for _ in range(4)]
        add(
            f"vcast {op} {flags_tbl(fl)} {w} {v} {vtbl(xs)}",
            f"{op} {' '.join(fl)} <4 x i{w}> {vlit(w, xs)} to <4 x i{v}>",
            kind="vec",
        )


# Three-way comparisons, `llvm.ucmp` and `llvm.scmp`: operands of width `w`, a result of width
# `v` (at least 2). Generated last, so the random draws of the cases above are unchanged.
for w, v, k in [(1, 2, 3), (8, 2, 8), (8, 8, 8), (32, 2, 8), (32, 32, 8), (64, 8, 8), (5, 3, 6)]:
    vals = interesting(w, k)
    for name in ["ucmp", "scmp"]:
        fn = f"@llvm.{name}.i{v}.i{w}"
        decl = f"declare i{v} {fn}(i{w}, i{w})"
        for a in vals:
            for b in vals:
                add(
                    f"cmp3 {name} - {w} {v} {tbl(a)} {tbl(b)}",
                    f"call i{v} {fn}(i{w} {ll_opnd(w, a)}, i{w} {ll_opnd(w, b)})",
                    {decl},
                )

# ---------------------------------------------------------------------------------------------
# Running llubi.

RES = re.compile(r"^\s*%r(\d+) = .* => (.*)$")
UBAT = re.compile(r"^#0\s+%r(\d+) = ")


def scalar(tok: str) -> str:
    tok = tok.strip()
    if tok == "poison":
        return P
    if tok == "T":
        return "1"
    if tok == "F":
        return "0"
    m = re.fullmatch(r"i\d+ (-?\d+)", tok)
    assert m, f"unexpected llubi scalar {tok!r}"
    return m.group(1)


def parse_result(kind: str, s: str) -> str:
    s = s.strip()
    if kind == "int":
        return scalar(s)
    if s == "poison":
        # a whole poison aggregate
        return "P;P" if kind == "ovf" else "Pvec"
    assert s.startswith("{") and s.endswith("}"), s
    return ";".join(scalar(t) for t in s[1:-1].split(","))


def run_batch(batch: list[int]) -> dict[int, str]:
    """Run cases `batch` (indices into `cases`); returns index -> verdict."""
    out: dict[int, str] = {}
    todo = list(batch)
    while todo:
        decls = set().union(*(cases[i][2] for i in todo))
        body = "\n".join(f"  %r{i} = {cases[i][1]}" for i in todo)
        src = (
            "\n".join(sorted(decls))
            + f"\ndefine void @main() {{\n{body}\n  ret void\n}}\n"
        )
        f = WORK / "batch.ll"
        f.write_text(src)
        p = subprocess.run([LLUBI, "--verbose", str(f)], capture_output=True, text=True)
        text = p.stdout + p.stderr
        ub_at = None
        for line in text.splitlines():
            m = RES.match(line)
            if m:
                i = int(m.group(1))
                out[i] = parse_result(cases[i][3], m.group(2))
            m = UBAT.match(line)
            if m and "Immediate UB" in text:
                ub_at = int(m.group(1))
        assert "error:" not in text or ub_at is not None, (
            f"llubi failed:\n{text[-2000:]}"
        )
        if ub_at is None:
            missing = [i for i in todo if i not in out]
            assert not missing, (
                f"llubi gave no result for {cases[missing[0]][1]!r}:\n{text[-2000:]}"
            )
            break
        out[ub_at] = "ub"
        todo = todo[todo.index(ub_at) + 1 :]
    return out


# The LLVM version of the llubi used, for the tables' headers.
VERSION = re.search(
    r"LLVM version (\S+)",
    subprocess.run([LLUBI, "--version"], capture_output=True, text=True).stdout,
)
assert VERSION, "llubi --version printed no LLVM version"
LLVM_VERSION = VERSION.group(1)

verdicts: dict[int, str] = {}
B = 300
for s in range(0, len(cases), B):
    verdicts.update(run_batch(list(range(s, min(s + B, len(cases))))))

lines = [f"{cases[i][0]} {verdicts[i]}" for i in range(len(cases))]
CH = 400  # lines per table
PER_FILE = (
    12  # tables per part file, keeping each file well under the repo's 500 KB limit
)
chunks = [lines[i : i + CH] for i in range(0, len(lines), CH)]
parts = [chunks[i : i + PER_FILE] for i in range(0, len(chunks), PER_FILE)]
HEADER = (
    "import LLVM2Lean.Validations.Value.LlubiHarness\n\n"
    "/-!\n# The llubi-checked table (generated), part {part}\n\n"
    "Each case was run through llubi (LLVM {version}, `--verbose`) by\n"
    "`LLVM2Lean/Validations/Value/llubi_gen.py`; do not edit by hand. Format and evaluator:\n"
    "`LLVM2Lean/Validations/Value/LlubiHarness.lean`.\n-/\n\n"
    "namespace LLVM2Lean.Validations.Value.Llubi\n\n"
)
OUT.parent.joinpath(OUT.stem).mkdir(exist_ok=True)
k = 0
for n, part in enumerate(parts):
    with OUT.parent.joinpath(OUT.stem, f"Part{n}.lean").open("w") as fo:
        fo.write(HEADER.format(part=n, version=LLVM_VERSION))
        for ch in part:
            fo.write(f'def table{k} : String := "\n' + "\n".join(ch) + '\n"\n\n')
            fo.write(f"#guard failures table{k} == []\n\n")
            k += 1
        fo.write("end LLVM2Lean.Validations.Value.Llubi\n")
with OUT.open("w") as fo:
    fo.write(
        "".join(
            f"import LLVM2Lean.Validations.Value.{OUT.stem}.Part{n}\n" for n in range(len(parts))
        )
    )
    fo.write(
        f"\n/-!\n# The llubi-checked table (generated)\n\n{len(lines)} cases in "
        f"{len(parts)} parts, each run through llubi (LLVM {LLVM_VERSION}) by\n"
        "`LLVM2Lean/Validations/Value/llubi_gen.py`; do not edit by hand.\n-/\n"
    )
print(f"{len(lines)} cases, {sum(1 for v in verdicts.values() if v == 'ub')} UB")
