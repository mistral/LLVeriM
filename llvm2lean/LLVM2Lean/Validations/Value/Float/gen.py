#!/usr/bin/env python3
"""Generate the reference tables of `LLVM2Lean/Validations/Value/Float/Ref/`.

Each case is one scalar floating-point operation on constant bit patterns, in the formats `half`,
`bfloat`, `float`, `double` and `fp128`. Its expected result comes from up to two references:

* llubi (LLVM 23.1.6's UB-aware interpreter, `--verbose`), run once with `--deterministic` and
  once per seed `0 .. SEEDS-1`; every run's result is recorded, the deterministic one first. llubi
  has no `llvm.sqrt` and no round-to-integral intrinsic.
* `apf.cpp`, built against LLVM 23.1.6's `APFloat`, the arithmetic of LLVM's constant folder: the
  NaN `APFloat` returns, the index-0 candidate under `NanDefault.propagate`; and the results llubi
  lacks (round-to-integral; `sqrt` through the host's `double` square root, rounded once more,
  which is exact for every format narrower than `double`, so no double rounding). `fp128`'s
  square root is computed here, exactly, with integer arithmetic (`sqrt128`).

A floating-point result that is a NaN is a set of candidates. Its set comes from neither
reference: `langref_nans` computes it here from the text of LangRef ("Behavior of
Floating-Point NaN values", `LangRef c46feed:4373-4388`, and the payload rules of `fptrunc` and
`fpext`, `:13260-13266`, `:13306-13309`), independently of the Lean library, and every llubi NaN
and every reference NaN is checked to be in it.

Values are hex bit patterns, one case per line:

    bin <fadd|fsub|fmul|fdiv|frem> <fmt> <a> <b> <llubi> <apf> <nans>
    fma <fmt> <a> <b> <c> <llubi> <apf> <nans>
    un <fneg|fabs> <fmt> <a> <llubi>
    cps <fmt> <a> <b> <llubi>                       llvm.copysign
    cmp <pred> <fmt> <a> <b> <llubi>                 1 or 0
    conv <src> <dst> <a> <llubi> <apf> <nans>       fpext / fptrunc
    toi <s|u> <w> <fmt> <a> <llubi>                 fptosi / fptoui, P = poison
    toif <s|u> <w> <fmt> <a> <llubi>                sitofp / uitofp, <a> an iw
    cls <mask> <fmt> <a> <llubi>                    llvm.is.fpclass, 1 or 0
    rint <floor|ceil|trunc|round|roundeven> <fmt> <a> - <apf> <nans>
    sqrt <fmt> <a> - <ref> <nans>

`<llubi>` lists the results of the runs, comma-separated, deterministic first; `-` means no such
reference. `<nans>` is LangRef's set of NaN results, comma-separated in increasing order, when the
reference result is a NaN, and `-` when it is not. The Lean side (`Harness.lean`) evaluates every
line with the value library and `#guard`s that none disagrees. The decision statistics on NaN
results (how often llubi's NaN, and APFloat's, is the index-0 candidate under each `NanDefault`)
and the sizes of LangRef's sets are printed at the end.

Usage: python3 -I gen.py <llubi> <llvm-config> <workdir> <outdir>
"""

import random
import re
import subprocess
import sys
from math import isqrt
from pathlib import Path

LLUBI, LLVM_CONFIG, WORK, OUT = sys.argv[1], sys.argv[2], Path(sys.argv[3]), Path(sys.argv[4])
WORK.mkdir(parents=True, exist_ok=True)
SEEDS = 8
rng = random.Random(20261107)

# name: (llvm type, intrinsic suffix, width, exponent bits, fraction bits)
FMTS = {
    "half": ("half", "f16", 16, 5, 10),
    "bfloat": ("bfloat", "bf16", 16, 8, 7),
    "float": ("float", "f32", 32, 8, 23),
    "double": ("double", "f64", 64, 11, 52),
    "fp128": ("fp128", "f128", 128, 15, 112),
}


def width(f: str) -> int:
    return FMTS[f][2]


def fb(f: str) -> int:
    return FMTS[f][4]


def emax(f: str) -> int:
    return (1 << FMTS[f][3]) - 1


def bias(f: str) -> int:
    return (1 << (FMTS[f][3] - 1)) - 1


def enc(f: str, neg: bool, e: int, m: int) -> int:
    return (int(neg) << (width(f) - 1)) | (e << fb(f)) | m


def val(f: str, k: int, m: int = 0, neg: bool = False) -> int:
    """`(1 + m / 2^fb) * 2^k`, negated if `neg`."""
    return enc(f, neg, bias(f) + k, m)


def neg(f: str, x: int) -> int:
    return x ^ (1 << (width(f) - 1))


def ones(n: int) -> int:
    return (1 << n) - 1


def corners(f: str) -> dict[str, int]:
    F = fb(f)
    return {
        "pz": 0,
        "nz": neg(f, 0),
        "minsub": 1,
        "maxsub": ones(F),
        "minnorm": enc(f, False, 1, 0),
        "one": val(f, 0),
        "half": val(f, -1),
        "onehalf": val(f, 0, 1 << (F - 1)),
        "two": val(f, 1),
        "twohalf": val(f, 1, 1 << (F - 2)),
        "three": val(f, 1, 1 << (F - 1)),
        "maxfin": enc(f, False, emax(f) - 1, ones(F)),
        "inf": enc(f, False, emax(f), 0),
        "qnan": enc(f, False, emax(f), 1 << (F - 1)),
        "qnanp": enc(f, False, emax(f), (1 << (F - 1)) | 1),
        "snan": enc(f, False, emax(f), 1),
        "snanhi": enc(f, False, emax(f), 1 << (F - 2)),
    }


def rnd_norm(f: str, klo: int, khi: int) -> int:
    k = rng.randint(max(klo, 1 - bias(f)), min(khi, bias(f)))
    return val(f, k, rng.getrandbits(fb(f)), rng.random() < 0.5)


def rnd_any(f: str) -> int:
    return rng.getrandbits(width(f))


def is_nan(f: str, x: int) -> bool:
    return (x >> fb(f)) & ones(FMTS[f][3]) == emax(f) and x & ones(fb(f)) != 0


def preferred(f: str) -> int:
    return enc(f, False, emax(f), 1 << (fb(f) - 1))


def moved(s: str, t: str, x: int) -> tuple[int, int]:
    """The quiet bit and payload (the stored fraction below the quiet bit) of the NaN `x` of `s`,
    carried to `t`: the payload goes to the high-order bits, its low-order bits discarded when
    narrowing (`fptrunc`, `LangRef c46feed:13260-13266`) and zeros appended when widening (`fpext`,
    :13306-13309)."""
    m = x & ones(fb(s))
    q, p = m >> (fb(s) - 1), m & ones(fb(s) - 1)
    d = fb(t) - fb(s)
    return q, (p << d if d >= 0 else p >> -d)


def langref_nans(f: str, nan_ins: list[tuple[int, int]]) -> list[int]:
    """LangRef's NaN results of format `f` for the NaN operands with quiet bits and payloads
    `nan_ins` (`LangRef c46feed:4373-4388`, on x86, whose set of "extra" payloads is empty):
    either sign, and as quiet bit and payload: set and all-zero (the preferred NaN); set and an
    operand's payload; an operand's own. A quiet bit and payload both zero is an infinity, not a
    NaN, so it is dropped (`fptrunc` of a signalling NaN whose payload is discarded,
    :13264-13266)."""
    opts = {(1, 0)} | {(1, p) for _, p in nan_ins} | set(nan_ins)
    return sorted(enc(f, sg, emax(f), (q << (fb(f) - 1)) | p)
                  for q, p in opts if q or p for sg in (False, True))


# ---------------------------------------------------------------------------------------------
# Cases. Each: (kind, params, operands, llubi IR template or None, decls, readout kind,
# apf query or None, other reference or None). The IR template uses `{i}` and defines `%o{i}`.

cases: list[dict] = []


def bc_in(f: str, name: str, x: int) -> str:
    ty, _, w, _, _ = FMTS[f]
    return f"%{name}{{i}} = bitcast i{w} {sgn(w, x)} to {ty}"


def sgn(w: int, x: int) -> int:
    x %= 1 << w
    return x - (1 << w) if x >> (w - 1) else x


def out_fp(f: str) -> str:
    ty, _, w, _, _ = FMTS[f]
    return f"%o{{i}} = bitcast {ty} %r{{i}} to i{w}"


def add(line: str, ir: list[str] | None, decls: set[str], readout: str, out_w: int,
        apf: str | None = None, ref: str | None = None,
        nan: tuple[str, str, list[int]] | None = None) -> None:
    """`nan`: for a floating-point math operation, its operand format, result format and
    operands, from which `<nans>` is computed."""
    cases.append(dict(line=line, ir=ir, decls=decls, readout=readout, w=out_w, apf=apf, ref=ref,
                      nan=nan))


def h(x: int) -> str:
    return format(x, "x")


OPS = {"fadd": "add", "fsub": "sub", "fmul": "mul", "fdiv": "div", "frem": "rem"}

for f in FMTS:
    ty, sfx, w, _, F = FMTS[f]
    c = corners(f)
    grid = [c[k] for k in ["pz", "nz", "minsub", "maxsub", "one", "onehalf", "three", "maxfin",
                           "inf", "qnanp", "snan"]]
    grid += [neg(f, c["onehalf"]), neg(f, c["inf"]), neg(f, c["snanhi"])]
    for op, aop in OPS.items():
        pairs = [(a, b) for a in grid for b in grid]
        pairs = rng.sample(pairs, 110)
        for _ in range(20):
            pairs.append((rnd_norm(f, -F - 2, F + 2), rnd_norm(f, -2, 2)))
        for _ in range(10):
            pairs.append((rnd_any(f), rnd_any(f)))
        for _ in range(4):
            pairs.append((rnd_norm(f, 1 - bias(f), 3 - bias(f)), rnd_norm(f, -F, 0)))
        for a, b in pairs:
            ir = [bc_in(f, "a", a), bc_in(f, "b", b), f"%r{{i}} = {op} {ty} %a{{i}}, %b{{i}}",
                  out_fp(f)]
            add(f"bin {op} {f} {h(a)} {h(b)}", ir, set(), "fp", w, f"bin {aop} {f} {h(a)} {h(b)}",
                nan=(f, f, [a, b]))

    # fneg, fabs, copysign: bit operations.
    vals = list(c.values()) + [neg(f, c["snan"]), rnd_any(f), rnd_any(f)]
    for a in vals:
        add(f"un fneg {f} {h(a)}", [bc_in(f, "a", a), f"%r{{i}} = fneg {ty} %a{{i}}", out_fp(f)],
            set(), "fp", w)
        d = f"declare {ty} @llvm.fabs.{sfx}({ty})"
        add(f"un fabs {f} {h(a)}",
            [bc_in(f, "a", a), f"%r{{i}} = call {ty} @llvm.fabs.{sfx}({ty} %a{{i}})", out_fp(f)],
            {d}, "fp", w)
    d = f"declare {ty} @llvm.copysign.{sfx}({ty}, {ty})"
    for a in vals[:10]:
        for b in [c["one"], neg(f, c["pz"]), neg(f, c["qnan"])]:
            add(f"cps {f} {h(a)} {h(b)}",
                [bc_in(f, "a", a), bc_in(f, "b", b),
                 f"%r{{i}} = call {ty} @llvm.copysign.{sfx}({ty} %a{{i}}, {ty} %b{{i}})",
                 out_fp(f)], {d}, "fp", w)

    # fma.
    d = f"declare {ty} @llvm.fma.{sfx}({ty}, {ty}, {ty})"
    sp = [c["pz"], c["nz"], c["one"], c["inf"], neg(f, c["inf"]), c["qnanp"], c["snan"],
          neg(f, c["qnan"]), c["maxfin"], c["minsub"]]
    triples = [(a, b, z) for a in sp for b in sp for z in sp]
    triples = rng.sample(triples, 70)
    for _ in range(20):
        triples.append((rnd_norm(f, -F, F), rnd_norm(f, -F, F), rnd_norm(f, -2 * F, 2 * F)))
    for _ in range(6):
        a = rnd_norm(f, -2, 2)
        b = rnd_norm(f, -2, 2)
        triples.append((a, b, neg(f, a)))  # x * y - x: cancellation
    for _ in range(4):
        triples.append((rnd_any(f), rnd_any(f), rnd_any(f)))
    for a, b, z in triples:
        add(f"fma {f} {h(a)} {h(b)} {h(z)}",
            [bc_in(f, "a", a), bc_in(f, "b", b), bc_in(f, "c", z),
             f"%r{{i}} = call {ty} @llvm.fma.{sfx}({ty} %a{{i}}, {ty} %b{{i}}, {ty} %c{{i}})",
             out_fp(f)], {d}, "fp", w, f"fma {f} {h(a)} {h(b)} {h(z)}", nan=(f, f, [a, b, z]))

    # fcmp: all 16 predicates.
    PREDS = ["false", "oeq", "ogt", "oge", "olt", "ole", "one", "ord", "uno", "ueq", "ugt", "uge",
             "ult", "ule", "une", "true"]
    cv = [c["qnan"], neg(f, c["inf"]), neg(f, c["one"]), c["nz"], c["pz"], c["one"], c["inf"]]
    if f == "double":
        cpairs = [(a, b) for a in cv for b in cv]
    else:
        cv2 = cv + [c["snan"], c["minsub"], c["onehalf"]]
        cpairs = [(rng.choice(cv2), rng.choice(cv2)) for _ in range(12)]
    for p in PREDS:
        for a, b in cpairs:
            add(f"cmp {p} {f} {h(a)} {h(b)}",
                [bc_in(f, "a", a), bc_in(f, "b", b),
                 f"%o{{i}} = fcmp {p} {ty} %a{{i}}, %b{{i}}"], set(), "bool", 1)

    # llvm.is.fpclass: every class bit, plus combinations.
    d = f"declare i1 @llvm.is.fpclass.{sfx}({ty}, i32)"
    cls_vals = [c[k] for k in ["pz", "nz", "minsub", "maxsub", "one", "inf", "qnan", "snan"]]
    cls_vals += [neg(f, c["minsub"]), neg(f, c["one"]), neg(f, c["inf"]), neg(f, c["snanhi"]),
                 neg(f, c["qnanp"])]
    for a in cls_vals:
        for m in [1 << j for j in range(10)] + [rng.getrandbits(10)]:
            add(f"cls {m} {f} {h(a)}",
                [bc_in(f, "a", a),
                 f"%o{{i}} = call i1 @llvm.is.fpclass.{sfx}({ty} %a{{i}}, i32 {m})"],
                {d}, "bool", 1)

    # fptoui / fptosi.
    for iw in [1, 8, 32, 64, 128]:
        if iw == 128 and f not in ("double", "fp128"):
            continue
        tv = [c["pz"], c["nz"], c["half"], neg(f, c["half"]), val(f, -1, ones(F)),
              neg(f, val(f, -1, ones(F))), c["one"], neg(f, c["one"]), c["onehalf"],
              neg(f, c["onehalf"]), c["inf"], neg(f, c["inf"]), c["qnan"], c["snan"], c["maxfin"],
              neg(f, c["maxfin"])]
        for k in [iw - 1, iw]:
            if k <= bias(f):
                tv += [val(f, k), val(f, k - 1, ones(F)), neg(f, val(f, k)), val(f, k, 1)]
                tv += [neg(f, val(f, k, 1)), neg(f, val(f, k - 1, ones(F)))]
        tv.append(rnd_norm(f, 0, iw))
        for sg in "su":
            for a in tv:
                op = "fptosi" if sg == "s" else "fptoui"
                add(f"toi {sg} {iw} {f} {h(a)}",
                    [bc_in(f, "a", a), f"%o{{i}} = {op} {ty} %a{{i}} to i{iw}"], set(), "int", iw)

    # uitofp / sitofp.
    for iw in [1, 8, 32, 64, 128]:
        iv = [0, 1, ones(iw), ones(iw - 1), 1 << (iw - 1), rng.getrandbits(iw), rng.getrandbits(iw)]
        for k in [F + 1, F + 2]:
            if k + 2 < iw:
                iv += [(1 << k) + 1, (1 << k) + 3, (1 << (k + 1)) + 2, (1 << (k + 1)) + 6]
        for sg in "su":
            for a in iv:
                op = "sitofp" if sg == "s" else "uitofp"
                add(f"toif {sg} {iw} {f} {h(a)}",
                    [f"%r{{i}} = {op} i{iw} {sgn(iw, a)} to {ty}", out_fp(f)], set(), "fp", w)

    # Round to integral (APFloat only).
    rv = [c["pz"], c["nz"], c["half"], neg(f, c["half"]), c["onehalf"], neg(f, c["onehalf"]),
          c["twohalf"], neg(f, c["twohalf"]), val(f, -2, ones(F)), neg(f, val(f, -1, 1)),
          c["minsub"], neg(f, c["minsub"]), c["maxfin"], neg(f, c["inf"]), c["qnanp"], c["snan"],
          val(f, F - 1, 1), neg(f, val(f, F - 1, 1)), val(f, F, 1)]
    rv += [rnd_norm(f, -3, F + 2) for _ in range(5)]
    for d_ in ["floor", "ceil", "trunc", "round", "roundeven"]:
        for a in rv:
            add(f"rint {d_} {f} {h(a)} -", None, set(), "fp", w, f"rint {d_} {f} {h(a)}",
                nan=(f, f, [a]))

    # Square root (host double sqrt, or exact for fp128).
    sv = [c["pz"], c["nz"], c["one"], c["two"], val(f, 2), c["minsub"], c["maxsub"], c["maxfin"],
          neg(f, c["one"]), neg(f, c["inf"]), c["inf"], c["qnanp"], c["snan"], neg(f, c["minsub"])]
    sv += [rnd_norm(f, -F, F) for _ in range(8)]
    sv += [val(f, rng.randint(-F, F), 0) for _ in range(2)]
    for a in sv:
        if f == "fp128":
            add(f"sqrt {f} {h(a)} -", None, set(), "fp", w, None, "sqrt128", nan=(f, f, [a]))
        else:
            add(f"sqrt {f} {h(a)} -", None, set(), "fp", w, f"sqrt {f} {h(a)}", nan=(f, f, [a]))

# fpext / fptrunc between every pair of distinct widths.
ORDER = ["half", "bfloat", "float", "double", "fp128"]
for s in ORDER:
    for t in ORDER:
        if width(s) == width(t):
            continue
        ext = width(s) < width(t)
        cs = corners(s)
        cv = [cs[k] for k in ["pz", "nz", "minsub", "maxsub", "minnorm", "one", "maxfin", "inf",
                              "qnan", "qnanp", "snan", "snanhi"]]
        cv += [neg(s, cs["three"]), neg(s, cs["snan"]), neg(s, cs["qnanp"])]
        if not ext:
            # values around the target's overflow, normal and subnormal boundaries
            lo = 1 - bias(t) - fb(t) - 2
            hi = bias(t) + 1
            cv += [rnd_norm(s, lo, lo + fb(t) + 3) for _ in range(5)]
            cv += [rnd_norm(s, hi - 1, hi) for _ in range(3)]
            cv += [rnd_norm(s, -4, 4) for _ in range(4)]
            # exact ties at the target's precision
            if fb(s) > fb(t) + 1:
                cv.append(val(s, 0, 1 << (fb(s) - fb(t) - 1)))
                cv.append(val(s, 0, (3 << (fb(s) - fb(t) - 1))))
        else:
            cv += [rnd_any(s) for _ in range(4)]
        op = "fpext" if ext else "fptrunc"
        for a in cv:
            add(f"conv {s} {t} {h(a)}",
                [bc_in(s, "a", a), f"%r{{i}} = {op} {FMTS[s][0]} %a{{i}} to {FMTS[t][0]}",
                 out_fp(t)], set(), "fp", width(t), f"conv {s} {t} {h(a)}", nan=(s, t, [a]))


# ---------------------------------------------------------------------------------------------
# References.


def sqrt128(x: int) -> int:
    """The square root of the `fp128` `x`, rounded to nearest even, exactly; NaN: the preferred
    NaN (membership only)."""
    f = "fp128"
    F, w = fb(f), width(f)
    s = x >> (w - 1)
    e = (x >> F) & ones(15)
    m = x & ones(F)
    if e == emax(f):
        if m != 0:
            return x | (1 << (F - 1))
        return x if s == 0 else preferred(f)
    if e == 0 and m == 0:
        return x
    if s:
        return preferred(f)
    if e == 0:
        mm, ee = m, 1 - bias(f) - F
    else:
        mm, ee = m | (1 << F), e - bias(f) - F
    if ee % 2:
        mm <<= 1
        ee -= 1
    p = F + 1
    sh = max(0, p + 4 - mm.bit_length() // 2)
    M, E = mm << (2 * sh), ee // 2 - sh
    r = isqrt(M)
    exact = r * r == M
    extra = r.bit_length() - p
    q, rem = r >> extra, r & ones(extra)
    half = 1 << (extra - 1)
    up = rem > half or (rem == half and (not exact or q & 1))
    q += up
    ex = E + extra
    if q >> p:
        q >>= 1
        ex += 1
    return enc(f, False, ex + F + bias(f), q - (1 << F))


def run_apf() -> dict[int, int]:
    exe = WORK / "apf"
    src = Path(__file__).with_name("apf.cpp")
    cfg = lambda *a: subprocess.run([LLVM_CONFIG, *a], capture_output=True, text=True,
                                    check=True).stdout.split()
    cxx = str(Path(cfg("--bindir")[0]) / "clang++")
    subprocess.run([cxx, "-O1", *cfg("--cxxflags"), str(src), *cfg("--ldflags", "--libs",
                    "support"), "-Wl,-rpath," + cfg("--libdir")[0], "-o", str(exe)], check=True)
    idx = [i for i, cs in enumerate(cases) if cs["apf"]]
    q = "".join(cases[i]["apf"] + "\n" for i in idx)
    p = subprocess.run([str(exe)], input=q, capture_output=True, text=True, check=True)
    ans = p.stdout.split()
    assert len(ans) == len(idx), (len(ans), len(idx))
    return {i: int(a, 16) for i, a in zip(idx, ans)}


RES = re.compile(r"^\s*%o(\d+) = .* => (.*)$")


def readout(kind: str, w: int, s: str) -> str:
    s = s.strip()
    if s == "poison":
        return "P"
    if s in ("T", "F"):  # an i1
        assert kind == "bool" or w == 1, s
        return "1" if s == "T" else "0"
    m = re.fullmatch(r"i\d+ (-?\d+)", s)
    assert m, f"unexpected llubi value {s!r}"
    return h(int(m.group(1)) % (1 << w))


def run_llubi(args: list[str]) -> dict[int, str]:
    out: dict[int, str] = {}
    idx = [i for i, cs in enumerate(cases) if cs["ir"]]
    B = 400
    for s in range(0, len(idx), B):
        batch = idx[s:s + B]
        decls = set().union(*(cases[i]["decls"] for i in batch))
        body = "\n".join("  " + l.format(i=i) for i in batch for l in cases[i]["ir"])
        src = "\n".join(sorted(decls)) + f"\ndefine void @main() {{\n{body}\n  ret void\n}}\n"
        fl = WORK / "batch.ll"
        fl.write_text(src)
        p = subprocess.run([LLUBI, "--verbose", *args, str(fl)], capture_output=True, text=True)
        text = p.stdout + p.stderr
        assert p.returncode == 0 and "error" not in text.lower(), text[-2000:]
        for line in text.splitlines():
            m = RES.match(line)
            if m:
                i = int(m.group(1))
                out[i] = readout(cases[i]["readout"], cases[i]["w"], m.group(2))
        missing = [i for i in batch if i not in out]
        assert not missing, f"no llubi result for {cases[missing[0]]['line']}"
    return out


apf = run_apf()
runs = [run_llubi(["--deterministic"])] + [run_llubi([f"--seed={k}"]) for k in range(SEEDS)]

lines: list[str] = []
stats = dict(cases=0, det_pref=0, det_apf=0, nd=0, nd_pref=0, nd_apf=0, apf_pref=0)
nan_sizes: dict[int, int] = {}
for i, cs in enumerate(cases):
    line = cs["line"]
    if cs["ir"]:
        rs = [r[i] for r in runs]
        uniq = [rs[0]] + sorted(set(rs[1:]) - {rs[0]})
        line += " " + ",".join(uniq)
    if cs["apf"] or cs["ref"]:
        a = sqrt128(int(line.split()[2], 16)) if cs["ref"] == "sqrt128" else apf[i]
        line += " " + h(a)
    if cs["nan"]:
        s, t, ops = cs["nan"]
        if is_nan(t, a):
            ns = langref_nans(t, [moved(s, t, x) for x in ops if is_nan(s, x)])
            got = [a] + ([int(r[i], 16) for r in runs] if cs["ir"] else [])
            assert all(n in ns for n in got if is_nan(t, n)), f"a NaN outside LangRef's set: {line}"
            nan_sizes[len(ns)] = nan_sizes.get(len(ns), 0) + 1
            line += " " + ",".join(h(n) for n in ns)
        else:
            line += " -"
    lines.append(line)
    # Decision statistics, on the cases whose llubi result is a NaN of an FP math operation.
    k = line.split()[0]
    if cs["ir"] and k in ("bin", "fma", "conv"):
        f = line.split()[1] if k == "fma" else line.split()[2]
        rs = [int(r[i], 16) for r in runs]
        if is_nan(f, rs[0]):
            stats["cases"] += 1
            stats["det_pref"] += rs[0] == preferred(f)
            stats["det_apf"] += rs[0] == apf[i]
            stats["apf_pref"] += apf[i] == preferred(f)
            for r in rs[1:]:
                stats["nd"] += 1
                stats["nd_pref"] += r == preferred(f)
                stats["nd_apf"] += r == apf[i]

CH = 380  # lines per part file, one table and one `#guard` each
parts = [lines[i:i + CH] for i in range(0, len(lines), CH)]
(OUT / "Ref").mkdir(parents=True, exist_ok=True)
for n, part in enumerate(parts):
    (OUT / "Ref" / f"Part{n}.lean").write_text(
        "import LLVM2Lean.Validations.Value.Float.Harness\n\n"
        f"/-!\n# Floating-point reference table (generated), part {n}\n\n"
        "Generated by `LLVM2Lean/Validations/Value/Float/gen.py` from llubi, APFloat (LLVM 23.1.6) and\n"
        "LangRef's NaN rules; do not edit by hand. Format and evaluator:\n"
        "`LLVM2Lean/Validations/Value/Float/Harness.lean`.\n-/\n\n"
        "namespace LLVM2Lean.Validations.Value.Float.Ref\n\n"
        f'def table{n} : String := "\n' + "\n".join(part) + '\n"\n\n'
        f"#guard failures table{n} == []\n\n"
        "end LLVM2Lean.Validations.Value.Float.Ref\n")
kinds: dict[str, int] = {}
for l in lines:
    key = " ".join(l.split()[:1] + ([l.split()[2]] if l.startswith(("bin", "cmp")) else []))
    kinds[key] = kinds.get(key, 0) + 1
(OUT / "Ref.lean").write_text(
    "".join(f"import LLVM2Lean.Validations.Value.Float.Ref.Part{n}\n" for n in range(len(parts)))
    + f"\n/-!\n# Floating-point reference tables (generated)\n\n{len(lines)} cases in "
    f"{len(parts)} parts, from llubi ({SEEDS} seeds and `--deterministic`), APFloat (LLVM 23.1.6)\n"
    "and LangRef's NaN rules, by `LLVM2Lean/Validations/Value/Float/gen.py`; do not edit by hand.\n-/\n")
print(f"{len(lines)} cases in {len(parts)} parts")
print("per kind:", " ".join(f"{k}={v}" for k, v in sorted(kinds.items())))
print("NaN statistics:", stats)
print("NaN results by size of LangRef's set:", dict(sorted(nan_sizes.items())))
