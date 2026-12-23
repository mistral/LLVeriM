"""Generate the reference tables of `FVM/Validations/IEEEFloat/Ref/`.

The reference is computed here on exact rationals (`fractions.Fraction`), from the text of
IEEE 754-2019 and independently of the Lean library:

* rounding in the five rounding-direction attributes (§4.3), of the exact result, the precision
  and exponent range of the destination format (§4.3, §3.3);
* the sign of an exact zero sum of operands of opposite signs, `-0` under roundTowardNegative
  only (§6.3);
* the flags (§7): invalid (signalling operand, invalid operations of §7.2, including
  `fma(0, inf, qNaN)`, which this table expects signalled, RISC-V's choice and the library's
  default `Config`); division by zero (§7.3); overflow, judged on the result rounded with an
  unbounded exponent range (§7.4), whose value is an infinity or the largest finite number by
  mode and sign; underflow, tiny and inexact (§7.5), tininess detected after rounding, the
  library's default `Config`, or before rounding; inexact (§7.6);
* conversions to integers with the flags of convertToIntegerExact (§5.8: invalid and no number
  for a NaN, an infinity or a value out of range; inexact otherwise when rounded), round to
  integral (§5.3.1), comparisons quiet and signalling (§5.11).

A NaN result is checked as a NaN (`N`): which NaN is the language's choice, not the library's.
Values are hex encodings; flags are five digits, invalid, division by zero, overflow, underflow,
inexact. One case per line:

    add|sub|mul|div <fmt> <rm> <a> <b> <r> <flags>
    fma <fmt> <rm> <a> <b> <c> <r> <flags>
    sqrt <fmt> <rm> <a> <r> <flags>
    cvt <src> <dst> <rm> <a> <r> <flags>
    i2f <fmt> <rm> <n> <r> <flags>                 n a decimal integer
    f2i <fmt> <rm> <s|u> <w> <a> <r> <flags>       r hex, N (NaN), O- or O+ (out of range)
    rti <fmt> <rm> <0|1> <a> <r> <flags>           1: the exact variant
    cmp <eq|lt|le> <0|1> <fmt> <a> <b> <0|1> <flags>   1 after the predicate: signalling
    before <case>                                  <case> with tininess detected before rounding

A case longer than a line of 100 characters continues on the next ones through Lean's string gaps
(a `\\` at the end of a line joins the next line without its indentation), so the table's string
still holds one case per line.

Usage, from FVM's folder, `fvm/`:

    python3 -I FVM/Validations/IEEEFloat/scripts/gen.py FVM/Validations/IEEEFloat

The tables are recorded results: `lake build` and `lake test` check them through the library
`IEEEFloatValidation`, and this script runs only to regenerate them. A rerun that changes
nothing leaves `git diff` empty.
"""

import random
import sys
from fractions import Fraction as Q
from pathlib import Path

OUT = Path(sys.argv[1])
rng = random.Random(20261116)
PART = 400  # cases per generated module
WIDTH = 100  # the longest line of a generated module


class Fmt:
    def __init__(self, name: str, eb: int, fb: int) -> None:
        self.name, self.eb, self.fb = name, eb, fb
        self.w = 1 + eb + fb
        self.p = fb + 1
        self.bias = 2 ** (eb - 1) - 1
        self.emin = 1 - self.bias
        self.emax = self.bias
        self.maxfin = (2**self.p - 1) * Q(2) ** (self.emax - self.p + 1)


FMTS = [Fmt("binary16", 5, 10), Fmt("bfloat16", 8, 7), Fmt("binary32", 8, 23),
        Fmt("binary64", 11, 52), Fmt("binary128", 15, 112)]
RMS = ["rne", "rtz", "rdn", "rup", "rna"]


def flags(nv=False, dz=False, of=False, uf=False, nx=False) -> str:
    return "".join("1" if b else "0" for b in (nv, dz, of, uf, nx))


def flog2(v: Q) -> int:
    """floor(log2 v) for v > 0."""
    e = v.numerator.bit_length() - v.denominator.bit_length()
    while Q(2) ** e > v:
        e -= 1
    while Q(2) ** (e + 1) <= v:
        e += 1
    return e


# --- encodings ---------------------------------------------------------------------------------

def decode(f: Fmt, x: int):
    sign = (x >> (f.w - 1)) & 1
    be = (x >> f.fb) & ((1 << f.eb) - 1)
    fr = x & ((1 << f.fb) - 1)
    if be == (1 << f.eb) - 1:
        if fr:
            return ("nan", sign, (fr >> (f.fb - 1)) & 1)
        return ("inf", sign)
    if be == 0:
        return ("fin", sign, Q(fr) * Q(2) ** (f.emin - f.fb))
    return ("fin", sign, Q(fr + (1 << f.fb)) * Q(2) ** (be - f.bias - f.fb))


def encode(f: Fmt, sign: int, mag: Q) -> int:
    s = sign << (f.w - 1)
    if mag == 0:
        return s
    e = flog2(mag)
    if e < f.emin:
        fr = mag / Q(2) ** (f.emin - f.fb)
        assert fr.denominator == 1 and fr < 2**f.fb
        return s | int(fr)
    m = mag / Q(2) ** (e - f.fb)
    assert m.denominator == 1 and 2**f.fb <= m < 2**f.p, (mag, e)
    assert e <= f.emax
    return s | ((e + f.bias) << f.fb) | (int(m) - (1 << f.fb))


def inf(f: Fmt, sign: int) -> int:
    return (sign << (f.w - 1)) | (((1 << f.eb) - 1) << f.fb)


def is_nan(d) -> bool:
    return d[0] == "nan"


def is_snan(d) -> bool:
    return d[0] == "nan" and d[2] == 0


def signed(d) -> Q:
    return -d[2] if d[1] else d[2]


# --- rounding ------------------------------------------------------------------------------------

def rnd_class(fl: int, cls: str, rm: str, sign: int) -> int:
    """The increment of a truncated integer `fl` whose dropped part is `cls` (exact, lt, eq, gt:
    against one half)."""
    if cls == "exact":
        return 0
    if rm == "rne":
        return int(cls == "gt" or (cls == "eq" and fl % 2 == 1))
    if rm == "rna":
        return int(cls in ("eq", "gt"))
    if rm == "rtz":
        return 0
    if rm == "rup":
        return int(sign == 0)
    return int(sign == 1)


def frac_class(t: Q) -> tuple[int, str]:
    fl = t.numerator // t.denominator
    rem = t - fl
    cls = "exact" if rem == 0 else ("lt" if rem < Q(1, 2) else "eq" if rem == Q(1, 2) else "gt")
    return fl, cls


def round_mag(f: Fmt, rm: str, sign: int, v: Q, bounded: bool, root: bool = False):
    """The magnitude v (or sqrt(v) when `root`) rounded to precision p, the exponent range bounded
    below by emin when `bounded`; (rounded magnitude, inexact)."""
    e = flog2(v)
    if root:
        e = e // 2
    if bounded:
        e = max(e, f.emin)
    q = Q(2) ** (e - f.p + 1)
    if not root:
        fl, cls = frac_class(v / q)
    else:
        t = v / (q * q)
        fl = isqrt_q(t)
        if fl * fl == t:
            cls = "exact"
        else:
            h = (fl + Q(1, 2)) ** 2
            cls = "lt" if t < h else ("eq" if t == h else "gt")
    n = fl + rnd_class(fl, cls, rm, sign)
    return n * q, cls != "exact"


def isqrt_q(t: Q) -> int:
    from math import isqrt
    return isqrt(t.numerator // t.denominator)


def round_val(f: Fmt, rm: str, sign: int, v: Q, root: bool = False,
              before: bool = False) -> tuple[int, str]:
    """The non-zero exact magnitude v (or sqrt(v)) with sign rounded for f: (encoding, flags).
    Tininess is detected after rounding, or before rounding when `before`: on the exact value."""
    r, inexact = round_mag(f, rm, sign, v, True, root)
    ru, _ = round_mag(f, rm, sign, v, False, root)
    if ru > f.maxfin:
        away = rm in ("rne", "rna") or (rm == "rup" and sign == 0) or (rm == "rdn" and sign == 1)
        return (inf(f, sign) if away else encode(f, sign, f.maxfin)), flags(of=True, nx=True)
    if before:
        tiny = v < Q(2) ** (2 * f.emin if root else f.emin)
    else:
        tiny = ru < Q(2) ** f.emin
    return encode(f, sign, r), flags(uf=tiny and inexact, nx=inexact)


def zero_sign(rm: str) -> int:
    return 1 if rm == "rdn" else 0


NAN = "N"


def nan(nv: bool) -> tuple[str, str]:
    return NAN, flags(nv=nv)


def exact_or_round(f: Fmt, rm: str, s: Q, zs: int) -> tuple[int, str]:
    if s == 0:
        return encode(f, zs, Q(0)), flags()
    return round_val(f, rm, 1 if s < 0 else 0, abs(s))


# --- operations ----------------------------------------------------------------------------------

def op_add(f, rm, a, b, neg_b=False):
    A, B = decode(f, a), decode(f, b)
    if is_nan(A) or is_nan(B):
        return nan(is_snan(A) or is_snan(B))
    sb = B[1] ^ int(neg_b)
    if A[0] == "inf" and B[0] == "inf":
        return (inf(f, A[1]), flags()) if A[1] == sb else nan(True)
    if A[0] == "inf":
        return inf(f, A[1]), flags()
    if B[0] == "inf":
        return inf(f, sb), flags()
    va, vb = signed(A), (-B[2] if sb else B[2])
    s = va + vb
    if s == 0:
        if A[2] == 0 and B[2] == 0 and A[1] == sb:
            return encode(f, A[1], Q(0)), flags()
        return encode(f, zero_sign(rm), Q(0)), flags()
    return round_val(f, rm, 1 if s < 0 else 0, abs(s))


def op_mul(f, rm, a, b, before=False):
    A, B = decode(f, a), decode(f, b)
    if is_nan(A) or is_nan(B):
        return nan(is_snan(A) or is_snan(B))
    s = A[1] ^ B[1]
    za = A[0] == "fin" and A[2] == 0
    zb = B[0] == "fin" and B[2] == 0
    if (A[0] == "inf" and zb) or (B[0] == "inf" and za):
        return nan(True)
    if A[0] == "inf" or B[0] == "inf":
        return inf(f, s), flags()
    v = A[2] * B[2]
    if v == 0:
        return encode(f, s, Q(0)), flags()
    return round_val(f, rm, s, v, before=before)


def op_div(f, rm, a, b, before=False):
    A, B = decode(f, a), decode(f, b)
    if is_nan(A) or is_nan(B):
        return nan(is_snan(A) or is_snan(B))
    s = A[1] ^ B[1]
    if A[0] == "inf" and B[0] == "inf":
        return nan(True)
    if A[0] == "inf":
        return inf(f, s), flags()
    if B[0] == "inf":
        return encode(f, s, Q(0)), flags()
    if B[2] == 0:
        if A[2] == 0:
            return nan(True)
        return inf(f, s), flags(dz=True)
    if A[2] == 0:
        return encode(f, s, Q(0)), flags()
    return round_val(f, rm, s, A[2] / B[2], before=before)


def op_fma(f, rm, a, b, c, before=False):
    A, B, C = decode(f, a), decode(f, b), decode(f, c)
    za = A[0] == "fin" and A[2] == 0
    zb = B[0] == "fin" and B[2] == 0
    zinf = (A[0] == "inf" and zb) or (B[0] == "inf" and za)
    if is_nan(A) or is_nan(B):
        return nan(is_snan(A) or is_snan(B) or is_snan(C))
    if is_nan(C):
        return nan(is_snan(C) or zinf)
    if zinf:
        return nan(True)
    ps = A[1] ^ B[1]
    pinf = A[0] == "inf" or B[0] == "inf"
    if pinf and C[0] == "inf":
        return (inf(f, ps), flags()) if ps == C[1] else nan(True)
    if pinf:
        return inf(f, ps), flags()
    if C[0] == "inf":
        return inf(f, C[1]), flags()
    p = A[2] * B[2]
    pv = -p if ps else p
    s = pv + signed(C)
    if s == 0:
        if p == 0 and C[2] == 0 and ps == C[1]:
            return encode(f, ps, Q(0)), flags()
        return encode(f, zero_sign(rm), Q(0)), flags()
    return round_val(f, rm, 1 if s < 0 else 0, abs(s), before=before)


def op_sqrt(f, rm, a):
    A = decode(f, a)
    if is_nan(A):
        return nan(is_snan(A))
    if A[0] == "inf":
        return (inf(f, 0), flags()) if A[1] == 0 else nan(True)
    if A[2] == 0:
        return encode(f, A[1], Q(0)), flags()
    if A[1]:
        return nan(True)
    return round_val(f, rm, 0, A[2], root=True)


def op_cvt(src, dst, rm, a, before=False):
    A = decode(src, a)
    if is_nan(A):
        return nan(is_snan(A))
    if A[0] == "inf":
        return inf(dst, A[1]), flags()
    if A[2] == 0:
        return encode(dst, A[1], Q(0)), flags()
    return round_val(dst, rm, A[1], A[2], before=before)


def op_i2f(f, rm, n):
    if n == 0:
        return encode(f, 0, Q(0)), flags()
    return round_val(f, rm, 1 if n < 0 else 0, Q(abs(n)))


def round_int(rm, sign, v: Q) -> tuple[int, bool]:
    fl, cls = frac_class(v)
    return fl + rnd_class(fl, cls, rm, sign), cls != "exact"


def op_f2i(f, rm, sg, w, a):
    A = decode(f, a)
    if is_nan(A):
        return NAN, flags(nv=True)
    if A[0] == "inf":
        return ("O-" if A[1] else "O+"), flags(nv=True)
    n, inexact = round_int(rm, A[1], A[2])
    n = -n if A[1] else n
    lo, hi = (-(2 ** (w - 1)), 2 ** (w - 1)) if sg == "s" else (0, 2**w)
    if lo <= n < hi:
        return n % (2**w), flags(nx=inexact)
    return ("O-" if n < 0 else "O+"), flags(nv=True)


def op_rti(f, rm, exact, a):
    A = decode(f, a)
    if is_nan(A):
        return nan(is_snan(A))
    if A[0] == "inf" or A[2] == 0:
        return a, flags()
    n, inexact = round_int(rm, A[1], A[2])
    return encode(f, A[1], Q(n)), flags(nx=exact and inexact)


def op_cmp(pred, sig, f, a, b):
    A, B = decode(f, a), decode(f, b)
    nv = is_snan(A) or is_snan(B) or (sig and (is_nan(A) or is_nan(B)))
    if is_nan(A) or is_nan(B):
        return 0, flags(nv=nv)

    def val(d):
        return (Q(-1) if d[1] else Q(1)) * Q(10) ** 9999 if d[0] == "inf" else signed(d)

    x, y = val(A), val(B)
    r = {"eq": x == y, "lt": x < y, "le": x <= y}[pred]
    return int(r), flags(nv=nv)


# --- operands ------------------------------------------------------------------------------------

def specials(f: Fmt) -> list[int]:
    s = 1 << (f.w - 1)
    exp_all = ((1 << f.eb) - 1) << f.fb
    one = f.bias << f.fb
    vals = [0, inf(f, 0), exp_all | (1 << (f.fb - 1)), exp_all | 1, exp_all | (1 << (f.fb - 1)) | 5,
            1, (1 << f.fb) - 1, 1 << f.fb, encode(f, 0, f.maxfin), one, one | 1,
            one | (1 << (f.fb - 1)),
            (f.bias + 1) << f.fb, ((f.bias + 1) << f.fb) - 1, ((1 << f.fb) - 1) | (1 << f.fb)]
    return vals + [v | s for v in vals]


def rand_val(f: Fmt, region: str | None = None) -> int:
    sign = rng.getrandbits(1)
    if region is None:
        region = rng.choice(["any", "low", "high", "mid", "mid", "special"])
    if region == "special":
        return rng.choice(specials(f))
    emaxf = (1 << f.eb) - 2
    if region == "any":
        be = rng.randint(0, emaxf)
    elif region == "low":
        be = rng.randint(0, min(3, emaxf))
    elif region == "high":
        be = rng.randint(max(0, emaxf - 2), emaxf)
    else:
        be = rng.randint(max(1, f.bias - 4), min(emaxf, f.bias + 4))
    fr = rng.getrandbits(f.fb)
    if rng.random() < 0.2:  # short significands: exact and tie cases
        fr &= ~((1 << max(0, f.fb - rng.randint(1, 4))) - 1)
    return (sign << (f.w - 1)) | (be << f.fb) | fr


def with_exp(f: Fmt, e: int, sign: int | None = None) -> int:
    """A random finite value whose unbiased exponent is e (clamped to the normal range)."""
    if sign is None:
        sign = rng.getrandbits(1)
    be = max(1, min((1 << f.eb) - 2, e + f.bias))
    fr = rng.getrandbits(f.fb)
    if rng.random() < 0.3:
        fr &= ~((1 << max(0, f.fb - rng.randint(1, 6))) - 1)
    return (sign << (f.w - 1)) | (be << f.fb) | fr


def pair(f: Fmt, op: str) -> tuple[int, int]:
    """Operands, half of the time aimed at the overflow or underflow boundary."""
    k = rng.random()
    if k < 0.5 or op in ("add", "sub"):
        if op in ("add", "sub") and k < 0.3:  # close magnitudes: cancellation
            a = rand_val(f, "mid")
            b = a ^ (1 << (f.w - 1)) if rng.random() < 0.5 else a
            b ^= rng.getrandbits(3)
            return a, b
        return rand_val(f), rand_val(f)
    target = (f.emin + rng.randint(-f.p - 1, 1) if rng.random() < 0.6
              else f.emax + rng.randint(-1, 1))
    ea = rng.randint(f.emin, f.emax)
    eb = target - ea if op == "mul" else ea - target
    return with_exp(f, ea), with_exp(f, eb)


def corners(f: Fmt, before: bool = False) -> list[str]:
    """Values just below the smallest normal magnitude, where tininess after rounding differs from
    a subnormal result: converted from a wider format, and a product. Every mode, both signs.
    With `before`, the same cases with tininess detected before rounding."""
    wide = {"binary16": "binary32", "bfloat16": "binary64", "binary32": "binary64",
            "binary64": "binary128", "binary128": None}[f.name]
    pre = "before " if before else ""
    out: list[str] = []
    top = Q(2) ** f.emin
    for rm in RMS:
        for sign in (0, 1):
            if wide is not None:
                g = next(h for h in FMTS if h.name == wide)
                for k, j in [(1, 0), (1, 1), (3, 2), (1, 2), (2, 1), (1, -1)]:
                    v = top - k * Q(2) ** (f.emin - f.p - j)
                    a = encode(g, sign, v)
                    r, fl = op_cvt(g, f, rm, a, before)
                    out.append(f"{pre}cvt {g.name} {f.name} {rm} {hx(a)} {hx(r)} {fl}")
            a = encode(f, sign, (2**f.p - 1) * Q(2) ** (1 - f.p))
            b = encode(f, 0, Q(2) ** (f.emin - 1))
            r, fl = op_mul(f, rm, a, b, before)
            out.append(f"{pre}mul {f.name} {rm} {hx(a)} {hx(b)} {hx(r)} {fl}")
    return out


def tininess(f: Fmt) -> list[str]:
    """Where the two ways of detecting tininess differ, and around. Under both ways, results just
    below the smallest normal magnitude `2^emin`, tiny before rounding only in the modes that round
    them up to `2^emin` (δ = 2^(1-p)): the products (1 + kδ) · 2^emin (1 - kδ) and the fused
    multiply-add (1 + δ) · 2^(emin+1) (1 - δ) - 2^emin. Then, before rounding only, the cases of
    `corners`, and products, quotients and fused multiply-adds aimed at `2^emin`. Every mode, both
    signs."""
    out: list[str] = []
    d, top = Q(2) ** (1 - f.p), Q(2) ** f.emin
    for rm in RMS:
        for sign in (0, 1):
            for pre, before in (("", False), ("before ", True)):
                for k in (1, 2):
                    a, b = encode(f, 0, 1 + k * d), encode(f, sign, top * (1 - k * d))
                    r, fl = op_mul(f, rm, a, b, before)
                    out.append(f"{pre}mul {f.name} {rm} {hx(a)} {hx(b)} {hx(r)} {fl}")
                a, b = encode(f, 0, 1 + d), encode(f, sign, 2 * top * (1 - d))
                c = encode(f, 1 - sign, top)
                r, fl = op_fma(f, rm, a, b, c, before)
                out.append(f"{pre}fma {f.name} {rm} {hx(a)} {hx(b)} {hx(c)} {hx(r)} {fl}")
    out += corners(f, before=True)
    for rm in RMS:
        for op in ("mul", "div", "fma"):
            for _ in range(4):
                ea, t = rng.randint(f.emin, -1), f.emin + rng.randint(-1, 0)
                a, b = with_exp(f, ea), with_exp(f, t - ea if op != "div" else ea - t)
                if op == "fma":
                    c = rand_val(f, "low")
                    r, fl = op_fma(f, rm, a, b, c, True)
                    out.append(f"before fma {f.name} {rm} {hx(a)} {hx(b)} {hx(c)} {hx(r)} {fl}")
                else:
                    r, fl = (op_mul if op == "mul" else op_div)(f, rm, a, b, True)
                    out.append(f"before {op} {f.name} {rm} {hx(a)} {hx(b)} {hx(r)} {fl}")
    return out


# --- tables --------------------------------------------------------------------------------------

def hx(v) -> str:
    return v if isinstance(v, str) else format(v, "x")


def wrap(case: str) -> str:
    """`case` as lines of at most `WIDTH` characters, joined by string gaps."""
    lines, cur = [], ""
    for word in case.split(" "):
        if cur and len(cur) + 1 + len(word) + 2 > WIDTH:
            lines.append(cur + " \\")
            cur = "  " + word
        else:
            cur = f"{cur} {word}" if cur else word
    return "\n".join(lines + [cur])


def gen() -> list[str]:
    lines: list[str] = []
    for f in FMTS:
        n = 6 if f.name == "binary128" else 30
        for rm in RMS:
            for op in ("add", "sub", "mul", "div"):
                for _ in range(n):
                    a, b = pair(f, op)
                    r, fl = {"add": lambda: op_add(f, rm, a, b),
                             "sub": lambda: op_add(f, rm, a, b, neg_b=True),
                             "mul": lambda: op_mul(f, rm, a, b),
                             "div": lambda: op_div(f, rm, a, b)}[op]()
                    lines.append(f"{op} {f.name} {rm} {hx(a)} {hx(b)} {hx(r)} {fl}")
            for _ in range(n):
                a, b = pair(f, "mul")
                c = rand_val(f) if rng.random() < 0.6 else (
                    a ^ b ^ rng.getrandbits(2) if rng.random() < 0.5 else rand_val(f, "low"))
                if rng.random() < 0.3:  # c cancels a*b roughly
                    a = with_exp(f, rng.randint(-3, 3))
                    b = with_exp(f, rng.randint(-3, 3))
                    c = with_exp(f, rng.randint(-2, 6))
                r, fl = op_fma(f, rm, a, b, c)
                lines.append(f"fma {f.name} {rm} {hx(a)} {hx(b)} {hx(c)} {hx(r)} {fl}")
            for _ in range(n // 2):
                a = rand_val(f)
                r, fl = op_sqrt(f, rm, a)
                lines.append(f"sqrt {f.name} {rm} {hx(a)} {hx(r)} {fl}")
            for g in FMTS:
                if g is f:
                    continue
                for _ in range(max(2, n // 6)):
                    a = rand_val(f) if rng.random() < 0.7 else with_exp(
                        f, rng.choice([g.emin - rng.randint(0, g.p + 1),
                                       g.emax + rng.randint(-1, 1)]))
                    r, fl = op_cvt(f, g, rm, a)
                    lines.append(f"cvt {f.name} {g.name} {rm} {hx(a)} {hx(r)} {fl}")
            for _ in range(n // 3):
                w = rng.choice([8, 16, 32, 64, 128])
                k = rng.randint(1, w)
                v = rng.getrandbits(k) * rng.choice([1, -1])
                r, fl = op_i2f(f, rm, v)
                lines.append(f"i2f {f.name} {rm} {v} {hx(r)} {fl}")
            for _ in range(n // 2):
                sg, w = rng.choice(["s", "u"]), rng.choice([8, 16, 32, 64])
                a = rand_val(f) if rng.random() < 0.5 else with_exp(f, rng.randint(-2, w + 1))
                r, fl = op_f2i(f, rm, sg, w, a)
                lines.append(f"f2i {f.name} {rm} {sg} {w} {hx(a)} {hx(r)} {fl}")
            for _ in range(n // 3):
                ex = rng.randint(0, 1)
                a = rand_val(f) if rng.random() < 0.4 else with_exp(f, rng.randint(-3, f.p))
                r, fl = op_rti(f, rm, ex, a)
                lines.append(f"rti {f.name} {rm} {ex} {hx(a)} {hx(r)} {fl}")
        lines += corners(f)
        for _ in range(n):
            pred, sig = rng.choice(["eq", "lt", "le"]), rng.randint(0, 1)
            a = rand_val(f)
            b = a if rng.random() < 0.2 else (
                a ^ (1 << (f.w - 1)) if rng.random() < 0.1 else rand_val(f))
            r, fl = op_cmp(pred, sig, f, a, b)
            lines.append(f"cmp {pred} {sig} {f.name} {hx(a)} {hx(b)} {r} {fl}")
    for f in FMTS:
        lines += tininess(f)
    return lines


HEADER = """import FVM.Validations.IEEEFloat.Harness

/-!
# Reference table (generated), part {i}

Generated by `FVM/Validations/IEEEFloat/scripts/gen.py` on exact rationals from IEEE 754-2019; do
not edit by hand. Format and evaluator: `FVM/Validations/IEEEFloat/Harness.lean`.
-/

namespace FVM.Validations.IEEEFloat.Ref

def table{i} : String := "
"""


def main() -> None:
    lines = gen()
    parts = [lines[i : i + PART] for i in range(0, len(lines), PART)]
    (OUT / "Ref").mkdir(parents=True, exist_ok=True)
    for i, part in enumerate(parts):
        text = HEADER.format(i=i) + "\n".join(map(wrap, part)) + '\n"\n\n'
        text += f"#guard failures table{i} == []\n\nend FVM.Validations.IEEEFloat.Ref\n"
        (OUT / "Ref" / f"Part{i}.lean").write_text(text)
    umb = "".join(f"import FVM.Validations.IEEEFloat.Ref.Part{i}\n" for i in range(len(parts)))
    umb += f"""
/-!
# Reference tables (generated)

{len(lines)} cases in {len(parts)} parts, computed on exact rationals from IEEE 754-2019 by
`FVM/Validations/IEEEFloat/scripts/gen.py`; do not edit by hand.
-/
"""
    (OUT / "Ref.lean").write_text(umb)
    counts: dict[str, int] = {}
    for l in lines:
        op = " ".join(l.split()[:2]) if l.startswith("before ") else l.split()[0]
        counts[op] = counts.get(op, 0) + 1
    flagged = sum(1 for l in lines if l.split()[-1] != "00000")
    uf = sum(1 for l in lines if len(l.split()[-1]) == 5 and l.split()[-1][3] == "1")
    of = sum(1 for l in lines if len(l.split()[-1]) == 5 and l.split()[-1][2] == "1")
    print(f"{len(lines)} cases in {len(parts)} parts: {counts}; flagged {flagged}, "
          f"underflow {uf}, overflow {of}")


if __name__ == "__main__":
    main()
