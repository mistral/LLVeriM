import FVM.Libraries.IEEEFloat

/-!
# Flushing to zero

`FVM.IEEEFloat.Flush` on the subnormal edge cases of every format of the library: the smallest and
the largest subnormal numbers, of both signs, beside the smallest normal one; an exact subnormal
result of two normal operands; subnormal operands read as zeros, in the special cases they then
reach (`0 × ∞`, a division by zero, the root of `−0`); and, in `binary32`, the values that rounding
carries over `2^emin`, on which the three tests of `FlushTest` differ, and which tininess of the
flag options changes flags but not values; a conversion under a source and a destination rule;
the operations with nothing flushed; and a finite quotient and square root under a rule, which the
bounds of `FVM.IEEEFloat.Error` reach. The expected values follow from IEEE 754-2019 and from the
rule's fields.
-/

open FVM.IEEEFloat Float.Model

namespace FVM.Tests.IEEEFloat.Flush

def cfg : Config := {}

/-- Operands and subnormal results flushed to the zero of their sign, raising underflow and
inexact. -/
def ftz : Flush :=
  { inputs := true, inputSign := .keep, results := true, test := .subnormal, resultSign := .keep,
    underflow := true, inexact := true }

def inputsOnly : Flush := { ftz with results := false }
def resultsOnly : Flush := { ftz with inputs := false }
def toPositive : Flush := { ftz with inputSign := .positive, resultSign := .positive }
/-- Operands flushed to the zero of their sign, results to `+0`. -/
def keepInPositiveOut : Flush := { ftz with resultSign := .positive }
/-- Operands flushed to `+0`, results to the zero of their sign. -/
def positiveInKeepOut : Flush := { ftz with inputSign := .positive }
def silent : Flush := { ftz with underflow := false, inexact := false }

def minSub (fmt : Format) : Bits fmt := 1
def maxSub (fmt : Format) : Bits fmt := BitVec.ofNat _ (2 ^ fmt.mantissaBitsWithoutImplicit - 1)
def minNorm (fmt : Format) : Bits fmt := BitVec.ofNat _ (2 ^ fmt.mantissaBitsWithoutImplicit)
/-- `1.5 · 2^emin`. -/
def minNorm3 (fmt : Format) : Bits fmt :=
  minNorm fmt ||| BitVec.ofNat _ (2 ^ (fmt.mantissaBitsWithoutImplicit - 1))
/-- `0.5 · 2^emin`, subnormal. -/
def halfMinNorm (fmt : Format) : Bits fmt :=
  BitVec.ofNat _ (2 ^ (fmt.mantissaBitsWithoutImplicit - 1))
def one (fmt : Format) : Bits fmt :=
  BitVec.ofNat _ (fmt.exponentBias * 2 ^ fmt.mantissaBitsWithoutImplicit)
def negZero (fmt : Format) : Bits fmt := signMask _
def inf (fmt : Format) : Bits fmt := infinity fmt false

def res {fmt : Format} (o : Out fmt) : Bits fmt × Flags := o.toBits (canonicalNaN fmt)

def uf : Flags := { underflow := true, inexact := true }

/-- The encodings: subnormal numbers flushed to their sign's zero, the rest kept. -/
def encodingsOk (fmt : Format) : Bool :=
  flushToZero fmt (minSub fmt) == 0 &&
  flushToZero fmt (neg (minSub fmt)) == negZero fmt &&
  flushToZero fmt (maxSub fmt) == 0 &&
  flushToZero fmt (neg (maxSub fmt)) == negZero fmt &&
  flushToZero fmt (minNorm fmt) == minNorm fmt &&
  flushToZero fmt (neg (minNorm fmt)) == neg (minNorm fmt) &&
  flushToZero fmt 0 == 0 && flushToZero fmt (negZero fmt) == negZero fmt &&
  flushToZero fmt (inf fmt) == inf fmt &&
  flushToZero fmt (canonicalNaN fmt) == canonicalNaN fmt &&
  ftz.input fmt (neg (minSub fmt)) == negZero fmt &&
  toPositive.input fmt (neg (minSub fmt)) == 0 &&
  keepInPositiveOut.input fmt (neg (minSub fmt)) == negZero fmt &&
  positiveInKeepOut.input fmt (neg (minSub fmt)) == 0 &&
  Flush.off.input fmt (minSub fmt) == minSub fmt &&
  subnormalInput fmt [one fmt, maxSub fmt] && !subnormalInput fmt [one fmt, minNorm fmt]

/-- An exact subnormal result of two normal operands, `1.5 · 2^emin − 2^emin`. -/
def resultsOk (fmt : Format) : Bool :=
  let a := minNorm3 fmt
  let b := minNorm fmt
  res (Flush.off.sub cfg fmt .rne a b) == (halfMinNorm fmt, {}) &&
  res (ftz.sub cfg fmt .rne a b) == (0, uf) &&
  res (ftz.sub cfg fmt .rne b a) == (negZero fmt, uf) &&
  res (toPositive.sub cfg fmt .rne b a) == (0, uf) &&
  res (keepInPositiveOut.sub cfg fmt .rne b a) == (0, uf) &&
  res (positiveInKeepOut.sub cfg fmt .rne b a) == (negZero fmt, uf) &&
  res (silent.sub cfg fmt .rne a b) == (0, {}) &&
  res (inputsOnly.sub cfg fmt .rne a b) == (halfMinNorm fmt, {}) &&
  res ({ ftz with test := .tinyAfterRounding }.sub cfg fmt .rne a b) == (0, uf) &&
  res ({ ftz with test := .tinyBeforeRounding }.sub cfg fmt .rne a b) == (0, uf) &&
  res (ftz.fma cfg fmt .rne a (one fmt) (neg b)) == (0, uf) &&
  res (Flush.off.fma cfg fmt .rne a (one fmt) (neg b)) == (halfMinNorm fmt, {})

/-- Subnormal operands read as zeros, and the special cases they reach. -/
def inputsOk (fmt : Format) : Bool :=
  let s := minSub fmt
  res (Flush.off.add cfg fmt .rne s s) == (2, {}) &&
  res (inputsOnly.add cfg fmt .rne s s) == (0, {}) &&
  res (resultsOnly.add cfg fmt .rne s s) == (0, uf) &&
  res (ftz.add cfg fmt .rne s s) == (0, {}) &&
  res (ftz.add cfg fmt .rne (neg s) (neg s)) == (negZero fmt, {}) &&
  res (Flush.off.mul cfg fmt .rne s (inf fmt)) == (inf fmt, {}) &&
  res (inputsOnly.mul cfg fmt .rne s (inf fmt)) == (canonicalNaN fmt, { invalid := true }) &&
  res (inputsOnly.div cfg fmt .rne (one fmt) s) == (inf fmt, { divByZero := true }) &&
  res (Flush.off.sqrt cfg fmt .rne (neg s)) == (canonicalNaN fmt, { invalid := true }) &&
  res (ftz.sqrt cfg fmt .rne (neg s)) == (negZero fmt, {}) &&
  res (toPositive.sqrt cfg fmt .rne (neg s)) == (0, {}) &&
  res (keepInPositiveOut.sqrt cfg fmt .rne (neg s)) == (negZero fmt, {}) &&
  res (positiveInKeepOut.sqrt cfg fmt .rne (neg s)) == (0, {}) &&
  -- any operation, here `minimum`: a subnormal operand flushed, or the subnormal result
  res (ftz.result cfg fmt fun _ =>
    minimum fmt (ftz.input fmt s) (ftz.input fmt (minNorm fmt))) == (0, {}) &&
  res (resultsOnly.result cfg fmt fun _ => minimum fmt s (minNorm fmt)) == (0, uf)

#guard encodingsOk binary16
#guard encodingsOk bfloat16
#guard encodingsOk binary32
#guard encodingsOk binary64
#guard encodingsOk binary128

#guard resultsOk binary16
#guard resultsOk bfloat16
#guard resultsOk binary32
#guard resultsOk binary64
#guard resultsOk binary128

#guard inputsOk binary16
#guard inputsOk bfloat16
#guard inputsOk binary32
#guard inputsOk binary64
#guard inputsOk binary128

/-! ## The three tests, in `binary32`

`2^emin = 2^−126` and the subnormal numbers are the multiples of `2^−149` below it. -/

def f32 (n d : Nat) : Bits binary32 := (res (ofRat cfg binary32 .rne false n d)).1

def withTest (t : FlushTest) : Flush := { ftz with test := t }

def mul32 (fz : Flush) (x y : Bits binary32) := res (fz.mul cfg binary32 .rne x y)

/-- `(2^24 − 1) · 2^−150 = 2^−126 − 2^−150`: tiny before and after rounding (24 bits hold it),
a tie on the subnormal grid that rounds to `2^−126`, normal, with underflow and inexact. -/
def a₁ : Bits binary32 := f32 (2 ^ 24 - 1) (2 ^ 86)
def a₂ : Bits binary32 := f32 1 (2 ^ 64)

#guard mul32 Flush.off a₁ a₂ == (0x00800000#32, uf)
#guard mul32 (withTest .subnormal) a₁ a₂ == (0x00800000#32, uf)
#guard mul32 (withTest .tinyAfterRounding) a₁ a₂ == (0, uf)
#guard mul32 (withTest .tinyBeforeRounding) a₁ a₂ == (0, uf)

/-- `(2^25 − 1) · 2^−151 = 2^−126 − 2^−151`: tiny before rounding only (24 bits round it up to
`2^−126`), and inexact. -/
def b₁ : Bits binary32 := f32 18631 (2 ^ 80)
def b₂ : Bits binary32 := f32 1801 (2 ^ 71)

#guard 18631 * 1801 = 2 ^ 25 - 1
#guard mul32 Flush.off b₁ b₂ == (0x00800000#32, { inexact := true })
#guard mul32 (withTest .subnormal) b₁ b₂ == (0x00800000#32, { inexact := true })
#guard mul32 (withTest .tinyAfterRounding) b₁ b₂ == (0x00800000#32, { inexact := true })
#guard mul32 (withTest .tinyBeforeRounding) b₁ b₂ == (0, uf)
#guard mul32 { withTest .tinyBeforeRounding with resultSign := .positive } (neg b₁) b₂ == (0, uf)
#guard mul32 (withTest .tinyBeforeRounding) (neg b₁) b₂ == (0x80000000#32, uf)

/-! `(1 − 2^−24) · 2^−126`, the exact product of `0x3F7FFFFF` and the smallest normal number,
rounded up to `2^−126` toward +∞, and to nearest, as a tie that goes to the even significand; its
negation as the product of two negative operands toward +∞. Both tiny tests flush it, from its
exact value; the test on the rounded result keeps the smallest normal number. Under a rule that
raises underflow alone, a flushed result raises no inexact flag. -/

def mulIn (fz : Flush) (rm : RoundingMode) (x y : Bits binary32) := res (fz.mul cfg binary32 rm x y)

#guard mulIn Flush.off .rne 0x3F7FFFFF#32 0x00800000#32 == (0x00800000#32, uf)
#guard mulIn (withTest .subnormal) .rne 0x3F7FFFFF#32 0x00800000#32 == (0x00800000#32, uf)
#guard mulIn (withTest .tinyAfterRounding) .rne 0x3F7FFFFF#32 0x00800000#32 == (0, uf)
#guard mulIn (withTest .tinyBeforeRounding) .rne 0x3F7FFFFF#32 0x00800000#32 == (0, uf)
#guard mulIn Flush.off .rup 0xBF7FFFFF#32 0x80800000#32 == (0x00800000#32, uf)
#guard mulIn (withTest .subnormal) .rup 0xBF7FFFFF#32 0x80800000#32 == (0x00800000#32, uf)
#guard mulIn (withTest .tinyAfterRounding) .rup 0xBF7FFFFF#32 0x80800000#32 == (0, uf)
#guard mulIn (withTest .tinyBeforeRounding) .rup 0xBF7FFFFF#32 0x80800000#32 == (0, uf)
#guard mulIn { withTest .tinyBeforeRounding with inexact := false } .rup 0xBF7FFFFF#32
  0x80800000#32 == (0, { underflow := true })
#guard mulIn (withTest .tinyBeforeRounding) .rdn 0x3F7FFFFF#32 0x00800000#32 == (0, uf)
#guard mulIn (withTest .tinyBeforeRounding) .rdn 0xBF7FFFFF#32 0x00800000#32 ==
  (0x80000000#32, uf)

/-- `2^−126 · 2^−30`, below the smallest subnormal: rounded to `+0` with underflow and inexact,
which `subnormal` keeps and the tiny tests replace by the rule's flags. -/
def c₂ : Bits binary32 := f32 1 (2 ^ 30)

#guard mul32 (withTest .subnormal) (minNorm binary32) c₂ == (0, uf)
#guard mul32 { silent with test := .subnormal } (minNorm binary32) c₂ == (0, uf)
#guard mul32 { silent with test := .tinyAfterRounding } (minNorm binary32) c₂ == (0, {})
#guard mul32 { silent with test := .tinyBeforeRounding } (minNorm binary32) c₂ == (0, {})

-- A normal result is never flushed.
#guard mul32 (withTest .tinyBeforeRounding) (minNorm binary32) (one binary32) ==
  (minNorm binary32, {})

/-! The flag options change flags, not which results are flushed: each tiny test reads the tininess
it names. Under options that detect tininess before rounding, `b₁ × b₂` raises underflow, and the
after-rounding test still keeps it; on each product above, in each mode, under rules that differ in
their other fields, every test gives the same value under both options, and a flushed result the
same flags. -/

def beforeRounding : Config := { tininess := .beforeRounding }

#guard res ((withTest .tinyAfterRounding).mul beforeRounding binary32 .rne b₁ b₂) ==
  (0x00800000#32, uf)
#guard res ((withTest .tinyBeforeRounding).mul beforeRounding binary32 .rne b₁ b₂) == (0, uf)

def modes : List RoundingMode := [.rne, .rtz, .rdn, .rup, .rna]

def products : List (Bits binary32 × Bits binary32) :=
  [(a₁, a₂), (b₁, b₂), (neg b₁, b₂), (0x3F7FFFFF#32, 0x00800000#32),
    (0xBF7FFFFF#32, 0x80800000#32), (minNorm binary32, c₂), (minNorm binary32, one binary32),
    (0x00C00000#32, 0x3F000000#32)]

/-- The value under both flag options is the same, and so are the flags of a flushed result. -/
def sameUnderBoth (fz : Flush) (rm : RoundingMode) (x y : Bits binary32) : Bool :=
  let a := res (fz.mul cfg binary32 rm x y)
  let b := res (fz.mul beforeRounding binary32 rm x y)
  a.1 == b.1 && (a == (res (Flush.off.mul cfg binary32 rm x y)) || a.2 == b.2)

#guard modes.all fun rm =>
  [ftz, resultsOnly, toPositive, silent].all fun fz =>
    [FlushTest.subnormal, .tinyAfterRounding, .tinyBeforeRounding].all fun t =>
      products.all fun (x, y) => sameUnderBoth { fz with test := t } rm x y

/-! The before-rounding test is the test on the exact value: non-zero and below `2^emin` in
magnitude exactly when rounding it toward zero gives a subnormal number, or a zero while
inexact. -/

#guard modes.all fun rm => products.all fun (x, y) =>
  let op := fun (c : Config) (r : RoundingMode) => mul c binary32 r x y
  let z := op cfg .rtz
  FlushTest.tinyBeforeRounding.holds binary32 (op cfg rm)
      (fun d => op { cfg with tininess := d } rm) ==
    (isSubnormalU binary32 z.val || (isZeroU z.val && z.flags.inexact))

/-! ## Conversion: the operand under the source format's rule, the result under the destination's

`2^-130` is normal in `binary64` and subnormal in `binary32`; the least subnormal `binary64`
value rounds to zero in `binary32`. -/

def f64 (n d : Nat) : Bits binary64 := (res (ofRat cfg binary64 .rne false n d)).1

def cvt (fzSrc fzDst : Flush) (x : Bits binary64) :=
  res (fzSrc.convert fzDst cfg binary64 binary32 .rne x)

#guard cvt Flush.off Flush.off (f64 1 (2 ^ 130)) == (0x00080000#32, {})
#guard cvt ftz ftz (f64 1 (2 ^ 130)) == (0, uf)
#guard cvt ftz Flush.off (f64 1 (2 ^ 130)) == (0x00080000#32, {})
#guard cvt Flush.off ftz (f64 1 (2 ^ 130)) == (0, uf)
#guard cvt Flush.off Flush.off (minSub binary64) == (0, uf)
#guard cvt inputsOnly inputsOnly (minSub binary64) == (0, {})
#guard cvt inputsOnly Flush.off (minSub binary64) == (0, {})
#guard cvt Flush.off inputsOnly (minSub binary64) == (0, uf)
-- the zero of a flushed operand has the source rule's sign, that of a flushed result the
-- destination rule's
#guard cvt toPositive ftz (neg (minSub binary64)) == (0, {})
#guard cvt ftz toPositive (neg (minSub binary64)) == (negZero binary32, {})
#guard cvt ftz toPositive (neg (f64 1 (2 ^ 130))) == (0, uf)
#guard cvt toPositive ftz (neg (f64 1 (2 ^ 130))) == (negZero binary32, uf)

/-! ## Nothing flushed -/

example (x y : Bits binary32) :
    Flush.off.sub cfg binary32 .rtz x y = sub cfg binary32 .rtz x y := by simp
example (x y : Bits binary32) :
    Flush.off.mul cfg binary32 .rne x y = mul cfg binary32 .rne x y := by simp
example (x y : Bits binary32) :
    Flush.off.div cfg binary32 .rup x y = div cfg binary32 .rup x y := by simp
example (x y z : Bits binary32) :
    Flush.off.fma cfg binary32 .rne x y z = fma cfg binary32 .rne x y z := by
  simp
example (x : Bits binary16) : Flush.off.sqrt cfg binary16 .rdn x = sqrt cfg binary16 .rdn x := by
  simp
example (x : Bits binary64) :
    Flush.off.convert Flush.off cfg binary64 binary32 .rne x =
      convert cfg binary64 binary32 .rne x := by
  simp

/-! ## The bounds under a rule

A finite quotient or square root under `ftz` is that of the operands themselves
(`Flush.div_of_finite`, `Flush.sqrt_of_finite`), so the bounds of `div` and `sqrt` hold for it:
here 1/3 and `2^-126 / 3`, which `ftz` flushes, and the root of two, in `binary32`. -/

/-- 1/3 under `ftz`: the bound of the normal range. -/
example := div_rne_normal (cfg := cfg) (fmt := binary32) (x := 0x3F800000#32) (y := 0x40400000#32)
  (s₁ := .positive) (m₁ := 8388608) (e₁ := -23) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 12582912) (e₂ := -22) (h₂ := by decide)
  (s := .positive) (m := 11184811) (e := -25) (hm := by decide) rfl rfl
  (ftz.div_of_finite (h₁ := by decide) (h₂ := by decide) (hm := by decide) rfl rfl rfl)
  (by decide +kernel)

-- `2^-126 / 3` is subnormal: `ftz` flushes it, and no bound applies to the zero it gives.
#guard (ftz.div cfg binary32 .rne 0x00800000#32 0x40400000#32).val == .zero .positive
#guard (div cfg binary32 .rne 0x00800000#32 0x40400000#32).val ==
  .finite .positive 2796203 (-149) (by decide)

-- The root of two under `ftz`, evaluated (`Nat.sqrt` does not reduce by `rfl`).
#guard (ftz.sqrt cfg binary32 .rne 0x40000000#32).val ==
  .finite .positive 11863283 (-23) (by decide)

/-- The square root of two under `ftz`: the bound of the normal range, on squares. -/
example (hr : (ftz.sqrt cfg binary32 .rne 0x40000000#32).val =
    .finite .positive 11863283 (-23) (by decide)) :=
  sqrt_rne_normal (m₁ := 8388608) (e₁ := -22) (h₁ := by decide) rfl (ftz.sqrt_of_finite hr)
    (by decide +kernel)

end FVM.Tests.IEEEFloat.Flush
