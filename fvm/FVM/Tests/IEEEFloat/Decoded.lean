import FVM.Libraries.IEEEFloat.Decoded

/-!
# Tests of `FVM.Libraries.IEEEFloat.Decoded`

Rounded values and their encodings, on `binary32` and `binary16`: encoding then decoding keeps the
least subnormal, the least normal and the largest finite value, and not a value that is not in
decoded form; decoding gives values in that form; a finite quotient and a finite square root,
encoded under the canonical NaN, read back as their value through `toRat?`; the square root of the
least subnormal value is in the normal range, so `sqrt_rne_normal_of_finite` applies to it; the
square roots of the least subnormal and the largest finite values are finite; a result of another
mode, the largest finite value of an overflow toward zero, is in decoded form.
-/

namespace FVM.Tests.IEEEFloat.Decoded

open FVM.IEEEFloat Float.Model

/-! ## Encoding then decoding -/

/-- `binary32`: the least subnormal value, `2^-149`. -/
example : unpack binary32 (pack binary32 (.finite .positive 1 (-149) (by decide))) =
    .finite .positive 1 (-149) (by decide) := unpack_pack_finite (by decide)

/-- `binary32`: the least normal value, negative. -/
example : unpack binary32 (pack binary32 (.finite .negative 8388608 (-149) (by decide))) =
    .finite .negative 8388608 (-149) (by decide) := unpack_pack_finite (by decide)

/-- `binary32`: the largest finite value. -/
example : unpack binary32 (pack binary32 (.finite .positive 16777215 104 (by decide))) =
    .finite .positive 16777215 104 (by decide) := unpack_pack_finite (by decide)

/-- `binary16`: the largest subnormal value, the least normal value and the largest finite
value. -/
example : unpack binary16 (pack binary16 (.finite .positive 1023 (-24) (by decide))) =
    .finite .positive 1023 (-24) (by decide) := unpack_pack_finite (by decide)
example : unpack binary16 (pack binary16 (.finite .positive 1024 (-24) (by decide))) =
    .finite .positive 1024 (-24) (by decide) := unpack_pack_finite (by decide)
example : unpack binary16 (pack binary16 (.finite .negative 2047 5 (by decide))) =
    .finite .negative 2047 5 (by decide) := unpack_pack_finite (by decide)

-- Not in decoded form: `1 · 2^0` is one, written `2^23 · 2^-23` by decoding; `pack` takes a
-- significand below `2^23` for a subnormal one and encodes the least subnormal value.
#guard !decide (Decoded binary32 1 0)
#guard unpack binary32 (pack binary32 (.finite .positive 1 0 (by decide))) ==
  .finite .positive 1 (-149) (by decide)
-- Not in decoded form: past the largest finite value, `pack` gives an infinity.
#guard !decide (Decoded binary16 1024 16)
#guard unpack binary16 (pack binary16 (.finite .positive 1024 16 (by decide))) == .infinity .positive

/-! ## Decoding gives values in decoded form -/

/-- `binary32`: the least subnormal encoding. -/
example := unpack_decoded (fmt := binary32) (x := 0x00000001#32) (s := .positive) (m := 1)
  (e := -149) (hm := by decide) rfl

/-- `binary16`: the largest finite encoding, negative. -/
example := unpack_decoded (fmt := binary16) (x := 0xFBFF#16) (s := .negative) (m := 2047)
  (e := 5) (hm := by decide) rfl

/-! ## Results on encodings -/

/-- `div`, binary32: 1/3, encoded and read back, is `11184811 / 2^25`. -/
example : toRat? binary32
    ((div {} binary32 .rne 0x3F800000#32 0x40400000#32).toBits (canonicalNaN binary32)).1 =
    some (false, 11184811, 2 ^ 25) :=
  div_toRat? (s := .positive) (m := 11184811) (e := -25) (hm := by decide) rfl _

/-- `div`, binary16: 1/3, encoded and read back, is `1365 / 2^12`. -/
example : toRat? binary16
    ((div {} binary16 .rne 0x3C00#16 0x4200#16).toBits (canonicalNaN binary16)).1 =
    some (false, 1365, 2 ^ 12) :=
  div_toRat? (s := .positive) (m := 1365) (e := -12) (hm := by decide) rfl _

/-- `div`, binary16: a subnormal quotient, `2^-14 / 3`, negative, read back. -/
example : toRat? binary16
    ((div {} binary16 .rne 0x8400#16 0x4200#16).toBits (canonicalNaN binary16)).1 =
    some (true, 341, 2 ^ 24) :=
  div_toRat? (s := .negative) (m := 341) (e := -24) (hm := by decide) rfl _

#guard toRat? binary32
  ((div {} binary32 .rne 0x3F800000#32 0x40400000#32).toBits (canonicalNaN binary32)).1 ==
  some (false, 11184811, 2 ^ 25)

/-- `sqrt`, binary32: the root of two, read back (the root is evaluated in `FVM.IEEEFloat.Error`'s
tests). -/
example (hr : (sqrt {} binary32 .rne 0x40000000#32).val =
    .finite .positive 11863283 (-23) (by decide)) :
    toRat? binary32 ((sqrt {} binary32 .rne 0x40000000#32).toBits (canonicalNaN binary32)).1 =
      some (false, 11863283, 2 ^ 23) :=
  sqrt_toRat? hr _

#guard toRat? binary32
  ((sqrt {} binary32 .rne 0x40000000#32).toBits (canonicalNaN binary32)).1 ==
  some (false, 11863283, 2 ^ 23)

/-! ## The square root of a finite operand is in the normal range -/

-- `sqrt`, binary32: the least subnormal value, `2^-149`; its root is `√2 · 2^-75`.
#guard (sqrt {} binary32 .rne 0x00000001#32).val ==
  .finite .positive 11863283 (-98) (by decide +kernel)

/-- `sqrt`, binary32: the least subnormal value. -/
example (hr : (sqrt {} binary32 .rne 0x00000001#32).val =
    .finite .positive 11863283 (-98) (by decide)) :=
  sqrt_rne_normal_of_finite (m₁ := 1) (e₁ := -149) (h₁ := by decide) (by decide) rfl hr

-- `sqrt`, binary16: the least subnormal value, `2^-24`; its root is `2^-12`.
#guard (sqrt {} binary16 .rne 0x0001#16).val == .finite .positive 1024 (-22) (by decide +kernel)

/-- `sqrt`, binary16: the least subnormal value. -/
example (hr : (sqrt {} binary16 .rne 0x0001#16).val =
    .finite .positive 1024 (-22) (by decide)) :=
  sqrt_rne_normal_of_finite (m₁ := 1) (e₁ := -24) (h₁ := by decide) (by decide) rfl hr

/-! ## The square root of a finite operand is finite -/

/-- binary16: the largest finite value is `maxMagnitude`. -/
example := le_maxMagnitude (fmt := binary16) (x := 0x7BFF#16) (s := .positive) (m := 2047) (e := 5)
  (hm := by decide) rfl

/-- `sqrt`, binary32: the root of the least subnormal value is finite. -/
example : ∃ m e hm, (sqrt {} binary32 .rne 0x00000001#32).val = .finite .positive m e hm :=
  sqrt_rne_finite (m₁ := 1) (e₁ := -149) (h₁ := by decide) rfl

/-- `sqrt`, binary32: the root of the largest finite value is finite. -/
example : ∃ m e hm, (sqrt {} binary32 .rne 0x7F7FFFFF#32).val = .finite .positive m e hm :=
  sqrt_rne_finite (m₁ := 16777215) (e₁ := 104) (h₁ := by decide) rfl

/-- `sqrt`, binary16: the root of the least subnormal value is finite. -/
example : ∃ m e hm, (sqrt {} binary16 .rne 0x0001#16).val = .finite .positive m e hm :=
  sqrt_rne_finite (m₁ := 1) (e₁ := -24) (h₁ := by decide) rfl

/-- `sqrt`, binary16: the root of the largest finite value is finite. -/
example : ∃ m e hm, (sqrt {} binary16 .rne 0x7BFF#16).val = .finite .positive m e hm :=
  sqrt_rne_finite (m₁ := 2047) (e₁ := 5) (h₁ := by decide) rfl

/-! ## Other modes -/

/-- `normalize`, binary16, toward zero: `100000` overflows to the largest finite value, which is in decoded form. -/
example := normalize_decoded (cfg := {}) (fmt := binary16) (rm := .rtz) (mant := 100000)
  (e := 0) (zs := .positive) (s' := .positive) (m' := 2047) (e' := 5) (hm' := by decide)
  (fl := { overflow := true, inexact := true }) rfl

end FVM.Tests.IEEEFloat.Decoded
