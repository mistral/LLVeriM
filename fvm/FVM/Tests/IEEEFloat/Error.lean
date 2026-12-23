import FVM.Libraries.IEEEFloat.Error

/-!
# Tests of `FVM.Libraries.IEEEFloat.Error`

The rounding-error bounds at `rne`, instantiated on edge values of `binary32` and `binary16`, every
hypothesis decided on the encodings: the quotient 1/3, the quotient of the values just below and
above one, the least normal value, a subnormal quotient, the largest finite value divided by three;
the square roots of two, of the value just below one and of the largest finite value; the
integers just below and above a power of two, rounded. The `#guard`s check the same bounds by
evaluation on the results. When a result is a zero, an infinity or finite: the values at half the
least subnormal magnitude and halfway past the largest finite value, and quotients on either side
of those thresholds. The overflow threshold is 65520 in `binary16` and `2^128 − 2^103` in
`binary32`; 65520 overflows, attaining the bound, and 65519 rounds to the largest finite value.
The largest finite value divided by one is finite in both formats: the quotient equals the
largest finite magnitude, so only the threshold, not that magnitude, bounds it strictly.
-/

namespace FVM.Tests.IEEEFloat.Error

open FVM.IEEEFloat Float.Model

/-- The value of a finite result. -/
def val? : UnpackedFloat → Option Rat
  | .finite _ m e _ => some ((m : Rat) * 2 ^ e)
  | _ => none

/-- Whether the finite result `r` lies within `v / 2^p` of `v`. -/
def withinRel (p : Nat) (v : Rat) : Option Rat → Bool
  | some r => decide (v - v / 2 ^ p ≤ r ∧ r ≤ v + v / 2 ^ p)
  | none => false

/-- Whether the finite result `r` lies within `2^emin / 2` of `v`. -/
def withinAbs (emin : Int) (v : Rat) : Option Rat → Bool
  | some r => decide (v - 2 ^ emin / 2 ≤ r ∧ r ≤ v + 2 ^ emin / 2)
  | none => false

#guard withinRel 24 (1 / 3) (val? (div {} binary32 .rne 0x3F800000#32 0x40400000#32).val)
#guard withinRel 11 (1 / 3) (val? (div {} binary16 .rne 0x3C00#16 0x4200#16).val)
#guard withinAbs (-149) ((1 / 3) * 2 ^ (-126 : Int))
  (val? (div {} binary32 .rne 0x00800000#32 0x40400000#32).val)
#guard withinAbs (-24) ((1 / 3) * 2 ^ (-14 : Int))
  (val? (div {} binary16 .rne 0x0400#16 0x4200#16).val)
-- The bound is tight to within one part in `2^p`: the quotient 1/3 is off by `2^-25 / 3`.
#guard val? (div {} binary32 .rne 0x3F800000#32 0x40400000#32).val = some (1 / 3 + 2 ^ (-25 : Int) / 3)

/-- `div`, binary32: 1/3. -/
example := div_rne_normal (cfg := {}) (fmt := binary32) (x := 0x3F800000#32) (y := 0x40400000#32)
  (s₁ := .positive) (m₁ := 8388608) (e₁ := -23) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 12582912) (e₂ := -22) (h₂ := by decide)
  (s := .positive) (m := 11184811) (e := -25) (hm := by decide) rfl rfl rfl (by decide +kernel)

/-- `div`, binary32: the value just below one by the value just above one. -/
example := div_rne_normal (cfg := {}) (fmt := binary32) (x := 0x3F7FFFFF#32) (y := 0x3F800001#32)
  (s₁ := .positive) (m₁ := 16777215) (e₁ := -24) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 8388609) (e₂ := -23) (h₂ := by decide)
  (s := .positive) (m := 16777213) (e := -24) (hm := by decide) rfl rfl rfl (by decide +kernel)

/-- `div`, binary32: the least normal value, `2^-126`, as `2^-125 / 2`. -/
example := div_rne_normal (cfg := {}) (fmt := binary32) (x := 0x01000000#32) (y := 0x40000000#32)
  (s₁ := .positive) (m₁ := 8388608) (e₁ := -148) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 8388608) (e₂ := -22) (h₂ := by decide)
  (s := .positive) (m := 8388608) (e := -149) (hm := by decide) rfl rfl rfl (by decide +kernel)

/-- `div`, binary32: a subnormal quotient, `2^-126 / 3`. -/
example := div_rne_subnormal (cfg := {}) (fmt := binary32) (x := 0x00800000#32) (y := 0x40400000#32)
  (s₁ := .positive) (m₁ := 8388608) (e₁ := -149) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 12582912) (e₂ := -22) (h₂ := by decide)
  (s := .positive) (m := 2796203) (e := -149) (hm := by decide) rfl rfl rfl (by decide +kernel)

/-- `div`, binary32: the largest finite value by three. -/
example := div_rne_normal (cfg := {}) (fmt := binary32) (x := 0x7F7FFFFF#32) (y := 0x40400000#32)
  (s₁ := .positive) (m₁ := 16777215) (e₁ := 104) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 12582912) (e₂ := -22) (h₂ := by decide)
  (s := .positive) (m := 11184810) (e := 103) (hm := by decide) rfl rfl rfl (by decide +kernel)

/-- `div`, binary16: 1/3. -/
example := div_rne_normal (cfg := {}) (fmt := binary16) (x := 0x3C00#16) (y := 0x4200#16)
  (s₁ := .positive) (m₁ := 1024) (e₁ := -10) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 1536) (e₂ := -9) (h₂ := by decide)
  (s := .positive) (m := 1365) (e := -12) (hm := by decide) rfl rfl rfl (by decide +kernel)

/-- `div`, binary16: the value just below one by the value just above one. -/
example := div_rne_normal (cfg := {}) (fmt := binary16) (x := 0x3BFF#16) (y := 0x3C01#16)
  (s₁ := .positive) (m₁ := 2047) (e₁ := -11) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 1025) (e₂ := -10) (h₂ := by decide)
  (s := .positive) (m := 2045) (e := -11) (hm := by decide) rfl rfl rfl (by decide +kernel)

/-- `div`, binary16: the least normal value, `2^-14`, as `2^-13 / 2`. -/
example := div_rne_normal (cfg := {}) (fmt := binary16) (x := 0x0800#16) (y := 0x4000#16)
  (s₁ := .positive) (m₁ := 1024) (e₁ := -23) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 1024) (e₂ := -9) (h₂ := by decide)
  (s := .positive) (m := 1024) (e := -24) (hm := by decide) rfl rfl rfl (by decide +kernel)

/-- `div`, binary16: a subnormal quotient, `2^-14 / 3`. -/
example := div_rne_subnormal (cfg := {}) (fmt := binary16) (x := 0x0400#16) (y := 0x4200#16)
  (s₁ := .positive) (m₁ := 1024) (e₁ := -24) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 1536) (e₂ := -9) (h₂ := by decide)
  (s := .positive) (m := 341) (e := -24) (hm := by decide) rfl rfl rfl (by decide +kernel)

/-- `div`, binary16: the largest finite value by three. -/
example := div_rne_normal (cfg := {}) (fmt := binary16) (x := 0x7BFF#16) (y := 0x4200#16)
  (s₁ := .positive) (m₁ := 2047) (e₁ := 5) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 1536) (e₂ := -9) (h₂ := by decide)
  (s := .positive) (m := 1365) (e := 4) (hm := by decide) rfl rfl rfl (by decide +kernel)

-- `sqrt`, binary32: two. The root is evaluated (`Nat.sqrt` does not reduce by `rfl`).
#guard (sqrt {} binary32 .rne 0x40000000#32).val == .finite .positive 11863283 (-23) (by decide +kernel)

/-- `sqrt`, binary32: two. -/
example (hr : (sqrt {} binary32 .rne 0x40000000#32).val =
    .finite .positive 11863283 (-23) (by decide)) :=
  sqrt_rne_normal (m₁ := 8388608) (e₁ := -22) (h₁ := by decide) rfl hr (by decide +kernel)

-- `sqrt`, binary32: the value just below one. The root is evaluated (`Nat.sqrt` does not reduce by `rfl`).
#guard (sqrt {} binary32 .rne 0x3F7FFFFF#32).val == .finite .positive 16777215 (-24) (by decide +kernel)

/-- `sqrt`, binary32: the value just below one. -/
example (hr : (sqrt {} binary32 .rne 0x3F7FFFFF#32).val =
    .finite .positive 16777215 (-24) (by decide)) :=
  sqrt_rne_normal (m₁ := 16777215) (e₁ := -24) (h₁ := by decide) rfl hr (by decide +kernel)

-- `sqrt`, binary32: the largest finite value. The root is evaluated (`Nat.sqrt` does not reduce by `rfl`).
#guard (sqrt {} binary32 .rne 0x7F7FFFFF#32).val == .finite .positive 16777215 (40) (by decide +kernel)

/-- `sqrt`, binary32: the largest finite value. -/
example (hr : (sqrt {} binary32 .rne 0x7F7FFFFF#32).val =
    .finite .positive 16777215 (40) (by decide)) :=
  sqrt_rne_normal (m₁ := 16777215) (e₁ := 104) (h₁ := by decide) rfl hr (by decide +kernel)

-- `sqrt`, binary16: two. The root is evaluated (`Nat.sqrt` does not reduce by `rfl`).
#guard (sqrt {} binary16 .rne 0x4000#16).val == .finite .positive 1448 (-10) (by decide +kernel)

/-- `sqrt`, binary16: two. -/
example (hr : (sqrt {} binary16 .rne 0x4000#16).val =
    .finite .positive 1448 (-10) (by decide)) :=
  sqrt_rne_normal (m₁ := 1024) (e₁ := -9) (h₁ := by decide) rfl hr (by decide +kernel)

-- `sqrt`, binary16: the value just below one. The root is evaluated (`Nat.sqrt` does not reduce by `rfl`).
#guard (sqrt {} binary16 .rne 0x3BFF#16).val == .finite .positive 2047 (-11) (by decide +kernel)

/-- `sqrt`, binary16: the value just below one. -/
example (hr : (sqrt {} binary16 .rne 0x3BFF#16).val =
    .finite .positive 2047 (-11) (by decide)) :=
  sqrt_rne_normal (m₁ := 2047) (e₁ := -11) (h₁ := by decide) rfl hr (by decide +kernel)

-- `sqrt`, binary16: the largest finite value. The root is evaluated (`Nat.sqrt` does not reduce by `rfl`).
#guard (sqrt {} binary16 .rne 0x7BFF#16).val == .finite .positive 2047 (-3) (by decide +kernel)

/-- `sqrt`, binary16: the largest finite value. -/
example (hr : (sqrt {} binary16 .rne 0x7BFF#16).val =
    .finite .positive 2047 (-3) (by decide)) :=
  sqrt_rne_normal (m₁ := 2047) (e₁ := 5) (h₁ := by decide) rfl hr (by decide +kernel)

/-- `round`, binary32: the integer just below `2^25`, which carries into `2^25`. -/
example := round_rne_normal (cfg := {}) (fmt := binary32) (s := .positive) (m := 2 ^ 25 - 1) (e := 0)
  (s' := .positive) (m' := 8388608) (e' := 2) (hm' := by decide) rfl (by decide +kernel)

/-- `round`, binary32: the integer just above `2^25`. -/
example := round_rne_normal (cfg := {}) (fmt := binary32) (s := .positive) (m := 2 ^ 25 + 1) (e := 0)
  (s' := .positive) (m' := 8388608) (e' := 2) (hm' := by decide) rfl (by decide +kernel)

/-- `round`, binary16: the integer just below `2^12`, which carries into `2^12`. -/
example := round_rne_normal (cfg := {}) (fmt := binary16) (s := .positive) (m := 2 ^ 12 - 1) (e := 0)
  (s' := .positive) (m' := 1024) (e' := 2) (hm' := by decide) rfl (by decide +kernel)

/-- `round`, binary16: the integer just above `2^12`. -/
example := round_rne_normal (cfg := {}) (fmt := binary16) (s := .positive) (m := 2 ^ 12 + 1) (e := 0)
  (s' := .positive) (m' := 1024) (e' := 2) (hm' := by decide) rfl (by decide +kernel)

/-- `round`, binary16: `3 · 2^-26`, three quarters of the least subnormal magnitude, rounds to it;
the subnormal bound `2^minExponent / 2` holds. -/
example := round_rne_subnormal (cfg := {}) (fmt := binary16) (s := .positive) (m := 3) (e := -26)
  (s' := .positive) (m' := 1) (e' := -24) (hm' := by decide) rfl (by decide +kernel)

/-- `round`, binary32: `3 · 2^-151`, three quarters of the least subnormal magnitude. -/
example := round_rne_subnormal (cfg := {}) (fmt := binary32) (s := .positive) (m := 3) (e := -151)
  (s' := .positive) (m' := 1) (e' := -149) (hm' := by decide) rfl (by decide +kernel)

/-- `normalize`, binary32: the negative integer just above `-2^25`, which carries into `-2^25`;
the bound is on its magnitude. -/
example := normalize_rne_normal (cfg := {}) (fmt := binary32) (mant := -(2 ^ 25 - 1)) (e := 0)
  (zs := .positive) (s' := .negative) (m' := 8388608) (e' := 2) (hm' := by decide) rfl
  (by decide +kernel)

/-- `normalize`, binary16: the integer just above `2^12`. -/
example := normalize_rne_normal (cfg := {}) (fmt := binary16) (mant := 2 ^ 12 + 1) (e := 0)
  (zs := .positive) (s' := .positive) (m' := 1024) (e' := 2) (hm' := by decide) rfl
  (by decide +kernel)

/-- `normalize`, binary16: `-3 · 2^-26`, a negative value below the least subnormal magnitude. -/
example := normalize_rne_subnormal (cfg := {}) (fmt := binary16) (mant := -3) (e := -26)
  (zs := .positive) (s' := .negative) (m' := 1) (e' := -24) (hm' := by decide) rfl
  (by decide +kernel)

/-- `normalize`, binary32: `5 · 2^-152`, five eighths of the least subnormal magnitude, rounds
to it. -/
example := normalize_rne_subnormal (cfg := {}) (fmt := binary32) (mant := 5) (e := -152)
  (zs := .positive) (s' := .positive) (m' := 1) (e' := -149) (hm' := by decide) rfl
  (by decide +kernel)

/-! ## Zero and overflow -/

#guard maxMagnitude binary16 = 65504
#guard maxMagnitude binary32 = (2 ^ 24 - 1) * 2 ^ (104 : Int)
#guard overflowThreshold binary16 = 65520
#guard overflowThreshold binary32 = 2 ^ (128 : Int) - 2 ^ (103 : Int)
-- Just below the threshold: 65519 rounds to the largest finite value, `2047 · 2^5`.
#guard (roundAcc binary16 .rne .positive 65519 0 .exact (fun _ => true)).1 ==
  .finite .positive 2047 5 (by decide)

/-- `roundAcc`, binary16: `2^-25`, half the least subnormal magnitude, rounds to the even zero;
the bound of `roundAcc_rne_zero` is attained. -/
example := roundAcc_rne_zero (fmt := binary16) (s := .positive) (m := 1) (e := -25)
  (acc := .exact) (tiny := fun _ => true) (v := 2 ^ (-25 : Int)) (s' := .positive)
  (by simp only [Describes]; decide +kernel) (Or.inl rfl) rfl

/-- `roundAcc`, binary16: `65520`, halfway between the largest finite value and `2^16`, rounds
to the even `2^16` and overflows; it is `overflowThreshold binary16`, so the bound of
`roundAcc_rne_overflow` is attained. -/
example := roundAcc_rne_overflow (fmt := binary16) (s := .positive) (m := 65520) (e := 0)
  (acc := .exact) (tiny := fun _ => true) (v := 65520) (s' := .positive)
  (by simp only [Describes]; decide +kernel) (by decide +kernel) rfl

/-- `div`, binary32: the least subnormal value by three is a zero. -/
example := div_rne_zero (cfg := {}) (fmt := binary32) (x := 0x00000001#32) (y := 0x40400000#32)
  (s₁ := .positive) (m₁ := 1) (e₁ := -149) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 12582912) (e₂ := -22) (h₂ := by decide) (s := .positive) rfl rfl rfl

/-- `div`, binary16: the least subnormal value by two, `2^-25`, is the even zero. -/
example := div_rne_zero (cfg := {}) (fmt := binary16) (x := 0x0001#16) (y := 0x4000#16)
  (s₁ := .positive) (m₁ := 1) (e₁ := -24) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 1024) (e₂ := -9) (h₂ := by decide) (s := .positive) rfl rfl rfl

/-- `div`, binary16: the largest finite value by the value just below one overflows. -/
example := div_rne_overflow (cfg := {}) (fmt := binary16) (x := 0x7BFF#16) (y := 0x3BFF#16)
  (s₁ := .positive) (m₁ := 2047) (e₁ := 5) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 2047) (e₂ := -11) (h₂ := by decide) (s := .positive) rfl rfl rfl

/-- `div`, binary32: 1/3 is finite. -/
example := div_rne_finite (cfg := {}) (fmt := binary32) (x := 0x3F800000#32) (y := 0x40400000#32)
  (s₁ := .positive) (m₁ := 8388608) (e₁ := -23) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 12582912) (e₂ := -22) (h₂ := by decide)
  rfl rfl (by decide +kernel) (by decide +kernel)

/-- `div`, binary16: the least subnormal value by the value just below two, just above `2^-25`,
is finite. -/
example := div_rne_finite (cfg := {}) (fmt := binary16) (x := 0x0001#16) (y := 0x3FFF#16)
  (s₁ := .positive) (m₁ := 1) (e₁ := -24) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 2047) (e₂ := -10) (h₂ := by decide)
  rfl rfl (by decide +kernel) (by decide +kernel)

/-- `div`, binary16: the largest finite value by the value just above one, negated, is finite
and negative. -/
example := div_rne_finite (cfg := {}) (fmt := binary16) (x := 0x7BFF#16) (y := 0xBC01#16)
  (s₁ := .positive) (m₁ := 2047) (e₁ := 5) (h₁ := by decide)
  (s₂ := .negative) (m₂ := 1025) (e₂ := -10) (h₂ := by decide)
  rfl rfl (by decide +kernel) (by decide +kernel)

/-- `div`, binary16: the largest finite value by one, `65504`, is finite: the quotient is the
largest finite magnitude, below the overflow threshold. -/
example := div_rne_finite (cfg := {}) (fmt := binary16) (x := 0x7BFF#16) (y := 0x3C00#16)
  (s₁ := .positive) (m₁ := 2047) (e₁ := 5) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 1024) (e₂ := -10) (h₂ := by decide)
  rfl rfl (by decide +kernel) (by decide +kernel)

/-- `div`, binary32: the largest finite value by one is finite: the quotient is the largest
finite magnitude, below the overflow threshold. -/
example := div_rne_finite (cfg := {}) (fmt := binary32) (x := 0x7F7FFFFF#32) (y := 0x3F800000#32)
  (s₁ := .positive) (m₁ := 16777215) (e₁ := 104) (h₁ := by decide)
  (s₂ := .positive) (m₂ := 8388608) (e₂ := -23) (h₂ := by decide)
  rfl rfl (by decide +kernel) (by decide +kernel)

#guard (div {} binary16 .rne 0x0001#16 0x3FFF#16).val == .finite .positive 1 (-24) (by decide)
#guard (div {} binary16 .rne 0x7BFF#16 0xBC01#16).val == .finite .negative 2045 5 (by decide)

end FVM.Tests.IEEEFloat.Error
