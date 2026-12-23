import FVM.Libraries.IEEEFloat.Exact

/-!
# Tests of `FVM.Libraries.IEEEFloat.Exact`

Rounding a value of the format returns it, at `rne`, on `binary32`: the value 3 rounded and
normalized from cuts that are not in decoded form, of either sign; one, a power of two, which
the error bound alone does not settle; the least subnormal value; the exact quotient 3/2 and the
exact square root of 4. Every hypothesis is decided on the numbers or the encodings.
-/

namespace FVM.Tests.IEEEFloat.Exact

open FVM.IEEEFloat Float.Model

/-- `round`, binary32: 3, given as `3 · 2^0`, is `12582912 · 2^-22`. -/
example : (IEEEFloat.round {} binary32 .rne .negative 3 0).1 =
    .finite .negative 12582912 (-22) (by decide) :=
  round_rne_exact (by decide) (by decide +kernel)

/-- `round`, binary32: one, given as `2^30 · 2^-30`, is `2^23 · 2^-23`. -/
example : (IEEEFloat.round {} binary32 .rne .positive (2 ^ 30) (-30)).1 =
    .finite .positive 8388608 (-23) (by decide) :=
  round_rne_exact (by decide) (by decide +kernel)

/-- `round`, binary32: the least subnormal value, given as `4 · 2^-151`. -/
example : (IEEEFloat.round {} binary32 .rne .positive 4 (-151)).1 =
    .finite .positive 1 (-149) (by decide) :=
  round_rne_exact (by decide) (by decide +kernel)

/-- `roundAcc`, binary32: an exact cut of 3 at its own last place. -/
example : (roundAcc binary32 .rne .positive 12582912 (-22) .exact (fun _ => false)).1 =
    .finite .positive 12582912 (-22) (by decide) :=
  roundAcc_rne_exact (by decide) rfl (by decide)

/-- `normalize`, binary32: `-6 · 2^-1` is -3, of the negative sign. -/
example : (normalize {} binary32 .rne (-6) (-1) .positive).1 =
    .finite .negative 12582912 (-22) (by decide) :=
  normalize_rne_exact (by decide) (by decide +kernel)

/-- `div`, binary32: 3 / 2 is exactly 1.5. -/
example : (div {} binary32 .rne 0x40400000#32 0x40000000#32).val =
    .finite .positive 12582912 (-23) (by decide) :=
  div_rne_exact (s₁ := .positive) (m₁ := 12582912) (e₁ := -22) (h₁ := by decide)
    (s₂ := .positive) (m₂ := 8388608) (e₂ := -22) (h₂ := by decide) rfl rfl (by decide)
    (by decide +kernel)

/-- `sqrt`, binary32: the square root of 4 is exactly 2. -/
example : (sqrt {} binary32 .rne 0x40800000#32).val =
    .finite .positive 8388608 (-22) (by decide) :=
  sqrt_rne_exact (m₁ := 8388608) (e₁ := -21) (h₁ := by decide) rfl (by decide)
    (by decide +kernel)

end FVM.Tests.IEEEFloat.Exact
