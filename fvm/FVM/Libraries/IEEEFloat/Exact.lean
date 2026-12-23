import FVM.Libraries.IEEEFloat.Decoded

/-!
# Rounding a value of the format

Provisional: the module entered without a language that uses it.

At `rne`, rounding a value that the format represents gives it back. Such a value, written as
decoding writes a finite value, `m · 2^e` in decoded form (`Decoded`), is the result of rounding
every cut that describes it and only drops bits (`roundAcc_rne_exact`): the cut's target exponent
is `e`, the value's last place (`targetExponent_decoded`), where the cut drops nothing
(`Describes.exact_of_multiple`), so that nothing rounds up and nothing overflows
(`overflows_decoded`). Hence:

* rounding or normalizing an exact value equal to it gives it, of the sign rounding is given
  (`round_rne_exact`, `normalize_rne_exact`);
* the quotient of finite operands whose exact quotient the format represents is that quotient
  (`div_rne_exact`), and the square root of a positive finite operand that is the square of a
  value of the format is that value (`sqrt_rne_exact`), through its cut on squares
  (`DescribesSq.describes`).

The bounds of `FVM.Libraries.IEEEFloat.Error` do not give this: a power of two and the value of
the format just below it lie half a unit of the power's last place apart, as far apart as the
bound at the power allows.

**Credits.** A value of the format is its own nearest value, so rounding to nearest returns it
(IEEE 754-2019 §4.3.1); the cuts are Lean core's (docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model
open Float.Model.UnpackedFloat (Sign Accuracy ExtendedMantissa shiftToTargetExponent
  decreaseExponent)

/-- **A value in decoded form is at its own last place**: its target exponent, the format's
exponent of its last place, is its exponent. -/
theorem targetExponent_decoded {fmt : Format} {m : Nat} {e : Int} (hm : 0 < m)
    (hd : Decoded fmt m e) : fmt.targetExponent (totalExponent m e) = e := by
  obtain ⟨hlt, hlo, -, hn⟩ := hd
  have hl := (Nat.log2_lt (by omega)).2 hlt
  have hT : totalExponent m e = (Nat.log2 m : Int) + 1 + e := rfl
  have htE : fmt.targetExponent (totalExponent m e) =
      max (totalExponent m e - fmt.mantissaBits) fmt.minExponent := rfl
  rw [htE, hT]
  rcases hn with hn | hn
  · have := (Nat.le_log2 (by omega)).2 hn
    omega
  · omega

/-- **A value in decoded form does not overflow**: its exponent is at most that of the largest
finite value. -/
theorem overflows_decoded {fmt : Format} {m : Nat} {e : Int} (hd : Decoded fmt m e) :
    overflows fmt e = false := by
  have he := fmt.he
  have hB : 2 ≤ 2 ^ (fmt.exponentBits - 1) :=
    Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ fmt.exponentBits - 1)
  have h2B : 2 ^ fmt.exponentBits = 2 * 2 ^ (fmt.exponentBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hbias : fmt.exponentBias + 1 = 2 ^ (fmt.exponentBits - 1) := by
    simp only [Format.exponentBias]; omega
  have := hd.2.2.1
  simp only [overflows, decide_eq_false_iff_not]
  omega

/-- **Rounding a value of the format returns it.** At `rne`, a cut that describes a value
`m_v · 2^e_v` in decoded form and only drops bits rounds to that value, of the cut's sign: the
first shift lands at the target exponent `e_v`, where the cut of a multiple of `2^e_v` is exact,
so nothing rounds up, the second shift drops nothing, and the value does not overflow. -/
theorem roundAcc_rne_exact {fmt : Format} {s : Sign} {m : Nat} {e : Int} {acc : Accuracy}
    {tiny : Unit → Bool} {mv : Nat} {ev : Int} {hmv : 0 < mv} (hd : Decoded fmt mv ev)
    (hv : Describes ((mv : Rat) * 2 ^ ev) m e acc)
    (hcut : e ≤ fmt.targetExponent (totalExponent m e)) :
    (roundAcc fmt .rne s m e acc tiny).1 = .finite s mv ev hmv := by
  have hm := hv.significand_pos hmv hd.2.1 hcut
  have hT := targetExponent_decoded hmv hd
  have hTm : fmt.targetExponent (totalExponent m e) = ev := by
    rw [totalExponent_eq_of_describes hv hm hmv, hT]
  unfold roundAcc
  generalize h1 : shiftToTargetExponent fmt m e acc = X1
  obtain ⟨em₁, e₁⟩ := X1
  simp only
  generalize h2 : shiftToTargetExponent fmt
    (em₁.mantissa + if roundsUp .rne s em₁.mantissa em₁.accuracy then 1 else 0) e₁ .exact = X2
  obtain ⟨em₂, e₂⟩ := X2
  simp only
  simp only [shiftToTargetExponent, UnpackedFloat.shiftToExponent, Prod.mk.injEq] at h1
  obtain ⟨h1m, h1e⟩ := h1
  have hd₁ : Describes ((mv : Rat) * 2 ^ ev) em₁.mantissa e₁ em₁.accuracy := by
    rw [← h1m, ← h1e]; exact hv.ofMantissaAndAccuracy _
  rw [hTm] at h1e
  have he₁ : e₁ = ev := by omega
  subst he₁
  obtain ⟨hacc₁, hm₁⟩ := hd₁.exact_of_multiple
  simp only [hacc₁, hm₁, roundsUp, Bool.false_eq_true, ite_false, Nat.add_zero] at h2
  simp only [shiftToTargetExponent, UnpackedFloat.shiftToExponent, Prod.mk.injEq] at h2
  obtain ⟨h2m, h2e⟩ := h2
  rw [hT] at h2m h2e
  have hm₂ : em₂.mantissa = mv := by
    rw [← h2m, mantissa_shiftRight]
    simp [ExtendedMantissa.ofMantissaAndAccuracy]
  have he₂ : e₂ = e₁ := by omega
  subst he₂
  split
  · omega
  split
  · rename_i hov
    rw [overflows_decoded hd] at hov
    exact absurd hov Bool.false_ne_true
  simp only [hm₂]

/-- **Rounding an exact value of the format returns it.** At `rne`, rounding `m · 2^e` equal to a
value `m_v · 2^e_v` in decoded form gives `m_v · 2^e_v`, of the sign rounding is given. -/
theorem round_rne_exact {cfg : Config} {fmt : Format} {s : Sign} {m mv : Nat} {e ev : Int}
    {hmv : 0 < mv} (hd : Decoded fmt mv ev) (hv : (m : Rat) * 2 ^ e = (mv : Rat) * 2 ^ ev) :
    (round cfg fmt .rne s m e).1 = .finite s mv ev hmv := by
  have hpos : (0 : Rat) < (mv : Rat) * 2 ^ ev :=
    Rat.mul_pos (by exact_mod_cast hmv) (Rat.zpow_pos (by decide))
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rw [← hv] at hpos
      simp at hpos
    · exact h0
  have hT := totalExponent_eq_of_describes (acc := .exact) (show _ = _ from hv.symm) hm hmv
  unfold round
  generalize hD : decreaseExponent m e (fmt.targetExponent (totalExponent m e)) = D
  obtain ⟨m₀, e₀⟩ := D
  simp only [decreaseExponent, Prod.mk.injEq] at hD
  obtain ⟨h1, h2⟩ := hD
  generalize hk : (e - fmt.targetExponent (totalExponent m e)).toNat = k at h1 h2
  subst h1 h2
  have hd₀ : Describes ((mv : Rat) * 2 ^ ev) (m <<< k) (e - k) .exact := by
    show (mv : Rat) * 2 ^ ev = ((m <<< k : Nat) : Rat) * 2 ^ (e - k)
    have : (2 : Rat) ^ e = 2 ^ (e - k) * 2 ^ k := by
      rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]; congr 1; omega
    rw [← hv, Nat.shiftLeft_eq, Rat.natCast_mul, Rat.natCast_pow, this]
    grind
  have hm₀ : 0 < m <<< k := by rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hm (Nat.two_pow_pos k)
  refine roundAcc_rne_exact hd hd₀ ?_
  rw [totalExponent_eq_of_describes hd₀ hm₀ hmv, ← hT]
  omega

/-- **Normalizing an exact value of the format returns it.** At `rne`, normalizing `mant · 2^e`
whose magnitude `|mant| · 2^e` is a value `m_v · 2^e_v` in decoded form gives `m_v · 2^e_v`, of
`mant`'s sign. -/
theorem normalize_rne_exact {cfg : Config} {fmt : Format} {mant e : Int} {zs : Sign} {mv : Nat}
    {ev : Int} {hmv : 0 < mv} (hd : Decoded fmt mv ev)
    (hv : (mant.natAbs : Rat) * 2 ^ e = (mv : Rat) * 2 ^ ev) :
    (normalize cfg fmt .rne mant e zs).1 =
      .finite (if mant < 0 then .negative else .positive) mv ev hmv := by
  unfold normalize
  split
  · rename_i h
    have hlt := Int.compare_eq_lt.1 h
    have : (-mant).toNat = mant.natAbs := by omega
    rw [this]
    simp only [hlt, ↓reduceIte]
    exact round_rne_exact hd hv
  · rename_i h
    have h0 := Int.compare_eq_eq.1 h
    have hpos : (0 : Rat) < (mv : Rat) * 2 ^ ev :=
      Rat.mul_pos (by exact_mod_cast hmv) (Rat.zpow_pos (by decide))
    rw [← hv, h0] at hpos
    simp at hpos
  · rename_i h
    have hgt := Int.compare_eq_gt.1 h
    have : mant.toNat = mant.natAbs := by omega
    have hn : ¬ mant < 0 := by omega
    rw [this]
    simp only [hn, ↓reduceIte]
    exact round_rne_exact hd hv

/-- **Division, exact quotient.** At `rne`, the division of finite non-zero operands whose exact
quotient is a value `m_v · 2^e_v` in decoded form gives that value, of the quotient's sign. -/
theorem div_rne_exact {cfg : Config} {fmt : Format} {x y : Bits fmt} {s₁ s₂ : Sign}
    {m₁ m₂ mv : Nat} {e₁ e₂ ev : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂} {hmv : 0 < mv}
    (hx : unpack fmt x = .finite s₁ m₁ e₁ h₁) (hy : unpack fmt y = .finite s₂ m₂ e₂ h₂)
    (hd : Decoded fmt mv ev)
    (hv : (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂) = (mv : Rat) * 2 ^ ev) :
    (div cfg fmt .rne x y).val = .finite (s₁ / s₂) mv ev hmv := by
  obtain ⟨q, t, acc, tiny, hq, hc, hval⟩ := div_rne_val (cfg := cfg) hx hy
  rw [hval]
  rw [hv] at hq
  exact roundAcc_rne_exact hd hq hc

/-- **Square root, exact root.** At `rne`, the square root of a positive finite operand that is
the square of a value `m_v · 2^e_v` in decoded form gives that value, positive. -/
theorem sqrt_rne_exact {cfg : Config} {fmt : Format} {x : Bits fmt} {m₁ mv : Nat}
    {e₁ ev : Int} {h₁ : 0 < m₁} {hmv : 0 < mv} (hx : unpack fmt x = .finite .positive m₁ e₁ h₁)
    (hd : Decoded fmt mv ev) (hv : (m₁ : Rat) * 2 ^ e₁ = ((mv : Rat) * 2 ^ ev) ^ 2) :
    (sqrt cfg fmt .rne x).val = .finite .positive mv ev hmv := by
  obtain ⟨q, t, acc, tiny, hq, hc, hval⟩ := sqrt_rne_val (cfg := cfg) hx
  rw [hval]
  rw [hv] at hq
  have h0 : (0 : Rat) ≤ (mv : Rat) * 2 ^ ev :=
    Rat.mul_nonneg (by exact_mod_cast Nat.zero_le mv) (Rat.le_of_lt (Rat.zpow_pos (by decide)))
  exact roundAcc_rne_exact hd (hq.describes h0) hc

end FVM.IEEEFloat
