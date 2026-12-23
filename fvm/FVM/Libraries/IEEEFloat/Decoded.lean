import FVM.Libraries.IEEEFloat.Error

/-!
# Rounded values and their encodings

The bounds of `FVM.IEEEFloat.Error` are stated on an operation's value, `Out.val`; a language reads
its result as an encoding (`Out.toBits`, `pack`) and the encoding's value through `unpack` or
`toRat?`. This module joins the two: a finite value that rounding leaves (`Decoded`) is one
`pack` encodes faithfully, so decoding its encoding gives it back, and the bounds hold for the
encoding read as a rational.

* `Decoded fmt m e`: `m · 2^e` written as decoding writes a finite value, a normal
  significand `2^(p − 1) ≤ m < 2^p` or a subnormal one at the least exponent, the exponent within
  the format's range. `unpack` gives only such values (`unpack_decoded`), and `pack` then
  `unpack` keeps them (`unpack_pack_finite`), as it keeps the zeros and the infinities.
* A finite result of `roundAcc` whose cut only drops bits is in decoded form, in every mode
  (`roundAcc_decoded`), and so are the finite results of `round`, `normalize`, `div` and `sqrt`.
* On encodings: the rational value of the encoding of a finite quotient or square root is its
  value (`div_toRat?`, `sqrt_toRat?`), whatever the NaN encoding; and a finite operand is at least
  the least subnormal magnitude, so the normal-range hypothesis of `sqrt_rne_normal` holds for
  every finite operand when the root of that magnitude is normal (`sqrt_rne_normal_of_finite`).
* A finite operand is at most the largest finite magnitude (`le_maxMagnitude`), so the square
  root of a positive finite operand is finite and positive in every format (`sqrt_rne_finite`).

**Credits.** The encoding and decoding are Lean core's (`UnpackedFloat.pack`, `unpack`); the
encodings of finite values are IEEE 754-2019's (§3.4) (docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model
open Float.Model.UnpackedFloat (Sign Accuracy ExtendedMantissa shiftToTargetExponent
  decreaseExponent packComponents unpackSign unpackExponent unpackMantissa divCore sqrtCore)

/-- `m · 2^e` is written as decoding writes a finite value of `fmt`: a significand below `2^p`
(`p = fmt.mantissaBits`), normal, at least `2^(p − 1)`, or at the least exponent `minExponent`,
and the exponent at most that of the largest finite value, `exponentBias − (p − 1)`. A property
of the pair `(m, e)`, not of an encoding. -/
def Decoded (fmt : Format) (m : Nat) (e : Int) : Prop :=
  m < 2 ^ fmt.mantissaBits ∧ fmt.minExponent ≤ e ∧
    e ≤ (fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit ∧
    (2 ^ (fmt.mantissaBits - 1) ≤ m ∨ e = fmt.minExponent)

/-- Whether a value is in decoded form is decided on its numbers. -/
instance (fmt : Format) (m : Nat) (e : Int) : Decidable (Decoded fmt m e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-! ## The format's constants -/

/-- The constants of `fmt` in terms of `B = 2^(exponentBits − 1)`, for `omega`. -/
private theorem consts (fmt : Format) :
    2 ≤ 2 ^ (fmt.exponentBits - 1) ∧
      2 ^ fmt.exponentBits = 2 * 2 ^ (fmt.exponentBits - 1) ∧
      fmt.exponentBias + 1 = 2 ^ (fmt.exponentBits - 1) ∧
      fmt.minExponent = 2 - ((2 ^ (fmt.exponentBits - 1) : Nat) : Int) -
        (fmt.mantissaBitsWithoutImplicit : Int) ∧
      fmt.mantissaBits = fmt.mantissaBitsWithoutImplicit + 1 ∧
      2 ^ fmt.mantissaBits = 2 * 2 ^ fmt.mantissaBitsWithoutImplicit := by
  have he := fmt.he
  have hB : 2 ≤ 2 ^ (fmt.exponentBits - 1) :=
    Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ fmt.exponentBits - 1)
  have hp : fmt.mantissaBits = fmt.mantissaBitsWithoutImplicit + 1 := by
    simp only [Format.mantissaBits]; omega
  refine ⟨hB, ?_, ?_, ?_, hp, ?_⟩
  · have : fmt.exponentBits = (fmt.exponentBits - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ]; omega
  · simp only [Format.exponentBias]; omega
  · simp only [Format.minExponent, Format.mantissaBits]; push_cast; omega
  · rw [hp, Nat.pow_succ]; omega

/-! ## Decoding gives values in decoded form, and keeps them -/

/-- The sign field of `packComponents` is the sign. -/
theorem unpackSign_packComponents {fmt : Format} {s : Sign} {E M} :
    unpackSign (packComponents fmt s E M) = s.toBitVec := by
  ext i hi
  obtain rfl : i = 0 := by omega
  have : ¬ fmt.mantissaBitsWithoutImplicit + fmt.exponentBits < fmt.mantissaBitsWithoutImplicit :=
    by omega
  simp [unpackSign, packComponents, BitVec.getLsbD_append, BitVec.getElem_append, this]

/-- Reading a sign back from its bit gives the sign. -/
theorem sign_ofBitVec_toBitVec (s : Sign) : Sign.ofBitVec s.toBitVec = s := by
  cases s <;> rfl

private theorem ofNat_ne_neg_one {w b : Nat} (h : b + 1 < 2 ^ w) : BitVec.ofNat w b ≠ -1#w := by
  intro h'
  have := congrArg BitVec.toNat h'
  rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at this
  omega

private theorem ofNat_ne_zero {w b : Nat} (h0 : 0 < b) (h : b < 2 ^ w) :
    BitVec.ofNat w b ≠ 0#w := by
  intro h'
  have := congrArg BitVec.toNat h'
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  simp at this; omega

private theorem toNat_one_append {w : Nat} (M : BitVec w) :
    (1#1 ++ M).toNat = 2 ^ w + M.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt M.isLt]
  simp [Nat.shiftLeft_eq]

private theorem unpack_normal {fmt : Format} {s : Sign} {E : BitVec fmt.exponentBits}
    {M : BitVec fmt.mantissaBitsWithoutImplicit} (h1 : E ≠ -1#_) (h0 : E ≠ 0#_) :
    unpack fmt (packComponents fmt s E M) = .finite s (1#1 ++ M).toNat
      ((E.toNat : Int) - (fmt.exponentBias + fmt.mantissaBitsWithoutImplicit)) (by simp) := by
  simp [unpack, UnpackedFloat.unpack, h1, h0, unpackSign_packComponents, sign_ofBitVec_toBitVec]

private theorem unpack_subnormal {fmt : Format} {s : Sign}
    {M : BitVec fmt.mantissaBitsWithoutImplicit} (h0 : M ≠ 0#_) :
    unpack fmt (packComponents fmt s 0#_ M) = .finite s M.toNat
      (-((fmt.exponentBias : Int) + fmt.mantissaBitsWithoutImplicit) + 1)
      (by simpa [BitVec.toNat_pos, BitVec.pos_iff_ne_zero] using h0) := by
  have := fmt.he
  simp [unpack, UnpackedFloat.unpack, h0, show fmt.exponentBits ≠ 0 by omega,
    unpackSign_packComponents, sign_ofBitVec_toBitVec]

/-- **Decoding gives values in decoded form.** A finite value that `unpack` decodes is in decoded
form: in particular its exponent is at least `minExponent` and its significand below `2^p`. -/
theorem unpack_decoded {fmt : Format} {x : Bits fmt} {s : Sign} {m : Nat} {e : Int}
    {hm : 0 < m} (h : unpack fmt x = .finite s m e hm) : Decoded fmt m e := by
  obtain ⟨hB, hE, hbias, hmin, hp, hP⟩ := consts fmt
  have hEl := (unpackExponent (spec := fmt) x).isLt
  have hMl := (unpackMantissa (spec := fmt) x).isLt
  simp only [unpack, UnpackedFloat.unpack] at h
  split at h
  · split at h <;> simp at h
  split at h
  · rename_i hE0
    split at h
    · simp at h
    simp only [UnpackedFloat.finite.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    simp only [hE0, BitVec.toNat_zero]
    refine ⟨by omega, ?_, ?_, Or.inr ?_⟩ <;> omega
  · rename_i hEm hE0
    simp only [UnpackedFloat.finite.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have h1 : (unpackExponent (spec := fmt) x).toNat ≠ 0 := fun h' =>
      hE0 (BitVec.eq_of_toNat_eq (by simp [h']))
    have h2 : (unpackExponent (spec := fmt) x).toNat ≠ 2 ^ fmt.exponentBits - 1 := fun h' =>
      hEm (BitVec.eq_of_toNat_eq (by simp [h', BitVec.neg_one_eq_allOnes]))
    rw [toNat_one_append]
    refine ⟨by omega, ?_, ?_, Or.inl ?_⟩
    · rw [hmin]; omega
    · omega
    · rw [hp]; simp

/-- **Encoding then decoding keeps a finite value in decoded form.** -/
theorem unpack_pack_finite {fmt : Format} {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (hc : Decoded fmt m e) : unpack fmt (pack fmt (.finite s m e hm)) = .finite s m e hm := by
  obtain ⟨hB, hE, hbias, hmin, hp, hP⟩ := consts fmt
  obtain ⟨hlt, hlo, hhi, hn⟩ := hc
  rw [hp, Nat.add_sub_cancel] at hn
  rw [hP] at hlt
  simp only [pack, UnpackedFloat.pack]
  generalize hb : (e + fmt.exponentBias + fmt.mantissaBitsWithoutImplicit).toNat = b
  have hb' : (b : Int) = e + fmt.exponentBias + fmt.mantissaBitsWithoutImplicit := by omega
  split
  · omega
  by_cases hnorm : 2 ^ fmt.mantissaBitsWithoutImplicit ≤ m
  · have hl : m.log2 + 1 = fmt.mantissaBits := by
      have h1 := (Nat.le_log2 (by omega)).2 hnorm
      have h2 := (Nat.log2_lt (by omega)).2 (show m < 2 ^ (fmt.mantissaBitsWithoutImplicit + 1)
        by rw [Nat.pow_succ]; omega)
      omega
    split
    · rw [unpack_normal (ofNat_ne_neg_one (by omega)) (ofNat_ne_zero (by omega) (by omega))]
      simp only [UnpackedFloat.finite.injEq, true_and]
      rw [toNat_one_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : b < _)]
      constructor
      · rw [Nat.mod_eq_sub_mod hnorm, Nat.mod_eq_of_lt (by omega)]; omega
      · omega
    · contradiction
  · have hl : m.log2 + 1 ≠ fmt.mantissaBits := by
      have := (Nat.log2_lt (by omega)).2 (show m < 2 ^ fmt.mantissaBitsWithoutImplicit by omega)
      omega
    have he : e = fmt.minExponent := hn.resolve_left hnorm
    split
    · contradiction
    · rw [unpack_subnormal (ofNat_ne_zero hm (by omega))]
      simp only [UnpackedFloat.finite.injEq, true_and, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show m < 2 ^ fmt.mantissaBitsWithoutImplicit by omega)]
      constructor
      · rfl
      · omega

/-- Encoding then decoding keeps a zero. -/
theorem unpack_pack_zero {fmt : Format} {s : Sign} : unpack fmt (pack fmt (.zero s)) = .zero s := by
  have := fmt.he
  simp [unpack, pack, UnpackedFloat.pack, UnpackedFloat.packedZero, UnpackedFloat.unpack,
    show fmt.exponentBits ≠ 0 by omega, unpackSign_packComponents, sign_ofBitVec_toBitVec]

/-- Encoding then decoding keeps an infinity. -/
theorem unpack_pack_infinity {fmt : Format} {s : Sign} :
    unpack fmt (pack fmt (.infinity s)) = .infinity s := by
  simp [unpack, pack, UnpackedFloat.pack, UnpackedFloat.packedInfinity, UnpackedFloat.unpack,
    unpackSign_packComponents, sign_ofBitVec_toBitVec]

/-! ## Rounding gives values in decoded form -/

private theorem mantissa_ofMantissaAndAccuracy' (m : Nat) (acc : Accuracy) :
    (ExtendedMantissa.ofMantissaAndAccuracy m acc).mantissa = m := by
  rcases acc with _ | (_ | _ | _) <;> rfl

/-- A significand below `2^p` at an exponent of the format's range, normal or at the least
exponent, that does not overflow is in decoded form. -/
private theorem decoded_of {fmt : Format} {m : Nat} {e : Int} (hm : m < 2 ^ fmt.mantissaBits)
    (hlo : fmt.minExponent ≤ e) (hn : 2 ^ (fmt.mantissaBits - 1) ≤ m ∨ e = fmt.minExponent)
    (ho : overflows fmt e = false) : Decoded fmt m e := by
  obtain ⟨hB, hE, hbias, hmin, hp, hP⟩ := consts fmt
  refine ⟨hm, hlo, ?_, hn⟩
  simp only [overflows, decide_eq_false_iff_not] at ho
  omega

/-- The largest finite value is in decoded form. -/
theorem decoded_maxFinite {fmt : Format} {s s' : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (h : maxFinite fmt s = .finite s' m e hm) : Decoded fmt m e := by
  obtain ⟨hB, hE, hbias, hmin, hp, hP⟩ := consts fmt
  simp only [maxFinite, UnpackedFloat.finite.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  have : 2 ^ (fmt.mantissaBits - 1) = 2 ^ fmt.mantissaBitsWithoutImplicit := by rw [hp]; rfl
  refine ⟨by omega, ?_, by omega, Or.inl (by omega)⟩
  rw [hmin]; omega

/-- **Rounding gives values in decoded form**, in every mode. A finite result of `roundAcc` is in
decoded form, provided the cut only drops bits (`e` at most the target exponent). -/
theorem roundAcc_decoded {fmt : Format} {rm : RoundingMode} {s : Sign} {m : Nat} {e : Int}
    {acc : Accuracy} {tiny : Unit → Bool} {s' : Sign} {m' : Nat} {e' : Int} {hm' : 0 < m'}
    {fl : Flags} (hcut : e ≤ fmt.targetExponent (totalExponent m e))
    (hr : roundAcc fmt rm s m e acc tiny = (.finite s' m' e' hm', fl)) : Decoded fmt m' e' := by
  obtain ⟨hB, hE, hbias, hmin, hp, hP⟩ := consts fmt
  unfold roundAcc at hr
  generalize h1 : shiftToTargetExponent fmt m e acc = X1 at hr
  obtain ⟨em₁, e₁⟩ := X1
  simp only at hr
  generalize hm₁ : (em₁.mantissa + if roundsUp rm s em₁.mantissa em₁.accuracy then 1 else 0)
    = m₁ at hr
  have hm₁le : em₁.mantissa ≤ m₁ ∧ m₁ ≤ em₁.mantissa + 1 := by
    rw [← hm₁]; split <;> omega
  generalize h2 : shiftToTargetExponent fmt m₁ e₁ .exact = X2 at hr
  obtain ⟨em₂, e₂⟩ := X2
  simp only at hr
  split at hr
  · simp at hr
  rename_i hz
  split at hr
  · simp only [Prod.mk.injEq] at hr
    cases rm <;> cases s <;> simp [overflowValue] at hr <;> exact decoded_maxFinite hr.1
  rename_i hov
  simp only [Prod.mk.injEq, UnpackedFloat.finite.injEq] at hr
  obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := hr
  have hov' : overflows fmt e₂ = false := by simpa using hov
  simp only [shiftToTargetExponent, UnpackedFloat.shiftToExponent, Prod.mk.injEq] at h1 h2
  obtain ⟨h1m, h1e⟩ := h1
  obtain ⟨h2m, h2e⟩ := h2
  have hT : ∀ n x, totalExponent n x = (Nat.log2 n : Int) + 1 + x := fun _ _ => rfl
  have htE : ∀ x, fmt.targetExponent x = max (x - fmt.mantissaBits) fmt.minExponent :=
    fun _ => rfl
  generalize ht : fmt.targetExponent (totalExponent m e) = t at hcut h1m h1e
  have he₁ : e₁ = t := by omega
  have hq₁ : em₁.mantissa = m / 2 ^ (t - e).toNat := by
    rw [← h1m, mantissa_shiftRight, mantissa_ofMantissaAndAccuracy']
  have hq₂ :
      em₂.mantissa = m₁ / 2 ^ (fmt.targetExponent (totalExponent m₁ e₁) - e₁).toNat := by
    rw [← h2m, mantissa_shiftRight, mantissa_ofMantissaAndAccuracy']
  have hmin₁ : fmt.minExponent ≤ e₁ := by rw [he₁, ← ht, htE]; omega
  rw [hT, htE] at ht
  -- The first cut is below `2^p`, and normal unless at the least exponent.
  have hlt : em₁.mantissa < 2 ^ fmt.mantissaBits := by
    rw [hq₁, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    refine Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) ?_)
    omega
  have hnorm₁ : 2 ^ (fmt.mantissaBits - 1) ≤ em₁.mantissa ∨ e₁ = fmt.minExponent := by
    by_cases hmn : e₁ = fmt.minExponent
    · exact Or.inr hmn
    · left
      have hm0 : m ≠ 0 := by
        rintro rfl; rw [Nat.log2_zero] at ht; have := fmt.hm; omega
      rw [hq₁, Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add]
      refine Nat.le_trans (Nat.pow_le_pow_right (by decide) ?_) (Nat.log2_self_le hm0)
      omega
  rcases Nat.lt_or_ge m₁ (2 ^ fmt.mantissaBits) with h | h
  · -- No carry: the second cut drops nothing.
    have hk : (fmt.targetExponent (totalExponent m₁ e₁) - e₁).toNat = 0 := by
      rw [hT, htE]
      rcases Nat.eq_zero_or_pos m₁ with h0 | h0
      · rw [h0, Nat.log2_zero]; omega
      · have := (Nat.log2_lt (by omega)).2 h; omega
    rw [hk] at hq₂ h2e
    simp only [Nat.pow_zero, Nat.div_one] at hq₂
    rw [hq₂]
    refine decoded_of h (by omega) ?_ hov'
    rcases hnorm₁ with h' | h'
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · -- A carry into `2^p`: the second cut drops one zero bit.
    have hc : m₁ = 2 ^ fmt.mantissaBits := by omega
    have hk : (fmt.targetExponent (totalExponent m₁ e₁) - e₁).toNat = 1 := by
      rw [hT, htE, hc, Nat.log2_two_pow]; omega
    rw [hk] at hq₂ h2e
    rw [hq₂, hc, hp, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    refine decoded_of (by rw [hp, Nat.pow_succ]; omega) (by omega) (Or.inl ?_) hov'
    rw [hp]; simp

private theorem log2_shiftLeft {m : Nat} (hm : 0 < m) (k : Nat) :
    (m <<< k).log2 = m.log2 + k := by
  rw [Nat.shiftLeft_eq]
  have h1 : 2 ^ (m.log2 + k) ≤ m * 2 ^ k := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))
  have h2 : m * 2 ^ k < 2 ^ (m.log2 + k + 1) := by
    rw [show m.log2 + k + 1 = (m.log2 + 1) + k by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
  have hne : m * 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hm (Nat.two_pow_pos _))
  have := (Nat.le_log2 hne).2 h1
  have := (Nat.log2_lt hne).2 h2
  omega

/-- A finite result of `round` of a non-zero significand is in decoded form, in every mode. -/
theorem round_decoded {cfg : Config} {fmt : Format} {rm : RoundingMode} {s s' : Sign}
    {m m' : Nat} {e e' : Int} {hm' : 0 < m'} {fl : Flags} (hm : 0 < m)
    (hr : round cfg fmt rm s m e = (.finite s' m' e' hm', fl)) : Decoded fmt m' e' := by
  unfold round at hr
  generalize hD : decreaseExponent m e (fmt.targetExponent (totalExponent m e)) = D at hr
  obtain ⟨m₀, e₀⟩ := D
  simp only at hr
  refine roundAcc_decoded ?_ hr
  simp only [decreaseExponent, Prod.mk.injEq] at hD
  obtain ⟨h1, h2⟩ := hD
  have hT : ∀ n x, totalExponent n x = (Nat.log2 n : Int) + 1 + x := fun _ _ => rfl
  have htE : ∀ x, fmt.targetExponent x = max (x - fmt.mantissaBits) fmt.minExponent :=
    fun _ => rfl
  rw [← h1, ← h2, hT, hT, log2_shiftLeft hm, htE, htE]
  omega

/-- A finite result of `normalize` is in decoded form, in every mode. -/
theorem normalize_decoded {cfg : Config} {fmt : Format} {rm : RoundingMode} {mant e e' : Int}
    {zs s' : Sign} {m' : Nat} {hm' : 0 < m'} {fl : Flags}
    (hr : normalize cfg fmt rm mant e zs = (.finite s' m' e' hm', fl)) : Decoded fmt m' e' := by
  unfold normalize at hr
  split at hr
  · exact round_decoded (by have := Int.compare_eq_lt.1 ‹_›; omega) hr
  · simp at hr
  · exact round_decoded (by have := Int.compare_eq_gt.1 ‹_›; omega) hr

/-- A finite quotient is a quotient of finite operands, and in decoded form, in every mode. -/
theorem div_decoded {cfg : Config} {fmt : Format} {rm : RoundingMode} {x y : Bits fmt}
    {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (hr : (div cfg fmt rm x y).val = .finite s m e hm) : Decoded fmt m e := by
  simp only [div, Out.ofOp] at hr
  generalize unpack fmt x = a at hr
  generalize unpack fmt y = b at hr
  cases a <;> cases b <;> simp [divU] at hr
  rename_i s₁ m₁ e₁ h₁ s₂ m₂ e₂ h₂
  generalize hD : divCore fmt m₁ e₁ m₂ e₂ = D at hr
  obtain ⟨q, t, acc⟩ := D
  exact roundAcc_decoded (divCore_spec h₁ h₂ hD).2 (Prod.ext hr rfl)

/-- A finite square root is the root of a positive finite operand, and in decoded form, in every
mode. -/
theorem sqrt_decoded {cfg : Config} {fmt : Format} {rm : RoundingMode} {x : Bits fmt}
    {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (hr : (sqrt cfg fmt rm x).val = .finite s m e hm) : Decoded fmt m e := by
  simp only [sqrt, Out.ofOp] at hr
  generalize unpack fmt x = a at hr
  rcases a with (_ | _) | _ | _ | ⟨_ | _, m₁, e₁, h₁⟩ <;> simp [sqrtU] at hr
  generalize hS : sqrtCore fmt m₁ e₁ = D at hr
  obtain ⟨q, t, acc⟩ := D
  exact roundAcc_decoded (sqrtCore_spec h₁ hS).2 (Prod.ext hr rfl)

/-! ## On encodings -/

/-- **A finite result read back.** The encoding of a flagged value whose value is a finite
`m · 2^e` in decoded form decodes to that value, whatever the encoding `n` of a NaN result. -/
theorem Out.unpack_toBits {fmt : Format} {o : Out fmt} {s : Sign} {m : Nat} {e : Int}
    {hm : 0 < m} (hr : o.val = .finite s m e hm) (hc : Decoded fmt m e) (n : Bits fmt) :
    unpack fmt (o.toBits n).1 = .finite s m e hm := by
  simp only [Out.toBits, hr]
  exact unpack_pack_finite hc

/-- The rational value of an encoding that decodes to a finite `m · 2^e`. -/
theorem toRat?_of_unpack {fmt : Format} {x : Bits fmt} {s : Sign} {m : Nat} {e : Int}
    {hm : 0 < m} (h : unpack fmt x = .finite s m e hm) :
    toRat? fmt x = some (s == .negative, m * 2 ^ e.toNat, 2 ^ (-e).toNat) := by
  simp only [toRat?, h]

/-- **A finite quotient on encodings.** The encoding of a finite quotient, in any mode, has the
quotient's value as its rational value, whatever the encoding `n` of a NaN result: the bounds of
`div_rne_normal` and `div_rne_subnormal` hold for the encoding read by `toRat?`. -/
theorem div_toRat? {cfg : Config} {fmt : Format} {rm : RoundingMode} {x y : Bits fmt}
    {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (hr : (div cfg fmt rm x y).val = .finite s m e hm) (n : Bits fmt) :
    toRat? fmt ((div cfg fmt rm x y).toBits n).1 =
      some (s == .negative, m * 2 ^ e.toNat, 2 ^ (-e).toNat) :=
  toRat?_of_unpack (Out.unpack_toBits hr (div_decoded hr) n)

/-- **A finite square root on encodings.** The encoding of a finite square root, in any mode,
has the root's value as its rational value, whatever the encoding `n` of a NaN result: the
bounds of `sqrt_rne_normal` hold for the encoding read by `toRat?`. -/
theorem sqrt_toRat? {cfg : Config} {fmt : Format} {rm : RoundingMode} {x : Bits fmt}
    {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (hr : (sqrt cfg fmt rm x).val = .finite s m e hm) (n : Bits fmt) :
    toRat? fmt ((sqrt cfg fmt rm x).toBits n).1 =
      some (s == .negative, m * 2 ^ e.toNat, 2 ^ (-e).toNat) :=
  toRat?_of_unpack (Out.unpack_toBits hr (sqrt_decoded hr) n)

/-! ## Finite operands are at least the least subnormal magnitude -/

private theorem two_zpow_mono {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b := by
  have hb : b = a + ((b - a).toNat : Nat) := by omega
  rw [hb, Rat.zpow_add (by decide), Rat.zpow_natCast]
  have h1 : (1 : Rat) ≤ 2 ^ (b - a).toNat := by exact_mod_cast Nat.one_le_two_pow
  have := Rat.zpow_pos (a := (2 : Rat)) (n := a) (by decide)
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt this)
  grind

/-- A finite value decoded from an encoding is at least the least subnormal magnitude,
`2^minExponent`. -/
theorem two_zpow_minExponent_le {fmt : Format} {x : Bits fmt} {s : Sign} {m : Nat} {e : Int}
    {hm : 0 < m} (h : unpack fmt x = .finite s m e hm) :
    (2 : Rat) ^ fmt.minExponent ≤ (m : Rat) * 2 ^ e := by
  have h1 := two_zpow_mono (unpack_decoded h).2.1
  have h2 : (1 : Rat) ≤ m := by exact_mod_cast hm
  have := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (Rat.zpow_pos (a := (2 : Rat))
    (n := e) (by decide)))
  grind

/-- **Square root, normal range, of any finite operand.** When the root of the least subnormal
magnitude is normal (`2 · (p − 1 + minExponent) ≤ minExponent`, true of the binary interchange
formats and `bfloat16`), the normal-range hypothesis of `sqrt_rne_normal` holds for every
positive finite operand. -/
theorem sqrt_rne_normal_of_finite {cfg : Config} {fmt : Format} {x : Bits fmt} {s : Sign}
    {m₁ m : Nat} {e₁ e : Int} {h₁ : 0 < m₁} {hm : 0 < m}
    (hfmt : 2 * ((fmt.mantissaBits : Int) - 1 + fmt.minExponent) ≤ fmt.minExponent)
    (hx : unpack fmt x = .finite .positive m₁ e₁ h₁)
    (hr : (sqrt cfg fmt .rne x).val = .finite s m e hm) :
    s = .positive ∧
      (1 - 1 / 2 ^ fmt.mantissaBits) ^ 2 * ((m₁ : Rat) * 2 ^ e₁) ≤ ((m : Rat) * 2 ^ e) ^ 2 ∧
      ((m : Rat) * 2 ^ e) ^ 2 ≤
        (1 + 1 / 2 ^ fmt.mantissaBits) ^ 2 * ((m₁ : Rat) * 2 ^ e₁) := by
  refine sqrt_rne_normal hx hr ?_
  rw [← Rat.zpow_add (by decide)]
  exact Rat.le_trans (two_zpow_mono (by omega)) (two_zpow_minExponent_le hx)

/-! ## The square root of a finite operand is finite -/

/-- A finite value decoded from an encoding is at most the largest finite magnitude,
`maxMagnitude fmt`. -/
theorem le_maxMagnitude {fmt : Format} {x : Bits fmt} {s : Sign} {m : Nat} {e : Int}
    {hm : 0 < m} (h : unpack fmt x = .finite s m e hm) :
    (m : Rat) * 2 ^ e ≤ maxMagnitude fmt := by
  obtain ⟨h1, -, h3, -⟩ := unpack_decoded h
  have hE := two_zpow_mono h3
  have hm' : (m : Rat) + 1 ≤ 2 ^ fmt.mantissaBits := by
    have : m + 1 ≤ 2 ^ fmt.mantissaBits := h1
    exact_mod_cast this
  have h0 : (0 : Rat) ≤ m := by exact_mod_cast Nat.zero_le m
  have h5 := Rat.mul_le_mul_of_nonneg_left hE h0
  have h6 := Rat.mul_le_mul_of_nonneg_right (by grind : (m : Rat) ≤ 2 ^ fmt.mantissaBits - 1)
    (Rat.le_of_lt (Rat.zpow_pos (a := (2 : Rat))
      (n := (fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit) (by decide)))
  unfold maxMagnitude
  grind

/-- **Square root, finite result.** At `rne`, the square root of a positive finite operand is
finite and positive, in every format: the operand is at least the least subnormal magnitude, above
the square of its half (`sqrt_rne_zero`), and at most the largest finite magnitude, below the
overflow threshold, which exceeds one and so is below its own square (`sqrt_rne_overflow`). -/
theorem sqrt_rne_finite {cfg : Config} {fmt : Format} {x : Bits fmt} {m₁ : Nat} {e₁ : Int}
    {h₁ : 0 < m₁} (hx : unpack fmt x = .finite .positive m₁ e₁ h₁) :
    ∃ m e hm, (sqrt cfg fmt .rne x).val = .finite .positive m e hm := by
  obtain ⟨q, t, acc, tiny, -, -, hv⟩ := sqrt_rne_val (cfg := cfg) hx
  rcases roundAcc_rne_cases fmt .positive q t acc tiny with h | h | h
  · have h1 := sqrt_rne_zero hx (hv.trans h)
    have h2 := two_zpow_minExponent_le hx
    have hmin : fmt.minExponent ≤ 0 := by
      obtain ⟨hB, -, -, hm, -, -⟩ := consts fmt
      omega
    have hu1 : (2 : Rat) ^ fmt.minExponent ≤ 1 := by
      have := two_zpow_mono hmin
      rwa [Rat.zpow_zero] at this
    have hu0 := Rat.zpow_pos (a := (2 : Rat)) (n := fmt.minExponent) (by decide)
    have := Rat.mul_le_mul_of_nonneg_right hu1 (Rat.le_of_lt hu0)
    grind
  · have h1 := sqrt_rne_overflow hx (hv.trans h)
    have h2 := le_maxMagnitude hx
    have h3 := one_lt_maxMagnitude fmt
    have h4 := maxMagnitude_lt_overflowThreshold fmt
    have := (Rat.mul_lt_mul_left (by grind : (0 : Rat) < overflowThreshold fmt)).2
      (by grind : 1 < overflowThreshold fmt)
    grind
  · obtain ⟨m, e, hm, h⟩ := h
    exact ⟨m, e, hm, hv.trans h⟩

end FVM.IEEEFloat
