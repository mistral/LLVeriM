import FVM.Libraries.IEEEFloat.Convert

/-!
# Rounding error at `rne`

How far a value rounded to nearest, ties to even, lies from the exact value, on Lean core's `Rat`.
`p = fmt.mantissaBits` is the precision, the implicit bit counted, and the least normal magnitude
is `2^(p − 1 + minExponent)`. A finite result `r` of an exact value `v ≥ 0` satisfies

* in the normal range, `v` at least the least normal magnitude: `|r − v| ≤ v / 2^p`, a relative
  error of at most `2^-p`;
* below it: `|r − v| ≤ 2^minExponent / 2`, half the spacing of the subnormal values;
* in any range: `|r − v| ≤ 2^t / 2`, `t` the exponent of `v`'s last place in the format.

Every bound is stated two-sided, `v − b ≤ r ≤ v + b`. Rounding works on a cut (`roundAcc`): a
significand `m` at exponent `e` with the `Accuracy` of the dropped part, which `Describes` relates
to the exact value. `roundAcc_rne_spec` is the core bound, for any cut that only drops bits; the
operations then supply their cuts and prove them correct:

* `round` and `normalize` of an exact value (`round_rne_normal`, `normalize_rne_normal` and their
  `subnormal` forms);
* `div` of finite non-zero operands, against the exact quotient: Lean's `divCore` cut describes it
  (`divCore_spec`; `div_rne_normal`, `div_rne_subnormal`);
* `sqrt` of a positive finite operand `x`, stated on squares since the root is in general
  irrational: Lean's `sqrtCore` cut describes the root on squares (`DescribesSq`,
  `sqrtCore_spec`), and in the normal range `(1 − 2^-p)² · x ≤ r² ≤ (1 + 2^-p)² · x`
  (`sqrt_rne_normal`).

The statements on encodings read the operands' values from `unpack` and the result from the
operation's `Out.val`, and assume the result finite: an overflow gives an infinity and no bound.
When the result is not finite is said apart: at `rne`, a zero comes only from a value at most
half the least subnormal magnitude, `2^minExponent / 2` (`roundAcc_rne_zero`), and an infinity
only from one at least the overflow threshold `overflowThreshold`, the largest finite magnitude
`maxMagnitude` plus half a unit in its last place (`roundAcc_rne_overflow`). So a quotient
strictly between the two is finite (`div_rne_zero`, `div_rne_overflow`, `div_rne_finite`),
and the square root is a zero or an infinity only for operands no format has (`sqrt_rne_zero`,
`sqrt_rne_overflow`; `FVM.Libraries.IEEEFloat.Decoded` concludes).

**Credits.** The bounds follow from rounding to nearest (IEEE 754-2019 §4.3.1): the result is a
nearest value of the format, so within half a unit in the last place; the relative form is the
usual model of floating-point error, `fl(v) = v · (1 + δ)` with `|δ| ≤ 2^-p`. The cuts are Lean
core's (docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model
open Float.Model.UnpackedFloat (Sign Accuracy ExtendedMantissa shiftToExponent
  shiftToTargetExponent decreaseExponent accuracyOfFraction divCore sqrtCore)

/-- `(m, e, acc)` describes the rational `v`, as Lean's cut describes the exact value it cuts:
with `.exact`, `v = m · 2^e`; with `.inexact o`, `v` lies strictly between `m · 2^e` and
`(m + 1) · 2^e`, and `o` compares it with the midpoint `(m + 1/2) · 2^e`. -/
def Describes (v : Rat) (m : Nat) (e : Int) : Accuracy → Prop
  | .exact => v = (m : Rat) * 2 ^ e
  | .inexact o => (m : Rat) * 2 ^ e < v ∧ v < ((m : Rat) + 1) * 2 ^ e ∧
    match o with
    | .lt => 2 * v < (2 * (m : Rat) + 1) * 2 ^ e
    | .eq => 2 * v = (2 * (m : Rat) + 1) * 2 ^ e
    | .gt => (2 * (m : Rat) + 1) * 2 ^ e < 2 * v

private theorem two_zpow_pos (e : Int) : (0 : Rat) < 2 ^ e := Rat.zpow_pos (by decide)

private theorem two_zpow_add_one (e : Int) : (2 : Rat) ^ (e + 1) = 2 * 2 ^ e := by
  rw [Rat.zpow_add_one (by decide), Rat.mul_comm]

private theorem two_zpow_add_nat (e : Int) (n : Nat) : (2 : Rat) ^ (e + n) = 2 ^ e * 2 ^ n := by
  rw [Rat.zpow_add (by decide), Rat.zpow_natCast]

/-- A described value is non-negative. -/
theorem Describes.nonneg {v : Rat} {m : Nat} {e : Int} :
    ∀ {acc : Accuracy}, Describes v m e acc → 0 ≤ v
  | .exact, h => by
    have := two_zpow_pos e
    have : (0 : Rat) ≤ m := by exact_mod_cast Nat.zero_le m
    simp only [Describes] at h
    subst h
    exact Rat.mul_nonneg this (Rat.le_of_lt (two_zpow_pos e))
  | .inexact _, h => by
    have : (0 : Rat) ≤ m := by exact_mod_cast Nat.zero_le m
    have := Rat.mul_nonneg this (Rat.le_of_lt (two_zpow_pos e))
    have := h.1
    grind

/-- Dropping one bit keeps the description: the dropped bit becomes the round bit, and the
old round and sticky bits the sticky bit (Lean's `shiftRightOne`). -/
theorem Describes.shiftRightOne {v : Rat} {em : ExtendedMantissa} {e : Int}
    (h : Describes v em.mantissa e em.accuracy) :
    Describes v em.shiftRightOne.mantissa (e + 1) em.shiftRightOne.accuracy := by
  obtain ⟨m, r, s⟩ := em
  have hp := two_zpow_add_one e
  have hpos := two_zpow_pos e
  have hm : ((m : Nat) : Rat) = 2 * ((m / 2 : Nat) : Rat) + ((m % 2 : Nat) : Rat) := by
    have := congrArg (Nat.cast (R := Rat)) (Nat.div_add_mod m 2).symm
    simpa [Rat.natCast_add, Rat.natCast_mul] using this
  rcases Nat.mod_two_eq_zero_or_one m with h2 | h2 <;>
  · rw [h2] at hm
    cases r <;> cases s <;>
    simp [ExtendedMantissa.shiftRightOne, ExtendedMantissa.accuracy, Describes, h2] at h ⊢ <;>
    rw [hp] <;> rw [hm] at h <;> grind

/-- A described value lies in `[m · 2^e, (m + 1) · 2^e)`, exact or not. -/
theorem Describes.bounds {v : Rat} {m : Nat} {e : Int} :
    ∀ {acc : Accuracy}, Describes v m e acc →
      (m : Rat) * 2 ^ e ≤ v ∧ v < ((m : Rat) + 1) * 2 ^ e
  | .exact, h => by
    have := two_zpow_pos e
    simp only [Describes] at h
    subst h
    grind
  | .inexact _, h => ⟨Rat.le_of_lt h.1, h.2.1⟩

private theorem shiftRight_succ (em : ExtendedMantissa) (n : Nat) :
    em >>> (n + 1) = (em >>> n).shiftRightOne := rfl

/-- Dropping `n` bits keeps the description (Lean's `>>>` on an extended significand). -/
theorem Describes.shiftRight {v : Rat} {em : ExtendedMantissa} {e : Int}
    (h : Describes v em.mantissa e em.accuracy) (n : Nat) :
    Describes v (em >>> n).mantissa (e + n) (em >>> n).accuracy := by
  induction n with
  | zero =>
    show Describes v em.mantissa (e + ((0 : Nat) : Int)) em.accuracy
    simpa using h
  | succ n ih =>
    have := ih.shiftRightOne
    rw [shiftRight_succ, show e + ((n + 1 : Nat) : Int) = e + n + 1 by omega]
    exact this

/-- Dropping `n` bits divides the significand by `2^n`. -/
theorem mantissa_shiftRight (em : ExtendedMantissa) (n : Nat) :
    (em >>> n).mantissa = em.mantissa / 2 ^ n := by
  induction n with
  | zero => show em.mantissa = em.mantissa / 2 ^ 0; simp
  | succ n ih =>
    rw [shiftRight_succ]
    simp only [ExtendedMantissa.shiftRightOne, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

private theorem mantissa_ofMantissaAndAccuracy (m : Nat) (acc : Accuracy) :
    (ExtendedMantissa.ofMantissaAndAccuracy m acc).mantissa = m := by
  rcases acc with _ | (_ | _ | _) <;> rfl

private theorem accuracy_ofMantissaAndAccuracy (m : Nat) (acc : Accuracy) :
    (ExtendedMantissa.ofMantissaAndAccuracy m acc).accuracy = acc := by
  rcases acc with _ | (_ | _ | _) <;> rfl

/-- A cut, its accuracy turned into round and sticky bits and `n` bits dropped, still
describes its value: the first step of `shiftToExponent`. -/
theorem Describes.ofMantissaAndAccuracy {v : Rat} {m : Nat} {e : Int} {acc : Accuracy}
    (h : Describes v m e acc) (n : Nat) :
    Describes v (ExtendedMantissa.ofMantissaAndAccuracy m acc >>> n).mantissa (e + n)
      (ExtendedMantissa.ofMantissaAndAccuracy m acc >>> n).accuracy := by
  apply Describes.shiftRight
  rw [mantissa_ofMantissaAndAccuracy, accuracy_ofMantissaAndAccuracy]
  exact h

/-- Rounding a described significand to nearest, ties to even (`roundsUp` at `rne`), moves it
by at most half a unit of its last place, `2^e / 2`. -/
theorem Describes.rne {v : Rat} {m : Nat} {e : Int} {acc : Accuracy} (s : Sign)
    (h : Describes v m e acc) :
    v - 2 ^ e / 2 ≤ ((m + if roundsUp .rne s m acc then 1 else 0 : Nat) : Rat) * 2 ^ e ∧
      ((m + if roundsUp .rne s m acc then 1 else 0 : Nat) : Rat) * 2 ^ e ≤ v + 2 ^ e / 2 := by
  have hpos := two_zpow_pos e
  rcases acc with _ | (_ | _ | _) <;>
  simp [roundsUp, Describes] at h ⊢ <;> (try split) <;> grind

/-- **The core bound.** A finite result `m' · 2^e'` of `roundAcc` at `rne` lies within half a
unit of the target exponent `t` of any `v` that `(m, e, acc)` describes, `2^t / 2`, provided the
cut only drops bits (`e ≤ t`; an exact cut needs no proviso). The second half, a non-zero
significand or a cut at or below `t`, serves the normal range. -/
theorem roundAcc_rne_spec {fmt : Format} {s : Sign} {m : Nat} {e : Int} {acc : Accuracy}
    {tiny : Unit → Bool} {v : Rat} {s' : Sign} {m' : Nat} {e' : Int} {hm' : 0 < m'}
    {fl : Flags} (hv : Describes v m e acc)
    (hcut : acc = .exact ∨ e ≤ fmt.targetExponent (totalExponent m e))
    (hr : roundAcc fmt .rne s m e acc tiny = (.finite s' m' e' hm', fl)) :
    (v - 2 ^ fmt.targetExponent (totalExponent m e) / 2 ≤ (m' : Rat) * 2 ^ e' ∧
      (m' : Rat) * 2 ^ e' ≤ v + 2 ^ fmt.targetExponent (totalExponent m e) / 2) ∧
      (0 < m ∨ e ≤ fmt.targetExponent (totalExponent m e)) := by
  have hp : 2 ≤ fmt.mantissaBits := by
    have := fmt.hm; simp only [Format.mantissaBits]; omega
  unfold roundAcc at hr
  generalize h1 : shiftToTargetExponent fmt m e acc = X1 at hr
  obtain ⟨em₁, e₁⟩ := X1
  simp only at hr
  generalize h2 : shiftToTargetExponent fmt
    (em₁.mantissa + if roundsUp .rne s em₁.mantissa em₁.accuracy then 1 else 0) e₁ .exact = X2
    at hr
  obtain ⟨em₂, e₂⟩ := X2
  simp only at hr
  split at hr
  · simp at hr
  split at hr
  · simp [overflowValue] at hr
  simp only [Prod.mk.injEq, UnpackedFloat.finite.injEq] at hr
  obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := hr
  simp only [shiftToTargetExponent, UnpackedFloat.shiftToExponent, Prod.mk.injEq] at h1 h2
  obtain ⟨h1m, h1e⟩ := h1
  obtain ⟨h2m, h2e⟩ := h2
  have hd₁ : Describes v em₁.mantissa e₁ em₁.accuracy := by
    rw [← h1m, ← h1e]; exact hv.ofMantissaAndAccuracy _
  have hq₁ : em₁.mantissa = m / 2 ^ (fmt.targetExponent (totalExponent m e) - e).toNat := by
    rw [← h1m, mantissa_shiftRight, mantissa_ofMantissaAndAccuracy]
  have hR := hd₁.rne s
  have hm₁le : (em₁.mantissa + if roundsUp .rne s em₁.mantissa em₁.accuracy then 1 else 0) ≤
      em₁.mantissa + 1 := by split <;> omega
  generalize hm₁ : (em₁.mantissa + if roundsUp .rne s em₁.mantissa em₁.accuracy then 1 else 0)
    = m₁ at h2m h2e hR hm₁le
  have hq₂ : em₂.mantissa =
      m₁ / 2 ^ (fmt.targetExponent (totalExponent m₁ e₁) - e₁).toNat := by
    rw [← h2m, mantissa_shiftRight, mantissa_ofMantissaAndAccuracy]
  rw [hq₂] at hm'
  rw [hq₂, ← h2e]
  -- The second cut is exact: it drops at most the one bit of a carry into `2^p`.
  have hT : ∀ n x, totalExponent n x = (Nat.log2 n : Int) + 1 + x := fun _ _ => rfl
  have htE : ∀ x, fmt.targetExponent x = max (x - fmt.mantissaBits) fmt.minExponent :=
    fun _ => rfl
  have hexact : ∀ k : Nat, (k = 0 ∨ (k = 1 ∧ m₁ = 2 ^ fmt.mantissaBits)) →
      ((m₁ / 2 ^ k : Nat) : Rat) * 2 ^ (e₁ + (k : Int)) = (m₁ : Rat) * 2 ^ e₁ := by
    intro k hk
    have hdvd : m₁ / 2 ^ k * 2 ^ k = m₁ := by
      rcases hk with rfl | ⟨rfl, hk⟩
      · simp
      · apply Nat.div_mul_cancel
        rw [hk]; exact Nat.pow_dvd_pow 2 (by omega)
    rw [two_zpow_add_nat, ← Rat.mul_assoc, Rat.mul_comm _ (2 ^ e₁), Rat.mul_assoc]
    rw [Rat.mul_comm (2 ^ e₁)]
    congr 1
    exact_mod_cast hdvd
  by_cases hA : e ≤ fmt.targetExponent (totalExponent m e)
  · have he₁ : e₁ = fmt.targetExponent (totalExponent m e) := by omega
    have hlt : em₁.mantissa < 2 ^ fmt.mantissaBits := by
      rw [hq₁, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      refine Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) ?_)
      rw [hT, htE] at hA ⊢; omega
    have hk : (fmt.targetExponent (totalExponent m₁ e₁) - e₁).toNat = 0 ∨
        ((fmt.targetExponent (totalExponent m₁ e₁) - e₁).toNat = 1 ∧
          m₁ = 2 ^ fmt.mantissaBits) := by
      have hmin : fmt.minExponent ≤ e₁ := by rw [he₁, htE]; omega
      rw [hT, htE]
      rcases Nat.lt_or_ge m₁ (2 ^ fmt.mantissaBits) with h | h
      · left
        rcases Nat.eq_zero_or_pos m₁ with h0 | h0
        · rw [h0, Nat.log2_zero]; omega
        · have := (Nat.log2_lt (by omega)).2 h; omega
      · right
        have h' : m₁ = 2 ^ fmt.mantissaBits := by omega
        rw [h', Nat.log2_two_pow]; omega
    refine ⟨?_, Or.inr hA⟩
    rw [hexact _ hk, ← he₁]
    exact hR
  · have hacc : acc = .exact := hcut.resolve_right hA
    subst hacc
    have hk0 : (fmt.targetExponent (totalExponent m e) - e).toNat = 0 := by omega
    rw [hk0] at h1m h1e hq₁
    have hacc₁ : em₁.accuracy = .exact := by rw [← h1m]; rfl
    have he₁ : e₁ = e := by omega
    subst he₁
    simp only [Nat.pow_zero, Nat.div_one] at hq₁
    rw [hacc₁, hq₁] at hm₁
    simp only [roundsUp] at hm₁
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hm₁
    subst hm₁
    have hk : (fmt.targetExponent (totalExponent m e₁) - e₁).toNat = 0 := by omega
    rw [hexact _ (Or.inl hk)]
    simp only [Describes] at hv
    rw [hk, Nat.pow_zero, Nat.div_one] at hm'
    have := two_zpow_pos (fmt.targetExponent (totalExponent m e₁))
    refine ⟨⟨?_, ?_⟩, Or.inl hm'⟩ <;> grind

private theorem two_zpow_le_two_zpow {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b := by
  have hb : b = a + ((b - a).toNat : Nat) := by omega
  rw [hb, two_zpow_add_nat]
  have h1 : (1 : Rat) ≤ 2 ^ (b - a).toNat := by exact_mod_cast Nat.one_le_two_pow
  have := two_zpow_pos a
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt this)
  grind

private theorem totalExponent_def (n : Nat) (x : Int) : totalExponent n x = (Nat.log2 n : Int) + 1 + x :=
  rfl

private theorem targetExponent_def (fmt : Format) (x : Int) :
    fmt.targetExponent x = max (x - fmt.mantissaBits) fmt.minExponent := rfl

private theorem two_zpow_log2_le (m : Nat) (e : Int) (hm : 0 < m) :
    (2 : Rat) ^ ((Nat.log2 m : Int) + e) ≤ (m : Rat) * 2 ^ e := by
  rw [Rat.zpow_add (by decide), Rat.zpow_natCast]
  have : (2 : Rat) ^ Nat.log2 m ≤ m := by exact_mod_cast Nat.log2_self_le (by omega)
  exact Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (two_zpow_pos e))

/-- A cut `m · 2^e` of a value above `2^K` has its top bit at position `K` or higher
(`totalExponent` at least `K + 1`). -/
theorem le_totalExponent {K e : Int} {m : Nat} (h : (2 : Rat) ^ K < ((m : Rat) + 1) * 2 ^ e) :
    K + 1 ≤ totalExponent m e := by
  rw [totalExponent_def]
  by_cases hK : e ≤ K
  · have hk : K = e + ((K - e).toNat : Nat) := by omega
    rw [hk, two_zpow_add_nat] at h
    have h' : (2 : Rat) ^ e * 2 ^ (K - e).toNat < 2 ^ e * ((m : Rat) + 1) := by grind
    replace h' := (Rat.mul_lt_mul_left (two_zpow_pos e)).1 h'
    have h'' : 2 ^ (K - e).toNat < m + 1 := by exact_mod_cast h'
    have hm : m ≠ 0 := by
      intro h0; subst h0; have := Nat.one_le_two_pow (n := (K - e).toNat); omega
    have := (Nat.le_log2 hm).2 (by omega : 2 ^ (K - e).toNat ≤ m)
    omega
  · omega

/-- A non-zero cut `m · 2^e` below `2^K` has its top bit below position `K`. -/
theorem totalExponent_le {K e : Int} {m : Nat} (hm : 0 < m) (h : (m : Rat) * 2 ^ e < 2 ^ K) :
    totalExponent m e ≤ K := by
  rw [totalExponent_def]
  have h1 : (2 : Rat) ^ ((Nat.log2 m : Int) + e) < 2 ^ K := by
    have := two_zpow_log2_le m e hm; grind
  by_cases hK : (Nat.log2 m : Int) + e < K
  · omega
  · have := two_zpow_le_two_zpow (Int.not_lt.1 hK); grind

/-- **Half-spacing bound, any range.** The result lies within `2^t / 2` of `v`, `t` the target
exponent of the cut: the format's exponent of `v`'s last place, `minExponent` below the normal
range. -/
theorem roundAcc_rne_abs {fmt : Format} {s : Sign} {m : Nat} {e : Int} {acc : Accuracy}
    {tiny : Unit → Bool} {v : Rat} {s' : Sign} {m' : Nat} {e' : Int} {hm' : 0 < m'}
    {fl : Flags} (hv : Describes v m e acc)
    (hcut : acc = .exact ∨ e ≤ fmt.targetExponent (totalExponent m e))
    (hr : roundAcc fmt .rne s m e acc tiny = (.finite s' m' e' hm', fl)) :
    v - 2 ^ fmt.targetExponent (totalExponent m e) / 2 ≤ (m' : Rat) * 2 ^ e' ∧
      (m' : Rat) * 2 ^ e' ≤ v + 2 ^ fmt.targetExponent (totalExponent m e) / 2 :=
  (roundAcc_rne_spec hv hcut hr).1

/-- **Relative bound, normal range.** When the cut's top bit is at position `p + minExponent` or
higher, the result lies within `v / 2^p` of `v`, `p = fmt.mantissaBits` counting the implicit
bit: half a unit in the last place is at most `2^-p` times a value whose top bit is that place's
`p − 1` places up. -/
theorem roundAcc_rne_rel {fmt : Format} {s : Sign} {m : Nat} {e : Int} {acc : Accuracy}
    {tiny : Unit → Bool} {v : Rat} {s' : Sign} {m' : Nat} {e' : Int} {hm' : 0 < m'}
    {fl : Flags} (hv : Describes v m e acc)
    (hcut : acc = .exact ∨ e ≤ fmt.targetExponent (totalExponent m e))
    (hn : (fmt.mantissaBits : Int) + fmt.minExponent ≤ totalExponent m e)
    (hr : roundAcc fmt .rne s m e acc tiny = (.finite s' m' e' hm', fl)) :
    v - v / 2 ^ fmt.mantissaBits ≤ (m' : Rat) * 2 ^ e' ∧
      (m' : Rat) * 2 ^ e' ≤ v + v / 2 ^ fmt.mantissaBits := by
  obtain ⟨⟨h1, h2⟩, hor⟩ := roundAcc_rne_spec hv hcut hr
  have hp : 2 ≤ fmt.mantissaBits := by
    have := fmt.hm; simp only [Format.mantissaBits]; omega
  have hm : 0 < m := by
    rcases hor with h | h
    · exact h
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp only [targetExponent_def, totalExponent_def, Nat.log2_zero] at h hn
        omega
      · exact h0
  have hlow := Rat.le_trans (two_zpow_log2_le m e hm) (hv.bounds.1)
  have ht : fmt.targetExponent (totalExponent m e) + (fmt.mantissaBits : Nat) =
      ((Nat.log2 m : Int) + e) + 1 := by
    simp only [targetExponent_def, totalExponent_def] at hn ⊢; omega
  have key : (2 : Rat) ^ fmt.targetExponent (totalExponent m e) * 2 ^ fmt.mantissaBits =
      2 * 2 ^ ((Nat.log2 m : Int) + e) := by
    rw [← two_zpow_add_nat, ht, two_zpow_add_one]
  have hP : (0 : Rat) < 2 ^ fmt.mantissaBits := Rat.pow_pos (by decide)
  have hhalf : (2 : Rat) ^ fmt.targetExponent (totalExponent m e) / 2 ≤
      v / 2 ^ fmt.mantissaBits := by
    rw [Rat.div_def, Rat.div_def]
    have hinv : (0 : Rat) ≤ (2 ^ fmt.mantissaBits)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 hP)
    have := Rat.mul_le_mul_of_nonneg_right hlow hinv
    have hc : (2 ^ fmt.mantissaBits : Rat) * (2 ^ fmt.mantissaBits)⁻¹ = 1 :=
      Rat.mul_inv_cancel _ (Rat.ne_of_gt hP)
    have heq : (2 : Rat) ^ fmt.targetExponent (totalExponent m e) * 2⁻¹ =
        2 ^ ((Nat.log2 m : Int) + e) * (2 ^ fmt.mantissaBits)⁻¹ := by
      calc (2 : Rat) ^ fmt.targetExponent (totalExponent m e) * 2⁻¹
          = 2 ^ fmt.targetExponent (totalExponent m e) * 2 ^ fmt.mantissaBits *
              (2 ^ fmt.mantissaBits)⁻¹ * 2⁻¹ := by rw [Rat.mul_assoc (2 ^ _), hc, Rat.mul_one]
        _ = 2 * 2 ^ ((Nat.log2 m : Int) + e) * (2 ^ fmt.mantissaBits)⁻¹ * 2⁻¹ := by rw [key]
        _ = 2 ^ ((Nat.log2 m : Int) + e) * (2 ^ fmt.mantissaBits)⁻¹ := by grind
    rw [heq]
    exact this
  constructor <;> grind

/-- **Relative bound, normal range**, on the value: at or above the least normal magnitude
`2^(p − 1 + minExponent)`. -/
theorem roundAcc_rne_normal {fmt : Format} {s : Sign} {m : Nat} {e : Int} {acc : Accuracy}
    {tiny : Unit → Bool} {v : Rat} {s' : Sign} {m' : Nat} {e' : Int} {hm' : 0 < m'}
    {fl : Flags} (hv : Describes v m e acc)
    (hcut : acc = .exact ∨ e ≤ fmt.targetExponent (totalExponent m e))
    (hn : (2 : Rat) ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent) ≤ v)
    (hr : roundAcc fmt .rne s m e acc tiny = (.finite s' m' e' hm', fl)) :
    v - v / 2 ^ fmt.mantissaBits ≤ (m' : Rat) * 2 ^ e' ∧
      (m' : Rat) * 2 ^ e' ≤ v + v / 2 ^ fmt.mantissaBits := by
  refine roundAcc_rne_rel hv hcut ?_ hr
  have := le_totalExponent (by have := hv.bounds.2; grind :
    (2 : Rat) ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent) < ((m : Rat) + 1) * 2 ^ e)
  omega

/-- **Absolute bound, subnormal range**: below the least normal magnitude, the error is at most
half the spacing `2^minExponent` of the subnormal values. -/
theorem roundAcc_rne_subnormal {fmt : Format} {s : Sign} {m : Nat} {e : Int} {acc : Accuracy}
    {tiny : Unit → Bool} {v : Rat} {s' : Sign} {m' : Nat} {e' : Int} {hm' : 0 < m'}
    {fl : Flags} (hv : Describes v m e acc)
    (hcut : acc = .exact ∨ e ≤ fmt.targetExponent (totalExponent m e))
    (hs : v < (2 : Rat) ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent))
    (hr : roundAcc fmt .rne s m e acc tiny = (.finite s' m' e' hm', fl)) :
    v - 2 ^ fmt.minExponent / 2 ≤ (m' : Rat) * 2 ^ e' ∧
      (m' : Rat) * 2 ^ e' ≤ v + 2 ^ fmt.minExponent / 2 := by
  obtain ⟨h, hor⟩ := roundAcc_rne_spec hv hcut hr
  have hp : 2 ≤ fmt.mantissaBits := by
    have := fmt.hm; simp only [Format.mantissaBits]; omega
  have ht : fmt.targetExponent (totalExponent m e) = fmt.minExponent := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rcases hor with h1 | h1
      · omega
      · subst h0
        simp only [targetExponent_def, totalExponent_def, Nat.log2_zero] at h1 ⊢
        omega
    · have := totalExponent_le h0 (by have := hv.bounds.1; grind :
        (m : Rat) * 2 ^ e < 2 ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent))
      rw [targetExponent_def]; omega
  rw [ht] at h
  exact h

/-- A finite result of `roundAcc` at `rne` has the sign it was given. -/
theorem roundAcc_rne_sign {fmt : Format} {s : Sign} {m : Nat} {e : Int} {acc : Accuracy}
    {tiny : Unit → Bool} {s' : Sign} {m' : Nat} {e' : Int} {hm' : 0 < m'} {fl : Flags}
    (hr : roundAcc fmt .rne s m e acc tiny = (.finite s' m' e' hm', fl)) : s' = s := by
  unfold roundAcc at hr
  generalize shiftToTargetExponent fmt m e acc = X1 at hr
  obtain ⟨em₁, e₁⟩ := X1
  simp only at hr
  generalize shiftToTargetExponent fmt
    (em₁.mantissa + if roundsUp .rne s em₁.mantissa em₁.accuracy then 1 else 0) e₁ .exact = X2
    at hr
  obtain ⟨em₂, e₂⟩ := X2
  simp only at hr
  split at hr
  · simp at hr
  split at hr
  · simp [overflowValue] at hr
  simp only [Prod.mk.injEq, UnpackedFloat.finite.injEq] at hr
  exact hr.1.1.symm

/-! ## Zero and overflow -/

/-- The largest finite magnitude of `fmt`, the value of `maxFinite`, as a rational:
`(2^p − 1) · 2^(emax + 1 − p)`, `p = fmt.mantissaBits` and `emax = exponentBias`. -/
def maxMagnitude (fmt : Format) : Rat :=
  ((2 : Rat) ^ fmt.mantissaBits - 1) *
    2 ^ ((fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit)

/-- The largest finite magnitude exceeds one: it is at least `3/4 · 2^(emax + 1)`, and a format
has at least two exponent bits, so `emax ≥ 1`. -/
theorem one_lt_maxMagnitude (fmt : Format) : 1 < maxMagnitude fmt := by
  have hp : 2 ≤ fmt.mantissaBits := by
    have := fmt.hm; simp only [Format.mantissaBits]; omega
  have he := fmt.he
  have hB : 2 ≤ 2 ^ (fmt.exponentBits - 1) :=
    Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ fmt.exponentBits - 1)
  have hbias : fmt.exponentBias + 1 = 2 ^ (fmt.exponentBits - 1) := by
    simp only [Format.exponentBias]; omega
  have h1 : (2 : Rat) ^ ((fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit) *
      2 ^ fmt.mantissaBits = 2 ^ (fmt.exponentBias + 1) := by
    rw [← two_zpow_add_nat, ← Rat.zpow_natCast]
    congr 1
    simp only [Format.mantissaBits]; omega
  have h2 : (4 : Rat) ≤ 2 ^ (fmt.exponentBias + 1) := by
    have : 4 ≤ 2 ^ (fmt.exponentBias + 1) :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast this
  have h3 : (4 : Rat) ≤ 2 ^ fmt.mantissaBits := by
    have : 4 ≤ 2 ^ fmt.mantissaBits :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hp)
    exact_mod_cast this
  have hE := two_zpow_pos ((fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit)
  have h4 := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt hE)
  unfold maxMagnitude
  grind

/-- The overflow threshold of rounding to nearest: the largest finite magnitude plus half a unit
in its last place, `2^(emax + 1) − 2^(emax − p)`, `p = fmt.mantissaBits` and
`emax = exponentBias`; 65520 in `binary16`. By IEEE 754-2019 §7.4 it is the least value that
overflows at `rne` and at `rna`: it lies halfway between `maxFinite` and `2^(emax + 1)`, and the
tie rounds to the even `2^(emax + 1)` at `rne`, away from zero at `rna`. `roundAcc_rne_overflow`
proves that at `rne` nothing below it overflows. -/
def overflowThreshold (fmt : Format) : Rat :=
  maxMagnitude fmt + 2 ^ ((fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit) / 2

/-- The largest finite magnitude is below the overflow threshold, so a bound below
`maxMagnitude fmt` gives one below `overflowThreshold fmt` in one step. -/
theorem maxMagnitude_lt_overflowThreshold (fmt : Format) :
    maxMagnitude fmt < overflowThreshold fmt := by
  have := two_zpow_pos ((fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit)
  unfold overflowThreshold
  grind

/-- At `rne`, `roundAcc` gives a zero, an infinity or a finite value, each of the sign it was
given. -/
theorem roundAcc_rne_cases (fmt : Format) (s : Sign) (m : Nat) (e : Int) (acc : Accuracy)
    (tiny : Unit → Bool) :
    (roundAcc fmt .rne s m e acc tiny).1 = .zero s ∨
      (roundAcc fmt .rne s m e acc tiny).1 = .infinity s ∨
      ∃ m' e' hm', (roundAcc fmt .rne s m e acc tiny).1 = .finite s m' e' hm' := by
  unfold roundAcc
  generalize shiftToTargetExponent fmt m e acc = X1
  obtain ⟨em₁, e₁⟩ := X1
  simp only
  generalize shiftToTargetExponent fmt
    (em₁.mantissa + if roundsUp .rne s em₁.mantissa em₁.accuracy then 1 else 0) e₁ .exact = X2
  obtain ⟨em₂, e₂⟩ := X2
  simp only
  split
  · exact Or.inl rfl
  split
  · refine Or.inr (Or.inl ?_)
    cases s <;> rfl
  · rename_i h0 _
    exact Or.inr (Or.inr ⟨_, _, Nat.pos_of_ne_zero h0, rfl⟩)

/-- **A zero result.** At `rne`, `roundAcc` gives a zero only for a value `v` at most half the
least subnormal magnitude, `2^minExponent / 2` (the midpoint rounds to the even zero), for any
cut that only drops bits: a non-zero rounded significand keeps its top bit at or above the
format's last place. -/
theorem roundAcc_rne_zero {fmt : Format} {s : Sign} {m : Nat} {e : Int} {acc : Accuracy}
    {tiny : Unit → Bool} {v : Rat} {s' : Sign} (hv : Describes v m e acc)
    (hcut : acc = .exact ∨ e ≤ fmt.targetExponent (totalExponent m e))
    (hr : (roundAcc fmt .rne s m e acc tiny).1 = .zero s') :
    v ≤ 2 ^ fmt.minExponent / 2 := by
  have hp : 2 ≤ fmt.mantissaBits := by
    have := fmt.hm; simp only [Format.mantissaBits]; omega
  unfold roundAcc at hr
  generalize h1 : shiftToTargetExponent fmt m e acc = X1 at hr
  obtain ⟨em₁, e₁⟩ := X1
  simp only at hr
  generalize h2 : shiftToTargetExponent fmt
    (em₁.mantissa + if roundsUp .rne s em₁.mantissa em₁.accuracy then 1 else 0) e₁ .exact = X2
    at hr
  obtain ⟨em₂, e₂⟩ := X2
  simp only at hr
  split at hr
  rotate_left
  · split at hr
    · cases s <;> simp [overflowValue] at hr
    · simp at hr
  rename_i h0
  simp only [shiftToTargetExponent, UnpackedFloat.shiftToExponent, Prod.mk.injEq] at h1 h2
  obtain ⟨h1m, h1e⟩ := h1
  obtain ⟨h2m, h2e⟩ := h2
  have hd₁ : Describes v em₁.mantissa e₁ em₁.accuracy := by
    rw [← h1m, ← h1e]; exact hv.ofMantissaAndAccuracy _
  have hq₁ : em₁.mantissa = m / 2 ^ (fmt.targetExponent (totalExponent m e) - e).toNat := by
    rw [← h1m, mantissa_shiftRight, mantissa_ofMantissaAndAccuracy]
  have hR := hd₁.rne s
  generalize hm₁ : (em₁.mantissa + if roundsUp .rne s em₁.mantissa em₁.accuracy then 1 else 0)
    = m₁ at h2m h2e hR
  have hq₂ : em₂.mantissa =
      m₁ / 2 ^ (fmt.targetExponent (totalExponent m₁ e₁) - e₁).toNat := by
    rw [← h2m, mantissa_shiftRight, mantissa_ofMantissaAndAccuracy]
  have ht := targetExponent_def fmt (totalExponent m e)
  have hT := totalExponent_def m e
  have ht₂ := targetExponent_def fmt (totalExponent m₁ e₁)
  have hT₂ := totalExponent_def m₁ e₁
  -- A non-zero significand `n` divided by at most `2^(log2 n)` stays non-zero.
  have hdiv : ∀ n k : Nat, n ≠ 0 → k ≤ Nat.log2 n → 0 < n / 2 ^ k := fun n k hn hk =>
    Nat.div_pos (Nat.le_trans (Nat.pow_le_pow_right (by decide) hk) (Nat.log2_self_le hn))
      (Nat.two_pow_pos _)
  have hm₁0 : m₁ = 0 := by
    apply Classical.byContradiction
    intro hne
    have := hdiv m₁ _ hne (by omega :
      (fmt.targetExponent (totalExponent m₁ e₁) - e₁).toNat ≤ Nat.log2 m₁)
    omega
  subst hm₁0
  have hem₁ : em₁.mantissa = 0 := by split at hm₁ <;> omega
  have hv0 : v ≤ 2 ^ e₁ / 2 := by
    have := hR.1
    have h00 : ((0 : Nat) : Rat) * 2 ^ e₁ = 0 := by simp
    grind
  have hpos := two_zpow_pos fmt.minExponent
  by_cases hA : e ≤ fmt.targetExponent (totalExponent m e)
  · have he₁ : e₁ = fmt.minExponent := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · subst hm0
        rw [Nat.log2_zero] at hT
        omega
      · apply Classical.byContradiction
        intro hne
        have := hdiv m _ (by omega) (by omega :
          (fmt.targetExponent (totalExponent m e) - e).toNat ≤ Nat.log2 m)
        omega
    rw [he₁] at hv0
    exact hv0
  · have hacc : acc = .exact := hcut.resolve_right hA
    subst hacc
    have hk0 : (fmt.targetExponent (totalExponent m e) - e).toNat = 0 := by omega
    rw [hk0, Nat.pow_zero, Nat.div_one] at hq₁
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Describes] at hv
    have h00 : ((0 : Nat) : Rat) * 2 ^ e = 0 := by simp
    grind

/-- **An infinite result.** At `rne`, `roundAcc` overflows only for a value `v` at least the
overflow threshold, `overflowThreshold fmt`, the largest finite magnitude plus half a unit in its
last place, for a cut at or below the format's last place (`e ≤ t`): a value below it rounds to
at most `maxFinite`. -/
theorem roundAcc_rne_overflow {fmt : Format} {s : Sign} {m : Nat} {e : Int} {acc : Accuracy}
    {tiny : Unit → Bool} {v : Rat} {s' : Sign} (hv : Describes v m e acc)
    (hcut : e ≤ fmt.targetExponent (totalExponent m e))
    (hr : (roundAcc fmt .rne s m e acc tiny).1 = .infinity s') :
    overflowThreshold fmt ≤ v := by
  have hp : 2 ≤ fmt.mantissaBits := by
    have := fmt.hm; simp only [Format.mantissaBits]; omega
  have hpw : fmt.mantissaBits = fmt.mantissaBitsWithoutImplicit + 1 := by
    simp only [Format.mantissaBits]; omega
  have he := fmt.he
  have hB : 2 ≤ 2 ^ (fmt.exponentBits - 1) :=
    Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ fmt.exponentBits - 1)
  have h2B : 2 ^ fmt.exponentBits = 2 * 2 ^ (fmt.exponentBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hbias : fmt.exponentBias + 1 = 2 ^ (fmt.exponentBits - 1) := by
    simp only [Format.exponentBias]; omega
  have hmin : fmt.minExponent = 2 - ((2 ^ (fmt.exponentBits - 1) : Nat) : Int) -
      (fmt.mantissaBitsWithoutImplicit : Int) := by
    simp only [Format.minExponent, Format.mantissaBits]; push_cast; omega
  unfold roundAcc at hr
  generalize h1 : shiftToTargetExponent fmt m e acc = X1 at hr
  obtain ⟨em₁, e₁⟩ := X1
  simp only at hr
  generalize h2 : shiftToTargetExponent fmt
    (em₁.mantissa + if roundsUp .rne s em₁.mantissa em₁.accuracy then 1 else 0) e₁ .exact = X2
    at hr
  obtain ⟨em₂, e₂⟩ := X2
  simp only at hr
  split at hr
  · simp at hr
  split at hr
  rotate_left
  · simp at hr
  rename_i hov
  simp only [overflows, decide_eq_true_eq] at hov
  simp only [shiftToTargetExponent, UnpackedFloat.shiftToExponent, Prod.mk.injEq] at h1 h2
  obtain ⟨h1m, h1e⟩ := h1
  obtain ⟨h2m, h2e⟩ := h2
  have hd₁ : Describes v em₁.mantissa e₁ em₁.accuracy := by
    rw [← h1m, ← h1e]; exact hv.ofMantissaAndAccuracy _
  have hR := hd₁.rne s
  generalize (em₁.mantissa + if roundsUp .rne s em₁.mantissa em₁.accuracy then 1 else 0)
    = m₁ at h2m h2e hR
  have ht := targetExponent_def fmt (totalExponent m e)
  have hT := totalExponent_def m e
  have ht₂ := targetExponent_def fmt (totalExponent m₁ e₁)
  have hT₂ := totalExponent_def m₁ e₁
  have hMF : overflowThreshold fmt =
      2 ^ ((fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit) * 2 ^ fmt.mantissaBits -
        2 ^ ((fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit) / 2 := by
    unfold overflowThreshold maxMagnitude; grind
  have hE := two_zpow_pos ((fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit)
  by_cases hcase : (fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit + 1 ≤ e₁
  · -- The cut's last place is past `maxFinite`'s: `v` has its top bit at `emax + 1` or higher.
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; rw [Nat.log2_zero] at hT; omega
      · exact h
    have hlog : (fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit +
        (fmt.mantissaBits : Nat) ≤ (Nat.log2 m : Int) + e := by omega
    have h1 := two_zpow_le_two_zpow hlog
    rw [two_zpow_add_nat] at h1
    have h2 := two_zpow_log2_le m e hm0
    have h3 := hv.bounds.1
    rw [hMF]; grind
  · -- The rounded significand carries past `p` bits: it is at least `2^(emax + 1)`, and `v`
    -- lies within half a unit of `maxFinite`'s last place of it.
    have hlog : (fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit +
        (fmt.mantissaBits : Nat) ≤ (Nat.log2 m₁ : Int) + e₁ := by omega
    have hm0 : 0 < m₁ := by
      rcases Nat.eq_zero_or_pos m₁ with h | h
      · subst h; rw [Nat.log2_zero] at hlog; omega
      · exact h
    have h1 := two_zpow_le_two_zpow hlog
    rw [two_zpow_add_nat] at h1
    have h2 := two_zpow_log2_le m₁ e₁ hm0
    have h3 := two_zpow_le_two_zpow (by omega :
      e₁ ≤ (fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit)
    have h4 := hR.2
    rw [hMF]; grind

/-! ## Rounding an exact value -/

/-- A finite result of `round` at `rne` is `roundAcc` of an exact cut of the same value. -/
theorem round_rne_cut {cfg : Config} {fmt : Format} {s s' : Sign} {m m' : Nat} {e e' : Int}
    {hm' : 0 < m'} {fl : Flags} (hr : round cfg fmt .rne s m e = (.finite s' m' e' hm', fl)) :
    ∃ m₀ e₀ tiny, Describes ((m : Rat) * 2 ^ e) m₀ e₀ .exact ∧
      roundAcc fmt .rne s m₀ e₀ .exact tiny = (.finite s' m' e' hm', fl) := by
  unfold round at hr
  generalize hD : decreaseExponent m e (fmt.targetExponent (totalExponent m e)) = D at hr
  obtain ⟨m₀, e₀⟩ := D
  simp only at hr
  refine ⟨m₀, e₀, _, ?_, hr⟩
  simp only [decreaseExponent, Prod.mk.injEq] at hD
  obtain ⟨h1, h2⟩ := hD
  generalize (e - fmt.targetExponent (totalExponent m e)).toNat = k at h1 h2
  subst h1 h2
  show (m : Rat) * 2 ^ e = ((m <<< k : Nat) : Rat) * 2 ^ (e - k)
  have : (2 : Rat) ^ e = 2 ^ (e - k) * 2 ^ k := by
    rw [← two_zpow_add_nat]; congr 1; omega
  rw [Nat.shiftLeft_eq, Rat.natCast_mul, Rat.natCast_pow, this]
  grind

/-- **Rounding, normal range.** At `rne`, a finite result of rounding the exact value
`v = m · 2^e`, `v` at least the least normal magnitude, keeps the sign and lies within
`v / 2^p` of `v` in magnitude. -/
theorem round_rne_normal {cfg : Config} {fmt : Format} {s s' : Sign} {m m' : Nat} {e e' : Int}
    {hm' : 0 < m'} {fl : Flags} (hr : round cfg fmt .rne s m e = (.finite s' m' e' hm', fl))
    (hn : (2 : Rat) ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent) ≤ (m : Rat) * 2 ^ e) :
    s' = s ∧
      (m : Rat) * 2 ^ e - (m : Rat) * 2 ^ e / 2 ^ fmt.mantissaBits ≤ (m' : Rat) * 2 ^ e' ∧
      (m' : Rat) * 2 ^ e' ≤ (m : Rat) * 2 ^ e + (m : Rat) * 2 ^ e / 2 ^ fmt.mantissaBits := by
  obtain ⟨m₀, e₀, tiny, hd, hra⟩ := round_rne_cut hr
  exact ⟨roundAcc_rne_sign hra, roundAcc_rne_normal hd (Or.inl rfl) hn hra⟩

/-- **Rounding, subnormal range.** At `rne`, a finite result of rounding the exact value
`v = m · 2^e`, `v` below the least normal magnitude, keeps the sign and lies within
`2^minExponent / 2` of `v` in magnitude. -/
theorem round_rne_subnormal {cfg : Config} {fmt : Format} {s s' : Sign} {m m' : Nat}
    {e e' : Int} {hm' : 0 < m'} {fl : Flags}
    (hr : round cfg fmt .rne s m e = (.finite s' m' e' hm', fl))
    (hs : (m : Rat) * 2 ^ e < (2 : Rat) ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent)) :
    s' = s ∧
      (m : Rat) * 2 ^ e - 2 ^ fmt.minExponent / 2 ≤ (m' : Rat) * 2 ^ e' ∧
      (m' : Rat) * 2 ^ e' ≤ (m : Rat) * 2 ^ e + 2 ^ fmt.minExponent / 2 := by
  obtain ⟨m₀, e₀, tiny, hd, hra⟩ := round_rne_cut hr
  exact ⟨roundAcc_rne_sign hra, roundAcc_rne_subnormal hd (Or.inl rfl) hs hra⟩

/-- A finite result of `normalize` at `rne` is a finite result of `round` of the magnitude
`|mant|`. -/
theorem normalize_rne_round {cfg : Config} {fmt : Format} {mant : Int} {e e' : Int} {zs s' : Sign}
    {m' : Nat} {hm' : 0 < m'} {fl : Flags}
    (hr : normalize cfg fmt .rne mant e zs = (.finite s' m' e' hm', fl)) :
    ∃ s, round cfg fmt .rne s mant.natAbs e = (.finite s' m' e' hm', fl) := by
  unfold normalize at hr
  split at hr
  · rename_i h
    have : (-mant).toNat = mant.natAbs := by have := Int.compare_eq_lt.1 h; omega
    exact ⟨_, this ▸ hr⟩
  · simp at hr
  · rename_i h
    have : mant.toNat = mant.natAbs := by have := Int.compare_eq_gt.1 h; omega
    exact ⟨_, this ▸ hr⟩

/-- **Normalizing, normal range.** At `rne`, a finite result of normalizing the exact value
`mant · 2^e`, of magnitude `v = |mant| · 2^e` at least the least normal magnitude, lies within
`v / 2^p` of `v` in magnitude. -/
theorem normalize_rne_normal {cfg : Config} {fmt : Format} {mant : Int} {e e' : Int}
    {zs s' : Sign} {m' : Nat} {hm' : 0 < m'} {fl : Flags}
    (hr : normalize cfg fmt .rne mant e zs = (.finite s' m' e' hm', fl))
    (hn : (2 : Rat) ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent) ≤
      (mant.natAbs : Rat) * 2 ^ e) :
    (mant.natAbs : Rat) * 2 ^ e - (mant.natAbs : Rat) * 2 ^ e / 2 ^ fmt.mantissaBits ≤
        (m' : Rat) * 2 ^ e' ∧
      (m' : Rat) * 2 ^ e' ≤
        (mant.natAbs : Rat) * 2 ^ e + (mant.natAbs : Rat) * 2 ^ e / 2 ^ fmt.mantissaBits := by
  obtain ⟨s, h⟩ := normalize_rne_round hr
  exact (round_rne_normal h hn).2

/-- **Normalizing, subnormal range.** At `rne`, a finite result of normalizing the exact value
`mant · 2^e`, of magnitude `v = |mant| · 2^e` below the least normal magnitude, lies within
`2^minExponent / 2` of `v` in magnitude. -/
theorem normalize_rne_subnormal {cfg : Config} {fmt : Format} {mant : Int} {e e' : Int}
    {zs s' : Sign} {m' : Nat} {hm' : 0 < m'} {fl : Flags}
    (hr : normalize cfg fmt .rne mant e zs = (.finite s' m' e' hm', fl))
    (hs : (mant.natAbs : Rat) * 2 ^ e <
      (2 : Rat) ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent)) :
    (mant.natAbs : Rat) * 2 ^ e - 2 ^ fmt.minExponent / 2 ≤ (m' : Rat) * 2 ^ e' ∧
      (m' : Rat) * 2 ^ e' ≤ (mant.natAbs : Rat) * 2 ^ e + 2 ^ fmt.minExponent / 2 := by
  obtain ⟨s, h⟩ := normalize_rne_round hr
  exact (round_rne_subnormal h hs).2

/-! ## Division -/

private theorem eq_of_mul_left_eq {c a b : Rat} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  have h1 : ¬ a < b := fun h' => by have := (Rat.mul_lt_mul_left hc).2 h'; grind
  have h2 : ¬ b < a := fun h' => by have := (Rat.mul_lt_mul_left hc).2 h'; grind
  grind

/-- A quotient `M / d` cut at exponent `t`, the remainder's fraction as its accuracy (Lean's
`accuracyOfFraction`), describes the rational `v` with `d · v = M · 2^t`. -/
theorem Describes.ofFraction {v : Rat} {M d : Nat} {t : Int} (hd : 0 < d)
    (hv : (d : Rat) * v = (M : Rat) * 2 ^ t) :
    Describes v (M / d) t (accuracyOfFraction (M % d) d) := by
  have hdR : (0 : Rat) < d := by exact_mod_cast hd
  have hpos := two_zpow_pos t
  have hM : (M : Rat) = (d : Rat) * ((M / d : Nat) : Rat) + ((M % d : Nat) : Rat) := by
    exact_mod_cast (Nat.div_add_mod M d).symm
  have hr : M % d < d := Nat.mod_lt _ hd
  generalize M / d = q at hM ⊢
  generalize M % d = r at hM hr ⊢
  have hrR : (r : Rat) < d := by exact_mod_cast hr
  rw [hM] at hv
  unfold accuracyOfFraction
  split
  · rename_i h0
    subst h0
    show v = (q : Rat) * 2 ^ t
    apply eq_of_mul_left_eq hdR
    grind
  · rename_i h0
    have hr2 : (0 : Rat) < (r : Rat) * 2 ^ t :=
      Rat.mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) hpos
    have hrd := (Rat.mul_lt_mul_left hpos).2 hrR
    refine ⟨?_, ?_, ?_⟩
    · apply (Rat.mul_lt_mul_left hdR).1; grind
    · apply (Rat.mul_lt_mul_left hdR).1; grind
    · rcases Nat.lt_trichotomy (2 * r) d with h | h | h
      · rw [Nat.compare_eq_lt.2 h]
        have := (Rat.mul_lt_mul_left hpos).2 (by exact_mod_cast h : (2 : Rat) * r < d)
        show 2 * v < (2 * (q : Rat) + 1) * 2 ^ t
        apply (Rat.mul_lt_mul_left hdR).1; grind
      · rw [Nat.compare_eq_eq.2 h]
        have : (2 : Rat) * r = d := by exact_mod_cast h
        show 2 * v = (2 * (q : Rat) + 1) * 2 ^ t
        apply eq_of_mul_left_eq hdR; grind
      · rw [Nat.compare_eq_gt.2 h]
        have := (Rat.mul_lt_mul_left hpos).2 (by exact_mod_cast h : (d : Rat) < 2 * r)
        show (2 * (q : Rat) + 1) * 2 ^ t < 2 * v
        apply (Rat.mul_lt_mul_left hdR).1; grind

/-- **Lean's division cut is correct.** `divCore` describes the exact quotient, and its cut
only drops bits. -/
theorem divCore_spec {fmt : Format} {m₁ m₂ q : Nat} {e₁ e₂ t : Int} {acc : Accuracy}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hD : divCore fmt m₁ e₁ m₂ e₂ = (q, t, acc)) :
    Describes ((m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂)) q t acc ∧
      t ≤ fmt.targetExponent (totalExponent q t) := by
  simp only [divCore, Prod.mk.injEq] at hD
  obtain ⟨hq, ht, hacc⟩ := hD
  rw [ht] at hq hacc
  have hk : e₁ - e₂ = t + ((e₁ - e₂ - t).toNat : Int) := by omega
  generalize (e₁ - e₂ - t).toNat = k at hq hacc hk
  rw [Nat.shiftLeft_eq] at hq hacc
  subst hq hacc
  constructor
  · apply Describes.ofFraction h₂
    have hm₂ : (0 : Rat) < m₂ := by exact_mod_cast h₂
    have hne : (m₂ : Rat) * 2 ^ e₂ ≠ 0 := Rat.ne_of_gt (Rat.mul_pos hm₂ (two_zpow_pos e₂))
    have hdiv := Rat.div_mul_cancel (a := (m₁ : Rat) * 2 ^ e₁) hne
    have he : (2 : Rat) ^ e₁ = 2 ^ e₂ * 2 ^ t * 2 ^ k := by
      rw [show e₁ = e₂ + t + (k : Int) by omega, two_zpow_add_nat, Rat.zpow_add (by decide)]
    apply eq_of_mul_left_eq (two_zpow_pos e₂)
    rw [Rat.natCast_mul, Rat.natCast_pow]
    grind
  · have hlog : Nat.log2 m₁ + k < Nat.log2 (m₁ * 2 ^ k / m₂) + Nat.log2 m₂ + 2 := by
      have hM : m₁ * 2 ^ k < (m₁ * 2 ^ k / m₂ + 1) * m₂ :=
        (Nat.div_lt_iff_lt_mul h₂).1 (Nat.lt_succ_self _)
      have ha : 2 ^ (Nat.log2 m₁ + k) ≤ m₁ * 2 ^ k := by
        rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))
      have hb : (m₁ * 2 ^ k / m₂ + 1) * m₂ ≤
          2 ^ (Nat.log2 (m₁ * 2 ^ k / m₂) + 1) * 2 ^ (Nat.log2 m₂ + 1) :=
        Nat.mul_le_mul (Nat.lt_log2_self) (Nat.le_of_lt Nat.lt_log2_self)
      rw [← Nat.pow_add] at hb
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
        (Nat.lt_of_le_of_lt ha (Nat.lt_of_lt_of_le hM hb))
      omega
    simp only [targetExponent_def, totalExponent_def] at ht ⊢
    omega

/-- A finite quotient of finite operands at `rne` is Lean's division cut rounded by `roundAcc`. -/
theorem div_rne_cut {cfg : Config} {fmt : Format} {x y : Bits fmt} {s₁ s₂ s : Sign}
    {m₁ m₂ m : Nat} {e₁ e₂ e : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂} {hm : 0 < m}
    (hx : unpack fmt x = .finite s₁ m₁ e₁ h₁) (hy : unpack fmt y = .finite s₂ m₂ e₂ h₂)
    (hr : (div cfg fmt .rne x y).val = .finite s m e hm) :
    ∃ q t acc tiny fl, Describes ((m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂)) q t acc ∧
      t ≤ fmt.targetExponent (totalExponent q t) ∧
      roundAcc fmt .rne (s₁ / s₂) q t acc tiny = (.finite s m e hm, fl) := by
  simp only [div, Out.ofOp, divU, hx, hy] at hr
  generalize hD : divCore fmt m₁ e₁ m₂ e₂ = D at hr
  obtain ⟨q, t, acc⟩ := D
  simp only at hr
  obtain ⟨hd, hc⟩ := divCore_spec h₁ h₂ hD
  exact ⟨q, t, acc, _, _, hd, hc, by rw [← hr]⟩

/-- **Division, normal range.** At `rne`, a finite result of the division of finite non-zero
operands whose exact quotient `Q` is at least the least normal magnitude has the quotient's
sign and lies within `Q / 2^p` of `Q` in magnitude. -/
theorem div_rne_normal {cfg : Config} {fmt : Format} {x y : Bits fmt} {s₁ s₂ s : Sign}
    {m₁ m₂ m : Nat} {e₁ e₂ e : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂} {hm : 0 < m}
    (hx : unpack fmt x = .finite s₁ m₁ e₁ h₁) (hy : unpack fmt y = .finite s₂ m₂ e₂ h₂)
    (hr : (div cfg fmt .rne x y).val = .finite s m e hm)
    (hn : (2 : Rat) ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent) ≤
      (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂)) :
    s = s₁ / s₂ ∧
      (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂) -
          (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂) / 2 ^ fmt.mantissaBits ≤
        (m : Rat) * 2 ^ e ∧
      (m : Rat) * 2 ^ e ≤ (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂) +
          (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂) / 2 ^ fmt.mantissaBits := by
  obtain ⟨q, t, acc, tiny, fl, hd, hc, hra⟩ := div_rne_cut hx hy hr
  exact ⟨roundAcc_rne_sign hra, roundAcc_rne_normal hd (Or.inr hc) hn hra⟩

/-- **Division, subnormal range.** At `rne`, a finite result of the division of finite non-zero
operands whose exact quotient `Q` is below the least normal magnitude has the quotient's sign
and lies within half the subnormal spacing, `2^minExponent / 2`, of `Q` in magnitude. -/
theorem div_rne_subnormal {cfg : Config} {fmt : Format} {x y : Bits fmt} {s₁ s₂ s : Sign}
    {m₁ m₂ m : Nat} {e₁ e₂ e : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂} {hm : 0 < m}
    (hx : unpack fmt x = .finite s₁ m₁ e₁ h₁) (hy : unpack fmt y = .finite s₂ m₂ e₂ h₂)
    (hr : (div cfg fmt .rne x y).val = .finite s m e hm)
    (hs : (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂) <
      (2 : Rat) ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent)) :
    s = s₁ / s₂ ∧
      (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂) - 2 ^ fmt.minExponent / 2 ≤
        (m : Rat) * 2 ^ e ∧
      (m : Rat) * 2 ^ e ≤ (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂) +
        2 ^ fmt.minExponent / 2 := by
  obtain ⟨q, t, acc, tiny, fl, hd, hc, hra⟩ := div_rne_cut hx hy hr
  exact ⟨roundAcc_rne_sign hra, roundAcc_rne_subnormal hd (Or.inr hc) hs hra⟩

/-- The value of the division of finite non-zero operands at `rne`, finite or not, is Lean's
division cut rounded by `roundAcc`. -/
theorem div_rne_val {cfg : Config} {fmt : Format} {x y : Bits fmt} {s₁ s₂ : Sign}
    {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (hx : unpack fmt x = .finite s₁ m₁ e₁ h₁) (hy : unpack fmt y = .finite s₂ m₂ e₂ h₂) :
    ∃ q t acc tiny, Describes ((m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂)) q t acc ∧
      t ≤ fmt.targetExponent (totalExponent q t) ∧
      (div cfg fmt .rne x y).val = (roundAcc fmt .rne (s₁ / s₂) q t acc tiny).1 := by
  simp only [div, Out.ofOp, divU, hx, hy]
  generalize hD : divCore fmt m₁ e₁ m₂ e₂ = D
  obtain ⟨q, t, acc⟩ := D
  obtain ⟨hd, hc⟩ := divCore_spec h₁ h₂ hD
  exact ⟨q, t, acc, _, hd, hc, rfl⟩

/-- **Division, zero result.** At `rne`, the division of finite non-zero operands gives a zero
only when the exact quotient `Q` is at most half the least subnormal magnitude,
`2^minExponent / 2`. -/
theorem div_rne_zero {cfg : Config} {fmt : Format} {x y : Bits fmt} {s₁ s₂ s : Sign}
    {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (hx : unpack fmt x = .finite s₁ m₁ e₁ h₁) (hy : unpack fmt y = .finite s₂ m₂ e₂ h₂)
    (hr : (div cfg fmt .rne x y).val = .zero s) :
    (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂) ≤ 2 ^ fmt.minExponent / 2 := by
  obtain ⟨q, t, acc, tiny, hd, hc, hv⟩ := div_rne_val (cfg := cfg) hx hy
  exact roundAcc_rne_zero hd (Or.inr hc) (hv.symm.trans hr)

/-- **Division, infinite result.** At `rne`, the division of finite non-zero operands overflows
only when the exact quotient `Q` is at least the overflow threshold, `overflowThreshold fmt`. -/
theorem div_rne_overflow {cfg : Config} {fmt : Format} {x y : Bits fmt} {s₁ s₂ s : Sign}
    {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (hx : unpack fmt x = .finite s₁ m₁ e₁ h₁) (hy : unpack fmt y = .finite s₂ m₂ e₂ h₂)
    (hr : (div cfg fmt .rne x y).val = .infinity s) :
    overflowThreshold fmt ≤ (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂) := by
  obtain ⟨q, t, acc, tiny, hd, hc, hv⟩ := div_rne_val (cfg := cfg) hx hy
  exact roundAcc_rne_overflow hd hc (hv.symm.trans hr)

/-- **Division, finite result.** At `rne`, the division of finite non-zero operands whose exact
quotient `Q` lies above half the least subnormal magnitude and below the overflow threshold,
`overflowThreshold fmt`, is finite, of the quotient's sign; `maxMagnitude_lt_overflowThreshold`
turns a bound below the largest finite magnitude into the second hypothesis. -/
theorem div_rne_finite {cfg : Config} {fmt : Format} {x y : Bits fmt} {s₁ s₂ : Sign}
    {m₁ m₂ : Nat} {e₁ e₂ : Int} {h₁ : 0 < m₁} {h₂ : 0 < m₂}
    (hx : unpack fmt x = .finite s₁ m₁ e₁ h₁) (hy : unpack fmt y = .finite s₂ m₂ e₂ h₂)
    (hz : (2 : Rat) ^ fmt.minExponent / 2 < (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂))
    (ho : (m₁ : Rat) * 2 ^ e₁ / ((m₂ : Rat) * 2 ^ e₂) < overflowThreshold fmt) :
    ∃ m e hm, (div cfg fmt .rne x y).val = .finite (s₁ / s₂) m e hm := by
  obtain ⟨q, t, acc, tiny, hd, hc, hv⟩ := div_rne_val (cfg := cfg) hx hy
  rw [hv]
  rcases roundAcc_rne_cases fmt (s₁ / s₂) q t acc tiny with h | h | h
  · exact absurd (roundAcc_rne_zero hd (Or.inr hc) h) (Rat.not_le.2 hz)
  · exact absurd (roundAcc_rne_overflow hd hc h) (Rat.not_le.2 ho)
  · exact h

/-! ## Square root -/

/-- `(q, t, acc)` describes the square root of the non-negative rational `x`, compared on
squares (the root is in general irrational): with `.exact`, `x = (q · 2^t)²`; with
`.inexact .lt`, `√x` lies strictly between `q · 2^t` and the midpoint `(q + 1/2) · 2^t`; with
`.inexact .gt`, strictly between the midpoint and `(q + 1) · 2^t`; never on the midpoint. -/
def DescribesSq (x : Rat) (q : Nat) (t : Int) : Accuracy → Prop
  | .exact => x = ((q : Rat) * 2 ^ t) ^ 2
  | .inexact .lt => ((q : Rat) * 2 ^ t) ^ 2 < x ∧ 4 * x < ((2 * (q : Rat) + 1) * 2 ^ t) ^ 2
  | .inexact .eq => False
  | .inexact .gt => ((2 * (q : Rat) + 1) * 2 ^ t) ^ 2 < 4 * x ∧ x < (((q : Rat) + 1) * 2 ^ t) ^ 2

/-- **Lean's square-root cut is correct.** `sqrtCore` describes the square root of `m · 2^e`
on squares, and its cut only drops bits. -/
theorem sqrtCore_spec {fmt : Format} {m q : Nat} {e t : Int} {acc : Accuracy} (hm : 0 < m)
    (hS : sqrtCore fmt m e = (q, t, acc)) :
    DescribesSq ((m : Rat) * 2 ^ e) q t acc ∧ t ≤ fmt.targetExponent (totalExponent q t) := by
  simp only [sqrtCore, Prod.mk.injEq] at hS
  obtain ⟨hq, ht, hacc⟩ := hS
  rw [ht] at hq hacc
  have hte : t ≤ e / 2 := by rw [← ht]; exact Int.min_le_left _ _
  have hk : e = 2 * t + ((e - 2 * t).toNat : Int) := by omega
  generalize (e - 2 * t).toNat = k at hq hacc hk
  rw [Nat.shiftLeft_eq] at hq hacc
  have hsq := Nat.sqrt_le (m * 2 ^ k)
  have hsq2 := Nat.lt_succ_sqrt (m * 2 ^ k)
  rw [hq] at hsq hsq2 hacc
  rw [Nat.succ_mul, Nat.mul_succ] at hsq2
  have hP : (0 : Rat) < 2 ^ t * 2 ^ t := Rat.mul_pos (two_zpow_pos t) (two_zpow_pos t)
  have hx : (m : Rat) * 2 ^ e = ((m * 2 ^ k : Nat) : Rat) * (2 ^ t * 2 ^ t) := by
    rw [hk, two_zpow_add_nat, show 2 * t = t + t by omega, Rat.zpow_add (by decide),
      Rat.natCast_mul, Rat.natCast_pow]
    grind
  constructor
  · rw [hx]
    generalize m * 2 ^ k = M at hsq hsq2 hacc
    subst hacc
    have cast_lt : ∀ a b : Nat, a < b → (2 ^ t * 2 ^ t) * (a : Rat) < (2 ^ t * 2 ^ t) * b :=
      fun a b h => (Rat.mul_lt_mul_left hP).2 (by exact_mod_cast h)
    split
    · rename_i h0
      have : M = q * q := by omega
      subst this
      show _ = _
      rw [Rat.natCast_mul]; grind
    · rename_i h0
      split
      · have h1 := cast_lt (q * q) M (by omega)
        have h2 := cast_lt (4 * M) (4 * (q * q) + 4 * q + 1) (by omega)
        simp only [Rat.natCast_mul, Rat.natCast_add] at h1 h2
        exact ⟨by grind, by grind⟩
      · have h1 := cast_lt (4 * (q * q) + 4 * q + 1) (4 * M) (by omega)
        have h2 := cast_lt M (q * q + q + q + 1) (by omega)
        simp only [Rat.natCast_mul, Rat.natCast_add] at h1 h2
        exact ⟨by grind, by grind⟩
  · have hq0 : q ≠ 0 := by
      intro h0; subst h0
      have : 1 ≤ m * 2 ^ k := Nat.mul_le_mul hm Nat.one_le_two_pow
      omega
    have hj : (Nat.log2 m + k) / 2 ≤ Nat.log2 q := by
      apply (Nat.le_log2 hq0).2
      apply Classical.byContradiction
      intro hlt
      have h1 : q + 1 ≤ 2 ^ ((Nat.log2 m + k) / 2) := by omega
      have h2 : 2 ^ ((Nat.log2 m + k) / 2) * 2 ^ ((Nat.log2 m + k) / 2) ≤ m * 2 ^ k := by
        rw [← Nat.pow_add]
        refine Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : _ ≤ Nat.log2 m + k)) ?_
        rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))
      have h3 := Nat.mul_le_mul h1 h1
      rw [Nat.succ_mul, Nat.mul_succ] at h3
      omega
    have hed : ∀ x : Int, x.ediv 2 = x / 2 := fun _ => rfl
    simp only [targetExponent_def, totalExponent_def, hed] at ht ⊢
    omega

/-- A finite square root of a positive finite operand at `rne` is Lean's square-root cut
rounded by `roundAcc`. -/
theorem sqrt_rne_cut {cfg : Config} {fmt : Format} {x : Bits fmt} {s : Sign}
    {m₁ m : Nat} {e₁ e : Int} {h₁ : 0 < m₁} {hm : 0 < m}
    (hx : unpack fmt x = .finite .positive m₁ e₁ h₁)
    (hr : (sqrt cfg fmt .rne x).val = .finite s m e hm) :
    ∃ q t acc tiny fl, DescribesSq ((m₁ : Rat) * 2 ^ e₁) q t acc ∧
      t ≤ fmt.targetExponent (totalExponent q t) ∧
      roundAcc fmt .rne .positive q t acc tiny = (.finite s m e hm, fl) := by
  simp only [sqrt, Out.ofOp, sqrtU, hx] at hr
  generalize hS : sqrtCore fmt m₁ e₁ = D at hr
  obtain ⟨q, t, acc⟩ := D
  simp only at hr
  obtain ⟨hd, hc⟩ := sqrtCore_spec h₁ hS
  exact ⟨q, t, acc, _, _, hd, hc, by rw [← hr]⟩

/-- The value of the square root of a positive finite operand at `rne`, finite or not, is Lean's
square-root cut rounded by `roundAcc`. -/
theorem sqrt_rne_val {cfg : Config} {fmt : Format} {x : Bits fmt} {m₁ : Nat} {e₁ : Int}
    {h₁ : 0 < m₁} (hx : unpack fmt x = .finite .positive m₁ e₁ h₁) :
    ∃ q t acc tiny, DescribesSq ((m₁ : Rat) * 2 ^ e₁) q t acc ∧
      t ≤ fmt.targetExponent (totalExponent q t) ∧
      (sqrt cfg fmt .rne x).val = (roundAcc fmt .rne .positive q t acc tiny).1 := by
  simp only [sqrt, Out.ofOp, sqrtU, hx]
  generalize hS : sqrtCore fmt m₁ e₁ = D
  obtain ⟨q, t, acc⟩ := D
  obtain ⟨hd, hc⟩ := sqrtCore_spec h₁ hS
  exact ⟨q, t, acc, _, hd, hc, rfl⟩

private theorem le_of_forall_lt_le {a b r c : Rat} (hab : a < b) (hc : 0 < c)
    (h : ∀ w, a < w → w < b → r ≤ w * c) : r ≤ a * c := by
  apply Classical.byContradiction
  intro hlt
  have h1 : a < r / c := (Rat.lt_div_iff hc).2 (by grind)
  by_cases hb : b ≤ r / c
  · have := h ((a + b) / 2) (by grind) (by grind)
    have := (Rat.lt_div_iff hc).1 (by grind : (a + b) / 2 < r / c)
    grind
  · have := h ((a + r / c) / 2) (by grind) (by grind)
    have := (Rat.lt_div_iff hc).1 (by grind : (a + r / c) / 2 < r / c)
    grind

private theorem ge_of_forall_lt_ge {a b r c : Rat} (hab : a < b) (hc : 0 < c)
    (h : ∀ w, a < w → w < b → w * c ≤ r) : b * c ≤ r := by
  apply Classical.byContradiction
  intro hlt
  have h1 : r / c < b := (Rat.div_lt_iff hc).2 (by grind)
  by_cases ha : r / c ≤ a
  · have := h ((a + b) / 2) (by grind) (by grind)
    have := (Rat.div_lt_iff hc).1 (by grind : r / c < (a + b) / 2)
    grind
  · have := h ((r / c + b) / 2) (by grind) (by grind)
    have := (Rat.div_lt_iff hc).1 (by grind : r / c < (r / c + b) / 2)
    grind

private theorem sq_le_sq_of_le {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h h0
  have h2 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans h0 h)
  grind

private theorem sq_lt_sq_of_lt {a b : Rat} (h0 : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by
  have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) h0
  have h2 := (Rat.mul_lt_mul_left (by grind : (0 : Rat) < b)).2 h
  grind

private theorem sq_bounds_of_interval {X a b r u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hr0 : 0 ≤ r)
    (hX1 : a ^ 2 ≤ X) (hX2 : X ≤ b ^ 2) (h1 : r ≤ a * (1 + u)) (h2 : b * (1 - u) ≤ r)
    (hb : 0 ≤ b) : (1 - u) ^ 2 * X ≤ r ^ 2 ∧ r ^ 2 ≤ (1 + u) ^ 2 * X := by
  have hr2 := sq_le_sq_of_le hr0 h1
  have hl2 := sq_le_sq_of_le (Rat.mul_nonneg hb (by grind)) h2
  have hs1 : (0 : Rat) ≤ (1 + u) ^ 2 := by
    have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 + u) (by grind : (0 : Rat) ≤ 1 + u); grind
  have hs2 : (0 : Rat) ≤ (1 - u) ^ 2 := by
    have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 - u) (by grind : (0 : Rat) ≤ 1 - u); grind
  have h3 := Rat.mul_le_mul_of_nonneg_left hX1 hs1
  have h4 := Rat.mul_le_mul_of_nonneg_left hX2 hs2
  constructor <;> grind

/-- **Square root, normal range**, on squares. At `rne`, the finite square root `r` of a
positive finite operand `x` whose root is at least the least normal magnitude (`x` at least its
square) has the positive sign and satisfies `(1 − 2^-p)² · x ≤ r² ≤ (1 + 2^-p)² · x`. -/
theorem sqrt_rne_normal {cfg : Config} {fmt : Format} {x : Bits fmt} {s : Sign}
    {m₁ m : Nat} {e₁ e : Int} {h₁ : 0 < m₁} {hm : 0 < m}
    (hx : unpack fmt x = .finite .positive m₁ e₁ h₁)
    (hr : (sqrt cfg fmt .rne x).val = .finite s m e hm)
    (hn : (2 : Rat) ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent) *
      2 ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent) ≤ (m₁ : Rat) * 2 ^ e₁) :
    s = .positive ∧
      (1 - 1 / 2 ^ fmt.mantissaBits) ^ 2 * ((m₁ : Rat) * 2 ^ e₁) ≤ ((m : Rat) * 2 ^ e) ^ 2 ∧
      ((m : Rat) * 2 ^ e) ^ 2 ≤ (1 + 1 / 2 ^ fmt.mantissaBits) ^ 2 * ((m₁ : Rat) * 2 ^ e₁) := by
  obtain ⟨q, t, acc, tiny, fl, hd, hc, hra⟩ := sqrt_rne_cut hx hr
  refine ⟨roundAcc_rne_sign hra, ?_⟩
  generalize (m₁ : Rat) * 2 ^ e₁ = X at hd hn ⊢
  have hpt := two_zpow_pos t
  have hq0 : (0 : Rat) ≤ q := by exact_mod_cast Nat.zero_le q
  have hqt : (0 : Rat) ≤ (q : Rat) * 2 ^ t := Rat.mul_nonneg hq0 (Rat.le_of_lt hpt)
  have hup : X < (((q : Rat) + 1) * 2 ^ t) ^ 2 := by
    rcases acc with _ | (_ | _ | _)
    · simp only [DescribesSq] at hd
      have := sq_lt_sq_of_lt hqt (by grind : (q : Rat) * 2 ^ t < ((q : Rat) + 1) * 2 ^ t)
      grind
    · simp only [DescribesSq] at hd
      have := sq_lt_sq_of_lt (by grind) (by grind :
        (2 * (q : Rat) + 1) * 2 ^ t < 2 * (((q : Rat) + 1) * 2 ^ t))
      grind
    · exact hd.elim
    · exact hd.2
  have hn' : (fmt.mantissaBits : Int) + fmt.minExponent ≤ totalExponent q t := by
    have : (2 : Rat) ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent) <
        ((q : Rat) + 1) * 2 ^ t := by
      apply Classical.byContradiction
      intro hlt
      have := sq_le_sq_of_le (by grind : (0 : Rat) ≤ ((q : Rat) + 1) * 2 ^ t) (by grind :
        ((q : Rat) + 1) * 2 ^ t ≤ 2 ^ ((fmt.mantissaBits : Int) - 1 + fmt.minExponent))
      grind
    have := le_totalExponent this
    omega
  have hrel : ∀ w, Describes w q t acc →
      w * (1 - 1 / 2 ^ fmt.mantissaBits) ≤ (m : Rat) * 2 ^ e ∧
        (m : Rat) * 2 ^ e ≤ w * (1 + 1 / 2 ^ fmt.mantissaBits) := by
    intro w hw
    have := roundAcc_rne_rel hw (Or.inr hc) hn' hra
    have hdiv : w / 2 ^ fmt.mantissaBits = w * (1 / 2 ^ fmt.mantissaBits) := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul]
    grind
  have hp : 2 ≤ fmt.mantissaBits := by
    have := fmt.hm; simp only [Format.mantissaBits]; omega
  have hP0 : (0 : Rat) < 2 ^ fmt.mantissaBits := Rat.pow_pos (by decide)
  have hP1 : (1 : Rat) < 2 ^ fmt.mantissaBits := by
    have : 1 < 2 ^ fmt.mantissaBits := Nat.one_lt_two_pow (by omega)
    exact_mod_cast this
  have hu0 : (0 : Rat) ≤ 1 / 2 ^ fmt.mantissaBits :=
    Rat.le_of_lt ((Rat.lt_div_iff hP0).2 (by grind))
  have hu1 : (1 : Rat) / 2 ^ fmt.mantissaBits < 1 := (Rat.div_lt_iff hP0).2 (by grind)
  have hr0 : (0 : Rat) ≤ (m : Rat) * 2 ^ e :=
    Rat.mul_nonneg (by exact_mod_cast Nat.zero_le m) (Rat.le_of_lt (two_zpow_pos e))
  rcases acc with _ | (_ | _ | _)
  · simp only [DescribesSq] at hd
    obtain ⟨h1, h2⟩ := hrel _ rfl
    exact sq_bounds_of_interval (a := (q : Rat) * 2 ^ t) (b := (q : Rat) * 2 ^ t) hu0
      (Rat.le_of_lt hu1) hr0 (by rw [hd]; exact Rat.le_refl) (by rw [hd]; exact Rat.le_refl) h2 h1
      hqt
  · simp only [DescribesSq] at hd
    have hab : (q : Rat) * 2 ^ t < (2 * (q : Rat) + 1) * 2 ^ t / 2 := by grind
    have h1 := le_of_forall_lt_le hab (by grind) fun w h₁ h₂ =>
      (hrel w ⟨h₁, by grind, by grind⟩).2
    have h2 := ge_of_forall_lt_ge hab (by grind) fun w h₁ h₂ =>
      (hrel w ⟨h₁, by grind, by grind⟩).1
    exact sq_bounds_of_interval (a := (q : Rat) * 2 ^ t) (b := (2 * (q : Rat) + 1) * 2 ^ t / 2)
      hu0 (Rat.le_of_lt hu1) hr0 (by grind) (by grind) h1 h2 (by grind)
  · exact hd.elim
  · simp only [DescribesSq] at hd
    have hab : (2 * (q : Rat) + 1) * 2 ^ t / 2 < ((q : Rat) + 1) * 2 ^ t := by grind
    have h1 := le_of_forall_lt_le hab (by grind) fun w h₁ h₂ =>
      (hrel w ⟨by grind, h₂, by grind⟩).2
    have h2 := ge_of_forall_lt_ge hab (by grind) fun w h₁ h₂ =>
      (hrel w ⟨by grind, h₂, by grind⟩).1
    have ha0 : (0 : Rat) ≤ (2 * (q : Rat) + 1) * 2 ^ t / 2 := by grind
    exact sq_bounds_of_interval (a := (2 * (q : Rat) + 1) * 2 ^ t / 2)
      (b := ((q : Rat) + 1) * 2 ^ t) hu0 (Rat.le_of_lt hu1) hr0 (by grind) (by grind) h1 h2
      (by grind)

/-- **Square root, zero result**, on squares. At `rne`, the square root of a positive finite
operand `x` gives a zero only when `x` is at most the square of half the least subnormal
magnitude: every value the cut describes is at most that half (`roundAcc_rne_zero`), and so is
the root. -/
theorem sqrt_rne_zero {cfg : Config} {fmt : Format} {x : Bits fmt} {s : Sign} {m₁ : Nat}
    {e₁ : Int} {h₁ : 0 < m₁} (hx : unpack fmt x = .finite .positive m₁ e₁ h₁)
    (hr : (sqrt cfg fmt .rne x).val = .zero s) :
    (m₁ : Rat) * 2 ^ e₁ ≤ (2 ^ fmt.minExponent / 2) ^ 2 := by
  obtain ⟨q, t, acc, tiny, hd, hc, hv⟩ := sqrt_rne_val (cfg := cfg) hx
  have hz : ∀ w, Describes w q t acc → w ≤ 2 ^ fmt.minExponent / 2 := fun w hw =>
    roundAcc_rne_zero hw (Or.inr hc) (hv.symm.trans hr)
  generalize (m₁ : Rat) * 2 ^ e₁ = X at hd ⊢
  generalize (2 : Rat) ^ fmt.minExponent / 2 = z at hz ⊢
  have hpt := two_zpow_pos t
  have hq0 : (0 : Rat) ≤ q := by exact_mod_cast Nat.zero_le q
  have hqt : (0 : Rat) ≤ (q : Rat) * 2 ^ t := Rat.mul_nonneg hq0 (Rat.le_of_lt hpt)
  rcases acc with _ | (_ | _ | _)
  · simp only [DescribesSq] at hd
    rw [hd]
    exact sq_le_sq_of_le hqt (hz _ rfl)
  · simp only [DescribesSq] at hd
    have hab : (q : Rat) * 2 ^ t < (2 * (q : Rat) + 1) * 2 ^ t / 2 := by grind
    have hb := ge_of_forall_lt_ge hab (r := z) (c := 1) (by decide) fun w h₁ h₂ => by
      have := hz w ⟨h₁, by grind, by grind⟩
      grind
    have := sq_le_sq_of_le (by grind) (by grind : (2 * (q : Rat) + 1) * 2 ^ t / 2 ≤ z)
    grind
  · exact hd.elim
  · simp only [DescribesSq] at hd
    have hab : (2 * (q : Rat) + 1) * 2 ^ t / 2 < ((q : Rat) + 1) * 2 ^ t := by grind
    have hb := ge_of_forall_lt_ge hab (r := z) (c := 1) (by decide) fun w h₁ h₂ => by
      have := hz w ⟨by grind, h₂, by grind⟩
      grind
    have := sq_le_sq_of_le (by grind) (by grind : ((q : Rat) + 1) * 2 ^ t ≤ z)
    grind

/-- **Square root, infinite result**, on squares. At `rne`, the square root of a positive
finite operand `x` overflows only when `x` is at least the square of the overflow threshold,
`overflowThreshold fmt`: every value the cut describes is at least that threshold
(`roundAcc_rne_overflow`), and so is the root. -/
theorem sqrt_rne_overflow {cfg : Config} {fmt : Format} {x : Bits fmt} {s : Sign} {m₁ : Nat}
    {e₁ : Int} {h₁ : 0 < m₁} (hx : unpack fmt x = .finite .positive m₁ e₁ h₁)
    (hr : (sqrt cfg fmt .rne x).val = .infinity s) :
    overflowThreshold fmt ^ 2 ≤ (m₁ : Rat) * 2 ^ e₁ := by
  obtain ⟨q, t, acc, tiny, hd, hc, hv⟩ := sqrt_rne_val (cfg := cfg) hx
  have hz : ∀ w, Describes w q t acc → overflowThreshold fmt ≤ w := fun w hw =>
    roundAcc_rne_overflow hw hc (hv.symm.trans hr)
  have hM : 0 ≤ overflowThreshold fmt := by
    have := one_lt_maxMagnitude fmt
    have := maxMagnitude_lt_overflowThreshold fmt
    grind
  generalize (m₁ : Rat) * 2 ^ e₁ = X at hd ⊢
  generalize overflowThreshold fmt = M at hz hM ⊢
  have hpt := two_zpow_pos t
  have hq0 : (0 : Rat) ≤ q := by exact_mod_cast Nat.zero_le q
  have hqt : (0 : Rat) ≤ (q : Rat) * 2 ^ t := Rat.mul_nonneg hq0 (Rat.le_of_lt hpt)
  rcases acc with _ | (_ | _ | _)
  · simp only [DescribesSq] at hd
    rw [hd]
    exact sq_le_sq_of_le hM (hz _ rfl)
  · simp only [DescribesSq] at hd
    have hab : (q : Rat) * 2 ^ t < (2 * (q : Rat) + 1) * 2 ^ t / 2 := by grind
    have ha := le_of_forall_lt_le hab (r := M) (c := 1) (by decide) fun w h₁ h₂ => by
      have := hz w ⟨h₁, by grind, by grind⟩
      grind
    have := sq_le_sq_of_le hM (by grind : M ≤ (q : Rat) * 2 ^ t)
    grind
  · exact hd.elim
  · simp only [DescribesSq] at hd
    have hab : (2 * (q : Rat) + 1) * 2 ^ t / 2 < ((q : Rat) + 1) * 2 ^ t := by grind
    have ha := le_of_forall_lt_le hab (r := M) (c := 1) (by decide) fun w h₁ h₂ => by
      have := hz w ⟨by grind, h₂, by grind⟩
      grind
    have := sq_le_sq_of_le hM (by grind : M ≤ (2 * (q : Rat) + 1) * 2 ^ t / 2)
    grind

/-! ## Cuts of a value the format represents

What `FVM.Libraries.IEEEFloat.Exact` needs to show that rounding returns a value of the format: a
cut of such a value reads its position, and at the value's own last place it drops nothing. -/

/-- **A cut at a multiple of its unit is exact.** Provisional: a step of the exactness of rounding
on values of the format (`FVM.Libraries.IEEEFloat.Exact`). A cut `(m, e, acc)` of `n · 2^e`, a
multiple of the cut's unit `2^e`, drops nothing: `acc` is exact and `m = n`. -/
theorem Describes.exact_of_multiple {n m : Nat} {e : Int} {acc : Accuracy}
    (h : Describes ((n : Rat) * 2 ^ e) m e acc) : acc = .exact ∧ m = n := by
  have hpos := two_zpow_pos e
  rcases acc with _ | o
  · refine ⟨rfl, ?_⟩
    simp only [Describes] at h
    have : (n : Rat) = m := eq_of_mul_left_eq hpos (by grind)
    exact_mod_cast this.symm
  · have h1 := (Rat.mul_lt_mul_left hpos).1 (by have := h.1; grind : (2 : Rat) ^ e * m < 2 ^ e * n)
    have h2 := (Rat.mul_lt_mul_left hpos).1
      (by have := h.2.1; grind : (2 : Rat) ^ e * n < 2 ^ e * ((m : Rat) + 1))
    have h1' : m < n := by exact_mod_cast h1
    have h2' : n < m + 1 := by exact_mod_cast h2
    omega

/-- **A cut of a value at or above the least subnormal magnitude is not zero.** Provisional: a
step of the exactness of rounding on values of the format (`FVM.Libraries.IEEEFloat.Exact`). A
cut that only drops bits of `n · 2^t`, `n > 0` and `t` at least `minExponent`, has a non-zero
significand: a zero one would put the value below `2^e`, and `e` at most `minExponent`. -/
theorem Describes.significand_pos {fmt : Format} {n m : Nat} {t e : Int} {acc : Accuracy}
    (h : Describes ((n : Rat) * 2 ^ t) m e acc) (hn : 0 < n) (ht : fmt.minExponent ≤ t)
    (hcut : e ≤ fmt.targetExponent (totalExponent m e)) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    have hp : 2 ≤ fmt.mantissaBits := by
      have := fmt.hm; simp only [Format.mantissaBits]; omega
    simp only [targetExponent_def, totalExponent_def, Nat.log2_zero] at hcut
    have h1 := h.bounds.2
    have h2 := two_zpow_le_two_zpow (by omega : e ≤ t)
    have h3 : (1 : Rat) ≤ n := by exact_mod_cast hn
    have := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt (two_zpow_pos t))
    grind
  · exact h0

/-- **A cut has the position of the value it cuts.** Provisional: a step of the exactness of
rounding on values of the format (`FVM.Libraries.IEEEFloat.Exact`). A cut `(m, e, acc)`, `m > 0`,
of `n · 2^t`, `n > 0`, has its top bit where the value has its own: the value lies in
`[m · 2^e, (m + 1) · 2^e)`, which no power of two splits but at its lower end. -/
theorem totalExponent_eq_of_describes {n m : Nat} {t e : Int} {acc : Accuracy}
    (h : Describes ((n : Rat) * 2 ^ t) m e acc) (hm : 0 < m) (hn : 0 < n) :
    totalExponent m e = totalExponent n t := by
  have hpos := two_zpow_pos t
  have hb := h.bounds
  have hup : (n : Rat) * 2 ^ t < 2 ^ totalExponent n t := by
    rw [totalExponent_def, show (Nat.log2 n : Int) + 1 + t = t + ((Nat.log2 n + 1 : Nat) : Int)
      by omega, two_zpow_add_nat]
    have : (n : Rat) < 2 ^ (Nat.log2 n + 1) := by exact_mod_cast Nat.lt_log2_self
    have := (Rat.mul_lt_mul_left hpos).2 this
    grind
  have hlow := two_zpow_log2_le n t hn
  have h1 := totalExponent_le hm (by grind : (m : Rat) * 2 ^ e < 2 ^ totalExponent n t)
  have h2 := le_totalExponent (by grind :
    (2 : Rat) ^ ((Nat.log2 n : Int) + t) < ((m : Rat) + 1) * 2 ^ e)
  have := totalExponent_def n t
  omega

/-- **A cut on squares of a square is a cut of its root.** Provisional: a step of the exactness of
the square root on values of the format (`FVM.Libraries.IEEEFloat.Exact`). For a nonnegative
rational `w`, a cut that describes `w` on squares (`DescribesSq` of `w²`) describes `w`: squaring
keeps the order of nonnegative numbers, so the comparisons on squares are those on roots. -/
theorem DescribesSq.describes {w : Rat} {q : Nat} {t : Int} {acc : Accuracy} (hw : 0 ≤ w)
    (h : DescribesSq (w ^ 2) q t acc) : Describes w q t acc := by
  have hpt := two_zpow_pos t
  have hq0 : (0 : Rat) ≤ q := by exact_mod_cast Nat.zero_le q
  have hqt : (0 : Rat) ≤ (q : Rat) * 2 ^ t := Rat.mul_nonneg hq0 (Rat.le_of_lt hpt)
  have lt_of_sq : ∀ {a b : Rat}, 0 ≤ b → a ^ 2 < b ^ 2 → a < b := fun {a b} hb hab =>
    Classical.byContradiction fun hn => by
      have := sq_le_sq_of_le hb (Rat.not_lt.1 hn)
      grind
  rcases acc with _ | (_ | _ | _)
  · simp only [DescribesSq] at h
    show w = (q : Rat) * 2 ^ t
    have h1 : ¬ w < (q : Rat) * 2 ^ t := fun hl => by have := sq_lt_sq_of_lt hw hl; grind
    have h2 : ¬ (q : Rat) * 2 ^ t < w := fun hg => by have := sq_lt_sq_of_lt hqt hg; grind
    exact Rat.le_antisymm (Rat.not_lt.1 h2) (Rat.not_lt.1 h1)
  · simp only [DescribesSq] at h
    have h1 := lt_of_sq hw h.1
    have h2 := lt_of_sq (by grind) (by grind : (2 * w) ^ 2 < ((2 * (q : Rat) + 1) * 2 ^ t) ^ 2)
    refine ⟨h1, by grind, h2⟩
  · exact h.elim
  · simp only [DescribesSq] at h
    have h1 := lt_of_sq (by grind) (by grind : ((2 * (q : Rat) + 1) * 2 ^ t) ^ 2 < (2 * w) ^ 2)
    have h2 := lt_of_sq (by grind) h.2
    refine ⟨by grind, h2, by grind⟩

end FVM.IEEEFloat
