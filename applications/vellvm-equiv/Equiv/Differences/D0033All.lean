import Equiv.Differences.D0033
import Equiv.Ops.FloatRound

/-! # D-0033 for every input: `ItofpAgreeIff` (DIFFERENCES.md, D-0033)

`ItofpAgreeIff` (stated in `Equiv/Differences/D0033.lean`) is proved here: `itofp_agree_iff`.
For every width `w ≥ 1` and every `w`-bit operand `x`, Vellvm's `uitofp`/`sitofp` to `float` or
`double` gives the same bits as LLVM2Lean's iff `x` is inside the 32-bit (`float`) or 64-bit
(`double`) range Vellvm reduces it to (`disagrees` is false).

**The two sides.** Both are the round-to-nearest-even of an integer `z`:
`Rb fmt z = pack fmt (normalize fmt z 0 +)` (Lean core's `Float.Model.UnpackedFloat`).
- Vellvm (`vellvm_uitofp_float` etc., D0033.lean): `BofZ` = `binary_normalize mode_NE z 0`
  (Vellvm/Numeric/IEEE754_extra.lean:106-108, Floats.lean:340-351, 491-501) of the integer reduced
  modulo 2^k (`k` = 32 or 64; signed or unsigned). The rounding bridge
  `Equiv.Ops.FloatRound.Proofs.normalize_agree_p` and `pack_toUnpacked64_p`/`32_p`
  give `v_bits`: its bits are `Rb fmt (reduced z)`.
- LLVM2Lean (`FP.itofp`, LLVM2Lean/IR/Value/Float/Basic.lean:321-322): `IEEEFloat.ofInt .rne` of
  `x` itself, which is `Rb fmt x` by FVM's `ofInt_rne` (FVM/Libraries/IEEEFloat/Agree.lean:170);
  `l_bits`.

**The rounding facts** (section *Rounding integers*). `round_int`: rounding a positive integer
`N` gives a normal mantissa, and when the exponent is ≥ 0 its value is in `[2^L, 2^(L+1)]`
(`L = log2 N`) and within half an ulp of `N`. `sep`: if `A < 2^k` and `X ≥ A + 2^k` (`k` at
least the precision + 1 and at most the exponent bias), the two rounded values pack to different
bits (they could only be equal at `2^k`, which the half-ulp bounds exclude). `Rb_ne`: an integer
`a` with `|a| < 2^k` and a different nonzero `b ≡ a (mod 2^k)` round to different bits (sign bit,
zero, or `sep`).

**Assembly** (section *The characterisation for every input*). `v_uf`/`v_ud`/`v_sf`/`v_sd` and
`l_eq` reduce both sides to `Rb`: Vellvm's to `Rb fmt a` with `a = x % 2^k` (unsigned) or
`x.bmod 2^k` (signed), LLVM2Lean's to `Rb fmt x`. Inside the range `a = x`, so the bits are equal.
Outside it, `a` has `|a| < 2^k` and differs from `x` by a nonzero multiple of 2^k, so `Rb_iff`
(from `Rb_ne`, with `k` = 32 for `float`: 25 ≤ 32 ≤ 127; 64 for `double`: 54 ≤ 64 ≤ 1023) gives
different bits.
-/

namespace Equiv.Differences.D0033All
open Float.Model (Format UnpackedFloat)
open Float.Model Float.Model.UnpackedFloat
open Equiv.Bridge.Float (toUnpacked toBits64 toBits32)
open Equiv.Ops.FloatRound.Proofs (packComponents_toNat)

/-! ## Rounding integers -/

theorem mod2 (R P : Nat) (h : 2 * R < P) : 2 * R % P = 2 * R := Nat.mod_eq_of_lt h
theorem mod2' (R P : Nat) (h1 : P ≤ 2 * R) (h2 : 2 * R < 2 * P) : 2 * R % P = 2 * R - P := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- After shifting out `n` bits: `mantissa = N / 2^n`, round bit = top dropped bit, sticky = any
lower dropped bit (`R = N % 2^n`: round iff `2^n ≤ 2R`; sticky iff `2R % 2^n ≠ 0`). -/
def Inv (N n : Nat) (em : ExtendedMantissa) : Prop :=
  em.mantissa = N / 2 ^ n ∧
  em.roundBit = decide (2 ^ n ≤ 2 * (N % 2 ^ n)) ∧
  em.stickyBit = decide (2 * (N % 2 ^ n) % 2 ^ n ≠ 0)

theorem inv_zero (N : Nat) : Inv N 0 ⟨N, false, false⟩ := by
  simp [Inv, Nat.mod_one]

theorem inv_succ (N n : Nat) (em : ExtendedMantissa) (h : Inv N n em) :
    Inv N (n + 1) em.shiftRightOne := by
  obtain ⟨m, r, s⟩ := em
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2 h3
  unfold Inv
  simp only [ExtendedMantissa.shiftRightOne]
  have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hms : N % 2 ^ (n + 1) = N % 2 ^ n + 2 ^ n * (N / 2 ^ n % 2) := Nat.mod_pow_succ
  have hdd : N / 2 ^ (n + 1) = N / 2 ^ n / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hP : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  generalize hR : N % 2 ^ n = R at *
  generalize hq : N / 2 ^ n = q at *
  have hlt : R < 2 ^ n := by rw [← hR]; exact Nat.mod_lt _ hp
  rw [hms, hdd, hP]
  generalize hPP : 2 ^ n = P at *
  have hb : q % 2 = 0 ∨ q % 2 = 1 := by omega
  refine ⟨rfl, ?_, ?_⟩
  · rcases hb with hb | hb <;> simp [hb] <;> omega
  · have e : 2 * (R + P * (q % 2)) % (2 * P) = 2 * R := by
      rcases hb with hb | hb <;> simp [hb]
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show 2 * (R + P) = 2 * R + 2 * P by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [e]
    by_cases h0 : R = 0
    · subst h0; simp; omega
    · by_cases hc : P ≤ 2 * R
      · simp [hc]; omega
      · rw [mod2 R P (by omega)]; simp; omega

theorem inv_shift (N n : Nat) : Inv N n ((⟨N, false, false⟩ : ExtendedMantissa) >>> n) := by
  induction n with
  | zero => exact inv_zero N
  | succ n ih =>
    show Inv N (n + 1) (Nat.repeat ExtendedMantissa.shiftRightOne (n + 1) _)
    exact inv_succ N n _ ih

/-- Round to nearest: the result is `q` or `q+1` and within half an ulp. -/
theorem rounded_bound (N n : Nat) (em : ExtendedMantissa) (h : Inv N n em) :
    (em.roundedMantissa = N / 2 ^ n ∨ em.roundedMantissa = N / 2 ^ n + 1) ∧
    2 * (em.roundedMantissa * 2 ^ n) ≤ 2 * N + 2 ^ n ∧
    2 * N ≤ 2 * (em.roundedMantissa * 2 ^ n) + 2 ^ n := by
  obtain ⟨m, r, s⟩ := em
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  subst h1 h2 h3
  have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hdm : N / 2 ^ n * 2 ^ n + N % 2 ^ n = N := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod N (2 ^ n)
  have hlt : N % 2 ^ n < 2 ^ n := Nat.mod_lt _ hp
  generalize N % 2 ^ n = R at *
  generalize N / 2 ^ n = q at *
  generalize 2 ^ n = P at *
  have hq1 : (q + 1) * P = q * P + P := Nat.succ_mul q P
  have hq2 : (q + q % 2) * P = q * P + q % 2 * P := Nat.add_mul q (q % 2) P
  have hb : q % 2 = 0 ∨ q % 2 = 1 := by omega
  by_cases hc : P ≤ 2 * R
  · have e := mod2' R P hc (by omega)
    by_cases hs : 2 * R - P = 0
    · simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
        Accuracy.roundToNearestEven, hc, e, hs]
      rcases hb with hb | hb <;> simp [hb] at hq2 ⊢ <;> omega
    · simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
        Accuracy.roundToNearestEven, hc, e, hs]
      omega
  · have e := mod2 R P (by omega)
    by_cases hs : 2 * R = 0
    · have hP0 : P ≠ 0 := by omega
      simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
        Accuracy.roundToNearestEven, hs, hP0]
      omega
    · simp [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
        Accuracy.roundToNearestEven, hc, e, hs]
      omega


theorem two_le_pow_e (spec : Format) : 2 ≤ (2:Int) ^ (spec.exponentBits - 1) := by
  have he := spec.he
  have : (2:Nat) ≤ 2 ^ (spec.exponentBits - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (spec.exponentBits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast this

theorem target_of (spec : Format) (M : Nat) (e : Int) (h : 1 ≤ (M.log2 : Int) + 1 + e) :
    spec.targetExponent (totalExponent M e) = (M.log2 : Int) + 1 + e - spec.mantissaBits := by
  have := two_le_pow_e spec
  simp only [Format.targetExponent, Format.minExponent, totalExponent]
  omega

theorem dec_nonneg (N : Nat) (T : Int) (hT : 0 ≤ T) : decreaseExponent N 0 T = (N, 0) := by
  simp only [decreaseExponent]
  rw [show (0 - T).toNat = 0 by omega]; simp

theorem dec_nonpos (N : Nat) (T : Int) (hT : T ≤ 0) :
    decreaseExponent N 0 T = (N * 2 ^ (-T).toNat, T) := by
  simp only [decreaseExponent, Nat.shiftLeft_eq]
  rw [show (0 - T).toNat = (-T).toNat by omega]
  simp; omega

theorem stt (spec : Format) (M : Nat) (e : Int) :
    shiftToTargetExponent spec M e .exact =
      ((⟨M, false, false⟩ : ExtendedMantissa) >>> (spec.targetExponent (totalExponent M e) - e).toNat,
        e + ((spec.targetExponent (totalExponent M e) - e).toNat : Int)) := rfl

theorem shr0 (em : ExtendedMantissa) : em >>> (0:Nat) = em := rfl
theorem shr1 (em : ExtendedMantissa) : em >>> (1:Nat) = em.shiftRightOne := rfl


theorem rwa_eq (spec : Format) (s : Sign) (M : Nat) (e : Int) (em1 em2 : ExtendedMantissa) (e1 e2 : Int)
    (h1 : shiftToTargetExponent spec M e .exact = (em1, e1))
    (h2 : shiftToTargetExponent spec em1.roundedMantissa e1 .exact = (em2, e2))
    (hm : 0 < em2.mantissa) :
    roundWithAccuracy spec s M e .exact = .finite s em2.mantissa e2 hm := by
  unfold roundWithAccuracy
  rw [h1]; dsimp only; rw [h2]; dsimp only
  rw [dif_neg (by omega)]

theorem round_eq (spec : Format) (s : Sign) (N : Nat) :
    round spec s N 0 = roundWithAccuracy spec s
      (decreaseExponent N 0 (spec.targetExponent (totalExponent N 0))).1
      (decreaseExponent N 0 (spec.targetExponent (totalExponent N 0))).2 .exact := rfl


theorem log2_bounds (N : Nat) (hN : 0 < N) : 2 ^ N.log2 ≤ N ∧ N < 2 ^ (N.log2 + 1) :=
  ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩

theorem log2_of_bounds (M k : Nat) (h1 : 2 ^ k ≤ M) (h2 : M < 2 ^ (k + 1)) : M.log2 = k :=
  (Nat.log2_eq_iff (by have := Nat.pow_pos (n := k) (show 0 < 2 by decide); omega)).2 ⟨h1, h2⟩

/-- **Rounding a positive integer** (`round spec s N 0`): a normal finite float with mantissa
`m ∈ [2^(p-1), 2^p)` and exponent `e ≥ log2 N + 1 - p`; when `e ≥ 0` its value `m·2^e` lies in
`[2^L, 2^(L+1)]` and within half an ulp (`2^(L+1-p)`) of `N` (`L = log2 N`). -/
theorem round_int (spec : Format) (s : Sign) (N : Nat) (hN : 0 < N) :
    ∃ m e, ∃ hm : 0 < m, round spec s N 0 = .finite s m e hm ∧
      2 ^ (spec.mantissaBits - 1) ≤ m ∧ m < 2 ^ spec.mantissaBits ∧
      (N.log2 : Int) + 1 - spec.mantissaBits ≤ e ∧
      (0 ≤ e → spec.mantissaBits ≤ N.log2 + 1 ∧
        2 ^ N.log2 ≤ m * 2 ^ e.toNat ∧ m * 2 ^ e.toNat ≤ 2 ^ (N.log2 + 1) ∧
        2 * (m * 2 ^ e.toNat) ≤ 2 * N + 2 ^ (N.log2 + 1 - spec.mantissaBits) ∧
        2 * N ≤ 2 * (m * 2 ^ e.toNat) + 2 ^ (N.log2 + 1 - spec.mantissaBits)) := by
  have hp1 : 1 ≤ spec.mantissaBitsWithoutImplicit := spec.hm
  have hpd : spec.mantissaBits = spec.mantissaBitsWithoutImplicit + 1 := by
    simp only [Format.mantissaBits]; omega
  generalize hP : spec.mantissaBits = p at *
  obtain ⟨hL1, hL2⟩ := log2_bounds N hN
  generalize hL : N.log2 = L at *
  rw [round_eq]
  by_cases hT : p ≤ L + 1
  · -- the integer has at least p digits: shift right by n = L + 1 - p, round
    have ht := target_of spec N 0 (by rw [hL]; omega)
    rw [hL, hP] at ht
    rw [dec_nonneg N _ (by rw [ht]; omega)]
    dsimp only
    generalize hn : L + 1 - p = n
    have hs1 := stt spec N 0
    rw [ht, show ((L:Int) + 1 + 0 - p - 0).toNat = n by omega] at hs1
    have hI := inv_shift N n
    generalize hem1 : (⟨N, false, false⟩ : ExtendedMantissa) >>> n = em1 at hI hs1
    obtain ⟨hr1, hr2, hr3⟩ := rounded_bound N n em1 hI
    have hpn : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hq1 : 2 ^ (p - 1) ≤ N / 2 ^ n := by
      rw [Nat.le_div_iff_mul_le hpn, ← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hL1
    have hq2 : N / 2 ^ n < 2 ^ p := by
      rw [Nat.div_lt_iff_lt_mul hpn, ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hpp : 2 ^ p = 2 * 2 ^ (p - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hLp : 2 ^ (L + 1) = 2 ^ p * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
    have hLp' : 2 ^ L = 2 ^ (p - 1) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
    generalize hr : em1.roundedMantissa = r at hr1 hr2 hr3
    by_cases hrp : r < 2 ^ p
    · -- no carry: the second shift is by 0
      have hlr : r.log2 = p - 1 := log2_of_bounds r (p - 1) (by omega) (by rw [show p - 1 + 1 = p by omega]; exact hrp)
      have ht2 := target_of spec r (0 + (n : Int)) (by omega)
      rw [hlr, hP] at ht2
      have hs2 := stt spec r (0 + (n : Int))
      rw [ht2, show ((((p - 1 : Nat) : Int) + 1 + (0 + (n:Int)) - p - (0 + (n:Int)))).toNat = 0 by omega, shr0] at hs2
      have hm : 0 < (⟨r, false, false⟩ : ExtendedMantissa).mantissa := by show 0 < r; omega
      rw [rwa_eq spec s N 0 em1 _ _ _ hs1 (by rw [hr]; exact hs2) hm]
      refine ⟨r, _, hm, rfl, by omega, hrp, by omega, fun _ => ?_⟩
      have e0 : ((0:Int) + (n:Int) + ((0:Nat):Int)).toNat = n := by omega
      rw [e0]
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [hLp']; exact Nat.mul_le_mul_right _ (by omega)
      · rw [hLp]; exact Nat.mul_le_mul_right _ (by omega)
      · first | exact hr2 | (rw [show L + 1 - p = n by omega]; exact hr2)
      · first | exact hr3 | (rw [show L + 1 - p = n by omega]; exact hr3)
    · -- carry: r = 2^p, the second shift is by 1
      have hr' : r = 2 ^ p := by
        rcases hr1 with h | h <;> omega
      have hlr : r.log2 = p := by rw [hr']; exact Nat.log2_two_pow
      have ht2 := target_of spec r (0 + (n : Int)) (by omega)
      rw [hlr, hP] at ht2
      have hs2 := stt spec r (0 + (n : Int))
      rw [ht2, show (((p : Nat) : Int) + 1 + (0 + (n:Int)) - p - (0 + (n:Int))).toNat = 1 by omega, shr1] at hs2
      have hmm : (ExtendedMantissa.shiftRightOne ⟨r, false, false⟩).mantissa = 2 ^ (p - 1) := by
        show r / 2 = _; rw [hr', hpp]; omega
      have hm : 0 < (ExtendedMantissa.shiftRightOne ⟨r, false, false⟩).mantissa := by
        rw [hmm]; exact Nat.pow_pos (by decide)
      rw [rwa_eq spec s N 0 em1 _ _ _ hs1 (by rw [hr]; exact hs2) hm]
      refine ⟨_, _, hm, rfl, by rw [hmm]; exact Nat.le_refl _, by rw [hmm]; omega, by omega, fun _ => ?_⟩
      rw [hmm]
      have e1 : ((0:Int) + (n : Int) + ((1 : Nat) : Int)).toNat = n + 1 := by omega
      rw [e1]
      have hx : 2 ^ (p - 1) * 2 ^ (n + 1) = 2 ^ p * 2 ^ n := by
        rw [Nat.pow_succ, hpp]; rw [Nat.mul_comm (2 ^ n) 2, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (p-1)) 2]
      rw [hx]
      rw [hr'] at hr2 hr3
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [hLp', hpp, Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
      · rw [hLp]; exact Nat.le_refl _
      · first | exact hr2 | (rw [show L + 1 - p = n by omega]; exact hr2)
      · first | exact hr3 | (rw [show L + 1 - p = n by omega]; exact hr3)
  · -- fewer than p digits: exact, shifted left
    have ht := target_of spec N 0 (by rw [hL]; omega)
    rw [hL, hP] at ht
    rw [dec_nonpos N _ (by rw [ht]; omega)]
    dsimp only
    generalize hk : p - (L + 1) = k
    rw [ht, show (-((L:Int) + 1 + 0 - p)).toNat = k by omega]
    have hM1 : 2 ^ (p - 1) ≤ N * 2 ^ k := by
      rw [show p - 1 = L + k by omega, Nat.pow_add]; exact Nat.mul_le_mul_right _ hL1
    have hM2 : N * 2 ^ k < 2 ^ p := by
      rw [show p = (L + 1) + k by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hL2 (Nat.pow_pos (by decide))
    have hlM : (N * 2 ^ k).log2 = p - 1 :=
      log2_of_bounds _ _ hM1 (by rw [show p - 1 + 1 = p by omega]; exact hM2)
    have ht2 := target_of spec (N * 2 ^ k) ((L:Int) + 1 + 0 - p) (by rw [hlM]; omega)
    rw [hlM, hP] at ht2
    have hs1 := stt spec (N * 2 ^ k) ((L:Int) + 1 + 0 - p)
    rw [ht2, show ((((p - 1 : Nat) : Int) + 1 + ((L:Int) + 1 + 0 - p) - p - ((L:Int) + 1 + 0 - p))).toNat = 0 by omega, shr0] at hs1
    have hm : 0 < (⟨N * 2 ^ k, false, false⟩ : ExtendedMantissa).mantissa := by
      show 0 < N * 2 ^ k; exact Nat.mul_pos hN (Nat.pow_pos (by decide))
    have hs2 : shiftToTargetExponent spec (⟨N * 2 ^ k, false, false⟩ : ExtendedMantissa).roundedMantissa
        ((L:Int) + 1 + 0 - p + ((0:Nat):Int)) .exact = (⟨N * 2 ^ k, false, false⟩, (L:Int) + 1 + 0 - p + ((0:Nat):Int) + ((0:Nat):Int)) := by
      show shiftToTargetExponent spec (N * 2 ^ k) _ .exact = _
      have h0 : (L:Int) + 1 + 0 - p + ((0:Nat):Int) = (L:Int) + 1 + 0 - p := by omega
      rw [h0, hs1]
    rw [rwa_eq spec s _ _ _ _ _ _ hs1 hs2 hm]
    exact ⟨_, _, hm, rfl, hM1, hM2, by omega, fun h => by omega⟩


theorem uniq (B B' r r' Q : Nat) (hr : r < Q) (hr' : r' < Q) (h : B * Q + r = B' * Q + r') :
    B = B' ∧ r = r' := by
  rcases Nat.lt_trichotomy B B' with hl | he | hl
  · exfalso
    have : (B + 1) * Q ≤ B' * Q := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at this; omega
  · subst he; omega
  · exfalso
    have : (B' + 1) * Q ≤ B * Q := Nat.mul_le_mul_right _ hl
    rw [Nat.succ_mul] at this; omega

theorem negone_toNat (n : Nat) : (-1#n).toNat = 2 ^ n - 1 := by
  rw [BitVec.toNat_neg]
  have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
  rcases n with _ | n
  · simp
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)),
      Nat.mod_eq_of_lt (by omega)]

/-- The bits of a normal-mantissa finite float. -/
theorem pack_fin (spec : Format) (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (h1 : 2 ^ spec.mantissaBitsWithoutImplicit ≤ m) (h2 : m < 2 ^ (spec.mantissaBitsWithoutImplicit + 1)) :
    (UnpackedFloat.pack spec (.finite s m e hm)).toNat =
      s.toBitVec.toNat * 2 ^ (spec.exponentBits + spec.mantissaBitsWithoutImplicit) +
      (if 2 ^ spec.exponentBits ≤ (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 1
       then (2 ^ spec.exponentBits - 1) * 2 ^ spec.mantissaBitsWithoutImplicit
       else (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat *
          2 ^ spec.mantissaBitsWithoutImplicit + (m - 2 ^ spec.mantissaBitsWithoutImplicit)) := by
  have hl : m.log2 = spec.mantissaBitsWithoutImplicit := log2_of_bounds _ _ h1 h2
  have hq : 2 ^ (spec.exponentBits + spec.mantissaBitsWithoutImplicit) =
      2 ^ spec.exponentBits * 2 ^ spec.mantissaBitsWithoutImplicit := Nat.pow_add ..
  generalize hB : (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat = B
  unfold UnpackedFloat.pack
  simp only [hB]
  split
  · simp only [UnpackedFloat.packedInfinity]
    rw [packComponents_toNat, negone_toNat, hq]; simp [Nat.add_mul, Nat.mul_assoc]
  · rename_i hB1
    rw [if_pos (by rw [hl]; simp [Format.mantissaBits]; omega), packComponents_toNat, hq]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have : m % 2 ^ spec.mantissaBitsWithoutImplicit = m - 2 ^ spec.mantissaBitsWithoutImplicit := by
      rw [Nat.pow_succ] at h2
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    rw [this]; simp [Nat.add_mul, Nat.mul_assoc]; omega


theorem fmt_facts (spec : Format) :
    spec.mantissaBits = spec.mantissaBitsWithoutImplicit + 1 ∧
    2 ^ spec.exponentBits = 2 * (spec.exponentBias + 1) ∧ 1 ≤ spec.exponentBias := by
  have he := spec.he
  have h2 : 2 ^ spec.exponentBits = 2 * 2 ^ (spec.exponentBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have h3 : 2 ≤ 2 ^ (spec.exponentBits - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Format.mantissaBits, Format.exponentBias]
  omega

/-- Two rounded positive integers, `A < 2^k` and `X ≥ A + 2^k`, with the same sign, pack to
different bits. -/
theorem sep (spec : Format) (s : Sign) (A X k : Nat) (hA : 0 < A) (hAk : A < 2 ^ k)
    (hX : A + 2 ^ k ≤ X) (hk1 : spec.mantissaBits + 1 ≤ k) (hk2 : k ≤ spec.exponentBias) :
    UnpackedFloat.pack spec (round spec s A 0) ≠ UnpackedFloat.pack spec (round spec s X 0) := by
  obtain ⟨hpd, heb, hb1⟩ := fmt_facts spec
  have hX0 : 0 < X := by omega
  obtain ⟨mA, eA, hmA, hrA, a1, a2, a3, a4⟩ := round_int spec s A hA
  obtain ⟨mX, eX, hmX, hrX, x1, x2, x3, x4⟩ := round_int spec s X hX0
  have hp1 : spec.mantissaBits - 1 = spec.mantissaBitsWithoutImplicit := by omega
  rw [hp1] at a1 x1
  rw [hpd] at a2 x2
  rw [hrA, hrX]
  intro h
  have h' := congrArg BitVec.toNat h
  rw [pack_fin spec s mA eA hmA a1 a2, pack_fin spec s mX eX hmX x1 x2] at h'
  have h'' := Nat.add_left_cancel h'
  have hmb' := spec.hm
  have hLA : A.log2 < k := (Nat.log2_lt (by omega)).2 hAk
  have hLX : k ≤ X.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  generalize spec.mantissaBitsWithoutImplicit = mb at *
  generalize spec.mantissaBits = p at *
  generalize spec.exponentBias = bias at *
  generalize spec.exponentBits = eb at *
  generalize A.log2 = LA at *
  generalize X.log2 = LX at *
  have hpos : 0 < 2 ^ mb := Nat.pow_pos (by decide)
  have heX : 0 ≤ eX := by omega
  -- A does not overflow: eA + mb ≤ k
  have hAe : eA + mb ≤ k := by
    by_cases he : 0 ≤ eA
    · obtain ⟨_, _, v2, _, _⟩ := a4 he
      have : 2 ^ (mb + eA.toNat) ≤ 2 ^ (LA + 1) := by
        rw [Nat.pow_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ a1) v2
      have := (Nat.pow_le_pow_iff_right (by decide)).1 this
      omega
    · omega
  have hnA : ¬ 2 ^ eb ≤ (eA + bias + mb).toNat + 1 := by omega
  rw [if_neg hnA] at h''

  have hr1 : mA - 2 ^ mb < 2 ^ mb := by rw [Nat.pow_succ] at a2; omega
  split at h''
  · have := (uniq _ (2 ^ eb - 1) _ 0 _ hr1 hpos (by rw [h'', Nat.add_zero])).1
    omega
  · have hr2 : mX - 2 ^ mb < 2 ^ mb := by rw [Nat.pow_succ] at x2; omega
    obtain ⟨hB, hm⟩ := uniq _ _ _ _ _ hr1 hr2 h''
    have hme : mA = mX := by omega
    have hee : eA = eX := by omega
    subst hme hee
    obtain ⟨_, v1, v2, v3, v4⟩ := a4 heX
    obtain ⟨_, w1, w2, w3, w4⟩ := x4 heX
    generalize mA * 2 ^ eA.toNat = V at *
    have hkX : 2 ^ k ≤ 2 ^ LX := Nat.pow_le_pow_right (by decide) hLX
    have hl1 : 2 ^ LX ≤ 2 ^ (LA + 1) := Nat.le_trans w1 v2
    have hl2 := (Nat.pow_le_pow_iff_right (by decide)).1 hl1
    have hLAk : LA + 1 = k := by omega
    have hLXk : LX = k := by omega
    subst hLXk
    rw [hLAk] at v2 v3
    have hV : V = 2 ^ LX := by omega
    subst hV
    -- the half-ulp bounds contradict X ≥ A + 2^k
    have hu1 : 2 ^ (LX + 1 - p) = 2 * 2 ^ (LX - p) := by
      rw [show LX + 1 - p = (LX - p) + 1 by omega, Nat.pow_succ]; omega
    have hu2 : 2 ^ (LA + 1 - p) = 2 ^ (LX - p) := by rw [hLAk]
    have hu3 : 2 ^ LX = 2 ^ (LX - p) * 2 ^ p := by
      rw [← Nat.pow_add]; congr 1; omega
    have hu4 : 4 ≤ 2 ^ p := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    try rw [hu2] at v3
    rw [hu1] at w4
    generalize 2 ^ (LX - p) = u at *
    have : 4 * u ≤ 2 ^ LX := by rw [hu3, Nat.mul_comm u]; exact Nat.mul_le_mul_right _ hu4
    omega


/-- The bits of a rounded positive integer: the sign bit on top, then something nonzero. -/
theorem pack_round_split (spec : Format) (s : Sign) (N : Nat) (hN : 0 < N) :
    ∃ r, 0 < r ∧ r < 2 ^ (spec.exponentBits + spec.mantissaBitsWithoutImplicit) ∧
      (UnpackedFloat.pack spec (round spec s N 0)).toNat =
        s.toBitVec.toNat * 2 ^ (spec.exponentBits + spec.mantissaBitsWithoutImplicit) + r := by
  obtain ⟨hpd, heb, hb1⟩ := fmt_facts spec
  obtain ⟨m, e, hm, hr, a1, a2, a3, a4⟩ := round_int spec s N hN
  have hp1 : spec.mantissaBits - 1 = spec.mantissaBitsWithoutImplicit := by omega
  rw [hp1] at a1; rw [hpd] at a2
  rw [hr, pack_fin spec s m e hm a1 a2]
  refine ⟨_, ?_, ?_, rfl⟩
  · have hq : 0 < 2 ^ spec.mantissaBitsWithoutImplicit := Nat.pow_pos (by decide)
    split
    · exact Nat.mul_pos (by omega) hq
    · have : 1 ≤ (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat := by
        have := spec.hm; omega
      have := Nat.mul_le_mul_right (2 ^ spec.mantissaBitsWithoutImplicit) this
      omega
  · rw [Nat.pow_add]
    have hq : 0 < 2 ^ spec.mantissaBitsWithoutImplicit := Nat.pow_pos (by decide)
    split
    · have : (2 ^ spec.exponentBits - 1) * 2 ^ spec.mantissaBitsWithoutImplicit <
          2 ^ spec.exponentBits * 2 ^ spec.mantissaBitsWithoutImplicit :=
        Nat.mul_lt_mul_of_pos_right (by omega) hq
      exact this
    · rename_i hB
      have hr1 : m - 2 ^ spec.mantissaBitsWithoutImplicit < 2 ^ spec.mantissaBitsWithoutImplicit := by
        rw [Nat.pow_succ] at a2; omega
      generalize (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat = B at *
      have : (B + 1) * 2 ^ spec.mantissaBitsWithoutImplicit ≤
          2 ^ spec.exponentBits * 2 ^ spec.mantissaBitsWithoutImplicit :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega

/-- The bits LLVM2Lean and Vellvm both produce for an integer `z` (as a natural). -/
def Rb (spec : Format) (z : Int) : Nat :=
  (UnpackedFloat.pack spec (UnpackedFloat.normalize spec z 0 .positive)).toNat

theorem Rb_zero (spec : Format) : Rb spec 0 = 0 := by
  simp only [Rb, UnpackedFloat.normalize]
  show (UnpackedFloat.pack spec (.zero .positive)).toNat = 0
  simp only [UnpackedFloat.pack, UnpackedFloat.packedZero]
  rw [packComponents_toNat]; simp [Sign.toBitVec]

theorem Rb_pos (spec : Format) (z : Int) (h : 0 < z) :
    Rb spec z = (UnpackedFloat.pack spec (round spec .positive z.toNat 0)).toNat := by
  simp only [Rb, UnpackedFloat.normalize]
  rw [show compare z 0 = .gt from Int.compare_eq_gt.mpr h]

theorem Rb_neg (spec : Format) (z : Int) (h : z < 0) :
    Rb spec z = (UnpackedFloat.pack spec (round spec .negative (-z).toNat 0)).toNat := by
  simp only [Rb, UnpackedFloat.normalize]
  rw [show compare z 0 = .lt from Int.compare_eq_lt.mpr h]

/-- An integer `a` with `|a| < 2^k` and a different nonzero `b ≡ a (mod 2^k)` round to different bits. -/
theorem Rb_ne (spec : Format) (k : Nat) (hk1 : spec.mantissaBits + 1 ≤ k) (hk2 : k ≤ spec.exponentBias)
    (a b : Int) (ha1 : -(2 ^ k : Int) < a) (ha2 : a < 2 ^ k) (hb : b ≠ 0) (hab : a ≠ b)
    (hmod : (b - a) % 2 ^ k = 0) : Rb spec a ≠ Rb spec b := by
  have hK : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
  obtain ⟨q, hq⟩ : ∃ q, b - a = 2 ^ k * q := ⟨(b - a) / 2 ^ k, by
    have := Int.emod_add_mul_ediv (b - a) (2 ^ k); omega⟩
  have hq0 : q ≠ 0 := by intro e; rw [e] at hq; simp at hq; omega
  have sgn1 : (Sign.negative).toBitVec.toNat = 1 := rfl
  have sgn0 : (Sign.positive).toBitVec.toNat = 0 := rfl
  have hpk : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have hqk : a + 2 ^ k ≤ b ∨ b + 2 ^ k ≤ a := by
    rcases Int.lt_or_gt_of_ne hq0 with h | h
    · right
      have : (2:Int) ^ k * q ≤ 2 ^ k * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · left
      have : (2:Int) ^ k * 1 ≤ 2 ^ k * q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  rcases Int.lt_or_gt_of_ne hb with hbn | hbp
  · obtain ⟨rb, rb1, rb2, hrb⟩ := pack_round_split spec .negative (-b).toNat (by omega)
    rw [Rb_neg spec b hbn]
    rcases Int.lt_trichotomy a 0 with han | hz | hap
    · rw [Rb_neg spec a han]
      have hX : (-a).toNat + 2 ^ k ≤ (-b).toNat := by omega
      have := sep spec .negative (-a).toNat (-b).toNat k (by omega) (by omega) hX hk1 hk2
      intro h; exact this (BitVec.eq_of_toNat_eq h)
    · subst hz; rw [Rb_zero, hrb, sgn1]; omega
    · obtain ⟨ra, ra1, ra2, hra⟩ := pack_round_split spec .positive a.toNat (by omega)
      rw [Rb_pos spec a hap, hra, hrb, sgn0, sgn1]; omega
  · obtain ⟨rb, rb1, rb2, hrb⟩ := pack_round_split spec .positive b.toNat (by omega)
    rw [Rb_pos spec b hbp]
    rcases Int.lt_trichotomy a 0 with han | hz | hap
    · obtain ⟨ra, ra1, ra2, hra⟩ := pack_round_split spec .negative (-a).toNat (by omega)
      rw [Rb_neg spec a han, hra, hrb, sgn0, sgn1]; omega
    · subst hz; rw [Rb_zero, hrb, sgn0]; omega
    · rw [Rb_pos spec a hap]
      have hX : a.toNat + 2 ^ k ≤ b.toNat := by omega
      have := sep spec .positive a.toNat b.toNat k (by omega) (by omega) hX hk1 hk2
      intro h; exact this (BitVec.eq_of_toNat_eq h)

/-! ## The two sides as `Rb` -/

theorem round_not_nan (spec : Format) (s : Sign) (N : Nat) (hN : 0 < N) :
    (round spec s N 0).isNaN = false := by
  obtain ⟨m, e, hm, hr, -⟩ := round_int spec s N hN
  rw [hr]; rfl

theorem normalize_not_nan (spec : Format) (z : Int) :
    (UnpackedFloat.normalize spec z 0 .positive).isNaN = false := by
  rcases Int.lt_trichotomy z 0 with h | h | h
  · simp only [UnpackedFloat.normalize, show compare z 0 = .lt from Int.compare_eq_lt.mpr h]
    exact round_not_nan _ _ _ (by omega)
  · subst h; rfl
  · simp only [UnpackedFloat.normalize, show compare z 0 = .gt from Int.compare_eq_gt.mpr h]
    exact round_not_nan _ _ _ (by omega)

/-- Vellvm's `double` of an integer `z` (`BofZ 53 1024`, `binary_normalize mode_NE z 0`). -/
theorem v_bits64 (z : Z) :
    (toBits64 (Vellvm.Numeric.IEEE754_extra.BofZ 53 1024 ⟨rfl⟩ ⟨rfl⟩ z)).toNat = Rb Format.binary64 z.toInt := by
  have hA := Equiv.Ops.FloatRound.Proofs.normalize_agree_p Format.binary64 53 1024
    Equiv.Ops.FloatRound.Proofs.h53 Equiv.Ops.FloatRound.Proofs.h1024 z Z0
  simp only [show (Z0 : Z).toInt = 0 from rfl] at hA
  have hnn : Binary.is_nan 53 1024 (Vellvm.Numeric.IEEE754_extra.BofZ 53 1024 ⟨rfl⟩ ⟨rfl⟩ z) = false := by
    cases h : Binary.is_nan 53 1024 (Vellvm.Numeric.IEEE754_extra.BofZ 53 1024 ⟨rfl⟩ ⟨rfl⟩ z)
    · rfl
    · have := (Equiv.Bridge.Float.toUnpacked_eq_nan_iff _).2 h
      have h1 := hA.1
      unfold Vellvm.Numeric.IEEE754_extra.BofZ at this
      rw [this, normalize_not_nan] at h1; cases h1
  rw [← Equiv.Ops.FloatRound.Proofs.pack_toUnpacked64_p _ hnn]
  simp only [LLVM2Lean.IR.FP.pack, BitVec.toNat_cast, FVM.IEEEFloat.pack, Rb]
  exact congrArg BitVec.toNat hA.2

/-- Vellvm's `float` of an integer `z` (`BofZ 24 128`). -/
theorem v_bits32 (z : Z) :
    (toBits32 (Vellvm.Numeric.IEEE754_extra.BofZ 24 128 ⟨rfl⟩ ⟨rfl⟩ z)).toNat = Rb Format.binary32 z.toInt := by
  have hA := Equiv.Ops.FloatRound.Proofs.normalize_agree_p Format.binary32 24 128
    Equiv.Ops.FloatRound.Proofs.h24 Equiv.Ops.FloatRound.Proofs.h128 z Z0
  simp only [show (Z0 : Z).toInt = 0 from rfl] at hA
  have hnn : Binary.is_nan 24 128 (Vellvm.Numeric.IEEE754_extra.BofZ 24 128 ⟨rfl⟩ ⟨rfl⟩ z) = false := by
    cases h : Binary.is_nan 24 128 (Vellvm.Numeric.IEEE754_extra.BofZ 24 128 ⟨rfl⟩ ⟨rfl⟩ z)
    · rfl
    · have := (Equiv.Bridge.Float.toUnpacked_eq_nan_iff _).2 h
      have h1 := hA.1
      unfold Vellvm.Numeric.IEEE754_extra.BofZ at this
      rw [this, normalize_not_nan] at h1; cases h1
  rw [← Equiv.Ops.FloatRound.Proofs.pack_toUnpacked32_p _ hnn]
  simp only [LLVM2Lean.IR.FP.pack, BitVec.toNat_cast, FVM.IEEEFloat.pack, Rb]
  exact congrArg BitVec.toNat hA.2

/-- LLVM2Lean's `itofp` of an integer `n` (`IEEEFloat.ofInt .rne`). -/
theorem l_bits (fty : LLVM2Lean.IR.FTy) (n : Int) :
    (LLVM2Lean.IR.FP.pack fty (FVM.IEEEFloat.ofInt {} fty.fmt .rne n).val).toNat = Rb fty.fmt n := by
  simp only [LLVM2Lean.IR.FP.pack, BitVec.toNat_cast, FVM.IEEEFloat.pack, Rb]
  exact congrArg BitVec.toNat (FVM.IEEEFloat.ofInt_rne {} fty.fmt n).2

/-! ## The characterisation for every input -/

section All
open Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Operations.Conversion Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Differences.D0033

/-- Vellvm's parameters, as `TopLevel.interpreter` uses them (as in D0033.lean). -/
local instance : Vellvm.Semantics.Interfaces.Params.Params := @ParamsV IPZ IPZTheory

theorem p32 : (32 : positive).toNat = 32 := by decide
theorem p64 : (64 : positive).toNat = 64 := by decide

theorem pw (w : Nat) (hw : 1 ≤ w) : (Pos.of_succ_nat (w-1)).toNat = w := by
  rw [Equiv.Bridge.Num.Pos_of_succ_nat_toNat]; omega


theorem pow_split (k : Nat) (hk : 1 ≤ k) : (2:Int)^k = 2 * 2^(k-1) := by
  rw [← Int.pow_succ']; congr 1; omega

theorem natpow_cast (k : Nat) : (((2^k : Nat)) : Int) = 2^k := by push_cast; rfl

/-- On integers congruent modulo `2^k`, one of which has `|a| < 2^k`, `Rb` is injective. -/
theorem Rb_iff (spec : Float.Model.Format) (k : Nat) (hk1 : spec.mantissaBits + 1 ≤ k)
    (hk2 : k ≤ spec.exponentBias) (a x : Int) (ha1 : -(2 ^ k : Int) < a) (ha2 : a < 2 ^ k)
    (hmod : (x - a) % 2 ^ k = 0) : Rb spec a = Rb spec x ↔ a = x := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  apply Classical.byContradiction; intro hne
  by_cases hx : x = 0
  · subst hx
    have hmod' : (a - 0) % 2 ^ k = 0 := by
      have := Int.dvd_of_emod_eq_zero hmod
      exact Int.emod_eq_zero_of_dvd (by simpa using (Int.dvd_neg.mpr this))
    exact Rb_ne spec k hk1 hk2 0 a (by have : (0:Int) < 2^k := Int.pow_pos (by decide); omega)
      (Int.pow_pos (by decide)) (by omega) (Ne.symm hne) hmod' h.symm
  · exact Rb_ne spec k hk1 hk2 a x ha1 ha2 hx hne hmod h

theorem umod_iff (k : Nat) (x : Int) (hx : 0 ≤ x) : x % 2^k = x ↔ ¬ (x ≥ 2^k) := by
  have hp : (0:Int) < 2^k := Int.pow_pos (by decide)
  constructor
  · intro h hge; have := Int.emod_lt_of_pos x hp; omega
  · intro h; exact Int.emod_eq_of_lt hx (by omega)

theorem bmod_iff (k : Nat) (hk : 1 ≤ k) (x : Int) :
    x.bmod (2^k) = x ↔ (-(2:Int)^(k-1) ≤ x ∧ x < 2^(k-1)) := by
  have hs := pow_split k hk
  have hc := natpow_cast k
  have hp : 0 < 2^k := Nat.two_pow_pos k
  have h1 := Int.le_bmod (x := x) hp
  have h2 := Int.bmod_lt (x := x) hp
  rw [hc] at h1 h2
  constructor
  · intro h; rw [h] at h1 h2; omega
  · intro ⟨l, u⟩; apply Int.bmod_eq_of_le <;> rw [hc] <;> omega

theorem bmod_range (k : Nat) (hk : 1 ≤ k) (x : Int) :
    -(2 ^ k : Int) < x.bmod (2^k) ∧ x.bmod (2^k) < 2 ^ k := by
  have hs := pow_split k hk
  have hc := natpow_cast k
  have hp : 0 < 2^k := Nat.two_pow_pos k
  have hq : (0:Int) < 2^(k-1) := Int.pow_pos (by decide)
  have h1 := Int.le_bmod (x := x) hp
  have h2 := Int.bmod_lt (x := x) hp
  rw [hc] at h1 h2; omega

theorem bmod_mod (k : Nat) (x : Int) : (x - x.bmod (2^k)) % 2 ^ k = 0 := by
  have := Int.bmod_emod (x := x) (m := 2^k)
  rw [natpow_cast] at this
  rw [Int.sub_emod, this]; simp

theorem umod_mod (k : Nat) (x : Int) : (x - x % 2^k) % 2 ^ k = 0 := by
  rw [Int.sub_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]; simp

theorem v_uf (w : Nat) (x : Int) (hw : 1 ≤ w) :
    vBits false false w x = some (Rb Float.Model.Format.binary32 (x % 2^w % 2^32)) := by
  simp only [vBits, Bool.false_eq_true, ite_false]
  rw [vellvm_uitofp_float]
  simp only [Floats.Float32.of_intu]
  rw [v_bits32, Equiv.Bridge.Int.unsigned_repr_toInt, Equiv.Bridge.Int.unsigned_repr_toInt,
    Z.toInt_ofInt, pw w hw, p32]

theorem v_ud (w : Nat) (x : Int) (hw : 1 ≤ w) :
    vBits false true w x = some (Rb Float.Model.Format.binary64 (x % 2^w % 2^64)) := by
  simp only [vBits, Bool.false_eq_true, ite_false, ite_true]
  rw [vellvm_uitofp_double]
  simp only [Floats.Float.of_longu]
  rw [v_bits64, Equiv.Bridge.Int.unsigned_repr_toInt, Equiv.Bridge.Int.unsigned_repr_toInt,
    Z.toInt_ofInt, pw w hw, p64]

theorem v_sf (w : Nat) (x : Int) (hw : 1 ≤ w) :
    vBits true false w x = some (Rb Float.Model.Format.binary32
      ((x.bmod (2^w)).bmod (2^32))) := by
  simp only [vBits, ite_true, Bool.false_eq_true, ite_false]
  rw [vellvm_sitofp_float]
  simp only [Floats.Float32.of_int]
  rw [v_bits32, Equiv.Bridge.Int.signed_toInt, Equiv.Bridge.Int.toBV_repr,
    Equiv.Bridge.Int.signed_toInt, Equiv.Bridge.Int.toBV_repr, Z.toInt_ofInt,
    BitVec.toInt_ofInt, BitVec.toInt_ofInt, pw w hw, p32]

theorem v_sd (w : Nat) (x : Int) (hw : 1 ≤ w) :
    vBits true true w x = some (Rb Float.Model.Format.binary64
      ((x.bmod (2^w)).bmod (2^64))) := by
  simp only [vBits, ite_true]
  rw [vellvm_sitofp_double]
  simp only [Floats.Float.of_long]
  rw [v_bits64, Equiv.Bridge.Int.signed_toInt, Equiv.Bridge.Int.toBV_repr,
    Equiv.Bridge.Int.signed_toInt, Equiv.Bridge.Int.toBV_repr, Z.toInt_ofInt,
    BitVec.toInt_ofInt, BitVec.toInt_ofInt, pw w hw, p64]

theorem l_eq (s d : Bool) (w : Nat) (x : Int) :
    lBits s d w x = Rb (if d then LLVM2Lean.IR.FTy.double else .float).fmt
      (if s then (BitVec.ofInt w x).toInt else ((BitVec.ofInt w x).toNat : Int)) := by
  simp only [lBits, LLVM2Lean.IR.FP.itofp]
  rw [l_bits]

/-- **D-0033 for every input** (`ItofpAgreeIff`, stated in D0033.lean): for each width `w ≥ 1`, each
`w`-bit operand, both operations and both formats, Vellvm and LLVM2Lean give the same bits iff not
`disagrees`, i.e. iff the operand is in the 32-bit (`float`) or 64-bit (`double`) range Vellvm
wraps to. E1 (both sides deterministic). -/
theorem itofp_agree_iff : ItofpAgreeIff := by
  intro s d w x hw hr
  have hw2 : 0 < w := hw
  rw [l_eq]
  have e32 : LLVM2Lean.IR.FTy.float.fmt = Float.Model.Format.binary32 := rfl
  have e64 : LLVM2Lean.IR.FTy.double.fmt = Float.Model.Format.binary64 := rfl
  cases s <;> cases d <;> simp only [InRange, Bool.false_eq_true, ite_false, ite_true, e32, e64] at hr ⊢
  all_goals first
    | (have hxw : ((BitVec.ofInt w x).toNat : Int) = x := by
         rw [BitVec.toNat_ofInt]; have := natpow_cast w
         rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
         exact Int.emod_eq_of_lt hr.1 (by omega)
       rw [hxw])
    | rw [BitVec.toInt_ofInt_eq_self hw2 hr.1 hr.2]
  · -- uitofp float
    rw [v_uf w x hw, Int.emod_eq_of_lt hr.1 hr.2, Option.some.injEq]
    have hp : (0:Int) < 2^32 := by decide
    rw [Rb_iff Float.Model.Format.binary32 32 (by decide) (by decide) _ x (by have := Int.emod_nonneg x (show (2:Int)^32 ≠ 0 by decide); omega)
      (Int.emod_lt_of_pos x hp) (umod_mod 32 x), umod_iff 32 x hr.1]
    simp [disagrees]
  · -- uitofp double
    rw [v_ud w x hw, Int.emod_eq_of_lt hr.1 hr.2, Option.some.injEq]
    have hp : (0:Int) < 2^64 := by decide
    rw [Rb_iff Float.Model.Format.binary64 64 (by decide) (by decide) _ x (by have := Int.emod_nonneg x (show (2:Int)^64 ≠ 0 by decide); omega)
      (Int.emod_lt_of_pos x hp) (umod_mod 64 x), umod_iff 64 x hr.1]
    simp [disagrees]
  · -- sitofp float
    rw [v_sf w x hw, (bmod_iff w hw x).2 hr, Option.some.injEq]
    have hb := bmod_range 32 (by decide) x
    rw [Rb_iff Float.Model.Format.binary32 32 (by decide) (by decide) _ x hb.1 hb.2 (bmod_mod 32 x), bmod_iff 32 (by decide) x]
    simp [disagrees]
  · -- sitofp double
    rw [v_sd w x hw, (bmod_iff w hw x).2 hr, Option.some.injEq]
    have hb := bmod_range 64 (by decide) x
    rw [Rb_iff Float.Model.Format.binary64 64 (by decide) (by decide) _ x hb.1 hb.2 (bmod_mod 64 x), bmod_iff 64 (by decide) x]
    simp [disagrees]

end All

end Equiv.Differences.D0033All
