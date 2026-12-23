import Equiv.Ops.FloatRound
import LLVM2Lean.Frontend.Elab.Float

/-!
# `float` literals in `0x` form

Vellvm reads `float 0x<16 digits>` as a `double`'s bits narrowed by `float_to_float32`
(`Vellvm/Numeric/VellvmFloats.lean:111`, `hexadecimal_uint_to_float32`: `Bconv` with `narrow_nan_32`
when `is_float_representable_as_float32`, otherwise `none`), LLVM2Lean by
`FpLit.ofDoubleBits binary32` (`LLVM2Lean/Frontend/Elab/Float.lean:188`, an error unless lossless).
`float_lit_narrow` states that they are **the same partial function** on all 64-bit patterns: the
same patterns are rejected and the accepted ones give the same `float` bits, NaN payloads included
(the payload shifted right by 29, not quieted). The digits-to-pattern step (`Z.of_hex_uint` against
`hexIntToVal`) and the rest of the constant elaboration are `Corr`'s.

**Corr obligation for the digits.** The theorem starts from a 64-bit pattern, so
it applies to a literal `0x<digits>` only when `Z.of_hex_uint h < 2^64` (at most 16 significant
digits); then `hexIntToVal digits = (Z.of_hex_uint h).toNat` is the obligation `Corr` must discharge.
Wider literals are not covered: LLVM2Lean's `hexIntToVal` (`Frontend/Elab/Float.lean:120-124`) takes
the value modulo `2^64` (or 0 on LLVM's overflow test) and keeps the module, while Vellvm's
`Bits.b64_of_bits` reads the unbounded `Z` with `split_bits`, whose sign test `2^63 ≤ x` sets the
sign for every value `≥ 2^64`. The two can differ there; `Corr`/the fragment must exclude such
literals (the corpus has none) or a difference entry must record them.


Names: `Z`, `positive` are Rocq's; no broad `open`.
-/

namespace Equiv.Ops.FLit

open Equiv.Bridge.Float (toBits64 toBits32 ofBits64 ofBits32)
open Vellvm.Numeric

/-! ## Proofs

Helpers for `float_lit_narrow`, by the shape of the double: zero and infinity (by evaluation),
NaN (`nan_case`: Vellvm keeps the payload shifted right by 29 when its low 29 bits are zero, as
LLVM2Lean does), finite (`finite_case`: `Canon` is the canonical `binary32` form; `rep_canon` and
`canon_rep` relate it to Vellvm's representability test, `div_canon` to LLVM2Lean's rounding of
`n / d`, and `bconv_eq` to Flocq's `Bconv`). -/

namespace Proofs
section
open Equiv.Bridge.Float (toUnpacked)
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat (ExtendedMantissa Accuracy Sign)

theorem shiftr_nat_toNat (p : positive) (n : Nat) (h : 2 ^ n ≤ p.toNat) :
    (Pos.shiftr_nat p n).toNat = p.toNat / 2 ^ n := by
  induction n with
  | zero => simp [Pos.shiftr_nat]
  | succ n ih =>
    have h' : 2 ^ n ≤ p.toNat := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h
    simp only [Pos.shiftr_nat]
    have hne : Pos.shiftr_nat p n ≠ xH := by
      intro he; have := ih h'; rw [he] at this; simp at this
      have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).2 (by rw [Nat.pow_succ] at h; omega : 2 * 2 ^ n ≤ p.toNat)
      omega
    rw [Equiv.Bridge.Num.pos_div2_toNat _ hne, ih h', Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem inf32 (neg : Bool) : LLVM2Lean.Frontend.Elab.FpLit.inf FVM.IEEEFloat.binary32 neg =
    (if neg then 2 ^ 31 else 0) + 255 * 2 ^ 23 := by cases neg <;> decide

theorem build_nan_eq' {prec emax : Z} (x : {x : Binary.binary_float prec emax // Binary.is_nan prec emax x = true}) :
    Binary.build_nan prec emax x = x.1 := by
  obtain ⟨x, h⟩ := x
  cases x with
  | B754_nan s pl hpl => rfl
  | _ => simp [Binary.is_nan] at h

theorem nan_case (s : Bool) (pl : positive) (h : Binary.nan_pl 53 pl = true) :
    (Floats.float_to_float32 (.B754_nan s pl h)).map (fun f => (toBits32 f).toNat)
      = (LLVM2Lean.Frontend.Elab.FpLit.ofDoubleBits FVM.IEEEFloat.binary32
          (toBits64 (.B754_nan s pl h)).toNat).toOption := by
  have hlt := Equiv.Bridge.Float.F64.nan64_lt h
  have hp := Pos.toNat_pos pl
  have hb : (toBits64 (.B754_nan s pl h)).toNat = (if s then 2 ^ 63 else 0) + 2047 * 2 ^ 52 + pl.toNat := by
    rw [Equiv.Bridge.Float.F64.toBits64_nan', BitVec.toNat_ofNat]; cases s <;> simp <;> omega
  have hdec : LLVM2Lean.Frontend.Elab.FpLit.decode FVM.IEEEFloat.binary64 (toBits64 (.B754_nan s pl h)).toNat = none := by
    unfold LLVM2Lean.Frontend.Elab.FpLit.decode FVM.IEEEFloat.toRat?
    rw [BitVec.ofNat_toNat]
    have : FVM.IEEEFloat.unpack FVM.IEEEFloat.binary64 (toBits64 (.B754_nan s pl h)) = .notANumber :=
      Equiv.Bridge.Float.unpack_toBits64 (.B754_nan s pl h)
    erw [BitVec.setWidth_eq, this]
  have hm : Z.eqb (Z.modulo (Zpos pl) (Z.pow 2 29)) 0 = decide (pl.toNat % 2 ^ 29 = 0) := by
    rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by decide)]
    rw [show (Z.pow 2 29).toInt = 2 ^ 29 by decide, show Z.toInt 0 = 0 from rfl, Z.toInt_Zpos]
    apply Bool.eq_iff_iff.2; simp only [beq_iff_eq, decide_eq_true_eq]; omega
  unfold LLVM2Lean.Frontend.Elab.FpLit.ofDoubleBits
  rw [hdec]; simp only [hb]
  unfold Floats.float_to_float32 Floats.is_float_representable_as_float32
  simp only [hm]
  have e1 : ((if s = true then 2 ^ 63 else 0) + 2047 * 2 ^ 52 + pl.toNat) % 2 ^ 52 = pl.toNat := by
    cases s <;> simp <;> omega
  have e2 : decide (((if s = true then 2 ^ 63 else 0) + 2047 * 2 ^ 52 + pl.toNat) / 2 ^ 63 % 2 = 1) = s := by
    cases s <;> simp <;> omega
  rw [e1, e2]
  by_cases hz : pl.toNat % 2 ^ 29 = 0
  · have hz' : ¬ (pl.toNat % 2 ^ (52 - 23) ≠ 0) := by simpa using hz
    rw [ite_cond_eq_true _ _ <| eq_true (by simpa using hz), ite_cond_eq_false _ _ <| eq_false hz']
    simp only [Option.map_some, Except.toOption]
    rw [Option.some_inj]
    show (toBits32 (Binary.build_nan 24 128 (Floats.narrow_nan_32 (.B754_nan s pl h)))).toNat = _
    rw [build_nan_eq']
    simp only [Floats.narrow_nan_32]
    have hpay : (Floats.narrow_nan_32_payload pl).toNat = pl.toNat / 2 ^ 29 := by
      have hge : 2 ^ 29 ≤ pl.toNat := by omega
      have hsh := shiftr_nat_toNat pl 29 hge
      have hr := Equiv.Bridge.Int.P_mod_two_p_toInt (Pos.shiftr_nat pl 29) 23
      rw [hsh, Nat.mod_eq_of_lt (by omega)] at hr
      unfold Floats.narrow_nan_32_payload
      generalize Integers.P_mod_two_p (Pos.shiftr_nat pl 29) 23 = z at hr
      cases z with
      | Z0 => simp at hr; omega
      | Zpos q => simp at hr; simp [Z.to_pos]; omega
      | Zneg q => simp at hr; omega
    rw [Equiv.Bridge.Float.F32.toBits32_nan', BitVec.toNat_ofNat, hpay, inf32]
    have := Floats.narrow_nan_32_proof pl
    have := Equiv.Bridge.Float.F32.nan32_lt this
    rw [hpay] at this
    cases s <;> simp <;> omega
  · rw [ite_cond_eq_false _ _ <| eq_false (by simpa using hz), ite_cond_eq_true _ _ <| eq_true (by simpa using hz)]
    rfl



theorem repeat_succ' {α : Type} (f : α → α) (n : Nat) (a : α) :
    Nat.repeat f (n + 1) a = Nat.repeat f n (f a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg f (ih a)

theorem hshr (em : ExtendedMantissa) (n : Nat) : em >>> n = Nat.repeat ExtendedMantissa.shiftRightOne n em := rfl

theorem rsh_exact (M j : Nat) :
    Nat.repeat ExtendedMantissa.shiftRightOne j ⟨M * 2 ^ j, false, false⟩ = ⟨M, false, false⟩ := by
  induction j generalizing M with
  | zero => simp [Nat.repeat]
  | succ j ih =>
    rw [repeat_succ']
    have : ExtendedMantissa.shiftRightOne ⟨M * 2 ^ (j + 1), false, false⟩ = ⟨M * 2 ^ j, false, false⟩ := by
      simp only [ExtendedMantissa.shiftRightOne, Nat.pow_succ, Bool.or_false]
      congr 1
      · rw [← Nat.mul_assoc]; omega
      · rw [← Nat.mul_assoc]; simp
    rw [this, ih]

theorem log2_mul_pow (M j : Nat) (hM : 0 < M) : (M * 2 ^ j).log2 = M.log2 + j := by
  have h1 := Nat.log2_self_le (n := M) (by omega)
  have h2 := Nat.lt_log2_self (n := M)
  have hp : 0 < 2 ^ j := Nat.two_pow_pos j
  apply Nat.le_antisymm
  · have : M * 2 ^ j < 2 ^ (M.log2 + j + 1) := by
      rw [show M.log2 + j + 1 = (M.log2 + 1) + j by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right h2 hp
    have := (Nat.log2_lt (n := M * 2 ^ j) (k := M.log2 + j + 1) (Nat.ne_of_gt (Nat.mul_pos hM hp))).2 this
    omega
  · apply (Nat.le_log2 (Nat.ne_of_gt (Nat.mul_pos hM hp))).2
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h1

/-- A canonical finite `binary32` value `M · 2^T`. -/
def Canon (M : Nat) (T : Int) : Prop :=
  0 < M ∧ M < 2 ^ 24 ∧ -149 ≤ T ∧ T ≤ 104 ∧ (2 ^ 23 ≤ M ∨ T = -149)

theorem mb32 : Format.binary32.mantissaBits = 24 := rfl
theorem me32 : Format.binary32.minExponent = -149 := by decide

theorem log2_canon {M : Nat} {T : Int} (h : Canon M T) : M.log2 ≤ 23 ∧ (2 ^ 23 ≤ M → M.log2 = 23) := by
  obtain ⟨h0, h1, -, -, -⟩ := h
  have a := (Nat.log2_lt (n := M) (k := 24) (by omega)).2 h1
  refine ⟨by omega, fun h => ?_⟩
  have b := (Nat.le_log2 (n := M) (k := 23) (by omega)).2 h
  omega

theorem target_canon {M : Nat} {T : Int} (h : Canon M T) (j : Nat) :
    Format.binary32.targetExponent (Float.Model.totalExponent (M * 2 ^ j) (T - j)) = T := by
  unfold Format.targetExponent Float.Model.totalExponent
  rw [log2_mul_pow M j h.1, mb32, me32]
  obtain ⟨l1, l2⟩ := log2_canon h
  obtain ⟨-, -, h3, -, h5⟩ := h
  rcases h5 with h5 | h5
  · have := l2 h5; push_cast; omega
  · push_cast; omega

theorem rwa_canon {M : Nat} {T : Int} (h : Canon M T) (j : Nat) (sg : Sign) :
    UnpackedFloat.roundWithAccuracy Format.binary32 sg (M * 2 ^ j) (T - j) .exact = .finite sg M T h.1 := by
  have ht := target_canon h j
  have ht0 := target_canon h 0
  simp only [Nat.pow_zero, Nat.mul_one, Int.natCast_zero, Int.sub_zero] at ht0
  unfold UnpackedFloat.roundWithAccuracy UnpackedFloat.shiftToTargetExponent UnpackedFloat.shiftToExponent
  simp only [ht]
  have e1 : (T - (T - (j : Int))).toNat = j := by omega
  simp only [e1, ExtendedMantissa.ofMantissaAndAccuracy]
  simp only [hshr, rsh_exact, Int.sub_add_cancel]
  simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]
  simp only [ht0, Int.sub_self, Int.toNat_zero, Int.natCast_zero, Int.add_zero]
  rw [dif_neg (by simp [Nat.repeat]; exact Nat.ne_of_gt h.1)]
  rfl

theorem pow_split (M0 k : Nat) (a b : Nat) (j : Nat) (h : k + a = j + b) :
    M0 * 2 ^ k * 2 ^ a / 2 ^ b = M0 * 2 ^ j := by
  rw [Nat.mul_assoc, ← Nat.pow_add, h, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos b)

theorem pow_split_mod (M0 k : Nat) (a b : Nat) (j : Nat) (h : k + a = j + b) :
    M0 * 2 ^ k * 2 ^ a % 2 ^ b = 0 := by
  rw [Nat.mul_assoc, ← Nat.pow_add, h, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_mod_left _ _

theorem round_canon {M0 : Nat} {T : Int} (h : Canon M0 T) (k : Nat) (E : Int) (hT : T = E + k)
    (sg : Sign) :
    UnpackedFloat.round Format.binary32 sg (M0 * 2 ^ k) E = .finite sg M0 T h.1 := by
  unfold UnpackedFloat.round UnpackedFloat.decreaseExponent
  have ht := target_canon h k
  rw [show T - (k : Int) = E by omega] at ht
  simp only [ht]
  rw [show (E - T).toNat = 0 by omega]
  simp only [Nat.shiftLeft_zero, Int.natCast_zero, Int.sub_zero]
  have := rwa_canon h k sg
  rw [show T - (k : Int) = E by omega] at this
  exact this

theorem div_canon {M0 : Nat} {T : Int} (h : Canon M0 T) (k : Nat) (E : Int) (hT : T = E + k)
    (sg : Sign) (h1 : 0 < M0 * 2 ^ k * 2 ^ E.toNat) (h2 : 0 < 2 ^ (-E).toNat) :
    UnpackedFloat.div Format.binary32 (.finite sg (M0 * 2 ^ k * 2 ^ E.toNat) 0 h1)
      (.finite .positive (2 ^ (-E).toNat) 0 h2) = .finite sg M0 T h.1 := by
  have hs : sg / Sign.positive = sg := by cases sg <;> rfl
  unfold UnpackedFloat.div UnpackedFloat.divCore
  simp only [hs]
  have hl1 : (M0 * 2 ^ k * 2 ^ E.toNat).log2 = M0.log2 + (k + E.toNat) := by
    rw [Nat.mul_assoc, ← Nat.pow_add]; exact log2_mul_pow _ _ h.1
  obtain ⟨l1, -⟩ := log2_canon h
  unfold Float.Model.totalExponent
  rw [hl1, Nat.log2_two_pow]
  generalize htg : min (0 - 0 : Int) (Format.binary32.targetExponent
    (↑(M0.log2 + (k + E.toNat)) + 1 + 0 - (↑((-E).toNat) + 1 + 0))) = tg
  have htg' : tg ≤ 0 ∧ tg ≤ T := by
    rw [← htg]; unfold Format.targetExponent; rw [mb32, me32]
    obtain ⟨-, -, h3, -, -⟩ := h
    constructor <;> omega
  have hj := rwa_canon h (T - tg).toNat sg
  rw [show T - ((T - tg).toNat : Int) = tg by omega] at hj
  rw [show (0 - 0 - tg).toNat = (-tg).toNat by omega]
  have e1 := pow_split M0 k (E.toNat + (-tg).toNat) (-E).toNat (T - tg).toNat (by omega)
  have e2 := pow_split_mod M0 k (E.toNat + (-tg).toNat) (-E).toNat (T - tg).toNat (by omega)
  rw [Nat.pow_add, ← Nat.mul_assoc] at e1 e2
  simp only [Nat.shiftLeft_eq, e1, e2, UnpackedFloat.accuracyOfFraction, if_true]
  exact hj

theorem hrep (s : Bool) (m : positive) (e : Z) (hb) :
    Floats.is_float_representable_as_float32 (.B754_finite s m e hb) =
      decide (-149 ≤ e.toInt + 52 ∧ e.toInt + 52 ≤ 127 ∧ m.toNat % 2 ^ (max 29 (-149 - e.toInt)).toNat = 0) := by
  obtain ⟨k1, k2, k3, k4⟩ := Equiv.Bridge.Float.F64.finite64_facts hb
  unfold Floats.is_float_representable_as_float32
  simp only
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Num.Z_leb_toInt, Equiv.Bridge.Num.Z_leb_toInt]
  have hmax : (Z.max 29 ((-97 : Z).sub (e.add 52))).toInt = max 29 (-149 - e.toInt) := by
    rw [Equiv.Bridge.Num.Z_max_toInt, Z.toInt_sub, Z.toInt_add]
    rw [show (29 : Z).toInt = 29 by decide, show (-97 : Z).toInt = -97 by decide, show (52 : Z).toInt = 52 by decide]
    congr 1; omega
  rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [Equiv.Bridge.Num.Z_pow_toInt _ _ (by rw [hmax]; omega)]; exact Int.pow_nonneg (by decide))]
  rw [Equiv.Bridge.Num.Z_pow_toInt _ _ (by rw [hmax]; omega), hmax]
  rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by decide)]
  rw [show (Z.pow 2 53).toInt = 2 ^ 53 by decide, Z.toInt_add, show (52 : Z).toInt = 52 by decide,
    show (-149 : Z).toInt = -149 by decide, show (127 : Z).toInt = 127 by decide, show Z.toInt 0 = 0 from rfl,
    show (2 : Z).toInt = 2 from rfl, Z.toInt_Zpos]
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hm53 : ((m.toNat : Int) % 2 ^ 53) = m.toNat := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hm53]
  have : ((2 : Int) ^ (max 29 (-149 - e.toInt)).toNat) = ((2 ^ (max 29 (-149 - e.toInt)).toNat : Nat) : Int) := by push_cast; rfl
  rw [this]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; refine ⟨a, b, ?_⟩; omega
  · rintro ⟨a, b, c⟩; refine ⟨⟨a, b⟩, ?_⟩; omega


theorem j_le {M0 j B : Nat} (h0 : 0 < M0) (h : M0 * 2 ^ j < 2 ^ B) : j < B := by
  have : 2 ^ j < 2 ^ B := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h0) h
  exact (Nat.pow_lt_pow_iff_right (by decide)).1 this

theorem j_ge {M0 j A B : Nat} (h0 : M0 < 2 ^ A) (h : 2 ^ B ≤ M0 * 2 ^ j) : B < A + j := by
  have : M0 * 2 ^ j < 2 ^ A * 2 ^ j := Nat.mul_lt_mul_of_pos_right h0 (Nat.two_pow_pos j)
  rw [← Nat.pow_add] at this
  exact (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt h this)

/-- (R) Vellvm's criterion gives the canonical `binary32` form. -/
theorem rep_canon {M : Nat} {E : Int} (k1 : -1074 ≤ E) (k3 : M < 2 ^ 53) (k4 : M < 2 ^ 52 → E = -1074)
    (hM : 0 < M) (r1 : -149 ≤ E + 52) (r2 : E + 52 ≤ 127) (r3 : M % 2 ^ (max 29 (-149 - E)).toNat = 0) :
    Canon (M / 2 ^ (max 29 (-149 - E)).toNat) (E + (max 29 (-149 - E)).toNat) ∧
      M = M / 2 ^ (max 29 (-149 - E)).toNat * 2 ^ (max 29 (-149 - E)).toNat := by
  generalize hz : (max 29 (-149 - E)).toNat = z at r3 ⊢
  have hd := Nat.div_add_mod M (2 ^ z)
  rw [r3, Nat.add_zero] at hd
  generalize M / 2 ^ z = M0 at hd ⊢
  subst hd
  have hM0 : 0 < M0 := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  have hz29 : 29 ≤ z := by omega
  have jl := j_le hM0 (by rw [Nat.mul_comm]; exact k3)
  refine ⟨⟨hM0, ?_, by omega, by omega, ?_⟩, Nat.mul_comm _ _⟩
  · have : M0 * 2 ^ 29 < 2 ^ 53 := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hz29)) (by rw [Nat.mul_comm] at k3; exact k3)
    have h2 : (2 : Nat) ^ 53 = 2 ^ 24 * 2 ^ 29 := by rw [← Nat.pow_add]
    rw [h2] at this
    exact Nat.lt_of_mul_lt_mul_right this
  · by_cases hb : 2 ^ 52 ≤ 2 ^ z * M0
    · by_cases hz' : z = 29
      · subst hz'; left
        have : 2 ^ 23 * 2 ^ 29 ≤ M0 * 2 ^ 29 := by rw [← Nat.pow_add, Nat.mul_comm]; exact hb
        exact Nat.le_of_mul_le_mul_right this (by decide)
      · right; omega
    · right; have := k4 (by omega); omega

/-- (N) A `binary32` value equal to `M · 2^E` makes Vellvm's criterion hold. -/
theorem canon_rep {M : Nat} {E : Int} (k1 : -1074 ≤ E) (k3 : M < 2 ^ 53) (k4 : M < 2 ^ 52 → E = -1074)
    (hM : 0 < M) {M0 : Nat} {T : Int} (hc : Canon M0 T)
    (heq : M0 * 2 ^ T.toNat * 2 ^ (-E).toNat = M * 2 ^ E.toNat * 2 ^ (-T).toNat) :
    -149 ≤ E + 52 ∧ E + 52 ≤ 127 ∧ M % 2 ^ (max 29 (-149 - E)).toNat = 0 := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add] at heq
  by_cases hTE : E ≤ T
  · -- M = M0 * 2^(T-E)
    have hM' : M = M0 * 2 ^ (T - E).toNat := by
      have e1 : T.toNat + (-E).toNat = (T - E).toNat + (E.toNat + (-T).toNat) := by omega
      rw [e1, Nat.pow_add (a := 2) (T - E).toNat, ← Nat.mul_assoc M0] at heq
      exact (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) heq).symm
    generalize hj : (T - E).toNat = j at hM'
    subst hM'
    have jl := j_le c0 k3
    by_cases hb : 2 ^ 52 ≤ M0 * 2 ^ j
    · have jg := j_ge c1 hb
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : (max 29 (-149 - E)).toNat ≤ j))]
      simp
    · have := k4 (by omega); omega
  · -- M0 = M * 2^(E-T)
    have hM' : M0 = M * 2 ^ (E - T).toNat := by
      have e1 : E.toNat + (-T).toNat = (E - T).toNat + (T.toNat + (-E).toNat) := by omega
      rw [e1, Nat.pow_add (a := 2) (E - T).toNat, ← Nat.mul_assoc M] at heq
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) heq
    subst hM'
    have jl := j_le hM (by exact c1)
    by_cases hb : 2 ^ 52 ≤ M
    · have : 2 ^ 52 < 2 ^ 24 := Nat.lt_of_le_of_lt hb
        (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) c1)
      exact absurd this (by decide)
    · have := k4 (by omega); omega


theorem canon_bounded {M : Nat} {T : Int} (h : Canon M T) :
    SpecFloat.bounded 24 128 (positive.ofNat M) (Z.ofInt T) = true := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := h
  rw [SpecFloat.Aux.bounded_iff, Z.toInt_ofInt, show (24 : Z).toInt = 24 by decide,
    show (128 : Z).toInt = 128 by decide]
  have hd := SpecFloat.Aux.digits2_pos_spec (positive.ofNat M)
  rw [positive.toNat_ofNat M c0] at hd
  generalize (SpecFloat.digits2_pos (positive.ofNat M)).toNat = D at hd
  obtain ⟨d1, d2, d3⟩ := SpecFloat.Aux.isDig_pos hd c0
  have hD : D ≤ 24 := by
    rcases Nat.lt_or_ge 24 D with h | h
    · have : 2 ^ 24 ≤ 2 ^ (D - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    · exact h
  refine ⟨?_, by omega⟩
  rcases c4 with c4 | c4
  · have : 24 ≤ D := by
      rcases Nat.lt_or_ge D 24 with h | h
      · have : 2 ^ D ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega); omega
      · exact h
    omega
  · omega

/-- The `binary32` float of a canonical `(M, T)`. -/
def g32 (s : Bool) (M : Nat) (T : Int) (h : Canon M T) : Bits.binary32 :=
  .B754_finite s (positive.ofNat M) (Z.ofInt T) (canon_bounded h)

theorem toUnpacked_g32 (s : Bool) {M : Nat} {T : Int} (h : Canon M T) :
    toUnpacked (g32 s M T h) = .finite (if s then .negative else .positive) M T h.1 := by
  simp only [g32, toUnpacked, positive.toNat_ofNat M h.1, Z.toInt_ofInt]


theorem dec64_fin (s : Bool) (m : positive) (e : Z) (hb) :
    LLVM2Lean.Frontend.Elab.FpLit.decode FVM.IEEEFloat.binary64 (toBits64 (.B754_finite s m e hb)).toNat
      = some (s, m.toNat * 2 ^ e.toInt.toNat, 2 ^ (-e.toInt).toNat) := by
  unfold LLVM2Lean.Frontend.Elab.FpLit.decode FVM.IEEEFloat.toRat?
  rw [BitVec.ofNat_toNat]
  have : FVM.IEEEFloat.unpack FVM.IEEEFloat.binary64 (toBits64 (.B754_finite s m e hb)) =
      toUnpacked (Binary.B754_finite s m e hb : Bits.binary64) :=
    Equiv.Bridge.Float.unpack_toBits64 _
  erw [BitVec.setWidth_eq, this]
  cases s <;> rfl

theorem dec32 (x : BitVec 32) :
    LLVM2Lean.Frontend.Elab.FpLit.decode FVM.IEEEFloat.binary32 x.toNat =
      FVM.IEEEFloat.toRat? FVM.IEEEFloat.binary32 (toBits32 (ofBits32 x)) := by
  unfold LLVM2Lean.Frontend.Elab.FpLit.decode
  rw [BitVec.ofNat_toNat, Equiv.Bridge.Float.toBits32_ofBits32]; rfl

theorem toRat_toBits32 (g : Bits.binary32) :
    FVM.IEEEFloat.toRat? FVM.IEEEFloat.binary32 (toBits32 g) =
      match toUnpacked g with
      | .zero s => some (s == .negative, 0, 1)
      | .finite s m e _ => some (s == .negative, m * 2 ^ e.toNat, 2 ^ (-e).toNat)
      | _ => none := by
  unfold FVM.IEEEFloat.toRat?
  have : FVM.IEEEFloat.unpack FVM.IEEEFloat.binary32 (toBits32 g) = toUnpacked g :=
    Equiv.Bridge.Float.unpack_toBits32 g
  rw [this]; cases toUnpacked g <;> rfl

theorem round_eq (neg : Bool) (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    LLVM2Lean.Frontend.Elab.FpLit.round FVM.IEEEFloat.binary32 neg n d =
      (LLVM2Lean.IR.FP.pack .float (UnpackedFloat.div Format.binary32
        (.finite (if neg then .negative else .positive) n 0 hn) (.finite .positive d 0 hd))).toNat := by
  unfold LLVM2Lean.Frontend.Elab.FpLit.round FVM.IEEEFloat.ofRat FVM.IEEEFloat.Out.ofOp
    FVM.IEEEFloat.ofNatSigned
  rw [dif_neg (Nat.ne_of_gt hn), dif_neg (Nat.ne_of_gt hd)]
  have := (FVM.IEEEFloat.divU_rne {} FVM.IEEEFloat.binary32
    (.finite (if neg then .negative else .positive) n 0 hn) (.finite .positive d 0 hd)).2
  exact congrArg BitVec.toNat this

theorem bconv_eq (s : Bool) (m : positive) (e : Z) (hb) (p1 : FLX.Prec_gt_0 24) (p2 : Z.lt 24 128)
    (nan) (g : Bits.binary32) (hg : Binary.is_nan 24 128 g = false)
    (hr : UnpackedFloat.round Format.binary32 (Equiv.Ops.FloatRound.sgn s) m.toNat e.toInt = toUnpacked g) :
    toBits32 (IEEE754_extra.Bconv 53 1024 24 128 p1 p2 nan .mode_NE (.B754_finite s m e hb))
      = toBits32 g := by
  have hA := Equiv.Ops.FloatRound.Proofs.normalize_bsn Format.binary32 24 128
    Equiv.Ops.FloatRound.Proofs.h24 Equiv.Ops.FloatRound.Proofs.h128 (hP := p1) (hE := ⟨p2⟩)
    (SpecFloat.cond_Zopp s (.Zpos m)) e s
  rw [Equiv.Ops.FloatRound.Proofs.cond_Zopp_toInt] at hA
  have hM := Pos.toNat_pos m
  have hn : UnpackedFloat.normalize Format.binary32 ((Equiv.Ops.FloatRound.sgn s).apply (Z.Zpos m).toInt)
      e.toInt (Equiv.Ops.FloatRound.sgn s) =
      UnpackedFloat.round Format.binary32 (Equiv.Ops.FloatRound.sgn s) m.toNat e.toInt := by
    unfold UnpackedFloat.normalize
    cases s
    · have : compare ((m.toNat : Int)) 0 = .gt := Int.compare_eq_gt.mpr (by omega)
      simp [Equiv.Ops.FloatRound.sgn, Sign.apply, this]
    · have : compare (-(m.toNat : Int)) 0 = .lt := Int.compare_eq_lt.mpr (by omega)
      simp [Equiv.Ops.FloatRound.sgn, Sign.apply, this]
  rw [hn, hr] at hA
  unfold IEEE754_extra.Bconv Binary.binary_normalize
  have hV : Binary.is_nan 24 128 (Binary.BSN2B' 24 128 (BinarySingleNaN.binary_normalize 24 128 p1 ⟨p2⟩
      .mode_NE (SpecFloat.cond_Zopp s (.Zpos m)) e s)
      (BinarySingleNaN.is_nan_binary_normalize 24 128 p1 ⟨p2⟩ .mode_NE _ e s)) = false := by
    have h1 := hA.1
    rw [← Equiv.Ops.FloatRound.Proofs.toUnpacked_BSN2B' _ (BinarySingleNaN.is_nan_binary_normalize 24 128 p1 ⟨p2⟩ .mode_NE _ e s)] at h1
    have h2 : (toUnpacked g).isNaN = false := by
      cases hh : (toUnpacked g).isNaN
      · rfl
      · rw [Equiv.Ops.FloatRound.Proofs.isNaN_notANumber, Equiv.Bridge.Float.toUnpacked_eq_nan_iff] at hh
        rw [hh] at hg; exact absurd hg (by decide)
    rw [h2] at h1
    cases hh : Binary.is_nan 24 128 _
    · rfl
    · rw [← Equiv.Bridge.Float.toUnpacked_eq_nan_iff, ← Equiv.Ops.FloatRound.Proofs.isNaN_notANumber] at hh
      rw [hh] at h1; exact absurd h1 (by decide)
  rw [← Equiv.Ops.FloatRound.Proofs.pack_toUnpacked32_p _ hV, ← Equiv.Ops.FloatRound.Proofs.pack_toUnpacked32_p g hg,
    Equiv.Ops.FloatRound.Proofs.toUnpacked_BSN2B']
  exact hA.2

theorem no_exact (s : Bool) (m : positive) (e : Z) (hb : SpecFloat.bounded 53 1024 m e = true)
    (hr : ¬(-149 ≤ e.toInt + 52 ∧ e.toInt + 52 ≤ 127 ∧ m.toNat % 2 ^ (max 29 (-149 - e.toInt)).toNat = 0))
    (r : BitVec 32) :
    (match LLVM2Lean.Frontend.Elab.FpLit.decode FVM.IEEEFloat.binary32 r.toNat with
      | some (neg', n', d') => neg' == s && n' * 2 ^ (-e.toInt).toNat == m.toNat * 2 ^ e.toInt.toNat * d'
      | none => false) = false := by
  obtain ⟨k1, k2, k3, k4⟩ := Equiv.Bridge.Float.F64.finite64_facts hb
  have hM := Pos.toNat_pos m
  rw [dec32, toRat_toBits32]
  generalize ofBits32 r = g
  cases g with
  | B754_zero s' =>
    show ((_ == s) && (0 * 2 ^ (-e.toInt).toNat == m.toNat * 2 ^ e.toInt.toNat * 1)) = false
    have : m.toNat * 2 ^ e.toInt.toNat * 1 ≠ 0 := by
      rw [Nat.mul_one]; exact Nat.ne_of_gt (Nat.mul_pos hM (Nat.two_pow_pos _))
    simp only [Nat.zero_mul]
    cases hq : (0 == m.toNat * 2 ^ e.toInt.toNat * 1)
    · simp
    · exact absurd (beq_iff_eq.mp hq).symm this
  | B754_infinity s' => rfl
  | B754_nan s' pl h => rfl
  | B754_finite s' m' e' hb' =>
    obtain ⟨c1, c2, c3, c4⟩ := Equiv.Bridge.Float.F32.finite32_facts hb'
    have hc : Canon m'.toNat e'.toInt := ⟨Pos.toNat_pos m', c3, c1, c2, by omega⟩
    show ((_ == s) && (m'.toNat * 2 ^ e'.toInt.toNat * 2 ^ (-e.toInt).toNat ==
      m.toNat * 2 ^ e.toInt.toNat * 2 ^ (-e'.toInt).toNat)) = false
    cases hq : (m'.toNat * 2 ^ e'.toInt.toNat * 2 ^ (-e.toInt).toNat ==
      m.toNat * 2 ^ e.toInt.toNat * 2 ^ (-e'.toInt).toNat)
    · simp
    · exact absurd (canon_rep k1 k3 k4 hM hc (by simpa using hq)) hr

theorem finite_case (s : Bool) (m : positive) (e : Z) (hb : SpecFloat.bounded 53 1024 m e = true) :
    (Floats.float_to_float32 (.B754_finite s m e hb)).map (fun f => (toBits32 f).toNat)
      = (LLVM2Lean.Frontend.Elab.FpLit.ofDoubleBits FVM.IEEEFloat.binary32
          (toBits64 (.B754_finite s m e hb)).toNat).toOption := by
  obtain ⟨k1, k2, k3, k4⟩ := Equiv.Bridge.Float.F64.finite64_facts hb
  have hM := Pos.toNat_pos m
  unfold LLVM2Lean.Frontend.Elab.FpLit.ofDoubleBits
  rw [dec64_fin]
  simp only
  have hn : 0 < m.toNat * 2 ^ e.toInt.toNat := Nat.mul_pos hM (Nat.two_pow_pos _)
  rw [round_eq s _ _ hn (Nat.two_pow_pos _)]
  unfold Floats.float_to_float32
  rw [hrep]
  by_cases hr : -149 ≤ e.toInt + 52 ∧ e.toInt + 52 ≤ 127 ∧
      m.toNat % 2 ^ (max 29 (-149 - e.toInt)).toNat = 0
  · obtain ⟨r1, r2, r3⟩ := hr
    rw [if_pos (by simpa using ⟨r1, r2, r3⟩)]
    obtain ⟨hc, hMeq⟩ := rep_canon k1 k3 k4 hM r1 r2 r3
    generalize (max 29 (-149 - e.toInt)).toNat = z at hc hMeq
    generalize m.toNat / 2 ^ z = M0 at hc hMeq
    -- LLVM2Lean's rounding
    have hdiv := div_canon hc z e.toInt rfl (if s then .negative else .positive)
      (by rw [← hMeq]; exact hn) (Nat.two_pow_pos _)
    have hg := toUnpacked_g32 s hc
    have hgn : Binary.is_nan 24 128 (g32 s M0 (e.toInt + z) hc) = false := rfl
    have hpk := Equiv.Ops.FloatRound.Proofs.pack_toUnpacked32_p _ hgn
    rw [hg] at hpk
    have hbc := bconv_eq s m e hb ⟨rfl⟩ rfl Floats.narrow_nan_32 (g32 s M0 (e.toInt + z) hc) hgn (by
      rw [hg, hMeq]; exact round_canon hc z e.toInt rfl _)
    simp only [Option.map_some]
    rw [hbc]
    simp only [hMeq] at hdiv ⊢
    have hd : LLVM2Lean.Frontend.Elab.FpLit.decode FVM.IEEEFloat.binary32
        (toBits32 (g32 s M0 (e.toInt + z) hc)).toNat = _ :=
      (dec32 _).trans (by rw [Equiv.Bridge.Float.ofBits32_toBits32, toRat_toBits32, hg])
    rw [hdiv, hpk]; erw [hd]
    have hx : M0 * 2 ^ (e.toInt + z).toNat * 2 ^ (-e.toInt).toNat =
        M0 * 2 ^ z * 2 ^ e.toInt.toNat * 2 ^ (-(e.toInt + z)).toNat := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      congr 2; omega
    rw [if_pos]
    · rfl
    · show ((_ == s) && (M0 * 2 ^ (e.toInt + z).toNat * 2 ^ (-e.toInt).toNat == _)) = true
      rw [hx]; cases s <;> simp
  · rw [if_neg (by simpa using hr), if_neg]
    · rfl
    · generalize LLVM2Lean.IR.FP.pack .float _ = r
      have := no_exact s m e hb hr r
      intro h; exact absurd (h.symm.trans this) (by decide)
end
end Proofs

/-- **Literal narrowing.** Vellvm's `float_to_float32 (b64_of_bits b)` (the `float 0x…` literal,
`hexadecimal_uint_to_float32`) and LLVM2Lean's `FpLit.ofDoubleBits binary32` are the same partial
function of the 64-bit pattern `b`: both reject the same patterns, and agree on the bits of the
accepted ones, NaN payloads included. -/
theorem float_lit_narrow (b : BitVec 64) :
    (Floats.float_to_float32 (ofBits64 b)).map (fun f => (toBits32 f).toNat)
      = (LLVM2Lean.Frontend.Elab.FpLit.ofDoubleBits FVM.IEEEFloat.binary32 b.toNat).toOption := by
  rw [← Equiv.Bridge.Float.toBits64_ofBits64 b, Equiv.Bridge.Float.ofBits64_toBits64]
  generalize ofBits64 b = f
  cases f with
  | B754_zero s => cases s <;> decide
  | B754_infinity s => cases s <;> decide
  | B754_nan s pl h => exact Proofs.nan_case s pl h
  | B754_finite s m e hb => exact Proofs.finite_case s m e hb

/-! ## Non-vacuity (corpus) and mutations (rule 6) -/

section Examples

/-- `tests/llvm-arith/float/float_eq1.ll`: the literals `float 0x41C8400000000000` and
`float 0x41E0000000000000` narrow to the same `float` bits on both sides
(`0x4E420000`, `0x4F000000`); `fcmp oeq` of them is false on both sides. -/
example : (Floats.float_to_float32 (ofBits64 0x41C8400000000000#64)).map (fun f => (toBits32 f).toNat)
    = some 0x4E420000 := by decide
example : (LLVM2Lean.Frontend.Elab.FpLit.ofDoubleBits FVM.IEEEFloat.binary32 0x41C8400000000000).toOption
    = some 0x4E420000 := by decide

/-- `tests/llvm-arith/float/hex_nan_literal.ll`: `float 0x7FF0000020000000` is the signalling NaN
`0x7F800001` on both sides (not quieted). Mutation: the quieted `0x7FC00001` is neither side's. -/
example : (LLVM2Lean.Frontend.Elab.FpLit.ofDoubleBits FVM.IEEEFloat.binary32 0x7FF0000020000000).toOption
    = some 0x7F800001 := by decide
example : (Floats.float_to_float32 (ofBits64 0x7FF0000020000000#64)).map (fun f => (toBits32 f).toNat)
    ≠ some 0x7FC00001 := by decide
/-- Mutation: a pattern with a dropped payload bit (`0x7FF0000010000000`) is rejected by both. -/
example : (LLVM2Lean.Frontend.Elab.FpLit.ofDoubleBits FVM.IEEEFloat.binary32 0x7FF0000010000000).toOption
    = none := by decide

/-- Subnormal boundary: `0x36A0000000000000` is `2^-149`, the least `float`
subnormal, accepted by both sides as `0x00000001`. Mutation: one exponent step below, `2^-150`
(`0x3690000000000000`), is rejected by both. -/
example : (LLVM2Lean.Frontend.Elab.FpLit.ofDoubleBits FVM.IEEEFloat.binary32 0x36A0000000000000).toOption
    = some 0x00000001 := by decide
example : (Floats.float_to_float32 (ofBits64 0x36A0000000000000#64)).map (fun f => (toBits32 f).toNat)
    = some 0x00000001 := by decide
example : (LLVM2Lean.Frontend.Elab.FpLit.ofDoubleBits FVM.IEEEFloat.binary32 0x3690000000000000).toOption
    = none := by decide
example : (Floats.float_to_float32 (ofBits64 0x3690000000000000#64)) = none := by decide

end Examples

end Equiv.Ops.FLit
