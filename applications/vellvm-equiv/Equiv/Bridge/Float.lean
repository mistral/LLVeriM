import Equiv.Bridge.Int
import Vellvm.Numeric.Floats
import LLVM2Lean.IR.Value.Float

/-!
# Bridge: Flocq's `binary32` / `binary64` against their bits

Vellvm's `float` and `double` values are Flocq's `binary32 = binary_float 24 128` and
`binary64 = binary_float 53 1024` (`Flocq/IEEE754/Bits.lean`, `Vellvm/Numeric/Floats.lean`).
LLVM2Lean's are their bits: a `double` is `Val.int 64 v` with `v : PVal 64`
(`LLVM2Lean/IR/Basic.lean:12`), decoded by `FP.unpack` (Lean core's `UnpackedFloat`).

Flocq's `binary_float` keeps a NaN's sign and payload (`B754_nan s pl _`, the payload a non-zero
fraction that fits: `nan_pl`). So Flocq's own encoding `bits_of_b64` is a bijection between
`binary64` and **all** `2^64` bit patterns, NaNs included (`ofBits64_toBits64`,
`toBits64_ofBits64`). This file gives:

* `toBits64 : binary64 → BitVec 64` (Flocq's `bits_of_b64`) and its inverse `ofBits64`
  (`b64_of_bits`); the same at 32 bits;
* the relations `F64Rel` / `F32Rel` (`toBits f = b`), the checkers, soundness, and `PF64Rel` /
  `PF32Rel` towards a defined `PVal`. These are building blocks: statements about whole values
  (poison and the `dtyp` included) use the value relation `ValRel` of the types+values bridge
 , whose `double` / `float` cases are defined through `toBits64` / `toBits32`;
* agreement with Vellvm's own `Float.to_bits` / `of_bits` through the integer bridge (`toBV`);
* **values**: `FP.unpack` of the bits is the value of the Flocq float (`unpack_toBits64`, through
  `toUnpacked`); on non-NaN floats `toUnpacked` is injective, so the bits and the value determine
  each other (`toUnpacked_inj`);
* **NaN payloads, exactly**: a Flocq NaN `B754_nan s pl _` is the bit pattern with sign `s`, the
  exponent all ones and the fraction `pl` (`toBits64_nan`); `nan_pl` says exactly that the fraction
  is non-zero and fits (`nan_pl_53_iff`); its LLVM2Lean class is NaN (`isNaN_toBits64`), signalling
  iff the quiet bit `2^51` is clear in `pl` (`isSNaN_toBits64_nan`); `FP.unpack` forgets the sign
  and payload (`unpack_toBits64_nan`) while Flocq keeps them. Which payload an *operation* returns,
  and rounding and arithmetic generally, are the operations' business, as is the
  narrowing of a `float 0x<16 digits>` literal (Vellvm's `float_to_float32 (b64_of_bits h)`);
* sign operations: Vellvm's `neg` / `abs` are LLVM2Lean's `fneg` / `fabs` on all values, NaNs
  included (`toBits64_neg`, `toBits64_abs`);
* non-vacuity examples on corpus constants and mutation tests.

The kernel evaluates 64-bit Rocq integers poorly: proofs go through `Z.toInt`.
Names: `Z`, `positive` are Rocq's; no broad `open`.
-/

namespace Equiv.Bridge.Float

open Vellvm.Numeric
open LLVM2Lean.IR (PVal FTy)
open Float.Model (UnpackedFloat)
open Equiv.Bridge.Int (toBV ofBV)

/-! ## Flocq's encoding, generically (`Bits.bits_of_binary_float` / `binary_float_of_bits`) -/

namespace Enc
open SpecFloat SpecFloat.Aux Binary

theorem lt_mul_add {a k M m : Int} (ha : a + 1 ≤ k) (hm : m < M) (h0 : 0 ≤ M) :
    a * M + m < k * M := by
  have := Int.mul_le_mul_of_nonneg_right ha h0
  rw [Int.add_mul] at this; omega

theorem join_toInt (mw ew : Z) (hmw : 0 ≤ mw.toInt) (s : Bool) (m e : Z) :
    (Bits.join_bits mw ew s m e).toInt =
      ((if s then (Z.pow (Zpos (xO xH)) ew).toInt else 0) + e.toInt) *
        (Z.pow (Zpos (xO xH)) mw).toInt + m.toInt := by
  unfold Bits.join_bits
  rw [Z.toInt_add, Equiv.Bridge.Num.Z_shiftl_toInt_of_nonneg _ _ hmw, Int.shiftLeft_eq,
    Z.toInt_add, pow2_toInt' _ hmw]
  cases s <;> simp

theorem split_join (mw ew : Z) (hmw : 0 ≤ mw.toInt) (_hew : 0 ≤ ew.toInt) (s : Bool) (m e : Z)
    (hm0 : 0 ≤ m.toInt) (hm1 : m.toInt < (Z.pow (Zpos (xO xH)) mw).toInt)
    (he0 : 0 ≤ e.toInt) (he1 : e.toInt < (Z.pow (Zpos (xO xH)) ew).toInt) :
    Bits.split_bits mw ew (Bits.join_bits mw ew s m e) = ((s, m), e) := by
  have hj := join_toInt mw ew hmw s m e
  unfold Bits.split_bits
  generalize Bits.join_bits mw ew s m e = x at hj ⊢
  generalize hMM : Z.pow (Zpos (xO xH)) mw = mm at hj hm1 ⊢
  generalize hEM : Z.pow (Zpos (xO xH)) ew = em at hj he1 ⊢
  have hmmpos : 0 < mm.toInt := by omega
  have hq := (Int.ediv_emod_unique (a := x.toInt) (b := mm.toInt)
      (q := (if s then em.toInt else 0) + e.toInt) (r := m.toInt) hmmpos).2
      ⟨by rw [hj]; exact Int.add_comm _ _ |>.trans (by rw [Int.mul_comm]), hm0, hm1⟩
  have hdiv : (Z.div x mm).toInt = (if s then em.toInt else 0) + e.toInt := by
    rw [Equiv.Bridge.Num.Z_div_toInt_of_nonneg _ _ (by omega)]; exact hq.1
  have hmod : Z.modulo x mm = m := by
    apply Z.toInt_inj; rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by omega)]; exact hq.2
  have hmod2 : Z.modulo (Z.div x mm) em = e := by
    apply Z.toInt_inj; rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by omega), hdiv]
    cases s
    · simp; exact Int.emod_eq_of_lt he0 he1
    · simp; exact Int.emod_eq_of_lt he0 he1
  have hleb : Z.leb (Z.mul mm em) x = s := by
    rw [Equiv.Bridge.Num.Z_leb_toInt, Z.toInt_mul, hj]
    cases s
    · simp
      have := lt_mul_add (a := e.toInt) (k := em.toInt) (M := mm.toInt) (m := m.toInt)
        (by omega) hm1 (by omega)
      have h1 := Int.mul_comm e.toInt mm.toInt
      have h2 := Int.mul_comm mm.toInt em.toInt
      omega
    · simp only [ite_true, decide_eq_true_eq]
      have h1 := Int.mul_comm mm.toInt em.toInt
      have h2 := Int.mul_nonneg he0 (show 0 ≤ mm.toInt by omega)
      rw [Int.add_mul]
      omega
  simp only [hleb, hmod, hmod2]

/-- Forget the validity proofs. -/
def toFF {prec emax : Z} (x : binary_float prec emax) : full_float :=
  match x with
  | B754_zero s => F754_zero s
  | B754_infinity s => F754_infinity s
  | B754_nan s pl _ => F754_nan s pl
  | B754_finite s m e _ => F754_finite s m e

theorem toFF_FF2B (prec emax : Z) (f : full_float) (h : valid_binary prec emax f = true) :
    toFF (FF2B prec emax f h) = f := by
  cases f <;> rfl

theorem toFF_inj {prec emax : Z} {x y : binary_float prec emax} (h : toFF x = toFF y) : x = y := by
  cases x <;> cases y <;> simp [toFF] at h ⊢ <;> (try obtain ⟨rfl, rfl⟩ := h) <;> (try obtain ⟨rfl, rfl, rfl⟩ := h) <;> (try subst h) <;> trivial

/-- `bits_of_binary_float` on a `full_float`. -/
def bitsFF (mw ew : Z) (x : full_float) : Z :=
  let prec := Z.add mw (Zpos xH)
  let emax := Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))
  match x with
  | F754_zero sx => Bits.join_bits mw ew sx Z0 Z0
  | F754_infinity sx => Bits.join_bits mw ew sx Z0 (Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH))
  | F754_nan sx plx => Bits.join_bits mw ew sx (Zpos plx) (Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH))
  | F754_finite sx mx ex =>
    let m := Z.sub (Zpos mx) (Z.pow (Zpos (xO xH)) mw)
    if Z.leb Z0 m then
      Bits.join_bits mw ew sx m (Z.add (Z.sub ex (emin prec emax)) (Zpos xH))
    else
      Bits.join_bits mw ew sx (Zpos mx) Z0

theorem bits_eq_bitsFF (mw ew : Z)
    (x : binary_float (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))) :
    Bits.bits_of_binary_float mw ew x = bitsFF mw ew (toFF x) := by
  cases x <;> rfl

theorem of_bits_of (mw ew : Z) (Hmw : Z.lt Z0 mw) (Hew : Z.lt Z0 ew)
    (Hmax : Z.lt (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))))
    (x : binary_float (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))) :
    Bits.binary_float_of_bits mw ew Hmw Hew Hmax (Bits.bits_of_binary_float mw ew x) = x := by
  apply toFF_inj
  unfold Bits.binary_float_of_bits
  rw [toFF_FF2B]
  rw [Z.lt_iff_toInt] at Hmw Hew Hmax
  simp only [Z.toInt_Z0] at Hmw Hew
  obtain ⟨MW, hMW⟩ : ∃ MW : Nat, mw.toInt = MW := ⟨mw.toInt.toNat, by omega⟩
  obtain ⟨EW, hEW⟩ : ∃ EW : Nat, ew.toInt = EW := ⟨ew.toInt.toNat, by omega⟩
  have hmm : (Z.pow (Zpos (xO xH)) mw).toInt = ((2 ^ MW : Nat) : Int) := by
    rw [pow2_toInt' mw (by omega), hMW]; simp
  have hem : (Z.pow (Zpos (xO xH)) ew).toInt = ((2 ^ EW : Nat) : Int) := by
    rw [pow2_toInt' ew (by omega), hEW]; simp
  have hemax :
      (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))).toInt = ((2 ^ (EW - 1) : Nat) : Int) := by
    rw [pow2_toInt' _ (by rw [Z.toInt_sub]; simp; omega), Z.toInt_sub, hEW]
    simp only [Z.toInt_Zpos, positive.toNat]
    congr 2; omega
  have hEW2 : 2 ^ EW = 2 * 2 ^ (EW - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hMW1 : 2 ≤ 2 ^ MW := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ MW by omega); simpa using this
  have hMW2 : 2 ^ (MW + 1) = 2 * 2 ^ MW := Nat.pow_succ' 
  generalize hMM : 2 ^ MW = MM at hmm hMW1 hMW2
  generalize 2 ^ (EW - 1) = EH at hemax hEW2
  generalize 2 ^ EW = EM at hem hEW2
  have hprec : (Z.add mw (Zpos xH)).toInt = MW + 1 := by rw [Z.toInt_add, hMW]; simp
  have hemin : (emin (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))).toInt =
      3 - (EH : Int) - (MW + 1) := by
    rw [emin_toInt, hprec, hemax]
  rw [hprec, hemax] at Hmax
  have hmw0 : 0 ≤ mw.toInt := by omega
  have hew0 : 0 ≤ ew.toInt := by omega
  have hEM1 : (Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH)).toInt = (EM : Int) - 1 := by
    rw [Z.toInt_sub, hem]; rfl
  cases x with
  | B754_zero s =>
    simp only [toFF, Bits.bits_of_binary_float]
    unfold Bits.binary_float_of_bits_aux
    rw [split_join mw ew hmw0 hew0 s Z0 Z0 (by simp) (by simp; omega) (by simp) (by simp; omega)]
    rfl
  | B754_infinity s =>
    simp only [toFF, Bits.bits_of_binary_float]
    unfold Bits.binary_float_of_bits_aux
    rw [split_join mw ew hmw0 hew0 s _ _ (by simp) (by simp; omega) (by omega) (by omega)]
    have h1 : Z.eqb (Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH)) Z0 = false := by
      rw [Equiv.Bridge.Num.Z_eqb_toInt, hEM1]; simp; omega
    simp only [h1, Equiv.Bridge.Num.Z_eqb_toInt, beq_self_eq_true, ite_true]
    rfl
  | B754_nan s pl hpl =>
    simp only [toFF, Bits.bits_of_binary_float]
    unfold Bits.binary_float_of_bits_aux
    rw [Bits.nan_pl_iff, hprec] at hpl
    have hd := digits2_pos_spec pl
    have hplt : (pl.toNat : Int) < MM := by
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · have := Pos.toNat_pos pl; omega
      · have : 2 ^ (digits2_pos pl).toNat ≤ 2 ^ MW := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    rw [split_join mw ew hmw0 hew0 s _ _ (by simp) (by simp; omega) (by omega) (by omega)]
    have h1 : Z.eqb (Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH)) Z0 = false := by
      rw [Equiv.Bridge.Num.Z_eqb_toInt, hEM1]; simp; omega
    simp only [h1, Equiv.Bridge.Num.Z_eqb_toInt, beq_self_eq_true, ite_true]
    rfl
  | B754_finite s m e hb =>
    rw [bounded_iff, hprec, hemax] at hb
    have hd := digits2_pos_spec m
    have hm0 := Pos.toNat_pos m
    simp only [toFF, Bits.bits_of_binary_float]
    by_cases hn : (MM : Int) ≤ m.toNat
    · -- normal
      have hD : (digits2_pos m).toNat = MW + 1 := by
        have := isDig_lower hd (k := MW + 1) (by omega) (by simp; omega)
        omega
      have hlt : m.toNat < 2 * MM := by
        rcases hd with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · omega
        · rw [hD, hMW2] at h3; exact h3
      have hle : Z.leb Z0 (Z.sub (Zpos m) (Z.pow (Zpos (xO xH)) mw)) = true := by
        rw [Z.leb_iff_toInt, Z.toInt_sub, hmm]; simp; omega
      simp only [hle, ite_true]
      unfold Bits.binary_float_of_bits_aux
      rw [split_join mw ew hmw0 hew0 s _ _ (by rw [Z.toInt_sub, hmm]; simp; omega)
        (by rw [Z.toInt_sub, hmm]; simp; omega)
        (by rw [Z.toInt_add, Z.toInt_sub, hemin]; simp; omega)
        (by rw [Z.toInt_add, Z.toInt_sub, hemin, hem]; simp; omega)]
      have h1 : Z.eqb (Z.add (Z.sub e (emin (Z.add mw (Zpos xH))
          (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))))) (Zpos xH)) Z0 = false := by
        rw [Equiv.Bridge.Num.Z_eqb_toInt, Z.toInt_add, Z.toInt_sub, hemin]; simp; omega
      have h2 : Z.eqb (Z.add (Z.sub e (emin (Z.add mw (Zpos xH))
          (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))))) (Zpos xH))
          (Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH)) = false := by
        rw [Equiv.Bridge.Num.Z_eqb_toInt, Z.toInt_add, Z.toInt_sub, hemin, hEM1]; simp; omega
      have h3 : Z.add (Z.sub (Zpos m) (Z.pow (Zpos (xO xH)) mw)) (Z.pow (Zpos (xO xH)) mw) =
          Zpos m := by
        apply Z.toInt_inj; rw [Z.toInt_add, Z.toInt_sub]; omega
      have h4 : Z.sub (Z.add (Z.add (Z.sub e (emin (Z.add mw (Zpos xH))
          (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))))) (Zpos xH))
          (emin (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))))) (Zpos xH) = e := by
        apply Z.toInt_inj; simp only [Z.toInt_add, Z.toInt_sub]; omega
      simp only [h1, h2, h3, h4]
      rfl
    · -- subnormal
      have hD : (digits2_pos m).toNat ≤ MW := isDig_upper hd (by omega)
      have he : e = emin (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))) := by
        apply Z.toInt_inj; rw [hemin]; omega
      have hle : Z.leb Z0 (Z.sub (Zpos m) (Z.pow (Zpos (xO xH)) mw)) = false := by
        rw [Equiv.Bridge.Num.Z_leb_toInt, Z.toInt_sub, hmm]; simp; omega
      simp only [hle, Bool.false_eq_true, ite_false]
      unfold Bits.binary_float_of_bits_aux
      rw [split_join mw ew hmw0 hew0 s _ _ (by simp) (by rw [hmm]; simp; omega) (by simp)
        (by rw [hem]; simp; omega)]
      subst he
      rfl

theorem join_split (mw ew : Z) (hmw : 0 ≤ mw.toInt) (hew : 0 ≤ ew.toInt) (z : Z)
    (hz0 : 0 ≤ z.toInt)
    (hz1 : z.toInt < 2 * ((Z.pow (Zpos (xO xH)) mw).toInt * (Z.pow (Zpos (xO xH)) ew).toInt)) :
    ∃ sx mx ex, Bits.split_bits mw ew z = ((sx, mx), ex) ∧
      0 ≤ mx.toInt ∧ mx.toInt < (Z.pow (Zpos (xO xH)) mw).toInt ∧
      0 ≤ ex.toInt ∧ ex.toInt < (Z.pow (Zpos (xO xH)) ew).toInt ∧
      Bits.join_bits mw ew sx mx ex = z := by
  have hj := join_toInt mw ew hmw
  have hmmp : 0 < (Z.pow (Zpos (xO xH)) mw).toInt := by
    rw [pow2_toInt' _ hmw]; have := Nat.two_pow_pos mw.toInt.toNat; omega
  have hemp : 0 < (Z.pow (Zpos (xO xH)) ew).toInt := by
    rw [pow2_toInt' _ hew]; have := Nat.two_pow_pos ew.toInt.toNat; omega
  unfold Bits.split_bits
  generalize Z.pow (Zpos (xO xH)) mw = mm at hj hmmp hz1 ⊢
  generalize Z.pow (Zpos (xO xH)) ew = em at hj hemp hz1 ⊢
  refine ⟨_, _, _, rfl, ?_⟩
  have hmod := Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg z mm (by omega)
  have hdiv := Equiv.Bridge.Num.Z_div_toInt_of_nonneg z mm (by omega)
  have hmod2 := Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg (Z.div z mm) em (by omega)
  rw [hdiv] at hmod2
  have hdm := Int.mul_ediv_add_emod z.toInt mm.toInt
  have hm0 := Int.emod_nonneg z.toInt (b := mm.toInt) (by omega)
  have hm1 := Int.emod_lt_of_pos z.toInt hmmp
  have hq0 : 0 ≤ z.toInt / mm.toInt := Int.ediv_nonneg hz0 (by omega)
  have hq1 : z.toInt / mm.toInt < 2 * em.toInt := by
    rw [Int.ediv_lt_iff_lt_mul hmmp]; rw [Int.mul_assoc, Int.mul_comm em.toInt]; exact hz1
  have hleb : Z.leb (Z.mul mm em) z = decide (em.toInt ≤ z.toInt / mm.toInt) := by
    rw [Equiv.Bridge.Num.Z_leb_toInt, Z.toInt_mul]
    rw [decide_eq_decide, Int.le_ediv_iff_mul_le hmmp, Int.mul_comm]
  refine ⟨by rw [hmod]; exact hm0, by rw [hmod]; exact hm1, ?_⟩
  have he0 : 0 ≤ z.toInt / mm.toInt % em.toInt := Int.emod_nonneg _ (by omega)
  have he1 : z.toInt / mm.toInt % em.toInt < em.toInt := Int.emod_lt_of_pos _ hemp
  refine ⟨by rw [hmod2]; exact he0, by rw [hmod2]; exact he1, ?_⟩
  rw [hleb]
  apply Z.toInt_inj
  rw [hj, hmod, hmod2]
  by_cases hc : em.toInt ≤ z.toInt / mm.toInt
  · have : z.toInt / mm.toInt % em.toInt = z.toInt / mm.toInt - em.toInt := by
      rw [Int.emod_def]
      have : z.toInt / mm.toInt / em.toInt = 1 := by
        rw [Int.ediv_emod_unique hemp |>.2 ⟨show z.toInt / mm.toInt - em.toInt + em.toInt * 1 = _ by omega, by omega, by omega⟩ |>.1]
      rw [this]; omega
    simp only [hc, decide_true, ite_true, this]
    have := Int.mul_comm mm.toInt (z.toInt / mm.toInt)
    rw [show em.toInt + (z.toInt / mm.toInt - em.toInt) = z.toInt / mm.toInt by omega]
    omega
  · have : z.toInt / mm.toInt % em.toInt = z.toInt / mm.toInt := Int.emod_eq_of_lt hq0 (by omega)
    simp only [hc, decide_false, this]
    have := Int.mul_comm mm.toInt (z.toInt / mm.toInt)
    simp; omega

theorem join_bound (mw ew : Z) (hmw : 0 ≤ mw.toInt) (s : Bool) (m e : Z)
    (hm0 : 0 ≤ m.toInt) (hm1 : m.toInt < (Z.pow (Zpos (xO xH)) mw).toInt)
    (he0 : 0 ≤ e.toInt) (he1 : e.toInt < (Z.pow (Zpos (xO xH)) ew).toInt) :
    0 ≤ (Bits.join_bits mw ew s m e).toInt ∧ (Bits.join_bits mw ew s m e).toInt <
      2 * ((Z.pow (Zpos (xO xH)) mw).toInt * (Z.pow (Zpos (xO xH)) ew).toInt) := by
  rw [join_toInt mw ew hmw]
  generalize (Z.pow (Zpos (xO xH)) mw).toInt = MM at hm1 ⊢
  generalize (Z.pow (Zpos (xO xH)) ew).toInt = EM at he1 ⊢
  have hq0 : 0 ≤ (if s = true then EM else 0) + e.toInt := by split <;> omega
  have hq1 : (if s = true then EM else 0) + e.toInt + 1 ≤ 2 * EM := by split <;> omega
  have := lt_mul_add hq1 hm1 (by omega)
  have := Int.mul_nonneg hq0 (show 0 ≤ MM by omega)
  have h3 : 2 * EM * MM = 2 * (MM * EM) := by
    rw [Int.mul_assoc, Int.mul_comm EM MM]
  omega

theorem pow_total (mw ew : Z) (hmw : 0 ≤ mw.toInt) (hew : 0 ≤ ew.toInt) :
    2 * ((Z.pow (Zpos (xO xH)) mw).toInt * (Z.pow (Zpos (xO xH)) ew).toInt) =
      ((2 ^ (mw.toInt + ew.toInt + 1).toNat : Nat) : Int) := by
  rw [pow2_toInt' _ hmw, pow2_toInt' _ hew,
    show (mw.toInt + ew.toInt + 1).toNat = mw.toInt.toNat + ew.toInt.toNat + 1 by omega,
    Nat.pow_succ, Nat.pow_add]
  push_cast
  rw [Int.mul_comm]

theorem bits_repr (mw ew : Z) (Hmw : Z.lt Z0 mw) (Hew : Z.lt Z0 ew)
    (x : binary_float (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))) :
    ∃ s m e, Bits.bits_of_binary_float mw ew x = Bits.join_bits mw ew s m e ∧
      0 ≤ m.toInt ∧ m.toInt < (Z.pow (Zpos (xO xH)) mw).toInt ∧
      0 ≤ e.toInt ∧ e.toInt < (Z.pow (Zpos (xO xH)) ew).toInt := by
  rw [Z.lt_iff_toInt] at Hmw Hew
  simp only [Z.toInt_Z0] at Hmw Hew
  obtain ⟨MW, hMW⟩ : ∃ MW : Nat, mw.toInt = MW := ⟨mw.toInt.toNat, by omega⟩
  obtain ⟨EW, hEW⟩ : ∃ EW : Nat, ew.toInt = EW := ⟨ew.toInt.toNat, by omega⟩
  have hmm : (Z.pow (Zpos (xO xH)) mw).toInt = ((2 ^ MW : Nat) : Int) := by
    rw [pow2_toInt' mw (by omega), hMW]; simp
  have hem : (Z.pow (Zpos (xO xH)) ew).toInt = ((2 ^ EW : Nat) : Int) := by
    rw [pow2_toInt' ew (by omega), hEW]; simp
  have hemax :
      (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))).toInt = ((2 ^ (EW - 1) : Nat) : Int) := by
    rw [pow2_toInt' _ (by rw [Z.toInt_sub]; simp; omega), Z.toInt_sub, hEW]
    simp only [Z.toInt_Zpos, positive.toNat]
    congr 2; omega
  have hEW2 : 2 ^ EW = 2 * 2 ^ (EW - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hMW1 : 2 ≤ 2 ^ MW := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ MW by omega); simpa using this
  have hMW2 : 2 ^ (MW + 1) = 2 * 2 ^ MW := Nat.pow_succ'
  have hEH0 := Nat.two_pow_pos (EW - 1)
  generalize hMM : 2 ^ MW = MM at hmm hMW1 hMW2
  generalize 2 ^ (EW - 1) = EH at hemax hEW2 hEH0
  generalize 2 ^ EW = EM at hem hEW2
  have hprec : (Z.add mw (Zpos xH)).toInt = MW + 1 := by rw [Z.toInt_add, hMW]; simp
  have hemin : (emin (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))).toInt =
      3 - (EH : Int) - (MW + 1) := by
    rw [emin_toInt, hprec, hemax]
  have hEM1 : (Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH)).toInt = (EM : Int) - 1 := by
    rw [Z.toInt_sub, hem]; rfl
  rw [hmm, hem]
  cases x with
  | B754_zero s => exact ⟨s, Z0, Z0, rfl, by simp, by simp; omega, by simp, by simp; omega⟩
  | B754_infinity s =>
    exact ⟨s, Z0, _, rfl, by simp, by simp; omega, by rw [hEM1]; omega, by rw [hEM1]; omega⟩
  | B754_nan s pl hpl =>
    rw [Bits.nan_pl_iff, hprec] at hpl
    have hd := digits2_pos_spec pl
    have hplt : (pl.toNat : Int) < MM := by
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · have := Pos.toNat_pos pl; omega
      · have : 2 ^ (digits2_pos pl).toNat ≤ 2 ^ MW := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    exact ⟨s, Zpos pl, _, rfl, by simp, by simp; omega, by rw [hEM1]; omega,
      by rw [hEM1]; omega⟩
  | B754_finite s m e hb =>
    rw [bounded_iff, hprec, hemax] at hb
    have hd := digits2_pos_spec m
    have hm0 := Pos.toNat_pos m
    simp only [Bits.bits_of_binary_float]
    have hDle : (digits2_pos m).toNat ≤ MW + 1 := by omega
    have hlt : m.toNat < 2 * MM := by
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · omega
      · have : 2 ^ (digits2_pos m).toNat ≤ 2 ^ (MW + 1) :=
          Nat.pow_le_pow_right (by decide) hDle
        omega
    by_cases hn : (MM : Int) ≤ m.toNat
    · have hle : Z.leb Z0 (Z.sub (Zpos m) (Z.pow (Zpos (xO xH)) mw)) = true := by
        rw [Z.leb_iff_toInt, Z.toInt_sub, hmm]; simp; omega
      simp only [hle, ite_true]
      refine ⟨s, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Z.toInt_sub, Z.toInt_add, hmm, hemin, Z.toInt_Zpos, positive.toNat] <;> omega
    · have hle : Z.leb Z0 (Z.sub (Zpos m) (Z.pow (Zpos (xO xH)) mw)) = false := by
        rw [Equiv.Bridge.Num.Z_leb_toInt, Z.toInt_sub, hmm]; simp; omega
      simp only [hle, Bool.false_eq_true, ite_false]
      exact ⟨s, _, _, rfl, by simp, by simp; omega, by simp, by simp; omega⟩

theorem range (mw ew : Z) (Hmw : Z.lt Z0 mw) (Hew : Z.lt Z0 ew)
    (x : binary_float (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))) :
    0 ≤ (Bits.bits_of_binary_float mw ew x).toInt ∧
      (Bits.bits_of_binary_float mw ew x).toInt < 2 ^ (mw.toInt + ew.toInt + 1).toNat := by
  have hmw : 0 ≤ mw.toInt := by rw [Z.lt_iff_toInt] at Hmw; simp at Hmw; omega
  have hew : 0 ≤ ew.toInt := by rw [Z.lt_iff_toInt] at Hew; simp at Hew; omega
  obtain ⟨s, m, e, h, h1, h2, h3, h4⟩ := bits_repr mw ew Hmw Hew x
  rw [h]
  have := join_bound mw ew hmw s m e h1 h2 h3 h4
  rw [pow_total mw ew hmw hew] at this
  exact_mod_cast this

theorem bits_of_of_bits (mw ew : Z) (Hmw : Z.lt Z0 mw) (Hew : Z.lt Z0 ew)
    (Hmax : Z.lt (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))) (z : Z)
    (hz : 0 ≤ z.toInt ∧ z.toInt < 2 ^ (mw.toInt + ew.toInt + 1).toNat) :
    Bits.bits_of_binary_float mw ew (Bits.binary_float_of_bits mw ew Hmw Hew Hmax z) = z := by
  have hmw : 0 ≤ mw.toInt := by rw [Z.lt_iff_toInt] at Hmw; simp at Hmw; omega
  have hew : 0 ≤ ew.toInt := by rw [Z.lt_iff_toInt] at Hew; simp at Hew; omega
  rw [bits_eq_bitsFF]
  unfold Bits.binary_float_of_bits
  rw [toFF_FF2B]
  have hz1 : z.toInt < 2 * ((Z.pow (Zpos (xO xH)) mw).toInt * (Z.pow (Zpos (xO xH)) ew).toInt) := by
    rw [pow_total mw ew hmw hew]; exact_mod_cast hz.2
  obtain ⟨sx, mx, ex, hs, hm0, hm1, he0, he1, hjz⟩ := join_split mw ew hmw hew z hz.1 hz1
  conv => rhs; rw [← hjz]
  unfold Bits.binary_float_of_bits_aux
  rw [hs]
  rw [Z.lt_iff_toInt] at Hmw Hew Hmax
  simp only [Z.toInt_Z0] at Hmw Hew
  obtain ⟨MW, hMW⟩ : ∃ MW : Nat, mw.toInt = MW := ⟨mw.toInt.toNat, by omega⟩
  obtain ⟨EW, hEW⟩ : ∃ EW : Nat, ew.toInt = EW := ⟨ew.toInt.toNat, by omega⟩
  have hmm : (Z.pow (Zpos (xO xH)) mw).toInt = ((2 ^ MW : Nat) : Int) := by
    rw [pow2_toInt' mw (by omega), hMW]; simp
  have hem : (Z.pow (Zpos (xO xH)) ew).toInt = ((2 ^ EW : Nat) : Int) := by
    rw [pow2_toInt' ew (by omega), hEW]; simp
  have hemax :
      (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))).toInt = ((2 ^ (EW - 1) : Nat) : Int) := by
    rw [pow2_toInt' _ (by rw [Z.toInt_sub]; simp; omega), Z.toInt_sub, hEW]
    simp only [Z.toInt_Zpos, positive.toNat]
    congr 2; omega
  have hEW2 : 2 ^ EW = 2 * 2 ^ (EW - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hMW1 : 2 ≤ 2 ^ MW := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ MW by omega); simpa using this
  have hEH0 := Nat.two_pow_pos (EW - 1)
  generalize hMM : 2 ^ MW = MM at hmm hMW1
  generalize 2 ^ (EW - 1) = EH at hemax hEW2 hEH0
  generalize 2 ^ EW = EM at hem hEW2
  have hprec : (Z.add mw (Zpos xH)).toInt = MW + 1 := by rw [Z.toInt_add, hMW]; simp
  have hemin : (emin (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))).toInt =
      3 - (EH : Int) - (MW + 1) := by
    rw [emin_toInt, hprec, hemax]
  have hEM1 : (Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH)).toInt = (EM : Int) - 1 := by
    rw [Z.toInt_sub, hem]; rfl
  rw [hmm] at hm1; rw [hem] at he1
  simp only
  split
  · rename_i hex
    rw [Z.eqb_iff_toInt] at hex
    have hex' : ex = Z0 := Z.toInt_inj hex
    subst hex'
    cases mx with
    | Z0 => rfl
    | Zneg p => simp at hm0; have := Pos.toNat_pos p; omega
    | Zpos px =>
      have hle : Z.leb Z0 (Z.sub (Zpos px) (Z.pow (Zpos (xO xH)) mw)) = false := by
        rw [Equiv.Bridge.Num.Z_leb_toInt, Z.toInt_sub, hmm]; simp at hm1 ⊢; omega
      simp only [bitsFF, hle, Bool.false_eq_true, ite_false]
  · split
    · rename_i _ hex
      rw [Z.eqb_iff_toInt] at hex
      have hex' : ex = Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH) := Z.toInt_inj hex
      subst hex'
      cases mx with
      | Z0 => rfl
      | Zneg p => simp at hm0; have := Pos.toNat_pos p; omega
      | Zpos px => rfl
    · rename_i hex1 hex2
      rw [Equiv.Bridge.Num.Z_eqb_toInt] at hex1 hex2
      simp only [beq_iff_eq] at hex1 hex2
      rw [hEM1] at hex2
      simp only [Z.toInt_Z0] at hex1
      have hv : (Z.add mx (Z.pow (Zpos (xO xH)) mw)).toInt = mx.toInt + (MM : Int) := by
        rw [Z.toInt_add, hmm]
      generalize hV : Z.add mx (Z.pow (Zpos (xO xH)) mw) = v at hv
      cases v with
      | Z0 => simp at hv; omega
      | Zneg p => simp at hv; have := Pos.toNat_pos p; omega
      | Zpos px =>
        simp only [Z.toInt_Zpos] at hv
        have hle : Z.leb Z0 (Z.sub (Zpos px) (Z.pow (Zpos (xO xH)) mw)) = true := by
          rw [Z.leb_iff_toInt, Z.toInt_sub, hmm]; simp; omega
        simp only [bitsFF, hle, ite_true]
        have h1 : Z.sub (Zpos px) (Z.pow (Zpos (xO xH)) mw) = mx := by
          apply Z.toInt_inj; rw [Z.toInt_sub, hmm]; simp; omega
        have h2 : Z.add (Z.sub (Z.sub (Z.add ex (emin (Z.add mw (Zpos xH))
            (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))))) (Zpos xH))
            (emin (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))))) (Zpos xH) =
            ex := by
          apply Z.toInt_inj; simp only [Z.toInt_add, Z.toInt_sub]; omega
        rw [h1, h2]

end Enc


section Generic

variable (mw ew : Z) (Hmw : Z.lt Z0 mw) (Hew : Z.lt Z0 ew)
  (Hmax : Z.lt (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))))

-- `include`: the statement does not mention `Hmw`, `Hew`, and without them it is false
-- (`mw = 5`, `ew = -1`: `+∞` encodes to `-32`).
include Hmw Hew in
/-- The bits of a float are a natural number below `2^(mw + ew + 1)`. -/
theorem bits_of_binary_float_range
    (x : Binary.binary_float (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))) :
    0 ≤ (Bits.bits_of_binary_float mw ew x).toInt ∧
      (Bits.bits_of_binary_float mw ew x).toInt < 2 ^ (mw.toInt + ew.toInt + 1).toNat :=
  Enc.range mw ew Hmw Hew x

/-- Decoding the bits of a float gives it back, NaN payload included (Rocq/Flocq:
`binary_float_of_bits_of_binary_float`). -/
theorem binary_float_of_bits_of_binary_float
    (x : Binary.binary_float (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))) :
    Bits.binary_float_of_bits mw ew Hmw Hew Hmax (Bits.bits_of_binary_float mw ew x) = x :=
  Enc.of_bits_of mw ew Hmw Hew Hmax x

/-- Encoding the float of bits in range gives them back (Rocq/Flocq:
`bits_of_binary_float_of_bits`). -/
theorem bits_of_binary_float_of_bits (z : Z)
    (hz : 0 ≤ z.toInt ∧ z.toInt < 2 ^ (mw.toInt + ew.toInt + 1).toNat) :
    Bits.bits_of_binary_float mw ew (Bits.binary_float_of_bits mw ew Hmw Hew Hmax z) = z :=
  Enc.bits_of_of_bits mw ew Hmw Hew Hmax z hz

end Generic

/-! ## The bijections -/

/-- The bits of a `binary64` (Flocq's `bits_of_b64`). -/
def toBits64 (f : Bits.binary64) : BitVec 64 :=
  BitVec.ofNat 64 (Bits.bits_of_b64 f).toInt.toNat

/-- The `binary64` of some bits (Flocq's `b64_of_bits`). -/
def ofBits64 (b : BitVec 64) : Bits.binary64 :=
  Bits.b64_of_bits (Z.ofInt b.toNat)

/-- The bits of a `binary32` (Flocq's `bits_of_b32`). -/
def toBits32 (f : Bits.binary32) : BitVec 32 :=
  BitVec.ofNat 32 (Bits.bits_of_b32 f).toInt.toNat

/-- The `binary32` of some bits (Flocq's `b32_of_bits`). -/
def ofBits32 (b : BitVec 32) : Bits.binary32 :=
  Bits.b32_of_bits (Z.ofInt b.toNat)

theorem bits_of_b64_range (f : Bits.binary64) :
    0 ≤ (Bits.bits_of_b64 f).toInt ∧ (Bits.bits_of_b64 f).toInt < 2 ^ 64 := by
  have := bits_of_binary_float_range 52 11 rfl rfl f
  have h1 : (52 : Z).toInt = 52 := Z.toInt_ofInt _
  have h2 : (11 : Z).toInt = 11 := Z.toInt_ofInt _
  rw [h1, h2] at this
  exact this
theorem bits_of_b32_range (f : Bits.binary32) :
    0 ≤ (Bits.bits_of_b32 f).toInt ∧ (Bits.bits_of_b32 f).toInt < 2 ^ 32 := by
  have := bits_of_binary_float_range 23 8 rfl rfl f
  have h1 : (23 : Z).toInt = 23 := Z.toInt_ofInt _
  have h2 : (8 : Z).toInt = 8 := Z.toInt_ofInt _
  rw [h1, h2] at this
  exact this

theorem toBits64_toNat (f : Bits.binary64) :
    ((toBits64 f).toNat : Int) = (Bits.bits_of_b64 f).toInt := by
  have := bits_of_b64_range f
  simp only [toBits64, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem toBits32_toNat (f : Bits.binary32) :
    ((toBits32 f).toNat : Int) = (Bits.bits_of_b32 f).toInt := by
  have := bits_of_b32_range f
  simp only [toBits32, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- `toBits64` is `BitVec.ofInt` of Flocq's bits (the form of `Bridge/Val.lean`'s placeholder
`floatBits64`). -/
theorem toBits64_eq_ofInt (f : Bits.binary64) :
    toBits64 f = BitVec.ofInt 64 (Bits.bits_of_b64 f).toInt := by
  apply BitVec.eq_of_toNat_eq
  have := bits_of_b64_range f
  have h := toBits64_toNat f
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt this.1 (by omega)]
  omega
theorem toBits32_eq_ofInt (f : Bits.binary32) :
    toBits32 f = BitVec.ofInt 32 (Bits.bits_of_b32 f).toInt := by
  apply BitVec.eq_of_toNat_eq
  have := bits_of_b32_range f
  have h := toBits32_toNat f
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt this.1 (by omega)]
  omega

theorem ofBits64_toBits64 (f : Bits.binary64) : ofBits64 (toBits64 f) = f := by
  have h : Z.ofInt (toBits64 f).toNat = Bits.bits_of_b64 f := by
    apply Z.toInt_inj; rw [Z.toInt_ofInt]; exact toBits64_toNat f
  unfold ofBits64; rw [h]
  exact binary_float_of_bits_of_binary_float 52 11 rfl rfl rfl f
theorem toBits64_ofBits64 (b : BitVec 64) : toBits64 (ofBits64 b) = b := by
  apply BitVec.eq_of_toNat_eq
  have h := toBits64_toNat (ofBits64 b)
  have e : Bits.bits_of_b64 (ofBits64 b) = Z.ofInt b.toNat := by
    apply bits_of_binary_float_of_bits 52 11 rfl rfl rfl
    have h1 : (52 : Z).toInt = 52 := Z.toInt_ofInt _
    have h2 : (11 : Z).toInt = 11 := Z.toInt_ofInt _
    rw [Z.toInt_ofInt, h1, h2]; have := b.isLt; constructor <;> simp <;> omega
  rw [e, Z.toInt_ofInt] at h; omega
theorem ofBits32_toBits32 (f : Bits.binary32) : ofBits32 (toBits32 f) = f := by
  have h : Z.ofInt (toBits32 f).toNat = Bits.bits_of_b32 f := by
    apply Z.toInt_inj; rw [Z.toInt_ofInt]; exact toBits32_toNat f
  unfold ofBits32; rw [h]
  exact binary_float_of_bits_of_binary_float 23 8 rfl rfl rfl f
theorem toBits32_ofBits32 (b : BitVec 32) : toBits32 (ofBits32 b) = b := by
  apply BitVec.eq_of_toNat_eq
  have h := toBits32_toNat (ofBits32 b)
  have e : Bits.bits_of_b32 (ofBits32 b) = Z.ofInt b.toNat := by
    apply bits_of_binary_float_of_bits 23 8 rfl rfl rfl
    have h1 : (23 : Z).toInt = 23 := Z.toInt_ofInt _
    have h2 : (8 : Z).toInt = 8 := Z.toInt_ofInt _
    rw [Z.toInt_ofInt, h1, h2]; have := b.isLt; constructor <;> simp <;> omega
  rw [e, Z.toInt_ofInt] at h; omega

theorem toBits64_injective : Function.Injective toBits64 := fun f g h => by
  rw [← ofBits64_toBits64 f, h, ofBits64_toBits64]
theorem toBits64_surjective : Function.Surjective toBits64 := fun b => ⟨_, toBits64_ofBits64 b⟩
theorem toBits32_injective : Function.Injective toBits32 := fun f g h => by
  rw [← ofBits32_toBits32 f, h, ofBits32_toBits32]
theorem toBits32_surjective : Function.Surjective toBits32 := fun b => ⟨_, toBits32_ofBits32 b⟩

/-! ## Vellvm's own `to_bits` / `of_bits` (through the integer bridge) -/

theorem toBV_Float_to_bits (f : Floats.float) : toBV 64 (Floats.Float.to_bits f) = toBits64 f := by
  rw [toBits64_eq_ofInt]; exact Equiv.Bridge.Int.toBV_repr 64 _
theorem Float_of_bits_ofBV (b : BitVec 64) : Floats.Float.of_bits (ofBV 64 b) = ofBits64 b := by
  have h : Integers.unsigned 64 (ofBV 64 b) = Z.ofInt b.toNat := by
    apply Z.toInt_inj
    rw [Equiv.Bridge.Int.unsigned_toInt, Z.toInt_ofInt]
    have := Equiv.Bridge.Int.toBV_ofBV 64 b
    exact congrArg (fun x : BitVec 64 => (x.toNat : Int)) this
  show Bits.b64_of_bits (Integers.unsigned 64 (ofBV 64 b)) = _
  rw [h]; rfl
theorem toBV_Float32_to_bits (f : Floats.float32) :
    toBV 32 (Floats.Float32.to_bits f) = toBits32 f := by
  rw [toBits32_eq_ofInt]; exact Equiv.Bridge.Int.toBV_repr 32 _
theorem Float32_of_bits_ofBV (b : BitVec 32) :
    Floats.Float32.of_bits (ofBV 32 b) = ofBits32 b := by
  have h : Integers.unsigned 32 (ofBV 32 b) = Z.ofInt b.toNat := by
    apply Z.toInt_inj
    rw [Equiv.Bridge.Int.unsigned_toInt, Z.toInt_ofInt]
    have := Equiv.Bridge.Int.toBV_ofBV 32 b
    exact congrArg (fun x : BitVec 32 => (x.toNat : Int)) this
  show Bits.b32_of_bits (Integers.unsigned 32 (ofBV 32 b)) = _
  rw [h]; rfl

/-! ## The relations, checkers and soundness -/

/-- A Vellvm `double` denotes these bits. -/
def F64Rel (f : Floats.float) (b : BitVec 64) : Prop := toBits64 f = b
/-- A Vellvm `float` denotes these bits. -/
def F32Rel (f : Floats.float32) (b : BitVec 32) : Prop := toBits32 f = b
/-- A Vellvm `double` denotes a defined LLVM2Lean value of width 64 (`Val.int 64 v`). A building
block: statements use `ValRel`, which adds the type and poison. -/
def PF64Rel (f : Floats.float) (v : PVal 64) : Prop := v = .val (toBits64 f)
/-- A Vellvm `float` denotes a defined LLVM2Lean value of width 32. -/
def PF32Rel (f : Floats.float32) (v : PVal 32) : Prop := v = .val (toBits32 f)

def f64Check (f : Floats.float) (b : BitVec 64) : Bool := toBits64 f == b
def f32Check (f : Floats.float32) (b : BitVec 32) : Bool := toBits32 f == b
def pf64Check (f : Floats.float) (v : PVal 64) : Bool := v == .val (toBits64 f)
def pf32Check (f : Floats.float32) (v : PVal 32) : Bool := v == .val (toBits32 f)

theorem f64Check_sound {f : Floats.float} {b : BitVec 64} (h : f64Check f b = true) :
    F64Rel f b := by
  simpa [f64Check, F64Rel] using h
theorem f32Check_sound {f : Floats.float32} {b : BitVec 32} (h : f32Check f b = true) :
    F32Rel f b := by
  simpa [f32Check, F32Rel] using h
theorem pf64Check_sound {f : Floats.float} {v : PVal 64} (h : pf64Check f v = true) :
    PF64Rel f v := by
  simpa [pf64Check, PF64Rel] using h
theorem pf32Check_sound {f : Floats.float32} {v : PVal 32} (h : pf32Check f v = true) :
    PF32Rel f v := by
  simpa [pf32Check, PF32Rel] using h

/-- The relation is a bijection: functional and injective on both sides. -/
theorem F64Rel.functional {f : Floats.float} {b c : BitVec 64} (h₁ : F64Rel f b) (h₂ : F64Rel f c) :
    b = c := h₁ ▸ h₂
theorem F64Rel.injective {f g : Floats.float} {b : BitVec 64} (h₁ : F64Rel f b) (h₂ : F64Rel g b) :
    f = g := toBits64_injective (h₁.trans h₂.symm)
theorem F32Rel.functional {f : Floats.float32} {b c : BitVec 32} (h₁ : F32Rel f b)
    (h₂ : F32Rel f c) : b = c := h₁ ▸ h₂
theorem F32Rel.injective {f g : Floats.float32} {b : BitVec 32} (h₁ : F32Rel f b)
    (h₂ : F32Rel g b) : f = g := toBits32_injective (h₁.trans h₂.symm)

/-! ## Values: LLVM2Lean's `unpack` of the bits -/

/-- The value of a Flocq float as Lean core's `UnpackedFloat`: a NaN loses its sign and payload,
a finite float `(-1)^s · m · 2^e` is `finite s m e`. -/
def toUnpacked {prec emax : Z} : Binary.binary_float prec emax → UnpackedFloat
  | .B754_zero s => .zero (if s then .negative else .positive)
  | .B754_infinity s => .infinity (if s then .negative else .positive)
  | .B754_nan _ _ _ => .notANumber
  | .B754_finite s m e _ =>
    .finite (if s then .negative else .positive) m.toNat e.toInt (positive.toNat_pos m)

/-! ## Proofs on the encodings (helpers) -/

section Helpers
open Equiv.Bridge.Num (Z_shiftl_toInt_of_nonneg)

theorem two_pow_toInt (n : Nat) : (Z.pow (Zpos (xO xH)) (Z.ofInt n)).toInt = 2 ^ n := by
  rw [SpecFloat.Aux.pow2_toInt' _ (by rw [Z.toInt_ofInt]; omega), Z.toInt_ofInt]; simp

theorem join_toInt (mw ew : Nat) (s : Bool) (m e : Z) :
    (Bits.join_bits (Z.ofInt mw) (Z.ofInt ew) s m e).toInt =
      ((if s then 2 ^ ew else 0) + e.toInt) * 2 ^ mw + m.toInt := by
  unfold Bits.join_bits
  rw [Z.toInt_add, Z_shiftl_toInt_of_nonneg _ _ (by rw [Z.toInt_ofInt]; omega), Z.toInt_add,
    Z.toInt_ofInt, Int.shiftLeft_eq]
  cases s <;> simp [two_pow_toInt]

theorem xor_top (n x : Nat) (hx : x < 2 ^ (n + 1)) :
    x ^^^ 2 ^ n = if x < 2 ^ n then x + 2 ^ n else x - 2 ^ n := by
  have hP : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : (x ^^^ 2 ^ n) % 2 ^ n = x % 2 ^ n := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have h2 : (x ^^^ 2 ^ n) / 2 ^ n = x / 2 ^ n ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos n)]
  have hy := Nat.div_add_mod (x ^^^ 2 ^ n) (2 ^ n)
  have hx' := Nat.div_add_mod x (2 ^ n)
  have hpos := Nat.two_pow_pos n
  rw [h1, h2] at hy
  have hm := Nat.mod_lt x (Nat.two_pow_pos n)
  generalize 2 ^ n = P at *
  generalize x ^^^ P = y at *
  have hq : x / P < 2 := by rw [Nat.div_lt_iff_lt_mul hpos]; omega
  generalize x / P = q at *
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · rw [show (0:Nat) ^^^ 1 = 1 by decide] at hy; split <;> omega
  · rw [show (1:Nat) ^^^ 1 = 0 by decide] at hy; split <;> omega

theorem and_not_top (n x : Nat) :
    x &&& (2 ^ (n + 1) - 1 - 2 ^ n) = x % 2 ^ n := by
  have : 2 ^ (n + 1) - 1 - 2 ^ n = 2 ^ n - 1 := by rw [Nat.pow_succ]; omega
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem dd (A B : Prop) [Decidable A] [Decidable B] (c : Bool) (h : (A ∧ B) ↔ c = true) :
    (decide A && decide B) = c := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact h

theorem finite_congr {s : UnpackedFloat.Sign} {m m' : Nat} {e e' : Int} {h : 0 < m} {h' : 0 < m'}
    (hm : m = m') (he : e = e') : UnpackedFloat.finite s m e h = .finite s m' e' h' := by
  subst hm he; rfl

namespace F64

theorem bits64_toInt (f : Bits.binary64) : (Bits.bits_of_b64 f).toInt =
    match f with
    | .B754_zero s => (if s then 2 ^ 11 else 0) * 2 ^ 52
    | .B754_infinity s => ((if s then 2 ^ 11 else 0) + (2 ^ 11 - 1)) * 2 ^ 52
    | .B754_nan s pl _ => ((if s then 2 ^ 11 else 0) + (2 ^ 11 - 1)) * 2 ^ 52 + pl.toNat
    | .B754_finite s m e _ =>
      if 2 ^ 52 ≤ (m.toNat : Int) then
        ((if s then 2 ^ 11 else 0) + (e.toInt + 1074 + 1)) * 2 ^ 52 + (m.toNat - 2 ^ 52)
      else (if s then 2 ^ 11 else 0) * 2 ^ 52 + m.toNat := by
  unfold Bits.bits_of_b64 Bits.bits_of_binary_float
  cases f with
  | B754_zero s => simp only; erw [join_toInt 52 11]; simp
  | B754_infinity s =>
    simp only; erw [join_toInt 52 11]; rw [Z.toInt_sub]; erw [two_pow_toInt]; simp
  | B754_nan s pl _ =>
    simp only; erw [join_toInt 52 11]; rw [Z.toInt_sub]; erw [two_pow_toInt]; simp
  | B754_finite s m e _ =>
    simp only
    have hm : (Z.sub (Zpos m) (Z.pow (Zpos (xO xH)) 52)).toInt = m.toNat - 2 ^ 52 := by
      rw [Z.toInt_sub]; erw [two_pow_toInt]; simp
    have hemin : (SpecFloat.emin (Z.add (52 : Z) (Zpos xH))
        (Z.pow (Zpos (xO xH)) (Z.sub (11 : Z) (Zpos xH)))).toInt = -1074 := by
      rw [SpecFloat.Aux.emin_toInt, Z.toInt_add, SpecFloat.Aux.pow2_toInt' _ (by rw [Z.toInt_sub]; erw [Z.toInt_ofInt]; simp), Z.toInt_sub]
      erw [Z.toInt_ofInt]; simp
    split
    · rename_i h
      rw [Z.leb_iff_toInt, hm, Z.toInt_Z0] at h
      erw [join_toInt 52 11]
      rw [hm, Z.toInt_add, Z.toInt_sub, hemin]
      have h' : (2:Int) ^ 52 ≤ m.toNat := by omega
      simp only [h', ite_true]; simp
    · rename_i h
      rw [Z.leb_iff_toInt, hm, Z.toInt_Z0] at h
      erw [join_toInt 52 11]
      have h' : ¬ (2:Int) ^ 52 ≤ m.toNat := by omega
      simp only [h', ite_false]; simp

theorem finite64_facts {m : positive} {e : Z} (h : SpecFloat.bounded 53 1024 m e = true) :
    -1074 ≤ e.toInt ∧ e.toInt ≤ 971 ∧ m.toNat < 2 ^ 53 ∧ (m.toNat < 2 ^ 52 → e.toInt = -1074) := by
  rw [SpecFloat.Aux.bounded_iff] at h
  have hd := SpecFloat.Aux.digits2_pos_spec m
  have h53 : (53 : Z).toInt = 53 := Z.toInt_ofInt _
  have h1024 : (1024 : Z).toInt = 1024 := Z.toInt_ofInt _
  rw [h53, h1024] at h
  generalize (SpecFloat.digits2_pos m).toNat = d at hd h
  have hm := Pos.toNat_pos m
  rcases hd with ⟨h0, _⟩ | ⟨hd1, hd2, hd3⟩
  · omega
  have hdle : d ≤ 53 := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact Nat.lt_of_lt_of_le hd3 (Nat.pow_le_pow_right (by decide) hdle)
  · intro hlt
    rcases Nat.lt_or_ge d 53 with hlt' | hge
    · omega
    · have : 2 ^ 52 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

theorem nan64_lt {pl : positive} (h : Binary.nan_pl 53 pl = true) : pl.toNat < 2 ^ 52 := by
  rw [Bits.nan_pl_iff] at h
  have h53 : (53 : Z).toInt = 53 := Z.toInt_ofInt _
  rw [h53] at h
  have hd := SpecFloat.Aux.digits2_pos_spec pl
  generalize (SpecFloat.digits2_pos pl).toNat = d at hd h
  rcases hd with ⟨h0, _⟩ | ⟨hd1, hd2, hd3⟩
  · omega
  exact Nat.lt_of_lt_of_le hd3 (Nat.pow_le_pow_right (by decide) (by omega))

theorem bits64_range (f : Bits.binary64) :
    0 ≤ (Bits.bits_of_b64 f).toInt ∧ (Bits.bits_of_b64 f).toInt < 2 ^ 64 := by
  rw [bits64_toInt]
  cases f with
  | B754_zero s => cases s <;> simp
  | B754_infinity s => cases s <;> simp
  | B754_nan s pl h => have := nan64_lt h; cases s <;> simp <;> omega
  | B754_finite s m e h =>
    obtain ⟨h1, h2, h3, h4⟩ := finite64_facts h
    simp only
    split <;> cases s <;> simp <;> omega

def expOf : Bits.binary64 → Nat
  | .B754_zero _ => 0
  | .B754_infinity _ => 2047
  | .B754_nan _ _ _ => 2047
  | .B754_finite _ m e _ => if 2 ^ 52 ≤ m.toNat then (e.toInt + 1075).toNat else 0

def fracOf : Bits.binary64 → Nat
  | .B754_zero _ => 0
  | .B754_infinity _ => 0
  | .B754_nan _ pl _ => pl.toNat
  | .B754_finite _ m _ _ => if 2 ^ 52 ≤ m.toNat then m.toNat - 2 ^ 52 else m.toNat

theorem fields (f : Bits.binary64) :
    (Bits.bits_of_b64 f).toInt =
      (((if Binary.Bsign 53 1024 f then 2 ^ 63 else 0) + expOf f * 2 ^ 52 + fracOf f : Nat) : Int) ∧
    expOf f < 2 ^ 11 ∧ fracOf f < 2 ^ 52 := by
  rw [bits64_toInt]
  cases f with
  | B754_zero s => cases s <;> simp [expOf, fracOf, Binary.Bsign]
  | B754_infinity s => cases s <;> simp [expOf, fracOf, Binary.Bsign]
  | B754_nan s pl h =>
    have := nan64_lt h
    simp only [expOf, fracOf, Binary.Bsign]
    refine ⟨?_, by decide, this⟩
    generalize pl.toNat = n at this ⊢
    cases s
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true]; omega
  | B754_finite s m e h =>
    obtain ⟨h1, h2, h3, h4⟩ := finite64_facts h
    simp only [expOf, fracOf, Binary.Bsign]
    by_cases hm : 2 ^ 52 ≤ m.toNat
    · have hm' : (2:Int) ^ 52 ≤ m.toNat := by exact_mod_cast hm
      simp only [hm, hm', ite_true]; cases s <;> simp <;> omega
    · have hm' : ¬ (2:Int) ^ 52 ≤ m.toNat := by exact_mod_cast hm
      simp only [hm, hm', ite_false]; cases s <;> simp <;> omega

theorem expField_toNat (b : BitVec 64) :
    (LLVM2Lean.IR.FP.expField .double b).toNat = b.toNat / 2 ^ 52 % 2 ^ 11 := by
  simp [LLVM2Lean.IR.FP.expField, FVM.IEEEFloat.expField, Float.Model.UnpackedFloat.unpackExponent,
    LLVM2Lean.IR.FP.core, Nat.shiftRight_eq_div_pow, BitVec.toNat_cast]
  rfl

theorem fracField_toNat (b : BitVec 64) :
    (LLVM2Lean.IR.FP.fracField .double b).toNat = b.toNat % 2 ^ 52 := by
  simp [LLVM2Lean.IR.FP.fracField, FVM.IEEEFloat.fracField, Float.Model.UnpackedFloat.unpackMantissa,
    LLVM2Lean.IR.FP.core, BitVec.toNat_cast]
  rfl
/-- `FP.unpack .double` on the natural number of the bits. -/

def U64 (n : Nat) : UnpackedFloat :=
    (let E : Nat := n / 2 ^ 52 % 2 ^ 11
     let F : Nat := n % 2 ^ 52
     let sg : Float.Model.UnpackedFloat.Sign := if n < 2 ^ 63 then .positive else .negative
     if E = 2047 then (if F = 0 then .infinity sg else .notANumber)
     else if E = 0 then (if h : F = 0 then .zero sg else .finite sg F (-1074) (by omega))
     else .finite sg (2 ^ 52 + F) ((E : Int) - 1075) (by omega))

theorem unpack_eq (b : BitVec 64) : LLVM2Lean.IR.FP.unpack .double b = U64 b.toNat := by
  unfold U64
  have he := expField_toNat b
  have hf := fracField_toNat b
  simp only [LLVM2Lean.IR.FP.expField, FVM.IEEEFloat.expField] at he
  simp only [LLVM2Lean.IR.FP.fracField, FVM.IEEEFloat.fracField] at hf
  simp only [LLVM2Lean.IR.FP.unpack, FVM.IEEEFloat.unpack, Float.Model.UnpackedFloat.unpack]
  have hs : Float.Model.UnpackedFloat.Sign.ofBitVec (Float.Model.UnpackedFloat.unpackSign (LLVM2Lean.IR.FP.core .double b)) =
      (if b.toNat < 2 ^ 63 then .positive else .negative) := by
    simp only [Float.Model.UnpackedFloat.Sign.ofBitVec, Float.Model.UnpackedFloat.unpackSign, LLVM2Lean.IR.FP.core]
    have hb := b.isLt
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    rw [← BitVec.toNat_inj, BitVec.extractLsb'_toNat]
    simp only [BitVec.toNat_cast, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    show b.toNat / 2 ^ 63 % 2 ^ 1 = 0 % 2 ^ 1 ↔ _
    omega
  rw [hs]
  simp only [← BitVec.toNat_inj, he, hf, BitVec.toNat_append]
  have c1 : (-1#LLVM2Lean.IR.FTy.double.fmt.exponentBits).toNat = 2047 := rfl
  have c2 : (0#LLVM2Lean.IR.FTy.double.fmt.exponentBits).toNat = 0 := rfl
  have c3 : (0#LLVM2Lean.IR.FTy.double.fmt.mantissaBitsWithoutImplicit).toNat = 0 := rfl
  have c4 : (LLVM2Lean.IR.FTy.double.fmt.exponentBias : Int) = 1023 := rfl
  have c5 : (LLVM2Lean.IR.FTy.double.fmt.mantissaBitsWithoutImplicit : Int) = 52 := rfl
  have c6 : (1#1).toNat <<< LLVM2Lean.IR.FTy.double.fmt.mantissaBitsWithoutImplicit ||| b.toNat % 2 ^ 52
      = 2 ^ 52 + b.toNat % 2 ^ 52 := by
    show 1 <<< 52 ||| b.toNat % 2 ^ 52 = _
    have := Nat.two_pow_add_eq_or_of_lt (i := 52) (Nat.mod_lt b.toNat (by decide : 0 < 2 ^ 52)) 1
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    simpa using this.symm
  simp only [c1, c2, c3, c4, c5, c6]
  by_cases h1 : b.toNat / 2 ^ 52 % 2 ^ 11 = 2047
  · simp only [h1, ite_true]
  · by_cases h2 : b.toNat / 2 ^ 52 % 2 ^ 11 = 0
    · simp only [h1, h2, ite_true, ite_false]
      by_cases h3 : b.toNat % 2 ^ 52 = 0
      · simp only [h3, dite_true]
      · simp only [h3, dite_false]; congr 1
    · simp only [h1, h2, ite_false]; congr 1

theorem toNat64 (f : Bits.binary64) : (toBits64 f).toNat =
    (if Binary.Bsign 53 1024 f then 2 ^ 63 else 0) + F64.expOf f * 2 ^ 52 + F64.fracOf f := by
  have h := toBits64_toNat f
  have := F64.fields f
  omega

theorem fneg_toNat (b : BitVec 64) : (LLVM2Lean.IR.FP.fneg b).toNat =
    if b.toNat < 2 ^ 63 then b.toNat + 2 ^ 63 else b.toNat - 2 ^ 63 := by
  show (b ^^^ BitVec.twoPow 64 63).toNat = _
  rw [BitVec.toNat_xor, BitVec.toNat_twoPow_of_lt (by decide)]
  exact xor_top 63 _ b.isLt

theorem fabs_toNat (b : BitVec 64) : (LLVM2Lean.IR.FP.fabs b).toNat = b.toNat % 2 ^ 63 := by
  show (b &&& ~~~BitVec.twoPow 64 63).toNat = _
  rw [BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_twoPow_of_lt (by decide)]
  exact and_not_top 63 _

theorem neg_fields (f : Floats.float) :
    Binary.Bsign 53 1024 (Floats.Float.neg f) = !Binary.Bsign 53 1024 f ∧
    F64.expOf (Floats.Float.neg f) = F64.expOf f ∧ F64.fracOf (Floats.Float.neg f) = F64.fracOf f := by
  cases f <;> exact ⟨rfl, rfl, rfl⟩

theorem abs_fields (f : Floats.float) :
    Binary.Bsign 53 1024 (Floats.Float.abs f) = false ∧
    F64.expOf (Floats.Float.abs f) = F64.expOf f ∧ F64.fracOf (Floats.Float.abs f) = F64.fracOf f := by
  cases f <;> exact ⟨rfl, rfl, rfl⟩

theorem toBits64_neg' (f : Floats.float) :
    toBits64 (Floats.Float.neg f) = LLVM2Lean.IR.FP.fneg (toBits64 f) := by
  apply BitVec.eq_of_toNat_eq
  rw [fneg_toNat, toNat64, toNat64]
  obtain ⟨h1, h2, h3⟩ := neg_fields f
  obtain ⟨-, h4, h5⟩ := F64.fields f
  rw [h1, h2, h3]
  cases Binary.Bsign 53 1024 f <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;> split <;> omega

theorem toBits64_abs' (f : Floats.float) :
    toBits64 (Floats.Float.abs f) = LLVM2Lean.IR.FP.fabs (toBits64 f) := by
  apply BitVec.eq_of_toNat_eq
  rw [fabs_toNat, toNat64, toNat64]
  obtain ⟨h1, h2, h3⟩ := abs_fields f
  obtain ⟨-, h4, h5⟩ := F64.fields f
  rw [h1, h2, h3]
  cases Binary.Bsign 53 1024 f <;> simp <;> omega

theorem msb_toBits64' (f : Bits.binary64) : (toBits64 f).msb = Binary.Bsign 53 1024 f := by
  rw [BitVec.msb_eq_decide, toNat64]
  obtain ⟨-, h4, h5⟩ := F64.fields f
  cases Binary.Bsign 53 1024 f <;> simp <;> omega

theorem nan_pl_iff' (pl : positive) : Binary.nan_pl 53 pl = true ↔ pl.toNat < 2 ^ 52 := by
  refine ⟨nan64_lt, fun h => ?_⟩
  rw [Bits.nan_pl_iff]
  have h53 : (53 : Z).toInt = 53 := Z.toInt_ofInt _
  rw [h53]
  have hd := SpecFloat.Aux.digits2_pos_spec pl
  generalize (SpecFloat.digits2_pos pl).toNat = d at hd
  rcases hd with ⟨h0, rfl⟩ | ⟨hd1, hd2, hd3⟩
  · omega
  · have : d - 1 < 52 := (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt hd2 h)
    omega

theorem toBits64_nan' (s : Bool) (pl : positive) (h : Binary.nan_pl 53 pl = true) :
    toBits64 (.B754_nan s pl h) =
      BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + (2 ^ 11 - 1) * 2 ^ 52 + pl.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := nan64_lt h
  rw [toNat64, BitVec.toNat_ofNat]
  simp only [Binary.Bsign, F64.expOf, F64.fracOf]
  cases s <;> simp <;> omega

theorem fracField_toBits64_nan' (s : Bool) (pl : positive) (h : Binary.nan_pl 53 pl = true) :
    LLVM2Lean.IR.FP.fracField .double (toBits64 (.B754_nan s pl h)) = BitVec.ofNat 52 pl.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := nan64_lt h
  rw [fracField_toNat, toNat64]
  show _ = pl.toNat % 2 ^ 52
  simp only [Binary.Bsign, F64.expOf, F64.fracOf]
  cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem isNaN_eq (b : BitVec 64) : LLVM2Lean.IR.FP.isNaN .double b =
    (decide (b.toNat / 2 ^ 52 % 2 ^ 11 = 2047) && decide (b.toNat % 2 ^ 52 ≠ 0)) := by
  have he := expField_toNat b
  have hf := fracField_toNat b
  show (LLVM2Lean.IR.FP.expField .double b == -1 && LLVM2Lean.IR.FP.fracField .double b != 0) = _
  have e1 : (LLVM2Lean.IR.FP.expField .double b == -1) = decide (b.toNat / 2 ^ 52 % 2 ^ 11 = 2047) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← he]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (h.trans rfl)⟩
  have e2 : (LLVM2Lean.IR.FP.fracField .double b != 0) = decide (b.toNat % 2 ^ 52 ≠ 0) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, ← hf]
    exact ⟨fun h h' => h (BitVec.eq_of_toNat_eq (h'.trans rfl)), fun h h' => h (by rw [h']; rfl)⟩
  rw [e1, e2]

theorem isNaN_toBits64' (f : Bits.binary64) :
    LLVM2Lean.IR.FP.isNaN .double (toBits64 f) = Binary.is_nan 53 1024 f := by
  rw [isNaN_eq, toNat64]
  apply dd
  cases f with
  | B754_zero s =>
    simp only [Binary.Bsign, F64.expOf, F64.fracOf, Binary.is_nan, Bool.false_eq_true, iff_false]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  | B754_infinity s =>
    simp only [Binary.Bsign, F64.expOf, F64.fracOf, Binary.is_nan, Bool.false_eq_true, iff_false]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  | B754_nan s pl h =>
    have := nan64_lt h; have := Pos.toNat_pos pl
    simp only [Binary.Bsign, F64.expOf, F64.fracOf, Binary.is_nan, iff_true]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  | B754_finite s m e h =>
    obtain ⟨h1, h2, h3, h4⟩ := finite64_facts h
    simp only [Binary.Bsign, F64.expOf, F64.fracOf, Binary.is_nan, Bool.false_eq_true, iff_false]
    have := Pos.toNat_pos m
    by_cases hn : 2 ^ 52 ≤ m.toNat
    · rw [if_pos hn, if_pos hn]
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    · rw [if_neg hn, if_neg hn]
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem sign_eq (s : Bool) (E F : Nat) (hE : E < 2 ^ 11) (hF : F < 2 ^ 52) :
    (if (if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F < 2 ^ 63 then UnpackedFloat.Sign.positive
      else .negative) = (if s then .negative else .positive) := by
  cases s
  · rw [if_pos (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)]; rfl
  · rw [if_neg (by simp only [↓reduceIte]; omega)]; rfl

section U64facts

variable (n : Nat)

theorem U64_inf (hE : n / 2 ^ 52 % 2 ^ 11 = 2047) (hF : n % 2 ^ 52 = 0) : U64 n = .infinity (if n < 2 ^ 63 then UnpackedFloat.Sign.positive else UnpackedFloat.Sign.negative) := by
  unfold U64; simp only [hE, hF, ↓reduceIte]

theorem U64_nan (hE : n / 2 ^ 52 % 2 ^ 11 = 2047) (hF : n % 2 ^ 52 ≠ 0) : U64 n = .notANumber := by
  unfold U64; simp only [hE, hF, ↓reduceIte]

theorem U64_zero (hE : n / 2 ^ 52 % 2 ^ 11 = 0) (hF : n % 2 ^ 52 = 0) : U64 n = .zero (if n < 2 ^ 63 then UnpackedFloat.Sign.positive else UnpackedFloat.Sign.negative) := by
  unfold U64; simp only [hE, hF, ↓reduceIte, ↓reduceDIte]; rfl

theorem U64_sub (hE : n / 2 ^ 52 % 2 ^ 11 = 0) (F : Nat) (hF : n % 2 ^ 52 = F) (h0 : 0 < F) :
    U64 n = .finite (if n < 2 ^ 63 then UnpackedFloat.Sign.positive else UnpackedFloat.Sign.negative) F (-1074) h0 := by
  subst hF
  unfold U64; simp only [hE, ↓reduceIte, Nat.ne_of_gt h0, ↓reduceDIte]; rfl

theorem U64_norm (E F : Nat) (hE : n / 2 ^ 52 % 2 ^ 11 = E) (h1 : E ≠ 2047) (h2 : E ≠ 0)
    (hF : n % 2 ^ 52 = F) (h0 : 0 < 2 ^ 52 + F) :
    U64 n = .finite (if n < 2 ^ 63 then UnpackedFloat.Sign.positive else UnpackedFloat.Sign.negative) (2 ^ 52 + F) ((E : Int) - 1075) h0 := by
  subst hE hF
  unfold U64; simp only [h1, h2, ↓reduceIte]

end U64facts

theorem unpack_toBits64' (f : Bits.binary64) :
    LLVM2Lean.IR.FP.unpack .double (toBits64 f) = toUnpacked f := by
  rw [unpack_eq, toNat64]
  obtain ⟨-, hE, hF⟩ := F64.fields f
  have hs : ∀ E F : Nat, E < 2 ^ 11 → F < 2 ^ 52 →
      ((if Binary.Bsign 53 1024 f then 2 ^ 63 else 0) + E * 2 ^ 52 + F) / 2 ^ 52 % 2 ^ 11 = E ∧
      ((if Binary.Bsign 53 1024 f then 2 ^ 63 else 0) + E * 2 ^ 52 + F) % 2 ^ 52 = F := by
    intro E F h1 h2; cases Binary.Bsign 53 1024 f <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  obtain ⟨h1, h2⟩ := hs _ _ hE hF
  have hsg := sign_eq (Binary.Bsign 53 1024 f) _ _ hE hF
  generalize (if Binary.Bsign 53 1024 f then 2 ^ 63 else 0) + F64.expOf f * 2 ^ 52 + F64.fracOf f = n
    at h1 h2 hsg
  cases f with
  | B754_zero s =>
    rw [U64_zero n h1 h2, hsg]; rfl
  | B754_infinity s =>
    rw [U64_inf n h1 h2, hsg]; rfl
  | B754_nan s pl h =>
    have := Pos.toNat_pos pl
    rw [U64_nan n h1 (by rw [h2]; simp only [F64.fracOf]; omega)]; rfl
  | B754_finite s m e h =>
    obtain ⟨k1, k2, k3, k4⟩ := finite64_facts h
    have := Pos.toNat_pos m
    by_cases hn : 2 ^ 52 ≤ m.toNat
    · have e1 : F64.expOf (.B754_finite s m e h) = (e.toInt + 1075).toNat := if_pos hn
      have e2 : F64.fracOf (.B754_finite s m e h) = m.toNat - 2 ^ 52 := if_pos hn
      rw [e1] at h1 hE; rw [e2] at h2
      rw [U64_norm n _ _ h1 (by omega) (by omega) h2 (by omega), hsg]
      simp only [toUnpacked, Binary.Bsign]
      exact finite_congr (by omega) (by omega)
    · have e1 : F64.expOf (.B754_finite s m e h) = 0 := if_neg hn
      have e2 : F64.fracOf (.B754_finite s m e h) = m.toNat := if_neg hn
      rw [e1] at h1; rw [e2] at h2
      rw [U64_sub n h1 _ h2 this, hsg]
      simp only [toUnpacked, Binary.Bsign]
      exact finite_congr rfl (by omega)

theorem isSNaN_toBits64_nan' (s : Bool) (pl : positive) (h : Binary.nan_pl 53 pl = true) :
    LLVM2Lean.IR.FP.isSNaN .double (toBits64 (.B754_nan s pl h)) = decide (pl.toNat < 2 ^ 51) := by
  have h1 := isNaN_toBits64' (.B754_nan s pl h)
  have h2 := fracField_toBits64_nan' s pl h
  have := nan64_lt h
  show (LLVM2Lean.IR.FP.isNaN .double _ && !(LLVM2Lean.IR.FP.fracField .double _).msb) = _
  rw [h1, h2]
  change (Binary.is_nan 53 1024 _ && !(@BitVec.msb 52 (BitVec.ofNat 52 pl.toNat))) = _
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  simp only [Binary.is_nan, Bool.true_and]
  rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  show ¬ 2 ^ 51 ≤ pl.toNat ↔ _
  omega

end F64

namespace F32

theorem bits32_toInt (f : Bits.binary32) : (Bits.bits_of_b32 f).toInt =
    match f with
    | .B754_zero s => (if s then 2 ^ 8 else 0) * 2 ^ 23
    | .B754_infinity s => ((if s then 2 ^ 8 else 0) + (2 ^ 8 - 1)) * 2 ^ 23
    | .B754_nan s pl _ => ((if s then 2 ^ 8 else 0) + (2 ^ 8 - 1)) * 2 ^ 23 + pl.toNat
    | .B754_finite s m e _ =>
      if 2 ^ 23 ≤ (m.toNat : Int) then
        ((if s then 2 ^ 8 else 0) + (e.toInt + 149 + 1)) * 2 ^ 23 + (m.toNat - 2 ^ 23)
      else (if s then 2 ^ 8 else 0) * 2 ^ 23 + m.toNat := by
  unfold Bits.bits_of_b32 Bits.bits_of_binary_float
  cases f with
  | B754_zero s => simp only; erw [join_toInt 23 8]; simp
  | B754_infinity s =>
    simp only; erw [join_toInt 23 8]; rw [Z.toInt_sub]; erw [two_pow_toInt]; simp
  | B754_nan s pl _ =>
    simp only; erw [join_toInt 23 8]; rw [Z.toInt_sub]; erw [two_pow_toInt]; simp
  | B754_finite s m e _ =>
    simp only
    have hm : (Z.sub (Zpos m) (Z.pow (Zpos (xO xH)) 23)).toInt = m.toNat - 2 ^ 23 := by
      rw [Z.toInt_sub]; erw [two_pow_toInt]; simp
    have hemin : (SpecFloat.emin (Z.add (23 : Z) (Zpos xH))
        (Z.pow (Zpos (xO xH)) (Z.sub (8 : Z) (Zpos xH)))).toInt = -149 := by
      rw [SpecFloat.Aux.emin_toInt, Z.toInt_add, SpecFloat.Aux.pow2_toInt' _ (by rw [Z.toInt_sub]; erw [Z.toInt_ofInt]; simp), Z.toInt_sub]
      erw [Z.toInt_ofInt]; simp
    split
    · rename_i h
      rw [Z.leb_iff_toInt, hm, Z.toInt_Z0] at h
      erw [join_toInt 23 8]
      rw [hm, Z.toInt_add, Z.toInt_sub, hemin]
      have h' : (2:Int) ^ 23 ≤ m.toNat := by omega
      simp only [h', ite_true]; simp
    · rename_i h
      rw [Z.leb_iff_toInt, hm, Z.toInt_Z0] at h
      erw [join_toInt 23 8]
      have h' : ¬ (2:Int) ^ 23 ≤ m.toNat := by omega
      simp only [h', ite_false]; simp

theorem finite32_facts {m : positive} {e : Z} (h : SpecFloat.bounded 24 128 m e = true) :
    -149 ≤ e.toInt ∧ e.toInt ≤ 104 ∧ m.toNat < 2 ^ 24 ∧ (m.toNat < 2 ^ 23 → e.toInt = -149) := by
  rw [SpecFloat.Aux.bounded_iff] at h
  have hd := SpecFloat.Aux.digits2_pos_spec m
  have h53 : (24 : Z).toInt = 24 := Z.toInt_ofInt _
  have h1024 : (128 : Z).toInt = 128 := Z.toInt_ofInt _
  rw [h53, h1024] at h
  generalize (SpecFloat.digits2_pos m).toNat = d at hd h
  have hm := Pos.toNat_pos m
  rcases hd with ⟨h0, _⟩ | ⟨hd1, hd2, hd3⟩
  · omega
  have hdle : d ≤ 24 := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact Nat.lt_of_lt_of_le hd3 (Nat.pow_le_pow_right (by decide) hdle)
  · intro hlt
    rcases Nat.lt_or_ge d 24 with hlt' | hge
    · omega
    · have : 2 ^ 23 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

theorem nan32_lt {pl : positive} (h : Binary.nan_pl 24 pl = true) : pl.toNat < 2 ^ 23 := by
  rw [Bits.nan_pl_iff] at h
  have h53 : (24 : Z).toInt = 24 := Z.toInt_ofInt _
  rw [h53] at h
  have hd := SpecFloat.Aux.digits2_pos_spec pl
  generalize (SpecFloat.digits2_pos pl).toNat = d at hd h
  rcases hd with ⟨h0, _⟩ | ⟨hd1, hd2, hd3⟩
  · omega
  exact Nat.lt_of_lt_of_le hd3 (Nat.pow_le_pow_right (by decide) (by omega))

theorem bits32_range (f : Bits.binary32) :
    0 ≤ (Bits.bits_of_b32 f).toInt ∧ (Bits.bits_of_b32 f).toInt < 2 ^ 32 := by
  rw [bits32_toInt]
  cases f with
  | B754_zero s => cases s <;> simp
  | B754_infinity s => cases s <;> simp
  | B754_nan s pl h => have := nan32_lt h; cases s <;> simp <;> omega
  | B754_finite s m e h =>
    obtain ⟨h1, h2, h3, h4⟩ := finite32_facts h
    simp only
    split <;> cases s <;> simp <;> omega

def expOf : Bits.binary32 → Nat
  | .B754_zero _ => 0
  | .B754_infinity _ => 255
  | .B754_nan _ _ _ => 255
  | .B754_finite _ m e _ => if 2 ^ 23 ≤ m.toNat then (e.toInt + 150).toNat else 0

def fracOf : Bits.binary32 → Nat
  | .B754_zero _ => 0
  | .B754_infinity _ => 0
  | .B754_nan _ pl _ => pl.toNat
  | .B754_finite _ m _ _ => if 2 ^ 23 ≤ m.toNat then m.toNat - 2 ^ 23 else m.toNat

theorem fields (f : Bits.binary32) :
    (Bits.bits_of_b32 f).toInt =
      (((if Binary.Bsign 24 128 f then 2 ^ 31 else 0) + expOf f * 2 ^ 23 + fracOf f : Nat) : Int) ∧
    expOf f < 2 ^ 8 ∧ fracOf f < 2 ^ 23 := by
  rw [bits32_toInt]
  cases f with
  | B754_zero s => cases s <;> simp [expOf, fracOf, Binary.Bsign]
  | B754_infinity s => cases s <;> simp [expOf, fracOf, Binary.Bsign]
  | B754_nan s pl h =>
    have := nan32_lt h
    simp only [expOf, fracOf, Binary.Bsign]
    refine ⟨?_, by decide, this⟩
    generalize pl.toNat = n at this ⊢
    cases s
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true]; omega
  | B754_finite s m e h =>
    obtain ⟨h1, h2, h3, h4⟩ := finite32_facts h
    simp only [expOf, fracOf, Binary.Bsign]
    by_cases hm : 2 ^ 23 ≤ m.toNat
    · have hm' : (2:Int) ^ 23 ≤ m.toNat := by exact_mod_cast hm
      simp only [hm, hm', ite_true]; cases s <;> simp <;> omega
    · have hm' : ¬ (2:Int) ^ 23 ≤ m.toNat := by exact_mod_cast hm
      simp only [hm, hm', ite_false]; cases s <;> simp <;> omega

theorem expField_toNat (b : BitVec 32) :
    (LLVM2Lean.IR.FP.expField .float b).toNat = b.toNat / 2 ^ 23 % 2 ^ 8 := by
  simp [LLVM2Lean.IR.FP.expField, FVM.IEEEFloat.expField, Float.Model.UnpackedFloat.unpackExponent,
    LLVM2Lean.IR.FP.core, Nat.shiftRight_eq_div_pow, BitVec.toNat_cast]
  rfl

theorem fracField_toNat (b : BitVec 32) :
    (LLVM2Lean.IR.FP.fracField .float b).toNat = b.toNat % 2 ^ 23 := by
  simp [LLVM2Lean.IR.FP.fracField, FVM.IEEEFloat.fracField, Float.Model.UnpackedFloat.unpackMantissa,
    LLVM2Lean.IR.FP.core, BitVec.toNat_cast]
  rfl
/-- `FP.unpack .float` on the natural number of the bits. -/

def U32 (n : Nat) : UnpackedFloat :=
    (let E : Nat := n / 2 ^ 23 % 2 ^ 8
     let F : Nat := n % 2 ^ 23
     let sg : Float.Model.UnpackedFloat.Sign := if n < 2 ^ 31 then .positive else .negative
     if E = 255 then (if F = 0 then .infinity sg else .notANumber)
     else if E = 0 then (if h : F = 0 then .zero sg else .finite sg F (-149) (by omega))
     else .finite sg (2 ^ 23 + F) ((E : Int) - 150) (by omega))

theorem unpack_eq (b : BitVec 32) : LLVM2Lean.IR.FP.unpack .float b = U32 b.toNat := by
  unfold U32
  have he := expField_toNat b
  have hf := fracField_toNat b
  simp only [LLVM2Lean.IR.FP.expField, FVM.IEEEFloat.expField] at he
  simp only [LLVM2Lean.IR.FP.fracField, FVM.IEEEFloat.fracField] at hf
  simp only [LLVM2Lean.IR.FP.unpack, FVM.IEEEFloat.unpack, Float.Model.UnpackedFloat.unpack]
  have hs : Float.Model.UnpackedFloat.Sign.ofBitVec (Float.Model.UnpackedFloat.unpackSign (LLVM2Lean.IR.FP.core .float b)) =
      (if b.toNat < 2 ^ 31 then .positive else .negative) := by
    simp only [Float.Model.UnpackedFloat.Sign.ofBitVec, Float.Model.UnpackedFloat.unpackSign, LLVM2Lean.IR.FP.core]
    have hb := b.isLt
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    rw [← BitVec.toNat_inj, BitVec.extractLsb'_toNat]
    simp only [BitVec.toNat_cast, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    show b.toNat / 2 ^ 31 % 2 ^ 1 = 0 % 2 ^ 1 ↔ _
    omega
  rw [hs]
  simp only [← BitVec.toNat_inj, he, hf, BitVec.toNat_append]
  have c1 : (-1#LLVM2Lean.IR.FTy.float.fmt.exponentBits).toNat = 255 := rfl
  have c2 : (0#LLVM2Lean.IR.FTy.float.fmt.exponentBits).toNat = 0 := rfl
  have c3 : (0#LLVM2Lean.IR.FTy.float.fmt.mantissaBitsWithoutImplicit).toNat = 0 := rfl
  have c4 : (LLVM2Lean.IR.FTy.float.fmt.exponentBias : Int) = 127 := rfl
  have c5 : (LLVM2Lean.IR.FTy.float.fmt.mantissaBitsWithoutImplicit : Int) = 23 := rfl
  have c6 : (1#1).toNat <<< LLVM2Lean.IR.FTy.float.fmt.mantissaBitsWithoutImplicit ||| b.toNat % 2 ^ 23
      = 2 ^ 23 + b.toNat % 2 ^ 23 := by
    show 1 <<< 23 ||| b.toNat % 2 ^ 23 = _
    have := Nat.two_pow_add_eq_or_of_lt (i := 23) (Nat.mod_lt b.toNat (by decide : 0 < 2 ^ 23)) 1
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    simpa using this.symm
  simp only [c1, c2, c3, c4, c5, c6]
  by_cases h1 : b.toNat / 2 ^ 23 % 2 ^ 8 = 255
  · simp only [h1, ite_true]
  · by_cases h2 : b.toNat / 2 ^ 23 % 2 ^ 8 = 0
    · simp only [h1, h2, ite_true, ite_false]
      by_cases h3 : b.toNat % 2 ^ 23 = 0
      · simp only [h3, dite_true]
      · simp only [h3, dite_false]; congr 1
    · simp only [h1, h2, ite_false]; congr 1

theorem toNat32 (f : Bits.binary32) : (toBits32 f).toNat =
    (if Binary.Bsign 24 128 f then 2 ^ 31 else 0) + F32.expOf f * 2 ^ 23 + F32.fracOf f := by
  have h := toBits32_toNat f
  have := F32.fields f
  omega

theorem fneg_toNat (b : BitVec 32) : (LLVM2Lean.IR.FP.fneg b).toNat =
    if b.toNat < 2 ^ 31 then b.toNat + 2 ^ 31 else b.toNat - 2 ^ 31 := by
  show (b ^^^ BitVec.twoPow 32 31).toNat = _
  rw [BitVec.toNat_xor, BitVec.toNat_twoPow_of_lt (by decide)]
  exact xor_top 31 _ b.isLt

theorem fabs_toNat (b : BitVec 32) : (LLVM2Lean.IR.FP.fabs b).toNat = b.toNat % 2 ^ 31 := by
  show (b &&& ~~~BitVec.twoPow 32 31).toNat = _
  rw [BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_twoPow_of_lt (by decide)]
  exact and_not_top 31 _

theorem neg_fields (f : Floats.float32) :
    Binary.Bsign 24 128 (Floats.Float32.neg f) = !Binary.Bsign 24 128 f ∧
    F32.expOf (Floats.Float32.neg f) = F32.expOf f ∧ F32.fracOf (Floats.Float32.neg f) = F32.fracOf f := by
  cases f <;> exact ⟨rfl, rfl, rfl⟩

theorem abs_fields (f : Floats.float32) :
    Binary.Bsign 24 128 (Floats.Float32.abs f) = false ∧
    F32.expOf (Floats.Float32.abs f) = F32.expOf f ∧ F32.fracOf (Floats.Float32.abs f) = F32.fracOf f := by
  cases f <;> exact ⟨rfl, rfl, rfl⟩

theorem toBits32_neg' (f : Floats.float32) :
    toBits32 (Floats.Float32.neg f) = LLVM2Lean.IR.FP.fneg (toBits32 f) := by
  apply BitVec.eq_of_toNat_eq
  rw [fneg_toNat, toNat32, toNat32]
  obtain ⟨h1, h2, h3⟩ := neg_fields f
  obtain ⟨-, h4, h5⟩ := F32.fields f
  rw [h1, h2, h3]
  cases Binary.Bsign 24 128 f <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;> split <;> omega

theorem toBits32_abs' (f : Floats.float32) :
    toBits32 (Floats.Float32.abs f) = LLVM2Lean.IR.FP.fabs (toBits32 f) := by
  apply BitVec.eq_of_toNat_eq
  rw [fabs_toNat, toNat32, toNat32]
  obtain ⟨h1, h2, h3⟩ := abs_fields f
  obtain ⟨-, h4, h5⟩ := F32.fields f
  rw [h1, h2, h3]
  cases Binary.Bsign 24 128 f <;> simp <;> omega

theorem msb_toBits32' (f : Bits.binary32) : (toBits32 f).msb = Binary.Bsign 24 128 f := by
  rw [BitVec.msb_eq_decide, toNat32]
  obtain ⟨-, h4, h5⟩ := F32.fields f
  cases Binary.Bsign 24 128 f <;> simp <;> omega

theorem nan_pl_iff' (pl : positive) : Binary.nan_pl 24 pl = true ↔ pl.toNat < 2 ^ 23 := by
  refine ⟨nan32_lt, fun h => ?_⟩
  rw [Bits.nan_pl_iff]
  have h53 : (24 : Z).toInt = 24 := Z.toInt_ofInt _
  rw [h53]
  have hd := SpecFloat.Aux.digits2_pos_spec pl
  generalize (SpecFloat.digits2_pos pl).toNat = d at hd
  rcases hd with ⟨h0, rfl⟩ | ⟨hd1, hd2, hd3⟩
  · omega
  · have : d - 1 < 23 := (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt hd2 h)
    omega

theorem toBits32_nan' (s : Bool) (pl : positive) (h : Binary.nan_pl 24 pl = true) :
    toBits32 (.B754_nan s pl h) =
      BitVec.ofNat 32 ((if s then 2 ^ 31 else 0) + (2 ^ 8 - 1) * 2 ^ 23 + pl.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := nan32_lt h
  rw [toNat32, BitVec.toNat_ofNat]
  simp only [Binary.Bsign, F32.expOf, F32.fracOf]
  cases s <;> simp <;> omega

theorem fracField_toBits32_nan' (s : Bool) (pl : positive) (h : Binary.nan_pl 24 pl = true) :
    LLVM2Lean.IR.FP.fracField .float (toBits32 (.B754_nan s pl h)) = BitVec.ofNat 23 pl.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := nan32_lt h
  rw [fracField_toNat, toNat32]
  show _ = pl.toNat % 2 ^ 23
  simp only [Binary.Bsign, F32.expOf, F32.fracOf]
  cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem isNaN_eq (b : BitVec 32) : LLVM2Lean.IR.FP.isNaN .float b =
    (decide (b.toNat / 2 ^ 23 % 2 ^ 8 = 255) && decide (b.toNat % 2 ^ 23 ≠ 0)) := by
  have he := expField_toNat b
  have hf := fracField_toNat b
  show (LLVM2Lean.IR.FP.expField .float b == -1 && LLVM2Lean.IR.FP.fracField .float b != 0) = _
  have e1 : (LLVM2Lean.IR.FP.expField .float b == -1) = decide (b.toNat / 2 ^ 23 % 2 ^ 8 = 255) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← he]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (h.trans rfl)⟩
  have e2 : (LLVM2Lean.IR.FP.fracField .float b != 0) = decide (b.toNat % 2 ^ 23 ≠ 0) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, ← hf]
    exact ⟨fun h h' => h (BitVec.eq_of_toNat_eq (h'.trans rfl)), fun h h' => h (by rw [h']; rfl)⟩
  rw [e1, e2]

theorem isNaN_toBits32' (f : Bits.binary32) :
    LLVM2Lean.IR.FP.isNaN .float (toBits32 f) = Binary.is_nan 24 128 f := by
  rw [isNaN_eq, toNat32]
  apply dd
  cases f with
  | B754_zero s =>
    simp only [Binary.Bsign, F32.expOf, F32.fracOf, Binary.is_nan, Bool.false_eq_true, iff_false]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  | B754_infinity s =>
    simp only [Binary.Bsign, F32.expOf, F32.fracOf, Binary.is_nan, Bool.false_eq_true, iff_false]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  | B754_nan s pl h =>
    have := nan32_lt h; have := Pos.toNat_pos pl
    simp only [Binary.Bsign, F32.expOf, F32.fracOf, Binary.is_nan, iff_true]
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  | B754_finite s m e h =>
    obtain ⟨h1, h2, h3, h4⟩ := finite32_facts h
    simp only [Binary.Bsign, F32.expOf, F32.fracOf, Binary.is_nan, Bool.false_eq_true, iff_false]
    have := Pos.toNat_pos m
    by_cases hn : 2 ^ 23 ≤ m.toNat
    · rw [if_pos hn, if_pos hn]
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    · rw [if_neg hn, if_neg hn]
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem sign_eq (s : Bool) (E F : Nat) (hE : E < 2 ^ 8) (hF : F < 2 ^ 23) :
    (if (if s then 2 ^ 31 else 0) + E * 2 ^ 23 + F < 2 ^ 31 then UnpackedFloat.Sign.positive
      else .negative) = (if s then .negative else .positive) := by
  cases s
  · rw [if_pos (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)]; rfl
  · rw [if_neg (by simp only [↓reduceIte]; omega)]; rfl

section U32facts

variable (n : Nat)

theorem U32_inf (hE : n / 2 ^ 23 % 2 ^ 8 = 255) (hF : n % 2 ^ 23 = 0) : U32 n = .infinity (if n < 2 ^ 31 then UnpackedFloat.Sign.positive else UnpackedFloat.Sign.negative) := by
  unfold U32; simp only [hE, hF, ↓reduceIte]

theorem U32_nan (hE : n / 2 ^ 23 % 2 ^ 8 = 255) (hF : n % 2 ^ 23 ≠ 0) : U32 n = .notANumber := by
  unfold U32; simp only [hE, hF, ↓reduceIte]

theorem U32_zero (hE : n / 2 ^ 23 % 2 ^ 8 = 0) (hF : n % 2 ^ 23 = 0) : U32 n = .zero (if n < 2 ^ 31 then UnpackedFloat.Sign.positive else UnpackedFloat.Sign.negative) := by
  unfold U32; simp only [hE, hF, ↓reduceIte, ↓reduceDIte]; rfl

theorem U32_sub (hE : n / 2 ^ 23 % 2 ^ 8 = 0) (F : Nat) (hF : n % 2 ^ 23 = F) (h0 : 0 < F) :
    U32 n = .finite (if n < 2 ^ 31 then UnpackedFloat.Sign.positive else UnpackedFloat.Sign.negative) F (-149) h0 := by
  subst hF
  unfold U32; simp only [hE, ↓reduceIte, Nat.ne_of_gt h0, ↓reduceDIte]; rfl

theorem U32_norm (E F : Nat) (hE : n / 2 ^ 23 % 2 ^ 8 = E) (h1 : E ≠ 255) (h2 : E ≠ 0)
    (hF : n % 2 ^ 23 = F) (h0 : 0 < 2 ^ 23 + F) :
    U32 n = .finite (if n < 2 ^ 31 then UnpackedFloat.Sign.positive else UnpackedFloat.Sign.negative) (2 ^ 23 + F) ((E : Int) - 150) h0 := by
  subst hE hF
  unfold U32; simp only [h1, h2, ↓reduceIte]

end U32facts

theorem unpack_toBits32' (f : Bits.binary32) :
    LLVM2Lean.IR.FP.unpack .float (toBits32 f) = toUnpacked f := by
  rw [unpack_eq, toNat32]
  obtain ⟨-, hE, hF⟩ := F32.fields f
  have hs : ∀ E F : Nat, E < 2 ^ 8 → F < 2 ^ 23 →
      ((if Binary.Bsign 24 128 f then 2 ^ 31 else 0) + E * 2 ^ 23 + F) / 2 ^ 23 % 2 ^ 8 = E ∧
      ((if Binary.Bsign 24 128 f then 2 ^ 31 else 0) + E * 2 ^ 23 + F) % 2 ^ 23 = F := by
    intro E F h1 h2; cases Binary.Bsign 24 128 f <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  obtain ⟨h1, h2⟩ := hs _ _ hE hF
  have hsg := sign_eq (Binary.Bsign 24 128 f) _ _ hE hF
  generalize (if Binary.Bsign 24 128 f then 2 ^ 31 else 0) + F32.expOf f * 2 ^ 23 + F32.fracOf f = n
    at h1 h2 hsg
  cases f with
  | B754_zero s =>
    rw [U32_zero n h1 h2, hsg]; rfl
  | B754_infinity s =>
    rw [U32_inf n h1 h2, hsg]; rfl
  | B754_nan s pl h =>
    have := Pos.toNat_pos pl
    rw [U32_nan n h1 (by rw [h2]; simp only [F32.fracOf]; omega)]; rfl
  | B754_finite s m e h =>
    obtain ⟨k1, k2, k3, k4⟩ := finite32_facts h
    have := Pos.toNat_pos m
    by_cases hn : 2 ^ 23 ≤ m.toNat
    · have e1 : F32.expOf (.B754_finite s m e h) = (e.toInt + 150).toNat := if_pos hn
      have e2 : F32.fracOf (.B754_finite s m e h) = m.toNat - 2 ^ 23 := if_pos hn
      rw [e1] at h1 hE; rw [e2] at h2
      rw [U32_norm n _ _ h1 (by omega) (by omega) h2 (by omega), hsg]
      simp only [toUnpacked, Binary.Bsign]
      exact finite_congr (by omega) (by omega)
    · have e1 : F32.expOf (.B754_finite s m e h) = 0 := if_neg hn
      have e2 : F32.fracOf (.B754_finite s m e h) = m.toNat := if_neg hn
      rw [e1] at h1; rw [e2] at h2
      rw [U32_sub n h1 _ h2 this, hsg]
      simp only [toUnpacked, Binary.Bsign]
      exact finite_congr rfl (by omega)

theorem isSNaN_toBits32_nan' (s : Bool) (pl : positive) (h : Binary.nan_pl 24 pl = true) :
    LLVM2Lean.IR.FP.isSNaN .float (toBits32 (.B754_nan s pl h)) = decide (pl.toNat < 2 ^ 22) := by
  have h1 := isNaN_toBits32' (.B754_nan s pl h)
  have h2 := fracField_toBits32_nan' s pl h
  have := nan32_lt h
  show (LLVM2Lean.IR.FP.isNaN .float _ && !(LLVM2Lean.IR.FP.fracField .float _).msb) = _
  rw [h1, h2]
  change (Binary.is_nan 24 128 _ && !(@BitVec.msb 23 (BitVec.ofNat 23 pl.toNat))) = _
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  simp only [Binary.is_nan, Bool.true_and]
  rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  show ¬ 2 ^ 22 ≤ pl.toNat ↔ _
  omega

end F32

end Helpers

/-- LLVM2Lean's value of the bits of a `binary64` is its value. -/
theorem unpack_toBits64 (f : Bits.binary64) : LLVM2Lean.IR.FP.unpack .double (toBits64 f) = toUnpacked f :=
  F64.unpack_toBits64' f
theorem unpack_toBits32 (f : Bits.binary32) : LLVM2Lean.IR.FP.unpack .float (toBits32 f) = toUnpacked f :=
  F32.unpack_toBits32' f

/-- On non-NaN floats, the value determines the float (a bijection on non-NaN values, with
`unpack_toBits64` and `toBits64_surjective`). -/
theorem toUnpacked_inj {prec emax : Z} {f g : Binary.binary_float prec emax}
    (hf : Binary.is_nan prec emax f = false) (h : toUnpacked f = toUnpacked g) : f = g := by
  have hs : ∀ s t : Bool, ((if s then UnpackedFloat.Sign.negative else .positive) =
      if t then .negative else .positive) → s = t := by decide
  cases f with
  | B754_nan => simp [Binary.is_nan] at hf
  | B754_zero s =>
    cases g <;> simp only [toUnpacked, reduceCtorEq, UnpackedFloat.zero.injEq] at h
    rw [hs _ _ h]
  | B754_infinity s =>
    cases g <;> simp only [toUnpacked, reduceCtorEq, UnpackedFloat.infinity.injEq] at h
    rw [hs _ _ h]
  | B754_finite s m e hb =>
    cases g with
    | B754_finite t m' e' hb' =>
      simp only [toUnpacked, UnpackedFloat.finite.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      cases hs _ _ h1
      cases Pos.toNat_inj h2
      cases Z.toInt_inj h3
      rfl
    | _ => simp only [toUnpacked, reduceCtorEq] at h

/-- Every NaN has the value `notANumber`, and nothing else has. -/
theorem toUnpacked_eq_nan_iff {prec emax : Z} (f : Binary.binary_float prec emax) :
    toUnpacked f = .notANumber ↔ Binary.is_nan prec emax f = true := by
  cases f <;> simp [toUnpacked, Binary.is_nan]

/-! ## NaN payloads, exactly -/

/-- A NaN payload of `binary64` is exactly a non-zero fraction field: below `2^52`. -/
theorem nan_pl_53_iff (pl : positive) : Binary.nan_pl 53 pl = true ↔ pl.toNat < 2 ^ 52 :=
  F64.nan_pl_iff' pl
theorem nan_pl_24_iff (pl : positive) : Binary.nan_pl 24 pl = true ↔ pl.toNat < 2 ^ 23 :=
  F32.nan_pl_iff' pl

/-- The bits of a NaN: its sign, the exponent all ones, its payload as the fraction. -/
theorem toBits64_nan (s : Bool) (pl : positive) (h : Binary.nan_pl 53 pl = true) :
    toBits64 (.B754_nan s pl h) =
      BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + (2 ^ 11 - 1) * 2 ^ 52 + pl.toNat) :=
  F64.toBits64_nan' s pl h
theorem toBits32_nan (s : Bool) (pl : positive) (h : Binary.nan_pl 24 pl = true) :
    toBits32 (.B754_nan s pl h) =
      BitVec.ofNat 32 ((if s then 2 ^ 31 else 0) + (2 ^ 8 - 1) * 2 ^ 23 + pl.toNat) :=
  F32.toBits32_nan' s pl h

/-- The sign bit is Flocq's sign, NaNs included. -/
theorem msb_toBits64 (f : Bits.binary64) : (toBits64 f).msb = Binary.Bsign 53 1024 f :=
  F64.msb_toBits64' f
theorem msb_toBits32 (f : Bits.binary32) : (toBits32 f).msb = Binary.Bsign 24 128 f :=
  F32.msb_toBits32' f

/-- The fraction field of a NaN's bits is its payload. -/
theorem fracField_toBits64_nan (s : Bool) (pl : positive) (h : Binary.nan_pl 53 pl = true) :
    LLVM2Lean.IR.FP.fracField .double (toBits64 (.B754_nan s pl h)) = BitVec.ofNat 52 pl.toNat :=
  F64.fracField_toBits64_nan' s pl h
theorem fracField_toBits32_nan (s : Bool) (pl : positive) (h : Binary.nan_pl 24 pl = true) :
    LLVM2Lean.IR.FP.fracField .float (toBits32 (.B754_nan s pl h)) = BitVec.ofNat 23 pl.toNat :=
  F32.fracField_toBits32_nan' s pl h

/-- LLVM2Lean's NaN class is Flocq's. -/
theorem isNaN_toBits64 (f : Bits.binary64) :
    LLVM2Lean.IR.FP.isNaN .double (toBits64 f) = Binary.is_nan 53 1024 f :=
  F64.isNaN_toBits64' f
theorem isNaN_toBits32 (f : Bits.binary32) :
    LLVM2Lean.IR.FP.isNaN .float (toBits32 f) = Binary.is_nan 24 128 f :=
  F32.isNaN_toBits32' f

/-- A NaN is signalling iff its quiet bit, the top payload bit, is clear. -/
theorem isSNaN_toBits64_nan (s : Bool) (pl : positive) (h : Binary.nan_pl 53 pl = true) :
    LLVM2Lean.IR.FP.isSNaN .double (toBits64 (.B754_nan s pl h)) = decide (pl.toNat < 2 ^ 51) :=
  F64.isSNaN_toBits64_nan' s pl h
theorem isSNaN_toBits32_nan (s : Bool) (pl : positive) (h : Binary.nan_pl 24 pl = true) :
    LLVM2Lean.IR.FP.isSNaN .float (toBits32 (.B754_nan s pl h)) = decide (pl.toNat < 2 ^ 22) :=
  F32.isSNaN_toBits32_nan' s pl h

/-- LLVM2Lean's value of a NaN's bits forgets its sign and payload. -/
theorem unpack_toBits64_nan (s : Bool) (pl : positive) (h : Binary.nan_pl 53 pl = true) :
    LLVM2Lean.IR.FP.unpack .double (toBits64 (.B754_nan s pl h)) = .notANumber :=
  unpack_toBits64 _

/-! ## Sign operations: `neg` / `abs` are `fneg` / `fabs`, NaNs included -/

theorem toBits64_neg (f : Floats.float) :
    toBits64 (Floats.Float.neg f) = LLVM2Lean.IR.FP.fneg (toBits64 f) :=
  F64.toBits64_neg' f
theorem toBits64_abs (f : Floats.float) :
    toBits64 (Floats.Float.abs f) = LLVM2Lean.IR.FP.fabs (toBits64 f) :=
  F64.toBits64_abs' f
theorem toBits32_neg (f : Floats.float32) :
    toBits32 (Floats.Float32.neg f) = LLVM2Lean.IR.FP.fneg (toBits32 f) :=
  F32.toBits32_neg' f
theorem toBits32_abs (f : Floats.float32) :
    toBits32 (Floats.Float32.abs f) = LLVM2Lean.IR.FP.fabs (toBits32 f) :=
  F32.toBits32_abs' f

/-! ## Non-vacuity on corpus constants, and mutations

`tests/llvm-arith/double/snan.ll` (Vellvm's corpus) adds `0x7FF0000000000001`, a signalling NaN,
and `qnan.ll` the quiet NaN `0x7FF8000000000000`; Vellvm reads such a literal with
`Float.of_bits` (`hexadecimal_uint_to_float`). -/

/-- The signalling NaN literal of `snan.ll`, read by Vellvm, denotes its bits. -/
example : F64Rel (Floats.Float.of_bits (ofBV 64 0x7FF0000000000001#64)) 0x7FF0000000000001#64 := by
  unfold F64Rel; rw [Float_of_bits_ofBV, toBits64_ofBits64]

/-- It is a signalling NaN for LLVM2Lean. -/
example : LLVM2Lean.IR.FP.isSNaN .double 0x7FF0000000000001#64 = true := by decide

/-- The quiet NaN literal of `qnan.ll`. -/
example : F64Rel (Floats.Float.of_bits (ofBV 64 0x7FF8000000000000#64)) 0x7FF8000000000000#64 := by
  unfold F64Rel; rw [Float_of_bits_ofBV, toBits64_ofBits64]

/-- `+0.0` (Vellvm's `Float.zero`) is all zeros. -/
example : F64Rel Floats.Float.zero 0#64 := by
  apply BitVec.eq_of_toNat_eq; rw [F64.toNat64]; rfl

/-- Mutation: the payload (`…01` for `…02`) is rejected. -/
example : ¬ F64Rel (Floats.Float.of_bits (ofBV 64 0x7FF0000000000001#64)) 0x7FF0000000000002#64 := by
  unfold F64Rel; rw [Float_of_bits_ofBV, toBits64_ofBits64]; decide

/-- Mutation: the quiet bit (signalling for quiet) is rejected. -/
example : ¬ F64Rel (Floats.Float.of_bits (ofBV 64 0x7FF0000000000001#64)) 0x7FF8000000000001#64 := by
  unfold F64Rel; rw [Float_of_bits_ofBV, toBits64_ofBits64]; decide

/-- Mutation: the sign of zero (`-0.0` for `+0.0`) is rejected. -/
example : ¬ F64Rel Floats.Float.zero 0x8000000000000000#64 := by
  intro h; have h' := congrArg BitVec.toNat h; rw [F64.toNat64] at h'; exact absurd h' (by decide)

/-! 32 bits: `tests/memory/bitcast.ll` reinterprets an `i32` as a `float`, which Vellvm reads with
`Float32.of_bits` (`MemoryBytes`); `tests/llvm-arith/float/hex_nan_literal.ll` expects the
signalling NaN `0x7F800001`, sign and payload kept (reached there by narrowing the double literal
`0x7FF0000020000000`; here we check the 32-bit encoding of that result). -/

/-- `bitcast i32 0 to float` (`bitcast.ll`) denotes `+0.0`, whose bits are zero. -/
example : F32Rel (Floats.Float32.of_bits (ofBV 32 0#32)) 0#32 := by
  unfold F32Rel; rw [Float32_of_bits_ofBV, toBits32_ofBits32]

/-- `+0.0` (Vellvm's `Float32.zero`) is all zeros. -/
example : F32Rel Floats.Float32.zero 0#32 := by
  apply BitVec.eq_of_toNat_eq; rw [F32.toNat32]; rfl

/-- The signalling NaN `0x7F800001` expected by `hex_nan_literal.ll`, as `Float32.of_bits`. -/
example : F32Rel (Floats.Float32.of_bits (ofBV 32 0x7F800001#32)) 0x7F800001#32 := by
  unfold F32Rel; rw [Float32_of_bits_ofBV, toBits32_ofBits32]

/-- It is a signalling NaN for LLVM2Lean. -/
example : LLVM2Lean.IR.FP.isSNaN .float 0x7F800001#32 = true := by decide

/-- Mutation: quieting it (`0x7FC00001`) is rejected. -/
example : ¬ F32Rel (Floats.Float32.of_bits (ofBV 32 0x7F800001#32)) 0x7FC00001#32 := by
  unfold F32Rel; rw [Float32_of_bits_ofBV, toBits32_ofBits32]; decide

/-- Mutation: the sign of zero (`-0.0` for `+0.0`) is rejected. -/
example : ¬ F32Rel Floats.Float32.zero 0x80000000#32 := by
  intro h; have h' := congrArg BitVec.toNat h; rw [F32.toNat32] at h'; exact absurd h' (by decide)

/-- Mutation: a poison value is not a float. -/
example : ¬ PF64Rel Floats.Float.zero .poison := by
  simp [PF64Rel]

end Equiv.Bridge.Float
