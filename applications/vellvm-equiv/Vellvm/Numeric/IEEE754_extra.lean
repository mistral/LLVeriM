/- SPDX-License-Identifier: LGPL-2.1-or-later
This file is a Lean 4 translation of part of CompCert, as distributed with Vellvm (commit 7f0610c),
copyright INRIA, distributed under the GNU Lesser General Public License version 2.1 or later
(LICENSES/LGPL-2.1.txt) and also under the INRIA Non-Commercial License. The translation, by Mistral
AI (2026), is distributed under the GNU Lesser General Public License version 2.1 or later.
THIRD-PARTY.md lists the sources and the changes. -/
import Flocq.IEEE754.Bits
import Stdlib.ZArith.ZArith_dec

/-!
# Additional operations on IEEE-754 binary floats (Rocq: `Vellvm.Numeric.IEEE754_extra`)

The definitions the closure needs (extracted module `IEEE754_extra`), ported literally in the source
order, in the namespace `Vellvm.Numeric.IEEE754_extra`. Rocq's section `Extra_ops` has the
variables `prec emax` and the contexts `prec_gt_0_ : Prec_gt_0 prec`,
`prec_lt_emax_ : Prec_lt_emax prec emax`; section `Conversions` has `prec1 emax1 prec2 emax2`,
`prec1_gt_0_`, `prec2_gt_0_` and the hypotheses `Hmax1 : prec1 < emax1`, `Hmax2 : prec2 < emax2`.
Each definition takes those it uses, explicitly, as after Rocq closes the sections. The names of
Flocq's `Binary` are opened (Rocq imports `Binary` after `BinarySingleNaN`, so its names win).

`integer_representable`, a proposition over the reals (Flocq's `generic_format`) used only in
proofs, is not ported. Rocq's `Defined` decision procedure `Beq_dec` is ported as the function
its term computes.
Rocq's `Program` definitions `Bexact_inverse` and `Bparse` take their proofs from the obligations
`Bexact_inverse_obligation_1` and `Bparse_obligation_1`, and from Flocq's `Bdiv_correct_aux`;
these are proved here with integer reasoning (`SpecFloat.Aux`, `BinarySingleNaN.*_valid`), as
Rocq proves them over the reals; they are not part of the port.
-/

namespace Vellvm.Numeric.IEEE754_extra

open SpecFloat SpecFloat.Aux Zaux FLX Binary
open BinarySingleNaN (mode mode_NE Prec_lt_emax prec_gt_0_toInt prec_lt_emax_toInt)

/-! ## Extra_ops -/

/-- The floats that cannot be `-0.0`: finite, and `+0.0` if zero (Rocq: `is_finite_pos0`). -/
def is_finite_pos0 (prec emax : Z) (f : binary_float prec emax) : Bool :=
  match f with
  | B754_zero s => !s
  | B754_infinity _ => false
  | B754_nan _ _ _ => false
  | B754_finite _ _ _ _ => true

/-! ### Decidable equality -/

/-- Decidable equality of floats (Rocq: `Beq_dec`, a `Defined` proof: by cases on both floats and
their signs, then `Pos.eq_dec` on the payloads, or `Pos.eq_dec` on the mantissas and `Z.eq_dec`
on the exponents). -/
def Beq_dec (prec emax : Z) (f1 f2 : binary_float prec emax) : Decidable (f1 = f2) :=
  match f1, f2 with
  | B754_zero s1, B754_zero s2 =>
    match s1, s2 with
    | true, true => isTrue rfl
    | true, false => isFalse (fun h => by cases h)
    | false, true => isFalse (fun h => by cases h)
    | false, false => isTrue rfl
  | B754_infinity s1, B754_infinity s2 =>
    match s1, s2 with
    | true, true => isTrue rfl
    | true, false => isFalse (fun h => by cases h)
    | false, true => isFalse (fun h => by cases h)
    | false, false => isTrue rfl
  | B754_nan s1 p1 _, B754_nan s2 p2 _ =>
    match s1, s2 with
    | true, true =>
      match Pos.eq_dec p1 p2 with
      | isTrue e => isTrue (by subst e; rfl)
      | isFalse n => isFalse (fun h => n (by cases h; rfl))
    | true, false => isFalse (fun h => by cases h)
    | false, true => isFalse (fun h => by cases h)
    | false, false =>
      match Pos.eq_dec p1 p2 with
      | isTrue e => isTrue (by subst e; rfl)
      | isFalse n => isFalse (fun h => n (by cases h; rfl))
  | B754_finite s1 m1 e1 _, B754_finite s2 m2 e2 _ =>
    match s1, s2 with
    | true, true =>
      match Pos.eq_dec m1 m2 with
      | isTrue hm =>
        match Z.eq_dec e1 e2 with
        | isTrue he => isTrue (by subst hm; subst he; rfl)
        | isFalse he => isFalse (fun h => he (by cases h; rfl))
      | isFalse hm => isFalse (fun h => hm (by cases h; rfl))
    | true, false => isFalse (fun h => by cases h)
    | false, true => isFalse (fun h => by cases h)
    | false, false =>
      match Pos.eq_dec m1 m2 with
      | isTrue hm =>
        match Z.eq_dec e1 e2 with
        | isTrue he => isTrue (by subst hm; subst he; rfl)
        | isFalse he => isFalse (fun h => he (by cases h; rfl))
      | isFalse hm => isFalse (fun h => hm (by cases h; rfl))
  | B754_zero _, B754_infinity _ | B754_zero _, B754_nan _ _ _ | B754_zero _, B754_finite _ _ _ _
  | B754_infinity _, B754_zero _ | B754_infinity _, B754_nan _ _ _
  | B754_infinity _, B754_finite _ _ _ _
  | B754_nan _ _ _, B754_zero _ | B754_nan _ _ _, B754_infinity _
  | B754_nan _ _ _, B754_finite _ _ _ _
  | B754_finite _ _ _ _, B754_zero _ | B754_finite _ _ _ _, B754_infinity _
  | B754_finite _ _ _ _, B754_nan _ _ _ =>
    isFalse (fun h => by cases h)

/-! ### Conversion from an integer to a FP number -/

/-- Conversion from an integer, rounding to nearest (Rocq: `BofZ`). -/
def BofZ (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax)
    (n : Z) : binary_float prec emax :=
  binary_normalize prec emax prec_gt_0_ prec_lt_emax_ mode_NE n Z0 false

/-- `x` rounded to odd at bit `p`: `x / 2^p`, made odd if inexact, times `2^p` (Rocq:
`int_round_odd`; Rocq's `x mod 2^p` and `x / 2^p` are `Z.modulo`, `Z.div`). -/
def int_round_odd (x p : Z) : Z :=
  Z.mul
    (if Z.eqb (Z.modulo x (Z.pow 2 p)) 0 || Z.odd (Z.div x (Z.pow 2 p))
     then Z.div x (Z.pow 2 p) else Z.add (Z.div x (Z.pow 2 p)) 1)
    (Z.pow 2 p)

/-! ### Conversion from a FP number to an integer -/

/-- Conversion to an integer, rounding toward zero; `none` for infinities and NaNs (Rocq:
`ZofB`). -/
def ZofB (prec emax : Z) (f : binary_float prec emax) : Option Z :=
  match f with
  | B754_finite s m (Zpos e) _ => some (Z.mul (cond_Zopp s (Zpos m)) (Z.pow_pos radix2 e))
  | B754_finite s m Z0 _ => some (cond_Zopp s (Zpos m))
  | B754_finite s m (Zneg e) _ => some (cond_Zopp s (Z.div (Zpos m) (Z.pow_pos radix2 e)))
  | B754_zero _ => some Z0
  | _ => none

/-- `ZofB`, but `none` outside `[zmin, zmax]` (Rocq: `ZofB_range`). -/
def ZofB_range (prec emax : Z) (f : binary_float prec emax) (zmin zmax : Z) : Option Z :=
  match ZofB prec emax f with
  | none => none
  | some z => if Z.leb zmin z && Z.leb z zmax then some z else none

/-! ### Divisions that can be turned into multiplications by an inverse -/

/-- The mantissa `2^(prec-1)` of the powers of two (Rocq: `Bexact_inverse_mantissa`). -/
def Bexact_inverse_mantissa (prec : Z) : positive := Z.iter (Z.sub prec (Zpos xH)) xO xH

/-- Rocq: `Bexact_inverse_mantissa_digits2_pos` (not part of the port). -/
theorem Bexact_inverse_mantissa_digits2_pos (prec : Z) [prec_gt_0_ : Prec_gt_0 prec] :
    Zpos (digits2_pos (Bexact_inverse_mantissa prec)) = prec := by
  have hP := prec_gt_0_toInt prec
  apply Z.toInt_inj
  simp only [Z.toInt_Zpos]
  have hs : (Z.sub prec (Zpos xH)).toInt = prec.toInt - 1 := by simp [Z.toInt_sub]
  unfold Bexact_inverse_mantissa Z.iter
  generalize Z.sub prec (Zpos xH) = d at hs
  cases d with
  | Z0 => simp at hs; simp [digits2_pos]; omega
  | Zneg q => simp at hs; have := Pos.toNat_pos q; omega
  | Zpos q =>
    simp at hs
    simp only
    have hd := digits2_pos_spec (Pos.iter xO xH q)
    rw [iter_xO_toNat] at hd
    have := isDig_unique hd (isDig_mul_pow q.toNat (digits2_pos_spec xH) (by decide))
    simp [digits2_pos] at this
    omega

/-- Rocq: `bounded_Bexact_inverse` (not part of the port). -/
theorem bounded_Bexact_inverse (prec emax : Z) [Prec_gt_0 prec] (e : Z) :
    (Z.le (emin prec emax) e ∧ Z.le e (Z.sub emax prec)) ↔
      bounded prec emax (Bexact_inverse_mantissa prec) e = true := by
  have hd := congrArg Z.toInt (Bexact_inverse_mantissa_digits2_pos prec)
  simp only [Z.toInt_Zpos] at hd
  rw [bounded_iff, Z.le_iff_toInt, Z.le_iff_toInt, emin_toInt, Z.toInt_sub, hd]
  omega

/-- The proof of `Bexact_inverse` (Rocq: its `Program` obligation; not part of the port). -/
theorem Bexact_inverse_obligation_1 (prec emax : Z) [Prec_gt_0 prec] (m : positive) (e : Z)
    (B : bounded prec emax m e = true) (hm : m = Bexact_inverse_mantissa prec)
    (h1 : Z.le (emin prec emax) (Z.sub (Z.opp e) (Z.mul (Z.sub prec (Zpos xH)) (Zpos (xO xH)))))
    (_h2 : Z.le (Z.sub (Z.opp e) (Z.mul (Z.sub prec (Zpos xH)) (Zpos (xO xH)))) emax) :
    bounded prec emax m (Z.sub (Z.opp e) (Z.mul (Z.sub prec (Zpos xH)) (Zpos (xO xH)))) = true := by
  subst hm
  rw [← bounded_Bexact_inverse] at B ⊢
  rw [Z.le_iff_toInt, Z.le_iff_toInt, emin_toInt] at B ⊢
  rw [Z.le_iff_toInt, emin_toInt] at h1
  simp only [Z.toInt_sub, Z.toInt_opp, Z.toInt_mul, Z.toInt_Zpos] at B h1 ⊢
  simp at B h1 ⊢
  omega

/-- The exact inverse of a power of two, if it is a float (Rocq: `Bexact_inverse`, a `Program`
definition). -/
def Bexact_inverse (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
    (_prec_lt_emax_ : Prec_lt_emax prec emax) (f : binary_float prec emax) :
    Option (binary_float prec emax) :=
  match f with
  | B754_finite s m e B =>
    match Pos.eq_dec m (Bexact_inverse_mantissa prec) with
    | isTrue hm =>
      let e' := Z.sub (Z.opp e) (Z.mul (Z.sub prec (Zpos xH)) (Zpos (xO xH)))
      match Z_le_dec (emin prec emax) e' with
      | isTrue h1 =>
        match Z_le_dec e' emax with
        | isTrue h2 =>
          some (B754_finite s m e' (Bexact_inverse_obligation_1 prec emax m e B hm h1 h2))
        | isFalse _ => none
      | isFalse _ => none
    | isFalse _ => none
  | _ => none

/-! ### Conversion from scientific notation -/

/-- `x ^ y` by repeated squaring (Rocq: `pos_pow`). -/
def pos_pow (x y : positive) : positive :=
  match y with
  | xH => x
  | xO y => Pos.square (pos_pow x y)
  | xI y => Pos.mul x (Pos.square (pos_pow x y))

/-- The proof of `Bparse` that the rounded quotient is not a NaN (Rocq: its `Program`
obligation; not part of the port). -/
theorem Bparse_obligation_1 (prec emax : Z) [Prec_gt_0 prec] [Prec_lt_emax prec emax]
    (m b : positive) :
    BinarySingleNaN.is_nan (BinarySingleNaN.SF2B _
      (BinarySingleNaN.Bdiv_correct_aux_valid prec emax mode_NE false m Z0 false b Z0)) =
      false := by
  apply BinarySingleNaN.is_nan_SF2B_ne
  obtain ⟨Q, hQ, _⟩ := SFdiv_core_binary_spec prec emax m b Z0 Z0
  generalize SFdiv_core_binary prec emax (Zpos m) Z0 (Zpos b) Z0 = r at hQ ⊢
  obtain ⟨⟨mz, ez⟩, lz⟩ := r
  exact BinarySingleNaN.binary_round_aux_not_nan prec emax mode_NE _ mz ez lz Q hQ

/-- The float nearest to `m * base ^ e` (Rocq: `Bparse`, a `Program` definition). -/
def Bparse (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax)
    (base m : positive) (e : Z) : binary_float prec emax :=
  match e with
  | Z0 =>
    BofZ prec emax prec_gt_0_ prec_lt_emax_ (Zpos m)
  | Zpos p =>
    if Z.ltb (Z.mul e (Z.log2 (Zpos base))) emax
    then BofZ prec emax prec_gt_0_ prec_lt_emax_ (Z.mul (Zpos m) (Zpos (pos_pow base p)))
    else B754_infinity false
  | Zneg p =>
    if Z.ltb (Z.add (Z.mul e (Z.log2 (Zpos base))) (Z.log2_up (Zpos m))) (emin prec emax)
    then B754_zero false
    else BSN2B' prec emax (BinarySingleNaN.SF2B _
      (BinarySingleNaN.Bdiv_correct_aux_valid prec emax mode_NE
        false m Z0 false (pos_pow base p) Z0))
      (Bparse_obligation_1 prec emax m (pos_pow base p))

/-! ## Conversions -/

/-- Conversion between formats; `conv_nan` gives the NaN result (Rocq: `Bconv`). -/
def Bconv (prec1 emax1 prec2 emax2 : Z) (prec2_gt_0_ : Prec_gt_0 prec2)
    (Hmax2 : Z.lt prec2 emax2)
    (conv_nan : binary_float prec1 emax1 →
      {x : binary_float prec2 emax2 // is_nan prec2 emax2 x = true})
    (md : mode) (f : binary_float prec1 emax1) : binary_float prec2 emax2 :=
  match f with
  | B754_nan _ _ _ => build_nan prec2 emax2 (conv_nan f)
  | B754_infinity s => B754_infinity s
  | B754_zero s => B754_zero s
  | B754_finite s m e _ =>
    binary_normalize prec2 emax2 prec2_gt_0_ ⟨Hmax2⟩ md (cond_Zopp s (Zpos m)) e s

end Vellvm.Numeric.IEEE754_extra
