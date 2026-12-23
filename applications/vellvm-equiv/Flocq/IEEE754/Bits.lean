/- SPDX-License-Identifier: LGPL-3.0-or-later
This file is a Lean 4 translation of part of Flocq 4.2, copyright Sylvie Boldo, Guillaume Melquiond
and contributors, distributed under the GNU Lesser General Public License version 3 or later
(LICENSES/LGPL-3.0.txt, with LICENSES/GPL-3.0.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Flocq.IEEE754.Binary

/-!
# Conversions between floats and their IEEE-754 bit patterns (Flocq: `Flocq.IEEE754.Bits`)

The definitions the closure needs, ported literally in the source order, in the namespace `Bits`
of Flocq's file module. Rocq's section `Binary_Bits` has the variables `mw ew` (the widths of the
fraction and of the exponent), the hypotheses `Hmw : 0 < mw`, `Hew : 0 < ew`,
`Hmax : prec < emax`, and the local definitions `Let prec := mw + 1`,
`Let emax := Zpower 2 (ew - 1)`, which Rocq inlines when the section closes: here they are written
out in the types and bound by `let` in the bodies, as in the extraction. The sections
`B32_Bits` and `B64_Bits` instantiate binary32 (`prec = 24`, `emax = 128`) and binary64
(`prec = 53`, `emax = 1024`); their local lemmas (`Let Hprec : (0 < 24)%Z`, ...) are the private
theorems `Hprec32`, ... here. Flocq proves `binary_float_of_bits_aux_correct`, the validity proof
that `binary_float_of_bits` passes to `FF2B`, over the reals; here it is proved with integer
reasoning (the lemmas of `SpecFloat.Aux`).
-/

namespace Bits

open SpecFloat Zaux FLX Binary
open SpecFloat.Aux
open BinarySingleNaN (mode Prec_lt_emax)

/-! ## Binary_Bits -/

section Binary_Bits

variable (mw ew : Z)

/-- The bit pattern of sign `s`, biased exponent `e` and fraction `m` (Rocq: `join_bits`). -/
def join_bits (s : Bool) (m e : Z) : Z :=
  Z.add (Z.shiftl (Z.add (if s then Z.pow (Zpos (xO xH)) ew else Z0) e) mw) m

/-- The sign, fraction and biased exponent of a bit pattern (Rocq: `split_bits`). -/
def split_bits (x : Z) : (Bool × Z) × Z :=
  let mm := Z.pow (Zpos (xO xH)) mw
  let em := Z.pow (Zpos (xO xH)) ew
  ((Z.leb (Z.mul mm em) x, Z.modulo x mm), Z.modulo (Z.div x mm) em)

/-- The bit pattern of a float (Rocq: `bits_of_binary_float`). -/
def bits_of_binary_float
    (x : binary_float (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))) : Z :=
  let prec := Z.add mw (Zpos xH)
  let emax := Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))
  match x with
  | B754_zero sx => join_bits mw ew sx Z0 Z0
  | B754_infinity sx => join_bits mw ew sx Z0 (Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH))
  | B754_nan sx plx _ => join_bits mw ew sx (Zpos plx) (Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH))
  | B754_finite sx mx ex _ =>
    let m := Z.sub (Zpos mx) (Z.pow (Zpos (xO xH)) mw)
    if Z.leb Z0 m then
      join_bits mw ew sx m (Z.add (Z.sub ex (emin prec emax)) (Zpos xH))
    else
      join_bits mw ew sx (Zpos mx) Z0

/-- The `full_float` of a bit pattern (Rocq: `binary_float_of_bits_aux`). -/
def binary_float_of_bits_aux (x : Z) : full_float :=
  let prec := Z.add mw (Zpos xH)
  let emax := Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))
  match split_bits mw ew x with
  | ((sx, mx), ex) =>
    if Z.eqb ex Z0 then
      match mx with
      | Z0 => F754_zero sx
      | Zpos px => F754_finite sx px (emin prec emax)
      | Zneg _ => F754_nan false xH -- dummy
    else if Z.eqb ex (Z.sub (Z.pow (Zpos (xO xH)) ew) (Zpos xH)) then
      match mx with
      | Z0 => F754_infinity sx
      | Zpos plx => F754_nan sx plx
      | Zneg _ => F754_nan false xH -- dummy
    else
      match Z.add mx (Z.pow (Zpos (xO xH)) mw) with
      | Zpos px => F754_finite sx px (Z.sub (Z.add ex (emin prec emax)) (Zpos xH))
      | _ => F754_nan false xH -- dummy

/-- Not part of the port. -/
theorem nan_pl_iff (prec : Z) (pl : positive) :
    nan_pl prec pl = true ↔ ((digits2_pos pl).toNat : Int) < prec.toInt := by
  unfold nan_pl; rw [Z.ltb_iff_toInt]; simp

/-- The `full_float` of a bit pattern is valid (Rocq: `binary_float_of_bits_aux_correct`,
proved over the reals in Flocq; here with integer reasoning). Not part of the port. -/
theorem binary_float_of_bits_aux_correct (Hmw : Z.lt Z0 mw) (Hew : Z.lt Z0 ew)
    (Hmax : Z.lt (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))) (x : Z) :
    Binary.valid_binary (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))
      (binary_float_of_bits_aux mw ew x) = true := by
  rw [Z.lt_iff_toInt] at Hmw Hew Hmax
  simp only [Z.toInt_Z0] at Hmw Hew
  obtain ⟨MW, hMW⟩ : ∃ MW : Nat, mw.toInt = MW := ⟨mw.toInt.toNat, by omega⟩
  obtain ⟨EW, hEW⟩ : ∃ EW : Nat, ew.toInt = EW := ⟨ew.toInt.toNat, by omega⟩
  -- the powers of two, as Nat atoms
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
  have hdig : ∀ px : positive, px.toNat < 2 ^ MW → (digits2_pos px).toNat ≤ MW :=
    fun px h => isDig_upper (digits2_pos_spec px) h
  generalize hMM : 2 ^ MW = MM at hmm hMW1 hdig
  generalize 2 ^ (EW - 1) = EH at hemax hEW2
  generalize 2 ^ EW = EM at hem hEW2
  have hprec : (Z.add mw (Zpos xH)).toInt = MW + 1 := by rw [Z.toInt_add, hMW]; simp
  have hemin : (emin (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))).toInt =
      3 - (EH : Int) - (MW + 1) := by
    rw [emin_toInt, hprec, hemax]
  rw [hprec, hemax] at Hmax
  have hnan1 : nan_pl (Z.add mw (Zpos xH)) xH = true := by
    rw [nan_pl_iff, hprec]; simp [digits2_pos]; omega
  unfold binary_float_of_bits_aux split_bits
  simp only
  have hm := modulo_spec x (Z.pow (Zpos (xO xH)) mw) (by rw [hmm]; omega)
  have he := modulo_spec (Z.div x (Z.pow (Zpos (xO xH)) mw)) (Z.pow (Zpos (xO xH)) ew)
    (by rw [hem]; omega)
  rw [hmm] at hm; rw [hem] at he
  generalize Z.modulo x (Z.pow (Zpos (xO xH)) mw) = mx at hm
  generalize Z.modulo (Z.div x (Z.pow (Zpos (xO xH)) mw)) (Z.pow (Zpos (xO xH)) ew) = ex at he
  generalize Z.leb (Z.mul (Z.pow (Zpos (xO xH)) mw) (Z.pow (Zpos (xO xH)) ew)) x = sx
  split
  · -- subnormal or zero
    rename_i hex
    rw [Z.eqb_iff_toInt] at hex; simp only [Z.toInt_Z0] at hex
    cases mx with
    | Z0 => rfl
    | Zneg _ => exact hnan1
    | Zpos px =>
      simp only [Binary.valid_binary]
      rw [bounded_iff, hprec, hemax, hemin]
      simp only [Z.toInt_Zpos] at hm
      have := hdig px (by omega)
      constructor <;> omega
  · split
    · -- infinity or NaN
      cases mx with
      | Z0 => rfl
      | Zneg _ => exact hnan1
      | Zpos plx =>
        simp only [Binary.valid_binary]
        rw [nan_pl_iff, hprec]
        simp only [Z.toInt_Zpos] at hm
        have := hdig plx (by omega)
        omega
    · -- normal
      rename_i hex1 hex2
      rw [Z.eqb_iff_toInt] at hex1 hex2
      rw [Z.toInt_sub, hem] at hex2
      simp only [Z.toInt_Z0, Z.toInt_Zpos, positive.toNat] at hex1 hex2
      have hv : (Z.add mx (Z.pow (Zpos (xO xH)) mw)).toInt = mx.toInt + (MM : Int) := by
        rw [Z.toInt_add, hmm]
      generalize Z.add mx (Z.pow (Zpos (xO xH)) mw) = v at hv
      cases v with
      | Z0 => exact hnan1
      | Zneg _ => exact hnan1
      | Zpos px =>
        simp only [Binary.valid_binary]
        rw [bounded_iff, hprec, hemax, Z.toInt_sub, Z.toInt_add, hemin]
        simp only [Z.toInt_Zpos] at hv
        have hd : IsDig px.toNat (MW + 1) := by
          right; refine ⟨by omega, ?_, ?_⟩
          · rw [show MW + 1 - 1 = MW by omega, hMM]; omega
          · rw [Nat.pow_succ, hMM]; omega
        have := isDig_unique (digits2_pos_spec px) hd
        simp only [Z.toInt_Zpos, positive.toNat]
        constructor <;> omega

/-- The float of a bit pattern (Rocq: `binary_float_of_bits`). -/
def binary_float_of_bits (Hmw : Z.lt Z0 mw) (Hew : Z.lt Z0 ew)
    (Hmax : Z.lt (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH)))) (x : Z) :
    binary_float (Z.add mw (Zpos xH)) (Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))) :=
  let prec := Z.add mw (Zpos xH)
  let emax := Z.pow (Zpos (xO xH)) (Z.sub ew (Zpos xH))
  FF2B prec emax _ (binary_float_of_bits_aux_correct mw ew Hmw Hew Hmax x)

end Binary_Bits

/-! ## B32_Bits: specialization for IEEE single precision operations -/

section B32_Bits

/-- Rocq: `binary32`. -/
abbrev binary32 : Type := binary_float 24 128

/-- Rocq: the section-local `Let Hprec : (0 < 24)%Z`. -/
private theorem Hprec32 : Prec_gt_0 24 := ⟨rfl⟩

/-- Rocq: the section-local `Let Hprec_emax : (24 < 128)%Z`. -/
private theorem Hprec_emax32 : Prec_lt_emax 24 128 := ⟨rfl⟩

/-- The default NaN of binary32, payload `2^22` (Rocq: `default_nan_pl32`). -/
def default_nan_pl32 : {nan : binary32 // is_nan 24 128 nan = true} :=
  ⟨B754_nan false (iter_nat xO 22 xH) rfl, rfl⟩

/-- The NaN result of a binary operation: the first NaN argument, else the default NaN (Rocq:
`binop_nan_pl32`). -/
def binop_nan_pl32 (f1 f2 : binary32) : {nan : binary32 // is_nan 24 128 nan = true} :=
  match f1, f2 with
  | B754_nan s1 pl1 Hpl1, _ => ⟨B754_nan s1 pl1 Hpl1, rfl⟩
  | _, B754_nan s2 pl2 Hpl2 => ⟨B754_nan s2 pl2 Hpl2, rfl⟩
  | _, _ => default_nan_pl32

/-- Rocq: `b32_plus`. -/
def b32_plus : mode → binary32 → binary32 → binary32 :=
  Bplus _ _ Hprec32 Hprec_emax32 binop_nan_pl32
/-- Rocq: `b32_minus`. -/
def b32_minus : mode → binary32 → binary32 → binary32 :=
  Bminus _ _ Hprec32 Hprec_emax32 binop_nan_pl32
/-- Rocq: `b32_mult`. -/
def b32_mult : mode → binary32 → binary32 → binary32 :=
  Bmult _ _ Hprec32 Hprec_emax32 binop_nan_pl32
/-- Rocq: `b32_div`. -/
def b32_div : mode → binary32 → binary32 → binary32 :=
  Bdiv _ _ Hprec32 Hprec_emax32 binop_nan_pl32

/-- Rocq: `b32_of_bits`,
`binary_float_of_bits 23 8 (refl_equal _) (refl_equal _) (refl_equal _)`. -/
def b32_of_bits : Z → binary32 := binary_float_of_bits 23 8 rfl rfl rfl
/-- Rocq: `bits_of_b32`. -/
def bits_of_b32 : binary32 → Z := bits_of_binary_float 23 8

end B32_Bits

/-! ## B64_Bits: specialization for IEEE double precision operations -/

section B64_Bits

/-- Rocq: `binary64`. -/
abbrev binary64 : Type := binary_float 53 1024

/-- Rocq: the section-local `Let Hprec : (0 < 53)%Z`. -/
private theorem Hprec64 : Prec_gt_0 53 := ⟨rfl⟩

/-- Rocq: the section-local `Let Hprec_emax : (53 < 1024)%Z`. -/
private theorem Hprec_emax64 : Prec_lt_emax 53 1024 := ⟨rfl⟩

/-- The default NaN of binary64, payload `2^51` (Rocq: `default_nan_pl64`). -/
def default_nan_pl64 : {nan : binary64 // is_nan 53 1024 nan = true} :=
  ⟨B754_nan false (iter_nat xO 51 xH) rfl, rfl⟩

/-- The NaN result of a binary operation: the first NaN argument, else the default NaN (Rocq:
`binop_nan_pl64`). -/
def binop_nan_pl64 (f1 f2 : binary64) : {nan : binary64 // is_nan 53 1024 nan = true} :=
  match f1, f2 with
  | B754_nan s1 pl1 Hpl1, _ => ⟨B754_nan s1 pl1 Hpl1, rfl⟩
  | _, B754_nan s2 pl2 Hpl2 => ⟨B754_nan s2 pl2 Hpl2, rfl⟩
  | _, _ => default_nan_pl64

/-- Rocq: `b64_plus`. -/
def b64_plus : mode → binary64 → binary64 → binary64 :=
  Bplus _ _ Hprec64 Hprec_emax64 binop_nan_pl64
/-- Rocq: `b64_minus`. -/
def b64_minus : mode → binary64 → binary64 → binary64 :=
  Bminus _ _ Hprec64 Hprec_emax64 binop_nan_pl64
/-- Rocq: `b64_mult`. -/
def b64_mult : mode → binary64 → binary64 → binary64 :=
  Bmult _ _ Hprec64 Hprec_emax64 binop_nan_pl64
/-- Rocq: `b64_div`. -/
def b64_div : mode → binary64 → binary64 → binary64 :=
  Bdiv _ _ Hprec64 Hprec_emax64 binop_nan_pl64

/-- Rocq: `b64_of_bits`,
`binary_float_of_bits 52 11 (refl_equal _) (refl_equal _) (refl_equal _)`. -/
def b64_of_bits : Z → binary64 := binary_float_of_bits 52 11 rfl rfl rfl
/-- Rocq: `bits_of_b64`. -/
def bits_of_b64 : binary64 → Z := bits_of_binary_float 52 11

end B64_Bits

end Bits
