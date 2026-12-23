/- SPDX-License-Identifier: LGPL-3.0-or-later
This file is a Lean 4 translation of part of Flocq 4.2, copyright Sylvie Boldo, Guillaume Melquiond
and contributors, distributed under the GNU Lesser General Public License version 3 or later
(LICENSES/LGPL-3.0.txt, with LICENSES/GPL-3.0.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Flocq.IEEE754.BinarySingleNaN

/-!
# IEEE-754 arithmetic with NaN payloads (Flocq: `Flocq.IEEE754.Binary`)

The definitions the closure needs, ported literally in the source order, in the namespace `Binary`
of Flocq's file module, with the logical definitions that their types need (`nan_pl`,
`valid_binary`). Rocq's section `Binary` has the variables `prec emax` and the contexts
`prec_gt_0_ : Prec_gt_0 prec`, `prec_lt_emax_ : Prec_lt_emax prec emax`; Binary.v declares no
`Arguments`, so each definition takes those it uses explicitly, as after Rocq closes the section.
Rocq's `{x | is_nan x = true}` is the subtype `{x // is_nan prec emax x = true}`.

Flocq's file `Require Import`s `BinarySingleNaN`, whose names it writes unqualified where Binary.v
defines no name of its own (`mode`, and in `Bmult`, ..., the operations of `BinarySingleNaN`, which
Binary's are not yet defined when their bodies refer to them); here they are qualified.
-/

namespace Binary

open SpecFloat Zaux FLX
open BinarySingleNaN (mode Prec_lt_emax)

/-! ## Any radix -/

/-- Floating-point numbers with NaN payloads, without validity proofs (Rocq: `full_float`). -/
inductive full_float : Type where
  | F754_zero (s : Bool)
  | F754_infinity (s : Bool)
  | F754_nan (s : Bool) (m : positive)
  | F754_finite (s : Bool) (m : positive) (e : Z)
  deriving DecidableEq

export full_float (F754_zero F754_infinity F754_nan F754_finite)

/-! ## Binary floats -/

/-- A NaN payload fits in the mantissa (Rocq: `nan_pl`). -/
def nan_pl (prec : Z) (pl : positive) : Bool :=
  Z.ltb (Zpos (digits2_pos pl)) prec

/-- A `full_float` is valid if its finite case is `bounded` and its payload fits (Rocq:
`valid_binary`). -/
def valid_binary (prec emax : Z) (x : full_float) : Bool :=
  match x with
  | F754_finite _ m e => bounded prec emax m e
  | F754_nan _ pl => nan_pl prec pl
  | _ => true

/-- Binary floating-point numbers with NaN payloads, one object per datum (Rocq:
`binary_float`). -/
inductive binary_float (prec emax : Z) : Type where
  | B754_zero (s : Bool)
  | B754_infinity (s : Bool)
  | B754_nan (s : Bool) (pl : positive) :
    nan_pl prec pl = true → binary_float prec emax
  | B754_finite (s : Bool) (m : positive) (e : Z) :
    bounded prec emax m e = true → binary_float prec emax
  deriving DecidableEq

export binary_float (B754_zero B754_infinity B754_nan B754_finite)

/-- Forget the NaN payload (Rocq: `B2BSN`). -/
def B2BSN (prec emax : Z) (x : binary_float prec emax) : BinarySingleNaN.binary_float prec emax :=
  match x with
  | B754_zero s => BinarySingleNaN.B754_zero s
  | B754_infinity s => BinarySingleNaN.B754_infinity s
  | B754_nan _ _ _ => BinarySingleNaN.B754_nan
  | B754_finite s m e H => BinarySingleNaN.B754_finite s m e H

/-- A valid `full_float` as a `binary_float` (Rocq: `FF2B`). -/
def FF2B (prec emax : Z) (x : full_float) :
    valid_binary prec emax x = true → binary_float prec emax :=
  match x with
  | F754_finite s m e => B754_finite s m e
  | F754_infinity s => fun _ => B754_infinity s
  | F754_zero s => fun _ => B754_zero s
  | F754_nan b pl => fun H => B754_nan b pl H

/-- The sign, including that of a NaN (Rocq: `Bsign`). -/
def Bsign (prec emax : Z) (x : binary_float prec emax) : Bool :=
  match x with
  | B754_nan s _ _ => s
  | B754_zero s => s
  | B754_infinity s => s
  | B754_finite s _ _ _ => s

/-- Rocq: `is_nan`. -/
def is_nan (prec emax : Z) (f : binary_float prec emax) : Bool :=
  match f with
  | B754_nan _ _ _ => true
  | _ => false

/-- The payload of a NaN; `1` otherwise (Rocq: `get_nan_pl`). -/
def get_nan_pl (prec emax : Z) (x : binary_float prec emax) : positive :=
  match x with
  | B754_nan _ pl _ => pl
  | _ => xH

/-- The NaN `x`, rebuilt from its sign and payload (Rocq: `build_nan`, a `Defined` proof
whose term is `B754_nan (Bsign (proj1_sig x)) (get_nan_pl (proj1_sig x)) _`). -/
def build_nan (prec emax : Z) (x : {x : binary_float prec emax // is_nan prec emax x = true}) :
    binary_float prec emax :=
  B754_nan (Bsign prec emax x.1) (get_nan_pl prec emax x.1)
    (match x with
     | ⟨B754_nan _ _ Px, _⟩ => Px
     | ⟨B754_zero _, H⟩ => nomatch H
     | ⟨B754_infinity _, H⟩ => nomatch H
     | ⟨B754_finite _ _ _ _, H⟩ => nomatch H)

/-- A single-NaN float with the payload `nan` for its NaN (Rocq: `BSN2B`). -/
def BSN2B (prec emax : Z) (nan : {x : binary_float prec emax // is_nan prec emax x = true})
    (x : BinarySingleNaN.binary_float prec emax) : binary_float prec emax :=
  match x with
  | BinarySingleNaN.B754_nan => build_nan prec emax nan
  | BinarySingleNaN.B754_zero s => B754_zero s
  | BinarySingleNaN.B754_infinity s => B754_infinity s
  | BinarySingleNaN.B754_finite s m e H => B754_finite s m e H

/-- A single-NaN float that is not a NaN (Rocq: `BSN2B'`, a `Defined` proof; the NaN case is
absurd, `elim Bool.diff_true_false`). -/
def BSN2B' (prec emax : Z) (x : BinarySingleNaN.binary_float prec emax) :
    BinarySingleNaN.is_nan x = false → binary_float prec emax :=
  match x with
  | BinarySingleNaN.B754_zero sx => fun _ => B754_zero sx
  | BinarySingleNaN.B754_infinity sx => fun _ => B754_infinity sx
  | BinarySingleNaN.B754_nan => fun H => nomatch H
  | BinarySingleNaN.B754_finite sx mx ex Bx => fun _ => B754_finite sx mx ex Bx

/-! ## Opposite and absolute value -/

/-- Opposite; `opp_nan` gives the NaN result (Rocq: `Bopp`). -/
def Bopp (prec emax : Z)
    (opp_nan : binary_float prec emax → {x : binary_float prec emax // is_nan prec emax x = true})
    (x : binary_float prec emax) : binary_float prec emax :=
  match x with
  | B754_nan _ _ _ => build_nan prec emax (opp_nan x)
  | B754_infinity sx => B754_infinity (!sx)
  | B754_finite sx mx ex Hx => B754_finite (!sx) mx ex Hx
  | B754_zero sx => B754_zero (!sx)

/-- Absolute value; `abs_nan` gives the NaN result (Rocq: `Babs`). -/
def Babs (prec emax : Z)
    (abs_nan : binary_float prec emax → {x : binary_float prec emax // is_nan prec emax x = true})
    (x : binary_float prec emax) : binary_float prec emax :=
  match x with
  | B754_nan _ _ _ => build_nan prec emax (abs_nan x)
  | B754_infinity _ => B754_infinity false
  | B754_finite _ mx ex Hx => B754_finite false mx ex Hx
  | B754_zero _ => B754_zero false

/-! ## Comparison -/

/-- Comparison; `none` when unordered (Rocq: `Bcompare`). -/
def Bcompare (prec emax : Z) (f1 f2 : binary_float prec emax) : Option comparison :=
  BinarySingleNaN.Bcompare (B2BSN prec emax f1) (B2BSN prec emax f2)

/-! ## Multiplication -/

/-- Multiplication; `mult_nan` gives the NaN result (Rocq: `Bmult`). -/
def Bmult (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax)
    (mult_nan : binary_float prec emax → binary_float prec emax →
      {x : binary_float prec emax // is_nan prec emax x = true})
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  BSN2B prec emax (mult_nan x y)
    (BinarySingleNaN.Bmult m (B2BSN prec emax x) (B2BSN prec emax y))

/-! ## Normalization and rounding -/

/-- Round `m * 2^e`; `szero` is the sign of a zero result (Rocq: `binary_normalize`). -/
def binary_normalize (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (mode : mode) (m e : Z) (szero : Bool) :
    binary_float prec emax :=
  BSN2B' prec emax _
    (BinarySingleNaN.is_nan_binary_normalize prec emax prec_gt_0_ prec_lt_emax_ mode m e szero)

/-! ## Addition and subtraction -/

/-- Addition; `plus_nan` gives the NaN result (Rocq: `Bplus`). -/
def Bplus (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax)
    (plus_nan : binary_float prec emax → binary_float prec emax →
      {x : binary_float prec emax // is_nan prec emax x = true})
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  BSN2B prec emax (plus_nan x y)
    (BinarySingleNaN.Bplus m (B2BSN prec emax x) (B2BSN prec emax y))

/-- Subtraction; `minus_nan` gives the NaN result (Rocq: `Bminus`). -/
def Bminus (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax)
    (minus_nan : binary_float prec emax → binary_float prec emax →
      {x : binary_float prec emax // is_nan prec emax x = true})
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  BSN2B prec emax (minus_nan x y)
    (BinarySingleNaN.Bminus m (B2BSN prec emax x) (B2BSN prec emax y))

/-! ## Fused multiply-add -/

/-- Fused multiply-add `x * y + z`; `fma_nan` gives the NaN result (Rocq: `Bfma`). -/
def Bfma (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax)
    (fma_nan : binary_float prec emax → binary_float prec emax → binary_float prec emax →
      {x : binary_float prec emax // is_nan prec emax x = true})
    (m : mode) (x y z : binary_float prec emax) : binary_float prec emax :=
  BSN2B prec emax (fma_nan x y z)
    (BinarySingleNaN.Bfma m (B2BSN prec emax x) (B2BSN prec emax y) (B2BSN prec emax z))

/-! ## Division and square root -/

/-- Division; `div_nan` gives the NaN result (Rocq: `Bdiv`). -/
def Bdiv (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax)
    (div_nan : binary_float prec emax → binary_float prec emax →
      {x : binary_float prec emax // is_nan prec emax x = true})
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  BSN2B prec emax (div_nan x y)
    (BinarySingleNaN.Bdiv m (B2BSN prec emax x) (B2BSN prec emax y))

/-- Square root; `sqrt_nan` gives the NaN result (Rocq: `Bsqrt`). -/
def Bsqrt (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec) (prec_lt_emax_ : Prec_lt_emax prec emax)
    (sqrt_nan :
      binary_float prec emax → {x : binary_float prec emax // is_nan prec emax x = true})
    (m : mode) (x : binary_float prec emax) : binary_float prec emax :=
  BSN2B prec emax (sqrt_nan x) (BinarySingleNaN.Bsqrt m (B2BSN prec emax x))

end Binary
