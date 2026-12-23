/- SPDX-License-Identifier: LGPL-3.0-or-later
This file is a Lean 4 translation of part of Flocq 4.2, copyright Sylvie Boldo, Guillaume Melquiond
and contributors, distributed under the GNU Lesser General Public License version 3 or later
(LICENSES/LGPL-3.0.txt, with LICENSES/GPL-3.0.txt). The translation, by Mistral AI (2026), is
distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.Floats.SpecFloat
import Flocq.Core.Zaux
import Flocq.Core.Defs
import Flocq.Core.FLX
import Flocq.Calc.Round
import Flocq.Calc.Operations
import Stdlib.ZArith.BinInt

/-!
# IEEE-754 arithmetic with a single NaN (Flocq: `Flocq.IEEE754.BinarySingleNaN`)

The definitions the closure needs, ported literally in the source order, in the namespace
`BinarySingleNaN` of Flocq's file module, with the logical definitions that their types need
(`Prec_lt_emax`, `is_nan`). Rocq's section `Binary` has the variables `prec emax` and the
contexts `prec_gt_0_ : Prec_gt_0 prec`, `prec_lt_emax_ : Prec_lt_emax prec emax`; each definition
takes those it uses, explicit or implicit as Rocq's `Arguments` make them after the section
(instance-implicit for the implicit contexts, which Rocq resolves by type classes).
`Bool.eqb a b` is `a == b`, `xorb` is `xor`, `negb` is `!`.

`binary_float` keeps Rocq's proof field: `B754_finite s m e` needs `bounded prec emax m e = true`.
The definitions that build one from a computed `spec_float` (`Bmult`, `binary_normalize`, `Bdiv`,
`Bsqrt`) use `SF2B` with a proof of validity, as in Rocq. Flocq takes it from a theorem stated over
the reals (`Bmult_correct_aux`, `binary_round_correct`, ...); here it is the theorem's first
conjunct, `valid_binary ... = true`, proved with integer reasoning (the lemmas `*_valid` below and
in `SpecFloat.Aux`), next to where Flocq states its theorem. These lemmas are not part of the port.
-/

namespace BinarySingleNaN

open SpecFloat Zaux Defs FLX Round Operations
open SpecFloat.Aux

/-- `prec < emax` (Rocq: `Class Prec_lt_emax prec emax := prec_lt_emax : (prec < emax)%Z`, a
definitional class; here a structure with the one field `prec_lt_emax`). -/
class Prec_lt_emax (prec emax : Z) : Prop where
  prec_lt_emax : Z.lt prec emax

/-- `Prec_gt_0` as an inequality on `Int` (not part of the port). -/
theorem prec_gt_0_toInt (prec : Z) [h : Prec_gt_0 prec] : 0 < prec.toInt := by
  have := (Z.lt_iff_toInt _ _).1 h.prec_gt_0; simpa using this

/-- `Prec_lt_emax` as an inequality on `Int` (not part of the port). -/
theorem prec_lt_emax_toInt (prec emax : Z) [h : Prec_lt_emax prec emax] :
    prec.toInt < emax.toInt :=
  (Z.lt_iff_toInt _ _).1 h.prec_lt_emax

/-! ## Binary floats -/

/-- Binary floating-point numbers, one object per datum: a finite one carries the proof that it is
`bounded` (Rocq: `binary_float`). -/
inductive binary_float (prec emax : Z) : Type where
  | B754_zero (s : Bool)
  | B754_infinity (s : Bool)
  | B754_nan
  | B754_finite (s : Bool) (m : positive) (e : Z) :
    bounded prec emax m e = true → binary_float prec emax
  deriving DecidableEq

export binary_float (B754_zero B754_infinity B754_nan B754_finite)

/-- A valid `spec_float` as a `binary_float` (Rocq: `SF2B`). -/
def SF2B {prec emax : Z} (x : spec_float) :
    valid_binary prec emax x = true → binary_float prec emax :=
  match x with
  | S754_finite s m e => B754_finite s m e
  | S754_infinity s => fun _ => B754_infinity s
  | S754_zero s => fun _ => B754_zero s
  | S754_nan => fun _ => B754_nan

/-- A `binary_float` as a `spec_float` (Rocq: `B2SF`). -/
def B2SF {prec emax : Z} (x : binary_float prec emax) : spec_float :=
  match x with
  | B754_finite s m e _ => S754_finite s m e
  | B754_infinity s => S754_infinity s
  | B754_zero s => S754_zero s
  | B754_nan => S754_nan

/-- The sign; `false` for NaN (Rocq: `Bsign`). -/
def Bsign {prec emax : Z} (x : binary_float prec emax) : Bool :=
  match x with
  | B754_nan => false
  | B754_zero s => s
  | B754_infinity s => s
  | B754_finite s _ _ _ => s

/-- Rocq: `is_nan`. Not extracted; the type of `Binary.BSN2B'` mentions it. -/
def is_nan {prec emax : Z} (f : binary_float prec emax) : Bool :=
  match f with
  | B754_nan => true
  | _ => false

/-- Comparison; `none` when unordered (Rocq: `Bcompare`). -/
def Bcompare {prec emax : Z} (f1 f2 : binary_float prec emax) : Option comparison :=
  SFcompare (B2SF f1) (B2SF f2)

/-! ## Rounding modes -/

/-- IEEE-754 rounding modes (Rocq: `mode`). -/
inductive mode : Type where
  | mode_NE
  | mode_ZR
  | mode_DN
  | mode_UP
  | mode_NA
  deriving DecidableEq

export mode (mode_NE mode_ZR mode_DN mode_UP mode_NA)

/-- The mantissa `mx`, rounded in mode `m` given its location `lx` and sign `sx` (Rocq:
`choice_mode`). -/
def choice_mode (m : mode) (sx : Bool) (mx : Z) (lx : location) : Z :=
  match m with
  | mode_NE => cond_incr (round_N (!(Z.even mx)) lx) mx
  | mode_ZR => mx
  | mode_DN => cond_incr (round_sign_DN sx lx) mx
  | mode_UP => cond_incr (round_sign_UP sx lx) mx
  | mode_NA => cond_incr (round_N true lx) mx

/-- Whether an overflow gives an infinity (Rocq: `overflow_to_inf`). -/
def overflow_to_inf (m : mode) (s : Bool) : Bool :=
  match m with
  | mode_NE => true
  | mode_NA => true
  | mode_ZR => false
  | mode_UP => !s
  | mode_DN => s

/-- The result of an overflow: an infinity or the largest float (Rocq: `binary_overflow`). -/
def binary_overflow (prec emax : Z) (m : mode) (s : Bool) : spec_float :=
  if overflow_to_inf m s then S754_infinity s
  else S754_finite s (Z.to_pos (Z.sub (Z.pow (Zpos (xO xH)) prec) (Zpos xH))) (Z.sub emax prec)

/-- The overflow is valid (Rocq: `binary_overflow_correct`; not part of the port). -/
theorem binary_overflow_valid (prec emax : Z) (hP : 0 < prec.toInt)
    (hE : prec.toInt < emax.toInt) (m : mode) (s : Bool) :
    valid_binary prec emax (binary_overflow prec emax m s) = true := by
  unfold binary_overflow
  split
  · rfl
  · simp only [valid_binary, bounded, Bool.and_eq_true]
    have hpow := pow2_toInt prec hP
    have hN2 := Nat.one_lt_two_pow (n := prec.toInt.toNat) (by omega)
    have hd' := isDig_pow_sub_one prec.toInt.toNat (by omega)
    generalize 2 ^ prec.toInt.toNat = N at hpow hN2 hd'
    have hzv : (Z.sub (Z.pow (Zpos (xO xH)) prec) (Zpos xH)).toInt = ((N - 1 : Nat) : Int) := by
      rw [Z.toInt_sub, hpow]; simp only [Z.toInt_Zpos, positive.toNat]; omega
    generalize Z.sub (Z.pow (Zpos (xO xH)) prec) (Zpos xH) = z at hzv
    cases z with
    | Z0 => simp at hzv; omega
    | Zneg p => simp at hzv; have := Pos.toNat_pos p; omega
    | Zpos p =>
      simp only [Z.to_pos]
      simp at hzv
      have hd := digits2_pos_spec p
      have hpn : p.toNat = N - 1 := by omega
      rw [hpn] at hd
      have := isDig_unique hd hd'
      refine ⟨(canonical_mantissa_iff _ _ _ _).2 ?_, ?_⟩
      · simp [Z.toInt_sub]; omega
      · rw [Z.leb_iff_toInt]; omega

/-- A canonical float, or the overflow if its exponent is too large (Rocq: `binary_fit_aux`). -/
def binary_fit_aux (prec emax : Z) (mode : mode) (sx : Bool) (mx : positive) (ex : Z) :
    spec_float :=
  if Z.leb ex (Z.sub emax prec) then S754_finite sx mx ex
  else binary_overflow prec emax mode sx

/-- Round `mx * 2^ex` at location `lx` (Rocq: `binary_round_aux`). -/
def binary_round_aux (prec emax : Z) (mode : mode) (sx : Bool) (mx ex : Z) (lx : location) :
    spec_float :=
  let (mrs', e') := shr_fexp prec emax mx ex lx
  let (mrs'', e'') :=
    shr_fexp prec emax (choice_mode mode sx (shr_m mrs') (loc_of_shr_record mrs')) e' loc_Exact
  match shr_m mrs'' with
  | Z0 => S754_zero sx
  | Zpos m => binary_fit_aux prec emax mode sx m e''
  | _ => S754_nan

/-- `choice_mode` rounds up by at most one (not part of the port). -/
theorem choice_mode_cases (m : mode) (sx : Bool) (mx : Z) (lx : location) :
    choice_mode m sx mx lx = mx ∨ choice_mode m sx mx lx = Z.add mx (Zpos xH) := by
  cases m <;> simp only [choice_mode, Round.cond_incr] <;> (try split) <;> simp

/-- `binary_round_aux` gives a valid float from a mantissa `mx ≥ 0` whose exponent is at most
the canonical one (Rocq: the first conjunct of `binary_round_aux_correct`, whose hypotheses are
over the reals; not part of the port). -/
theorem binary_round_aux_valid (prec emax : Z) (hP : 0 < prec.toInt)
    (hE : prec.toInt < emax.toInt) (mode : mode) (sx : Bool) (mx ex : Z) (lx : location) (M : Nat)
    (hm : mx.toInt = M)
    (hinv : ex.toInt ≤ (fexp prec emax (Z.add (Zdigits2 mx) ex)).toInt) :
    valid_binary prec emax (binary_round_aux prec emax mode sx mx ex lx) = true := by
  obtain ⟨D, hD, hMD⟩ := Zdigits2_spec mx M hm
  obtain ⟨M1, hM1, hz1, hc1⟩ := shr_fexp_post prec emax mx ex lx M D hP hm hD hMD hinv
  unfold binary_round_aux
  generalize shr_fexp prec emax mx ex lx = r1 at hM1 hz1 hc1
  obtain ⟨mrs', e'⟩ := r1
  simp only at hM1 hz1 hc1 ⊢
  generalize hc : choice_mode mode sx (shr_m mrs') (loc_of_shr_record mrs') = m2
  have hm2 : m2.toInt = M1 ∨ m2.toInt = M1 + 1 := by
    rcases choice_mode_cases mode sx (shr_m mrs') (loc_of_shr_record mrs') with h | h <;>
      rw [hc] at h <;> subst h <;> simp [Z.toInt_add, hM1]
  obtain ⟨M2, hM2⟩ : ∃ M2 : Nat, m2.toInt = M2 := by
    rcases hm2 with h | h
    · exact ⟨M1, h⟩
    · exact ⟨M1 + 1, by rw [h]; simp⟩
  obtain ⟨D2, hD2, hMD2⟩ := Zdigits2_spec m2 M2 hM2
  by_cases hM2z : M2 = 0
  · -- the rounded mantissa is zero: so is the shifted one
    obtain ⟨h1, _⟩ := shr_fexp_spec prec emax m2 e' loc_Exact M2 hM2
    generalize shr_fexp prec emax m2 e' loc_Exact = r2 at h1
    obtain ⟨mrs'', e''⟩ := r2
    simp only at h1 ⊢
    subst hM2z
    have : mrs''.shr_m = Z0 := Z.toInt_inj (by rw [h1]; simp)
    rw [this]; rfl
  · have hinv2 : e'.toInt ≤ (fexp prec emax (Z.add (Zdigits2 m2) e')).toInt := by
      rw [fexp_toInt, Z.toInt_add, hD2]
      by_cases hM1z : M1 = 0
      · have : M2 = 1 := by omega
        subst this
        have : D2 = 1 := isDig_unique hMD2 (by right; simp)
        subst this
        have := hz1 hM1z; simpa using this
      · obtain ⟨D1, hD1⟩ : ∃ D1, IsDig M1 D1 := by
          obtain ⟨D1, _, h⟩ := Zdigits2_spec (shr_m mrs') M1 hM1; exact ⟨D1, h⟩
        have h1 := hc1 D1 hD1 (by omega)
        have h2 := isDig_mono hD1 hMD2 (by omega)
        omega
    obtain ⟨M3, hM3, _, hc3⟩ :=
      shr_fexp_post prec emax m2 e' loc_Exact M2 D2 hP hM2 hD2 hMD2 hinv2
    generalize shr_fexp prec emax m2 e' loc_Exact = r2 at hM3 hc3
    obtain ⟨mrs'', e''⟩ := r2
    simp only at hM3 hc3 ⊢
    cases hm3 : mrs''.shr_m with
    | Z0 => rfl
    | Zneg _ => rfl
    | Zpos p =>
      rw [hm3] at hM3; simp at hM3
      have hM3' : M3 = p.toNat := by omega
      subst hM3'
      simp only [binary_fit_aux]
      split
      · rename_i hle
        simp only [valid_binary, bounded, Bool.and_eq_true]
        refine ⟨(canonical_mantissa_iff _ _ _ _).2 ?_, hle⟩
        exact hc3 _ (digits2_pos_spec p) (Pos.toNat_pos p)
      · exact binary_overflow_valid prec emax hP hE mode sx

/-- `shr_fexp` keeps a mantissa nonnegative (not part of the port). -/
theorem shr_fexp_m_nonneg (prec emax m e : Z) (l : location) (M : Nat) (hm : m.toInt = M) :
    ∃ M1 : Nat, (shr_fexp prec emax m e l).1.shr_m.toInt = M1 :=
  ⟨_, (shr_fexp_spec prec emax m e l M hm).1⟩

/-- Not part of the port. -/
theorem binary_fit_aux_not_nan (prec emax : Z) (mode : mode) (sx : Bool) (mx : positive)
    (ex : Z) : binary_fit_aux prec emax mode sx mx ex ≠ S754_nan := by
  unfold binary_fit_aux binary_overflow
  split
  · simp
  · split <;> simp

/-- `binary_round_aux` of a nonnegative mantissa is not a NaN (not part of the port). -/
theorem binary_round_aux_not_nan (prec emax : Z) (mode : mode) (sx : Bool) (mx ex : Z)
    (lx : location) (M : Nat) (hm : mx.toInt = M) :
    binary_round_aux prec emax mode sx mx ex lx ≠ S754_nan := by
  obtain ⟨M1, hM1⟩ := shr_fexp_m_nonneg prec emax mx ex lx M hm
  unfold binary_round_aux
  generalize shr_fexp prec emax mx ex lx = r1 at hM1
  obtain ⟨mrs', e'⟩ := r1
  simp only at hM1 ⊢
  generalize hc : choice_mode mode sx (shr_m mrs') (loc_of_shr_record mrs') = m2
  obtain ⟨M2, hM2⟩ : ∃ M2 : Nat, m2.toInt = M2 := by
    rcases choice_mode_cases mode sx (shr_m mrs') (loc_of_shr_record mrs') with h | h <;>
      rw [hc] at h <;> subst h
    · exact ⟨M1, hM1⟩
    · exact ⟨M1 + 1, by simp [Z.toInt_add, hM1]⟩
  obtain ⟨M3, hM3⟩ := shr_fexp_m_nonneg prec emax m2 e' loc_Exact M2 hM2
  generalize shr_fexp prec emax m2 e' loc_Exact = r2 at hM3
  obtain ⟨mrs'', e''⟩ := r2
  simp only at hM3 ⊢
  cases h3 : mrs''.shr_m with
  | Z0 => simp
  | Zpos p => exact binary_fit_aux_not_nan prec emax mode sx p e''
  | Zneg p => rw [h3] at hM3; simp at hM3; have := Pos.toNat_pos p; omega

/-! ## Multiplication -/

/-- The rounded product is valid (Rocq: the first conjunct of `Bmult_correct_aux`; not part of
the port). -/
theorem Bmult_correct_aux_valid (prec emax : Z) [Prec_gt_0 prec] [Prec_lt_emax prec emax]
    (m : mode) (sx : Bool) (mx : positive) (ex : Z) (Hx : bounded prec emax mx ex = true)
    (sy : Bool) (my : positive) (ey : Z) (Hy : bounded prec emax my ey = true) :
    valid_binary prec emax
      (binary_round_aux prec emax m (xor sx sy) (Zpos (Pos.mul mx my)) (Z.add ex ey) loc_Exact)
      = true := by
  have hP := prec_gt_0_toInt prec
  have hE := prec_lt_emax_toInt prec emax
  apply binary_round_aux_valid prec emax hP hE m _ _ _ _ (Pos.mul mx my).toNat rfl
  rw [(bounded_iff _ _ _ _)] at Hx Hy
  have hdx := digits2_pos_spec mx
  have hdy := digits2_pos_spec my
  have hdxy := digits2_pos_spec (Pos.mul mx my)
  rw [Pos.toNat_mul] at hdxy
  have hm := isDig_mul hdx hdy hdxy (Pos.toNat_pos mx) (Pos.toNat_pos my)
  have := (isDig_pos hdx (Pos.toNat_pos mx)).1
  have := (isDig_pos hdy (Pos.toNat_pos my)).1
  simp only [Zdigits2]
  rw [fexp_toInt]
  simp only [Z.toInt_add, Z.toInt_Zpos]
  omega

/-- Multiplication (Rocq: `Bmult`). -/
def Bmult {prec emax : Z} [prec_gt_0_ : Prec_gt_0 prec] [prec_lt_emax_ : Prec_lt_emax prec emax]
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  match x, y with
  | B754_nan, _ | _, B754_nan => B754_nan
  | B754_infinity sx, B754_infinity sy => B754_infinity (xor sx sy)
  | B754_infinity sx, B754_finite sy _ _ _ => B754_infinity (xor sx sy)
  | B754_finite sx _ _ _, B754_infinity sy => B754_infinity (xor sx sy)
  | B754_infinity _, B754_zero _ => B754_nan
  | B754_zero _, B754_infinity _ => B754_nan
  | B754_finite sx _ _ _, B754_zero sy => B754_zero (xor sx sy)
  | B754_zero sx, B754_finite sy _ _ _ => B754_zero (xor sx sy)
  | B754_zero sx, B754_zero sy => B754_zero (xor sx sy)
  | B754_finite sx mx ex Hx, B754_finite sy my ey Hy =>
    SF2B _ (Bmult_correct_aux_valid prec emax m sx mx ex Hx sy my ey Hy)

/-! ## Normalization and rounding -/

/-- Shift left to the canonical exponent (Rocq: `shl_align_fexp`). -/
def shl_align_fexp (prec emax : Z) (mx : positive) (ex : Z) : positive × Z :=
  shl_align mx ex (fexp prec emax (Z.add (Zpos (digits2_pos mx)) ex))

/-- Round `mx * 2^ex` with sign `sx` (Rocq: `binary_round`). -/
def binary_round (prec emax : Z) (m : mode) (sx : Bool) (mx : positive) (ex : Z) : spec_float :=
  let (mz, ez) := shl_align_fexp prec emax mx ex
  binary_round_aux prec emax m sx (Zpos mz) ez loc_Exact

/-- After `shl_align_fexp`, the exponent is at most the canonical one (Rocq: the second conjunct
of `shl_align_fexp_correct`; not part of the port). -/
theorem shl_align_fexp_le (prec emax : Z) (mx : positive) (ex : Z) :
    (shl_align_fexp prec emax mx ex).2.toInt ≤
      (fexp prec emax (Z.add (Zdigits2 (Zpos (shl_align_fexp prec emax mx ex).1))
        (shl_align_fexp prec emax mx ex).2)).toInt := by
  unfold shl_align_fexp shl_align
  have hdx := digits2_pos_spec mx
  have hF := fexp_toInt prec emax (Z.add (Zpos (digits2_pos mx)) ex)
  generalize fexp prec emax (Z.add (Zpos (digits2_pos mx)) ex) = F at hF
  have hs := Z.toInt_sub F ex
  cases hn : Z.sub F ex with
  | Zneg d =>
    rw [hn] at hs
    simp only [Zdigits2]
    rw [fexp_toInt, Z.toInt_add]
    have hd := digits2_pos_spec (Pos.iter xO mx d)
    rw [iter_xO_toNat] at hd
    have := isDig_unique hd (isDig_mul_pow d.toNat hdx (Pos.toNat_pos mx))
    simp [Z.toInt_add] at hF hs ⊢
    omega
  | Z0 =>
    rw [hn] at hs
    simp only [Zdigits2]
    rw [fexp_toInt, Z.toInt_add]
    simp [Z.toInt_add] at hF hs ⊢
    omega
  | Zpos d =>
    rw [hn] at hs
    simp only [Zdigits2]
    rw [fexp_toInt, Z.toInt_add]
    simp [Z.toInt_add] at hF hs ⊢
    omega

/-- The rounded value is valid (Rocq: the first conjunct of `binary_round_correct`; not part of
the port). -/
theorem binary_round_correct_valid (prec emax : Z) [Prec_gt_0 prec] [Prec_lt_emax prec emax]
    (m : mode) (sx : Bool) (mx : positive) (ex : Z) :
    valid_binary prec emax (binary_round prec emax m sx mx ex) = true := by
  have hP := prec_gt_0_toInt prec
  have hE := prec_lt_emax_toInt prec emax
  unfold binary_round
  have h := shl_align_fexp_le prec emax mx ex
  generalize shl_align_fexp prec emax mx ex = r at h
  obtain ⟨mz, ez⟩ := r
  exact binary_round_aux_valid prec emax hP hE m sx (Zpos mz) ez loc_Exact mz.toNat rfl h

/-- Rocq: `is_nan_binary_round` (not part of the port). -/
theorem binary_round_not_nan (prec emax : Z) (m : mode) (sx : Bool) (mx : positive) (ex : Z) :
    binary_round prec emax m sx mx ex ≠ S754_nan := by
  unfold binary_round
  generalize shl_align_fexp prec emax mx ex = r
  obtain ⟨mz, ez⟩ := r
  exact binary_round_aux_not_nan prec emax m sx (Zpos mz) ez loc_Exact mz.toNat rfl

/-- Round `m * 2^e`; `szero` is the sign of a zero result (Rocq: `binary_normalize`). -/
def binary_normalize (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (mode : mode) (m e : Z) (szero : Bool) :
    binary_float prec emax :=
  match m with
  | Z0 => B754_zero szero
  | Zpos m => SF2B _ (binary_round_correct_valid prec emax mode false m e)
  | Zneg m => SF2B _ (binary_round_correct_valid prec emax mode true m e)

/-- `SF2B` of a `spec_float` that is not a NaN is not a NaN (not part of the port). -/
theorem is_nan_SF2B_ne {prec emax : Z} (x : spec_float) (H : valid_binary prec emax x = true)
    (hx : x ≠ S754_nan) : is_nan (SF2B x H) = false := by
  cases x with
  | S754_nan => exact absurd rfl hx
  | _ => rfl

/-- Rocq: `is_nan_binary_normalize` (proved over the reals in Flocq; here from
`binary_round_not_nan`). Not part of the port; `Binary.binary_normalize` needs it. -/
theorem is_nan_binary_normalize (prec emax : Z) (prec_gt_0_ : Prec_gt_0 prec)
    (prec_lt_emax_ : Prec_lt_emax prec emax) (mode : mode) (m e : Z) (szero : Bool) :
    is_nan (binary_normalize prec emax prec_gt_0_ prec_lt_emax_ mode m e szero) = false := by
  cases m with
  | Z0 => rfl
  | Zpos m => exact is_nan_SF2B_ne _ _ (binary_round_not_nan prec emax mode false m e)
  | Zneg m => exact is_nan_SF2B_ne _ _ (binary_round_not_nan prec emax mode true m e)

/-! ## Addition -/

/-- The sum of the signed mantissas aligned to the exponent `ez` (Rocq: `Fplus_naive`). -/
def Fplus_naive (sx : Bool) (mx : positive) (ex : Z) (sy : Bool) (my : positive) (ey ez : Z) :
    Z :=
  Z.add (cond_Zopp sx (Zpos (Prod.fst (shl_align mx ex ez))))
    (cond_Zopp sy (Zpos (Prod.fst (shl_align my ey ez))))

/-- Addition (Rocq: `Bplus`). -/
def Bplus {prec emax : Z} [prec_gt_0_ : Prec_gt_0 prec] [prec_lt_emax_ : Prec_lt_emax prec emax]
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  match x, y with
  | B754_nan, _ | _, B754_nan => B754_nan
  | B754_infinity sx, B754_infinity sy => if sx == sy then x else B754_nan
  | B754_infinity _, _ => x
  | _, B754_infinity _ => y
  | B754_zero sx, B754_zero sy =>
    if sx == sy then x else
    match m with
    | mode_DN => B754_zero true
    | _ => B754_zero false
  | B754_zero _, _ => y
  | _, B754_zero _ => x
  | B754_finite sx mx ex _, B754_finite sy my ey _ =>
    let ez := Z.min ex ey
    binary_normalize prec emax prec_gt_0_ prec_lt_emax_ m (Fplus_naive sx mx ex sy my ey ez)
      ez (match m with | mode_DN => true | _ => false)

/-! ## Subtraction -/

/-- Subtraction (Rocq: `Bminus`). -/
def Bminus {prec emax : Z} [prec_gt_0_ : Prec_gt_0 prec] [prec_lt_emax_ : Prec_lt_emax prec emax]
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  match x, y with
  | B754_nan, _ | _, B754_nan => B754_nan
  | B754_infinity sx, B754_infinity sy =>
    if sx == !sy then x else B754_nan
  | B754_infinity _, _ => x
  | _, B754_infinity sy => B754_infinity (!sy)
  | B754_zero sx, B754_zero sy =>
    if sx == !sy then x else
    match m with
    | mode_DN => B754_zero true
    | _ => B754_zero false
  | B754_zero _, B754_finite sy my ey Hy => B754_finite (!sy) my ey Hy
  | _, B754_zero _ => x
  | B754_finite sx mx ex _, B754_finite sy my ey _ =>
    let ez := Z.min ex ey
    binary_normalize prec emax prec_gt_0_ prec_lt_emax_ m (Fplus_naive sx mx ex (!sy) my ey ez)
      ez (match m with | mode_DN => true | _ => false)

/-! ## Fused multiply-add -/

/-- The sign of a zero result of `x * y + z` (Rocq: `Bfma_szero`). -/
def Bfma_szero (prec emax : Z) (m : mode) (x y z : binary_float prec emax) : Bool :=
  let s_xy := xor (Bsign x) (Bsign y)
  if s_xy == Bsign z then s_xy
  else match m with | mode_DN => true | _ => false

/-- Fused multiply-add `x * y + z` (Rocq: `Bfma`). Rocq's local name `Z` is `Z'` here, since
`Z` is the type. -/
def Bfma {prec emax : Z} [prec_gt_0_ : Prec_gt_0 prec] [prec_lt_emax_ : Prec_lt_emax prec emax]
    (m : mode) (x y z : binary_float prec emax) : binary_float prec emax :=
  match x, y with
  | B754_nan, _ | _, B754_nan
  | B754_infinity _, B754_zero _
  | B754_zero _, B754_infinity _ =>
      -- Multiplication produces NaN
      B754_nan
  | B754_infinity sx, B754_infinity sy
  | B754_infinity sx, B754_finite sy _ _ _
  | B754_finite sx _ _ _, B754_infinity sy =>
      let s := xor sx sy
      -- Multiplication produces infinity with sign `s`
      match z with
      | B754_nan => B754_nan
      | B754_infinity sz => if s == sz then z else B754_nan
      | _ => B754_infinity s
  | B754_finite _ _ _ _, B754_zero _
  | B754_zero _, B754_finite _ _ _ _
  | B754_zero _, B754_zero _ =>
      -- Multiplication produces zero
      match z with
      | B754_nan => B754_nan
      | B754_zero _ => B754_zero (Bfma_szero prec emax m x y z)
      | _ => z
  | B754_finite sx mx ex _, B754_finite sy my ey _ =>
      -- Multiplication produces a finite, non-zero result
      match z with
      | B754_nan => B754_nan
      | B754_infinity _ => z
      | B754_zero _ =>
         let X : float radix2 := float.Float (cond_Zopp sx (Zpos mx)) ex
         let Y : float radix2 := float.Float (cond_Zopp sy (Zpos my)) ey
         match Fmult X Y with
         | float.Float mr er =>
           binary_normalize prec emax prec_gt_0_ prec_lt_emax_ m mr er
             (Bfma_szero prec emax m x y z)
      | B754_finite sz mz ez _ =>
         let X : float radix2 := float.Float (cond_Zopp sx (Zpos mx)) ex
         let Y : float radix2 := float.Float (cond_Zopp sy (Zpos my)) ey
         let Z' : float radix2 := float.Float (cond_Zopp sz (Zpos mz)) ez
         match Fplus (Fmult X Y) Z' with
         | float.Float mr er =>
           binary_normalize prec emax prec_gt_0_ prec_lt_emax_ m mr er
             (Bfma_szero prec emax m x y z)

/-! ## Division -/

/-- The rounded quotient is valid (Rocq: the first conjunct of `Bdiv_correct_aux`; not part of
the port). -/
theorem Bdiv_correct_aux_valid (prec emax : Z) [Prec_gt_0 prec] [Prec_lt_emax prec emax]
    (m : mode) (sx : Bool) (mx : positive) (ex : Z) (sy : Bool) (my : positive) (ey : Z) :
    valid_binary prec emax
      (match SFdiv_core_binary prec emax (Zpos mx) ex (Zpos my) ey with
       | ((mz, ez), lz) => binary_round_aux prec emax m (xor sx sy) mz ez lz) = true := by
  obtain ⟨Q, hQ, hinv⟩ := SFdiv_core_binary_spec prec emax mx my ex ey
  generalize SFdiv_core_binary prec emax (Zpos mx) ex (Zpos my) ey = r at hQ hinv
  obtain ⟨⟨mz, ez⟩, lz⟩ := r
  exact binary_round_aux_valid prec emax (prec_gt_0_toInt prec) (prec_lt_emax_toInt prec emax)
    m _ mz ez lz Q hQ hinv

/-- Division (Rocq: `Bdiv`). -/
def Bdiv {prec emax : Z} [prec_gt_0_ : Prec_gt_0 prec] [prec_lt_emax_ : Prec_lt_emax prec emax]
    (m : mode) (x y : binary_float prec emax) : binary_float prec emax :=
  match x, y with
  | B754_nan, _ | _, B754_nan => B754_nan
  | B754_infinity _, B754_infinity _ => B754_nan
  | B754_infinity sx, B754_finite sy _ _ _ => B754_infinity (xor sx sy)
  | B754_finite sx _ _ _, B754_infinity sy => B754_zero (xor sx sy)
  | B754_infinity sx, B754_zero sy => B754_infinity (xor sx sy)
  | B754_zero sx, B754_infinity sy => B754_zero (xor sx sy)
  | B754_finite sx _ _ _, B754_zero sy => B754_infinity (xor sx sy)
  | B754_zero sx, B754_finite sy _ _ _ => B754_zero (xor sx sy)
  | B754_zero _, B754_zero _ => B754_nan
  | B754_finite sx mx ex _, B754_finite sy my ey _ =>
    SF2B _ (Bdiv_correct_aux_valid prec emax m sx mx ex sy my ey)

/-! ## Square root -/

/-- The rounded root is valid (Rocq: the first conjunct of `Bsqrt_correct_aux`; not part of
the port). Flocq's hypothesis `Hx` is not needed. -/
theorem Bsqrt_correct_aux_valid (prec emax : Z) [Prec_gt_0 prec] [Prec_lt_emax prec emax]
    (m : mode) (mx : positive) (ex : Z) (_Hx : bounded prec emax mx ex = true) :
    valid_binary prec emax
      (match SFsqrt_core_binary prec emax (Zpos mx) ex with
       | ((mz, ez), lz) => binary_round_aux prec emax m false mz ez lz) = true := by
  obtain ⟨Q, hQ, hinv⟩ := SFsqrt_core_binary_spec prec emax mx ex
  generalize SFsqrt_core_binary prec emax (Zpos mx) ex = r at hQ hinv
  obtain ⟨⟨mz, ez⟩, lz⟩ := r
  exact binary_round_aux_valid prec emax (prec_gt_0_toInt prec) (prec_lt_emax_toInt prec emax)
    m _ mz ez lz Q hQ hinv

/-- Square root (Rocq: `Bsqrt`). -/
def Bsqrt {prec emax : Z} [prec_gt_0_ : Prec_gt_0 prec] [prec_lt_emax_ : Prec_lt_emax prec emax]
    (m : mode) (x : binary_float prec emax) : binary_float prec emax :=
  match x with
  | B754_nan => B754_nan
  | B754_infinity false => x
  | B754_infinity true => B754_nan
  | B754_finite true _ _ _ => B754_nan
  | B754_zero _ => x
  | B754_finite _ mx ex Hx =>
    SF2B _ (Bsqrt_correct_aux_valid prec emax m mx ex Hx)

end BinarySingleNaN
