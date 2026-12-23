/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.BinNums.IntDef

/-!
# Specification of floating-point arithmetic (Rocq: `Corelib.Floats.SpecFloat`)

The definitions the closure needs, ported literally in the source order, in the namespace
`SpecFloat` of Rocq's file module (Flocq `Require Import`s it: Lean code `open`s it). Rocq's
section variables `prec emax` are explicit arguments of the definitions that use them, as after
Rocq closes the section; `valid_binary`, not extracted, is ported because the types of Flocq's
`SF2B` and `B754_finite` mention it. Rocq's numerals are written with constructors (`Zpos 2` is
`Zpos (xO xH)`). Rocq's `A * B * C` is `(A * B) * C`: so are the Lean tuples here.

The `deriving DecidableEq` instances serve the tests; they are not part of the port.
The lemmas of the last section are not part of the port either: they prove the validity facts
that Flocq's definitions need (`Flocq/IEEE754/BinarySingleNaN.lean`), with integer reasoning.
-/

universe u

namespace SpecFloat

/-! ## Inductive specification of floating-point numbers -/

/-- Floating-point numbers, as Flocq's `full_float` but with no NaN payload (Rocq:
`spec_float`). -/
inductive spec_float : Type where
  | S754_zero (s : Bool)
  | S754_infinity (s : Bool)
  | S754_nan
  | S754_finite (s : Bool) (m : positive) (e : Z)
  deriving DecidableEq

export spec_float (S754_zero S754_infinity S754_nan S754_finite)

/-! ## Parameterized definitions

`prec` is the number of bits of the mantissa including the implicit one; `emax` is the exponent
of the infinities. For instance, binary64 is defined by `prec = 53` and `emax = 1024`. -/

section FloatOps

variable (prec emax : Z)

/-- The minimal exponent (Rocq: `emin`). -/
def emin : Z := Z.sub (Z.sub (Zpos (xI xH)) emax) prec

/-- The exponent function of the FLT format (Rocq: `fexp`). -/
def fexp (e : Z) : Z := Z.max (Z.sub e prec) (emin prec emax)

/-! ### Zdigits2 -/

/-- The number of binary digits of a positive number (Rocq: `digits2_pos`). -/
def digits2_pos (n : positive) : positive :=
  match n with
  | xH => xH
  | xO p => Pos.succ (digits2_pos p)
  | xI p => Pos.succ (digits2_pos p)

/-- The number of binary digits of an integer, `0` for `0` (Rocq: `Zdigits2`). -/
def Zdigits2 (n : Z) : Z :=
  match n with
  | Z0 => n
  | Zpos p => Zpos (digits2_pos p)
  | Zneg p => Zpos (digits2_pos p)

/-! ### ValidBinary -/

/-- `m * 2^e` has the canonical exponent (Rocq: `canonical_mantissa`). -/
def canonical_mantissa (m : positive) (e : Z) : Bool :=
  Z.eqb (fexp prec emax (Z.add (Zpos (digits2_pos m)) e)) e

/-- `m * 2^e` is canonical and below the overflow threshold (Rocq: `bounded`). -/
def bounded (m : positive) (e : Z) : Bool :=
  canonical_mantissa prec emax m e && Z.leb e (Z.sub emax prec)

/-- A `spec_float` is valid if its finite case is `bounded` (Rocq: `valid_binary`). -/
def valid_binary (x : spec_float) : Bool :=
  match x with
  | S754_finite _ m e => bounded prec emax m e
  | _ => true

/-! ### Iter -/

section Iter

variable {A : Type u} (f : A → A)

/-- `f` iterated `n` times (Rocq: `iter_pos`). -/
def iter_pos (n : positive) (x : A) : A :=
  match n with
  | xI n' => iter_pos n' (iter_pos n' (f x))
  | xO n' => iter_pos n' (iter_pos n' x)
  | xH => f x

end Iter

/-! ### Rounding -/

/-- Where a real number lies relative to the midpoint of two consecutive floats (Rocq:
`location`). -/
inductive location : Type where
  | loc_Exact
  | loc_Inexact : comparison → location
  deriving DecidableEq

export location (loc_Exact loc_Inexact)

/-- A mantissa with its round and sticky bits (Rocq: `shr_record`). -/
structure shr_record : Type where
  Build_shr_record ::
  shr_m : Z
  shr_r : Bool
  shr_s : Bool
  deriving DecidableEq

export shr_record (Build_shr_record shr_m shr_r shr_s)

/-- Shift the mantissa right by one bit, updating the round and sticky bits (Rocq: `shr_1`). -/
def shr_1 (mrs : shr_record) : shr_record :=
  match mrs with
  | Build_shr_record m r s =>
    let s := r || s
    match m with
    | Z0 => Build_shr_record Z0 false s
    | Zpos xH => Build_shr_record Z0 true s
    | Zpos (xO p) => Build_shr_record (Zpos p) false s
    | Zpos (xI p) => Build_shr_record (Zpos p) true s
    | Zneg xH => Build_shr_record Z0 true s
    | Zneg (xO p) => Build_shr_record (Zneg p) false s
    | Zneg (xI p) => Build_shr_record (Zneg p) true s

/-- The location that the round and sticky bits encode (Rocq: `loc_of_shr_record`). -/
def loc_of_shr_record (mrs : shr_record) : location :=
  match mrs with
  | Build_shr_record _ false false => loc_Exact
  | Build_shr_record _ false true => loc_Inexact .Lt
  | Build_shr_record _ true false => loc_Inexact .Eq
  | Build_shr_record _ true true => loc_Inexact .Gt

/-- The round and sticky bits that encode a location (Rocq: `shr_record_of_loc`). -/
def shr_record_of_loc (m : Z) (l : location) : shr_record :=
  match l with
  | loc_Exact => Build_shr_record m false false
  | loc_Inexact .Lt => Build_shr_record m false true
  | loc_Inexact .Eq => Build_shr_record m true false
  | loc_Inexact .Gt => Build_shr_record m true true

/-- Shift right by `n` bits if `n` is positive, adding `n` to the exponent (Rocq: `shr`). -/
def shr (mrs : shr_record) (e n : Z) : shr_record × Z :=
  match n with
  | Zpos p => (iter_pos shr_1 p mrs, Z.add e n)
  | _ => (mrs, e)

/-- Shift right to the canonical exponent (Rocq: `shr_fexp`). -/
def shr_fexp (m e : Z) (l : location) : shr_record × Z :=
  shr (shr_record_of_loc m l) e (Z.sub (fexp prec emax (Z.add (Zdigits2 m) e)) e)

/-- Shift left to the exponent `ex'` if it is smaller than `ex` (Rocq: `shl_align`). -/
def shl_align (mx : positive) (ex ex' : Z) : positive × Z :=
  match Z.sub ex' ex with
  | Zneg d => (Pos.iter xO mx d, ex')
  | _ => (mx, ex)

/-! ## Define operations -/

/-- Comparison; `none` when unordered (Rocq: `SFcompare`). -/
def SFcompare (f1 f2 : spec_float) : Option comparison :=
  match f1, f2 with
  | S754_nan, _ | _, S754_nan => none
  | S754_infinity s1, S754_infinity s2 =>
    some (match s1, s2 with
      | true, true => .Eq
      | false, false => .Eq
      | true, false => .Lt
      | false, true => .Gt)
  | S754_infinity s, _ => some (if s then .Lt else .Gt)
  | _, S754_infinity s => some (if s then .Gt else .Lt)
  | S754_finite s _ _, S754_zero _ => some (if s then .Lt else .Gt)
  | S754_zero _, S754_finite s _ _ => some (if s then .Gt else .Lt)
  | S754_zero _, S754_zero _ => some .Eq
  | S754_finite s1 m1 e1, S754_finite s2 m2 e2 =>
    some (match s1, s2 with
      | true, false => .Lt
      | false, true => .Gt
      | false, false =>
        match Z.compare e1 e2 with
        | .Lt => .Lt
        | .Gt => .Gt
        | .Eq => Pos.compare_cont .Eq m1 m2
      | true, true =>
        match Z.compare e1 e2 with
        | .Lt => .Gt
        | .Gt => .Lt
        | .Eq => CompOpp (Pos.compare_cont .Eq m1 m2))

/-- `-m` if `b`, else `m` (Rocq: `cond_Zopp`). -/
def cond_Zopp (b : Bool) (m : Z) : Z := if b then Z.opp m else m

/-- The location of `k` steps out of an even number `nb_steps` (Rocq: `new_location_even`). -/
def new_location_even (nb_steps k : Z) : location :=
  if Z.eqb k Z0 then loc_Exact
  else loc_Inexact (Z.compare (Z.mul (Zpos (xO xH)) k) nb_steps)

/-- The location of `k` steps out of an odd number `nb_steps` (Rocq: `new_location_odd`). -/
def new_location_odd (nb_steps k : Z) : location :=
  if Z.eqb k Z0 then loc_Exact
  else
    loc_Inexact
    (match Z.compare (Z.add (Z.mul (Zpos (xO xH)) k) (Zpos xH)) nb_steps with
      | .Lt => .Lt
      | .Eq => .Lt
      | .Gt => .Gt)

/-- The location of `k` steps out of `nb_steps` (Rocq: `new_location`). -/
def new_location (nb_steps : Z) : Z → location :=
  if Z.even nb_steps then new_location_even nb_steps else new_location_odd nb_steps

/-- The quotient of `m1 * 2^e1` by `m2 * 2^e2`, with its exponent and location (Rocq:
`SFdiv_core_binary`). -/
def SFdiv_core_binary (m1 e1 m2 e2 : Z) : (Z × Z) × location :=
  let d1 := Zdigits2 m1
  let d2 := Zdigits2 m2
  let e' := Z.min (fexp prec emax (Z.sub (Z.add d1 e1) (Z.add d2 e2))) (Z.sub e1 e2)
  let s := Z.sub (Z.sub e1 e2) e'
  let m' :=
    match s with
    | Zpos _ => Z.shiftl m1 s
    | Z0 => m1
    | Zneg _ => Z0
  let (q, r) := Z.div_eucl m' m2
  ((q, e'), new_location m2 r)

/-- The square root of `m * 2^e`, with its exponent and location (Rocq:
`SFsqrt_core_binary`). -/
def SFsqrt_core_binary (m e : Z) : (Z × Z) × location :=
  let d := Zdigits2 m
  let e' := Z.min (fexp prec emax (Z.div2 (Z.add (Z.add d e) (Zpos xH)))) (Z.div2 e)
  let s := Z.sub e (Z.mul (Zpos (xO xH)) e')
  let m' :=
    match s with
    | Zpos _ => Z.shiftl m s
    | Z0 => m
    | Zneg _ => Z0
  let (q, r) := Z.sqrtrem m'
  let l :=
    if Z.eqb r Z0 then loc_Exact
    else loc_Inexact (if Z.leb r q then .Lt else .Gt)
  ((q, e'), l)

end FloatOps

/-! ## Lemmas (not part of the port)

Integer facts about the definitions above, for the proofs of validity that Flocq's definitions
build `binary_float`s with (`Flocq/IEEE754/BinarySingleNaN.lean`): Flocq proves them over the
reals, these with integers. The statements go through the bridges `Z.toInt` and
`positive.toNat`; `IsDig M D` says that `M` has `D` binary digits. -/

namespace Aux

/-- `M` has `D` binary digits. -/
def IsDig (M D : Nat) : Prop := (M = 0 ∧ D = 0) ∨ (1 ≤ D ∧ 2 ^ (D - 1) ≤ M ∧ M < 2 ^ D)

theorem pow_succ' (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem isDig_zero : IsDig 0 0 := .inl ⟨rfl, rfl⟩

theorem isDig_pos {M D : Nat} (h : IsDig M D) (hM : 0 < M) :
    1 ≤ D ∧ 2 ^ (D - 1) ≤ M ∧ M < 2 ^ D := by
  rcases h with ⟨h1, _⟩ | h
  · omega
  · exact h

theorem isDig_eq_zero {M D : Nat} (h : IsDig M D) : M = 0 ↔ D = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · omega
  · constructor
    · intro hM; subst hM; have := Nat.two_pow_pos (D - 1); omega
    · intro hD; omega

theorem isDig_upper {M D k : Nat} (h : IsDig M D) (hk : M < 2 ^ k) : D ≤ k := by
  rcases h with ⟨_, h2⟩ | ⟨h1, h2, h3⟩
  · omega
  · apply Nat.not_lt.mp
    intro hlt
    have : 2 ^ k ≤ 2 ^ (D - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem isDig_lower {M D k : Nat} (h : IsDig M D) (hk1 : 1 ≤ k) (hk : 2 ^ (k - 1) ≤ M) :
    k ≤ D := by
  rcases h with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
  · subst h1; have := Nat.two_pow_pos (k - 1); omega
  · apply Nat.not_lt.mp
    intro hlt
    have : 2 ^ D ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem isDig_unique {M D D' : Nat} (h : IsDig M D) (h' : IsDig M D') : D = D' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · subst h1; exact (h2.trans ((isDig_eq_zero h').1 rfl).symm)
  · have a := isDig_upper h' h3
    have b := isDig_lower h' h1 h2
    omega

theorem isDig_mono {M D M' D' : Nat} (h : IsDig M D) (h' : IsDig M' D') (hle : M ≤ M') :
    D ≤ D' := by
  rcases h with ⟨_, h2⟩ | ⟨h1, h2, _⟩
  · omega
  · exact isDig_lower h' h1 (Nat.le_trans h2 hle)

theorem isDig_div {M D : Nat} (n : Nat) (h : IsDig M D) : IsDig (M / 2 ^ n) (D - n) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · subst h1; subst h2; simp [IsDig]
  · by_cases hn : D ≤ n
    · left
      constructor
      · apply Nat.div_eq_of_lt
        exact Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) hn)
      · omega
    · right
      refine ⟨by omega, ?_, ?_⟩
      · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos n), ← Nat.pow_add]
        have : D - n - 1 + n = D - 1 := by omega
        rw [this]; exact h2
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← Nat.pow_add]
        have : D - n + n = D := by omega
        rw [this]; exact h3

theorem isDig_mul_pow {M D : Nat} (n : Nat) (h : IsDig M D) (hM : 0 < M) :
    IsDig (M * 2 ^ n) (D + n) := by
  obtain ⟨h1, h2, h3⟩ := isDig_pos h hM
  right
  refine ⟨by omega, ?_, ?_⟩
  · have : D + n - 1 = (D - 1) + n := by omega
    rw [this, Nat.pow_add]
    exact Nat.mul_le_mul_right _ h2
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right h3 (Nat.two_pow_pos n)

theorem isDig_mul {a da b db d : Nat} (ha : IsDig a da) (hb : IsDig b db) (hab : IsDig (a * b) d)
    (ha0 : 0 < a) (hb0 : 0 < b) : da + db - 1 ≤ d := by
  obtain ⟨a1, a2, _⟩ := isDig_pos ha ha0
  obtain ⟨b1, b2, _⟩ := isDig_pos hb hb0
  apply isDig_lower hab (by omega)
  have : da + db - 1 - 1 = (da - 1) + (db - 1) := by omega
  rw [this, Nat.pow_add]
  exact Nat.mul_le_mul a2 b2

theorem isDig_xO {M D : Nat} (h : IsDig M D) (hM : 0 < M) : IsDig (2 * M) (D + 1) := by
  have := isDig_mul_pow 1 h hM
  simpa [Nat.mul_comm] using this

theorem isDig_xI {M D : Nat} (h : IsDig M D) (hM : 0 < M) : IsDig (2 * M + 1) (D + 1) := by
  obtain ⟨h1, h2, h3⟩ := isDig_pos h hM
  right
  refine ⟨by omega, ?_, ?_⟩
  · have e : D + 1 - 1 = (D - 1) + 1 := by omega
    rw [e, pow_succ']; omega
  · rw [pow_succ']; omega

theorem isDig_pow_sub_one (P : Nat) (hP : 1 ≤ P) : IsDig (2 ^ P - 1) P := by
  right
  have h1 : 2 ^ P = 2 * 2 ^ (P - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have := Nat.two_pow_pos (P - 1)
  omega

/-- `digits2_pos p` is the number of binary digits of `p`. -/
theorem digits2_pos_spec (p : positive) : IsDig p.toNat (digits2_pos p).toNat := by
  induction p with
  | xH => right; simp [digits2_pos]
  | xO p ih =>
    simp only [digits2_pos, Pos.toNat_succ, positive.toNat]
    exact isDig_xO ih (Pos.toNat_pos p)
  | xI p ih =>
    simp only [digits2_pos, Pos.toNat_succ, positive.toNat]
    exact isDig_xI ih (Pos.toNat_pos p)

theorem toInt_max (a b : Z) : (Z.max a b).toInt = max a.toInt b.toInt := by
  unfold Z.max
  cases h : Z.compare a b
  · have := (Z.compare_eq_iff_toInt a b).1 h; simp; omega
  · have := (Z.compare_lt_iff_toInt a b).1 h; simp; omega
  · have := (Z.compare_gt_iff_toInt a b).1 h; simp; omega

theorem toInt_min (a b : Z) : (Z.min a b).toInt = min a.toInt b.toInt := by
  unfold Z.min
  cases h : Z.compare a b
  · have := (Z.compare_eq_iff_toInt a b).1 h; simp; omega
  · have := (Z.compare_lt_iff_toInt a b).1 h; simp; omega
  · have := (Z.compare_gt_iff_toInt a b).1 h; simp; omega

theorem toInt_div2 (z : Z) : (Z.div2 z).toInt = z.toInt / 2 := by
  cases z with
  | Z0 => rfl
  | Zpos p => cases p <;> simp [Z.div2, Pos.div2] <;> omega
  | Zneg p => cases p <;> simp [Z.div2, Pos.div2_up, Pos.toNat_succ] <;> omega

theorem iter_mul2_toInt (p : positive) : ∀ b : Z,
    (Pos.iter (Z.mul (Zpos (xO xH))) b p).toInt = ((2 ^ p.toNat : Nat) : Int) * b.toInt := by
  induction p with
  | xH => intro b; simp [Pos.iter, Z.toInt_mul]
  | xO p ih =>
    intro b; simp only [Pos.iter]; rw [ih, ih]
    simp only [positive.toNat]
    rw [show 2 * p.toNat = p.toNat + p.toNat by omega, Nat.pow_add]; push_cast; grind
  | xI p ih =>
    intro b; simp only [Pos.iter]; rw [Z.toInt_mul, ih, ih]
    simp only [positive.toNat]
    rw [show 2 * p.toNat + 1 = (p.toNat + p.toNat) + 1 by omega, Nat.pow_succ, Nat.pow_add]
    push_cast; simp; grind

theorem iter_xO_toNat (p : positive) : ∀ x : positive,
    (Pos.iter xO x p).toNat = x.toNat * 2 ^ p.toNat := by
  induction p with
  | xH => intro x; simp [Pos.iter, positive.toNat]; omega
  | xO p ih =>
    intro x; simp only [Pos.iter]; rw [ih, ih]
    simp only [positive.toNat]
    rw [show 2 * p.toNat = p.toNat + p.toNat by omega, Nat.pow_add, Nat.mul_assoc]
  | xI p ih =>
    intro x; simp only [Pos.iter]; simp only [positive.toNat]; rw [ih, ih]
    rw [show 2 * p.toNat + 1 = (p.toNat + p.toNat) + 1 by omega, Nat.pow_succ, Nat.pow_add]
    grind

theorem pow2_toInt (prec : Z) (hP : 0 < prec.toInt) :
    (Z.pow (Zpos (xO xH)) prec).toInt = ((2 ^ prec.toInt.toNat : Nat) : Int) := by
  cases prec with
  | Z0 => simp at hP
  | Zneg p => simp at hP; omega
  | Zpos p =>
    simp only [Z.pow, Z.pow_pos]
    rw [iter_mul2_toInt]; simp

theorem pow2_toInt' (z : Z) (hz : 0 ≤ z.toInt) :
    (Z.pow (Zpos (xO xH)) z).toInt = ((2 ^ z.toInt.toNat : Nat) : Int) := by
  cases z with
  | Z0 => rfl
  | Zneg p => simp at hz; have := Pos.toNat_pos p; omega
  | Zpos p => exact pow2_toInt (Zpos p) (by simp; exact Pos.toNat_pos p)

/-- `Z.pos_div_eucl a b` is the Euclidean division of `a` by `b > 0`. -/
theorem pos_div_eucl_spec (a : positive) (b : Z) (hb : 0 < b.toInt) :
    (a.toNat : Int) = (Z.pos_div_eucl a b).1.toInt * b.toInt + (Z.pos_div_eucl a b).2.toInt ∧
    0 ≤ (Z.pos_div_eucl a b).2.toInt ∧ (Z.pos_div_eucl a b).2.toInt < b.toInt := by
  induction a with
  | xH =>
    simp only [Z.pos_div_eucl]
    split
    · rename_i h; rw [Z.leb_iff_toInt] at h; simp at h ⊢; omega
    · rename_i h; rw [Z.leb_iff_toInt] at h; simp at h ⊢; omega
  | xO a ih =>
    simp only [Z.pos_div_eucl]
    generalize Z.pos_div_eucl a b = qr at ih
    obtain ⟨q, r⟩ := qr
    simp only at ih ⊢
    obtain ⟨h1, h2, h3⟩ := ih
    split
    · rename_i h; rw [Z.ltb_iff_toInt] at h
      simp [Z.toInt_mul] at h ⊢
      refine ⟨?_, by omega, by omega⟩
      rw [h1]; grind
    · rename_i h; rw [Z.ltb_iff_toInt] at h
      simp [Z.toInt_mul, Z.toInt_add, Z.toInt_sub] at h ⊢
      refine ⟨?_, by omega, by omega⟩
      rw [h1]; grind
  | xI a ih =>
    simp only [Z.pos_div_eucl]
    generalize Z.pos_div_eucl a b = qr at ih
    obtain ⟨q, r⟩ := qr
    simp only at ih ⊢
    obtain ⟨h1, h2, h3⟩ := ih
    split
    · rename_i h; rw [Z.ltb_iff_toInt] at h
      simp [Z.toInt_mul, Z.toInt_add] at h ⊢
      refine ⟨?_, by omega, by omega⟩
      rw [h1]; grind
    · rename_i h; rw [Z.ltb_iff_toInt] at h
      simp [Z.toInt_mul, Z.toInt_add, Z.toInt_sub] at h ⊢
      refine ⟨?_, by omega, by omega⟩
      rw [h1]; grind

/-- `Z.modulo x b` is in `[0, b)` for `b > 0`. -/
theorem modulo_spec (x b : Z) (hb : 0 < b.toInt) :
    0 ≤ (Z.modulo x b).toInt ∧ (Z.modulo x b).toInt < b.toInt := by
  obtain ⟨bp, rfl⟩ : ∃ bp, b = Zpos bp := by
    cases b with
    | Zpos p => exact ⟨p, rfl⟩
    | Z0 => simp at hb
    | Zneg p => simp at hb; omega
  have hbp := Pos.toNat_pos bp
  unfold Z.modulo Z.div_eucl
  cases x with
  | Z0 => simp; omega
  | Zpos a =>
    obtain ⟨_, h2, h3⟩ := pos_div_eucl_spec a (Zpos bp) hb
    exact ⟨h2, h3⟩
  | Zneg a =>
    obtain ⟨_, h2, h3⟩ := pos_div_eucl_spec a (Zpos bp) hb
    simp only
    generalize Z.pos_div_eucl a (Zpos bp) = qr at h2 h3 ⊢
    obtain ⟨q, r⟩ := qr
    simp only at h2 h3 ⊢
    cases r with
    | Z0 => simp only [Z.toInt_Z0, Z.toInt_Zpos]; omega
    | Zpos r =>
      simp only [Z.toInt_sub, Z.toInt_Zpos] at h2 h3 ⊢
      have := Pos.toNat_pos r
      omega
    | Zneg r => simp at h2; have := Pos.toNat_pos r; omega

/-- The meaning of `Pos.sub_mask x y`: `x - y` as a mask. -/
def maskSpec (x y : Nat) : Pos.mask → Prop
  | .IsNul => x = y
  | .IsPos z => x = y + z.toNat
  | .IsNeg => x < y

/-- `Pos.sub_mask x y` is `x - y`, and `Pos.sub_mask_carry x y` is `x - y - 1`, as masks. -/
theorem sub_mask_spec (x : positive) : ∀ y : positive,
    maskSpec x.toNat y.toNat (Pos.sub_mask x y) ∧
    maskSpec x.toNat (y.toNat + 1) (Pos.sub_mask_carry x y) := by
  induction x with
  | xH =>
    intro y
    cases y <;> simp [Pos.sub_mask, Pos.sub_mask_carry, maskSpec] <;>
      (have := Pos.toNat_pos ‹positive›; omega)
  | xO p ih =>
    intro y
    cases y with
    | xH =>
      have := Pos.toNat_pos p
      simp [Pos.sub_mask, Pos.sub_mask_carry, maskSpec, Pos.toNat_pred_double]
      cases p <;> simp [Pos.double_pred_mask, Pos.toNat_pred_double] <;>
        (try have := Pos.toNat_pos ‹positive›) <;> omega
    | xO q =>
      obtain ⟨h1, h2⟩ := ih q
      simp only [Pos.sub_mask, Pos.sub_mask_carry]
      revert h1 h2
      cases Pos.sub_mask p q <;> cases Pos.sub_mask_carry p q <;>
        simp [maskSpec, Pos.double_mask, Pos.succ_double_mask] <;> omega
    | xI q =>
      obtain ⟨h1, h2⟩ := ih q
      simp only [Pos.sub_mask, Pos.sub_mask_carry]
      revert h1 h2
      cases Pos.sub_mask p q <;> cases Pos.sub_mask_carry p q <;>
        simp [maskSpec, Pos.double_mask, Pos.succ_double_mask] <;> omega
  | xI p ih =>
    intro y
    cases y with
    | xH =>
      have := Pos.toNat_pos p
      simp [Pos.sub_mask, Pos.sub_mask_carry, maskSpec, Pos.toNat_pred_double] <;> omega
    | xO q =>
      obtain ⟨h1, h2⟩ := ih q
      simp only [Pos.sub_mask, Pos.sub_mask_carry]
      revert h1 h2
      cases Pos.sub_mask p q <;> cases Pos.sub_mask_carry p q <;>
        simp [maskSpec, Pos.double_mask, Pos.succ_double_mask] <;> omega
    | xI q =>
      obtain ⟨h1, h2⟩ := ih q
      simp only [Pos.sub_mask, Pos.sub_mask_carry]
      revert h1 h2
      cases Pos.sub_mask p q <;> cases Pos.sub_mask_carry p q <;>
        simp [maskSpec, Pos.double_mask, Pos.succ_double_mask] <;> omega

/-- The meaning of `Pos.sqrtrem p = (s, m)`: `p = s * s + m` with `m ≤ 2 * s`. -/
def sqrtSpec (n : Nat) : positive × Pos.mask → Prop
  | (s, .IsNul) => n = s.toNat * s.toNat
  | (s, .IsPos r) => n = s.toNat * s.toNat + r.toNat ∧ r.toNat ≤ 2 * s.toNat
  | (_, .IsNeg) => False

theorem sqrtrem_step_spec (f g : positive → positive) (b : Nat) (hb : b ≤ 3)
    (hfg : ∀ x, (g (f x)).toNat = 4 * x.toNat + b) (n : Nat) (q : positive × Pos.mask)
    (hq : sqrtSpec n q) : sqrtSpec (4 * n + b) (Pos.sqrtrem_step f g q) := by
  obtain ⟨s, m⟩ := q
  have hs := Pos.toNat_pos s
  cases m with
  | IsNeg => simp [sqrtSpec] at hq
  | IsNul =>
    simp only [sqrtSpec] at hq
    simp only [Pos.sqrtrem_step]
    have hspec := (sub_mask_spec (g (f xH)) (xO (xO xH))).1
    rw [hfg] at hspec
    revert hspec
    cases Pos.sub_mask (g (f xH)) (xO (xO xH)) with
    | IsNul => simp [maskSpec, sqrtSpec]; intro h; subst hq; grind
    | IsPos z => simp [maskSpec, sqrtSpec]; intro h; subst hq; constructor <;> grind
    | IsNeg => simp [maskSpec, sqrtSpec]
  | IsPos r =>
    simp only [sqrtSpec] at hq
    obtain ⟨hq1, hq2⟩ := hq
    simp only [Pos.sqrtrem_step]
    split
    · rename_i hle
      have hle' : (xI (xO s)).toNat ≤ (g (f r)).toNat := by
        unfold Pos.leb at hle
        cases hc : Pos.compare (xI (xO s)) (g (f r)) with
        | Gt => rw [hc] at hle; simp at hle
        | Lt => have := (Pos.compare_lt_iff_toNat _ _).1 hc; omega
        | Eq => have := (Pos.compare_eq_iff_toNat _ _).1 hc; omega
      have hspec := (sub_mask_spec (g (f r)) (xI (xO s))).1
      rw [hfg] at hspec hle'
      simp only [positive.toNat] at hspec hle'
      revert hspec
      cases Pos.sub_mask (g (f r)) (xI (xO s)) with
      | IsNul => simp [maskSpec, sqrtSpec]; intro h; subst hq1; grind
      | IsPos z =>
        simp [maskSpec, sqrtSpec]; intro h; subst hq1
        constructor
        · grind
        · omega
      | IsNeg => simp [maskSpec, sqrtSpec]; omega
    · rename_i hle
      have hlt : (g (f r)).toNat < (xI (xO s)).toNat := by
        unfold Pos.leb at hle
        cases hc : Pos.compare (xI (xO s)) (g (f r)) with
        | Gt => have := (Pos.compare_gt_iff_toNat _ _).1 hc; omega
        | Lt => rw [hc] at hle; simp at hle
        | Eq => rw [hc] at hle; simp at hle
      rw [hfg] at hlt
      simp only [positive.toNat] at hlt
      simp only [sqrtSpec, positive.toNat]
      rw [hfg]
      subst hq1
      constructor
      · grind
      · omega

/-- `Pos.sqrtrem p = (s, r)` with `p = s * s + r` and `r ≤ 2 * s`. -/
theorem sqrtrem_spec : (p : positive) → sqrtSpec p.toNat (Pos.sqrtrem p)
  | xH => by simp [Pos.sqrtrem, sqrtSpec]
  | xO xH => by simp [Pos.sqrtrem, sqrtSpec]
  | xI xH => by simp [Pos.sqrtrem, sqrtSpec]
  | xO (xO p) => by
    have := sqrtrem_step_spec xO xO 0 (by omega) (by intro x; simp; omega) p.toNat _
      (sqrtrem_spec p)
    simp only [Pos.sqrtrem, positive.toNat]
    rw [show 2 * (2 * p.toNat) = 4 * p.toNat + 0 by omega]; exact this
  | xI (xO p) => by
    have := sqrtrem_step_spec xO xI 1 (by omega) (by intro x; simp; omega) p.toNat _
      (sqrtrem_spec p)
    simp only [Pos.sqrtrem, positive.toNat]
    rw [show 2 * (2 * p.toNat) + 1 = 4 * p.toNat + 1 by omega]; exact this
  | xO (xI p) => by
    have := sqrtrem_step_spec xI xO 2 (by omega) (by intro x; simp; omega) p.toNat _
      (sqrtrem_spec p)
    simp only [Pos.sqrtrem, positive.toNat]
    rw [show 2 * (2 * p.toNat + 1) = 4 * p.toNat + 2 by omega]; exact this
  | xI (xI p) => by
    have := sqrtrem_step_spec xI xI 3 (by omega) (by intro x; simp; omega) p.toNat _
      (sqrtrem_spec p)
    simp only [Pos.sqrtrem, positive.toNat]
    rw [show 2 * (2 * p.toNat + 1) + 1 = 4 * p.toNat + 3 by omega]; exact this

theorem Z_sqrtrem_pos (a : positive) :
    ∃ s : positive, (Z.sqrtrem (Zpos a)).1 = Zpos s ∧
      a.toNat < (s.toNat + 1) * (s.toNat + 1) := by
  have h := sqrtrem_spec a
  simp only [Z.sqrtrem]
  generalize Pos.sqrtrem a = q at h
  obtain ⟨s, m⟩ := q
  refine ⟨s, ?_, ?_⟩
  · cases m <;> rfl
  · cases m with
    | IsNul => simp [sqrtSpec] at h; rw [h]; grind
    | IsPos r => simp [sqrtSpec] at h; obtain ⟨h1, h2⟩ := h; rw [h1]; grind
    | IsNeg => simp [sqrtSpec] at h

theorem emin_toInt (prec emax : Z) : (emin prec emax).toInt = 3 - emax.toInt - prec.toInt := by
  simp [emin, Z.toInt_sub]

/-- `fexp e = max (e - prec) emin`. -/
theorem fexp_toInt (prec emax e : Z) :
    (fexp prec emax e).toInt = max (e.toInt - prec.toInt) (3 - emax.toInt - prec.toInt) := by
  simp [fexp, toInt_max, Z.toInt_sub, emin_toInt]

/-- `Zdigits2 m` is the number of binary digits of `m ≥ 0`. -/
theorem Zdigits2_spec (m : Z) (M : Nat) (hm : m.toInt = M) :
    ∃ D : Nat, (Zdigits2 m).toInt = D ∧ IsDig M D := by
  cases m with
  | Z0 => simp at hm; refine ⟨0, rfl, ?_⟩; rw [show M = 0 by omega]; exact isDig_zero
  | Zpos p =>
    simp at hm
    refine ⟨(digits2_pos p).toNat, rfl, ?_⟩
    rw [show M = p.toNat by omega]; exact digits2_pos_spec p
  | Zneg p => simp at hm; have := Pos.toNat_pos p; omega

theorem canonical_mantissa_iff (prec emax : Z) (m : positive) (e : Z) :
    canonical_mantissa prec emax m e = true ↔
      max ((digits2_pos m).toNat + e.toInt - prec.toInt) (3 - emax.toInt - prec.toInt) =
        e.toInt := by
  unfold canonical_mantissa
  rw [Z.eqb_iff_toInt, fexp_toInt, Z.toInt_add]; simp

theorem bounded_iff (prec emax : Z) (m : positive) (e : Z) :
    bounded prec emax m e = true ↔
      max ((digits2_pos m).toNat + e.toInt - prec.toInt) (3 - emax.toInt - prec.toInt) = e.toInt ∧
      e.toInt ≤ emax.toInt - prec.toInt := by
  unfold bounded
  rw [Bool.and_eq_true, canonical_mantissa_iff, Z.leb_iff_toInt, Z.toInt_sub]

/-- `shr_1` halves a nonnegative mantissa, rounding down. -/
theorem shr_1_m (mrs : shr_record) (M : Nat) (h : mrs.shr_m.toInt = M) :
    (shr_1 mrs).shr_m.toInt = ↑(M / 2) := by
  obtain ⟨m, r, s⟩ := mrs
  simp only at h
  cases m with
  | Z0 =>
    simp at h
    have : M = 0 := by omega
    subst this; rfl
  | Zpos p =>
    cases p with
    | xI p => simp [shr_1] at h ⊢; omega
    | xO p => simp [shr_1] at h ⊢; omega
    | xH => simp [shr_1] at h ⊢; omega
  | Zneg p => simp at h; have := Pos.toNat_pos p; omega

/-- `iter_pos shr_1 p` divides a nonnegative mantissa by `2^p`, rounding down. -/
theorem iter_pos_shr_1_m (p : positive) :
    ∀ (mrs : shr_record) (M : Nat), mrs.shr_m.toInt = M →
      (iter_pos shr_1 p mrs).shr_m.toInt = ↑(M / 2 ^ p.toNat) := by
  induction p with
  | xH => intro mrs M h; simpa [iter_pos] using shr_1_m mrs M h
  | xO p ih =>
    intro mrs M h
    simp only [iter_pos]
    rw [ih _ (M / 2 ^ p.toNat) (ih mrs M h)]
    have e : M / 2 ^ p.toNat / 2 ^ p.toNat = M / 2 ^ (xO p).toNat := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      simp only [positive.toNat]; congr 2; omega
    rw [e]
  | xI p ih =>
    intro mrs M h
    simp only [iter_pos]
    rw [ih _ (M / 2 / 2 ^ p.toNat) (ih _ (M / 2) (shr_1_m mrs M h))]
    have e : M / 2 / 2 ^ p.toNat / 2 ^ p.toNat = M / 2 ^ (xI p).toNat := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add]
      simp only [positive.toNat]
      congr 1
      rw [show 2 * p.toNat + 1 = (p.toNat + p.toNat) + 1 by omega]
      exact Nat.pow_succ'.symm
    rw [e]

theorem shr_record_of_loc_m (m : Z) (l : location) : (shr_record_of_loc m l).shr_m = m := by
  cases l with
  | loc_Exact => rfl
  | loc_Inexact c => cases c <;> rfl

/-- `shr_fexp` shifts `m ≥ 0` right to the exponent `max e (fexp (Zdigits2 m + e))`. -/
theorem shr_fexp_spec (prec emax m e : Z) (l : location) (M : Nat) (hm : m.toInt = M) :
    (shr_fexp prec emax m e l).1.shr_m.toInt =
      ↑(M / 2 ^ ((fexp prec emax (Z.add (Zdigits2 m) e)).toInt - e.toInt).toNat) ∧
    (shr_fexp prec emax m e l).2.toInt =
      max e.toInt (fexp prec emax (Z.add (Zdigits2 m) e)).toInt := by
  unfold shr_fexp shr
  generalize fexp prec emax (Z.add (Zdigits2 m) e) = F
  have hs : (Z.sub F e).toInt = F.toInt - e.toInt := Z.toInt_sub F e
  cases hn : Z.sub F e with
  | Z0 =>
    rw [hn] at hs; simp at hs
    refine ⟨?_, ?_⟩
    · simp [shr_record_of_loc_m, hm]; rw [show (F.toInt - e.toInt).toNat = 0 by omega]; simp
    · simp; omega
  | Zpos p =>
    rw [hn] at hs; simp at hs
    refine ⟨?_, ?_⟩
    · simp only
      rw [iter_pos_shr_1_m p _ M (by rw [shr_record_of_loc_m]; exact hm)]
      congr 3; omega
    · simp [Z.toInt_add]; omega
  | Zneg p =>
    rw [hn] at hs; simp at hs
    have := Pos.toNat_pos p
    refine ⟨?_, ?_⟩
    · simp [shr_record_of_loc_m, hm]; rw [show (F.toInt - e.toInt).toNat = 0 by omega]; simp
    · simp; omega

theorem shr_fexp_m_nonneg (prec emax m e : Z) (l : location) (M : Nat) (hm : m.toInt = M) :
    ∃ M1 : Nat, (shr_fexp prec emax m e l).1.shr_m.toInt = M1 :=
  ⟨_, (shr_fexp_spec prec emax m e l M hm).1⟩

/-- The rounding loop's invariant after `shr_fexp`, in Int: `fx` is `fexp`. -/
theorem shr_fexp_post (prec emax m e : Z) (l : location) (M D : Nat)
    (hP : 0 < prec.toInt)
    (hm : m.toInt = M) (hD : (Zdigits2 m).toInt = D) (hMD : IsDig M D)
    (hinv : e.toInt ≤ (fexp prec emax (Z.add (Zdigits2 m) e)).toInt) :
    ∃ M1 : Nat, (shr_fexp prec emax m e l).1.shr_m.toInt = M1 ∧
      (M1 = 0 → (shr_fexp prec emax m e l).2.toInt ≤
          max (1 + (shr_fexp prec emax m e l).2.toInt - prec.toInt)
            (3 - emax.toInt - prec.toInt)) ∧
      (∀ D1, IsDig M1 D1 → 0 < M1 →
        max (D1 + (shr_fexp prec emax m e l).2.toInt - prec.toInt)
          (3 - emax.toInt - prec.toInt) = (shr_fexp prec emax m e l).2.toInt) := by
  obtain ⟨h1, h2⟩ := shr_fexp_spec prec emax m e l M hm
  generalize hF : fexp prec emax (Z.add (Zdigits2 m) e) = F at h1 h2 hinv
  have hFv : F.toInt = max (D + e.toInt - prec.toInt) (3 - emax.toInt - prec.toInt) := by
    rw [← hF, fexp_toInt, Z.toInt_add, hD]
  generalize shr_fexp prec emax m e l = r at h1 h2
  refine ⟨M / 2 ^ (F.toInt - e.toInt).toNat, h1, ?_, ?_⟩
  · intro h0
    have hd := isDig_div (F.toInt - e.toInt).toNat hMD
    have hD0 : D - (F.toInt - e.toInt).toNat = 0 := (isDig_eq_zero hd).1 h0
    omega
  · intro D1 hD1 hpos
    have hd := isDig_div (F.toInt - e.toInt).toNat hMD
    have := isDig_unique hD1 hd
    have hne : D - (F.toInt - e.toInt).toNat ≠ 0 := fun h => by
      have := (isDig_eq_zero hd).2 h; omega
    omega

theorem quot_digits_lower {A B q r d1 d2 s : Nat} (hA : A = q * B + r) (hr : r < B)
    (hB : B < 2 ^ d2) (hA2 : 2 ^ (d1 - 1 + s) ≤ A) (hd1 : 1 ≤ d1) (hk : d2 + 1 ≤ d1 + s) :
    2 ^ (d1 + s - d2 - 1) ≤ q := by
  apply Nat.not_lt.mp
  intro hq
  have h2 : (q + 1) * B ≤ 2 ^ (d1 + s - d2 - 1) * B := Nat.mul_le_mul_right _ hq
  have h3 : 2 ^ (d1 + s - d2 - 1) * B < 2 ^ (d1 + s - d2 - 1) * 2 ^ d2 :=
    Nat.mul_lt_mul_of_pos_left hB (Nat.two_pow_pos _)
  have h4 : 2 ^ (d1 + s - d2 - 1) * 2 ^ d2 = 2 ^ (d1 - 1 + s) := by
    rw [← Nat.pow_add, show d1 + s - d2 - 1 + d2 = d1 - 1 + s by omega]
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem div_valid_aux (prec emax : Z) (a mx my : positive) (S : Nat) (ex ey e' : Z)
    (ha : a.toNat = mx.toNat * 2 ^ S)
    (hS : (S : Int) = ex.toInt - ey.toInt - e'.toInt)
    (he' : e'.toInt ≤
      max (((digits2_pos mx).toNat + ex.toInt) - ((digits2_pos my).toNat + ey.toInt) - prec.toInt)
        (3 - emax.toInt - prec.toInt)) :
    ∃ Q : Nat, (Z.pos_div_eucl a (Zpos my)).1.toInt = Q ∧
      e'.toInt ≤ (fexp prec emax (Z.add (Zdigits2 (Z.pos_div_eucl a (Zpos my)).1) e')).toInt := by
  have hmy := Pos.toNat_pos my
  obtain ⟨h1, h2, h3⟩ := pos_div_eucl_spec a (Zpos my) (by simpa using hmy)
  generalize Z.pos_div_eucl a (Zpos my) = qr at h1 h2 h3
  obtain ⟨q, r⟩ := qr
  simp only [Z.toInt_Zpos] at h1 h2 h3 ⊢
  have hq0 : 0 ≤ q.toInt := by
    apply Int.not_lt.mp; intro hq
    have : q.toInt * (my.toNat : Int) ≤ -1 * (my.toNat : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have := Pos.toNat_pos a
    omega
  obtain ⟨Q, hQ⟩ : ∃ Q : Nat, q.toInt = Q := ⟨q.toInt.toNat, by omega⟩
  obtain ⟨R, hR⟩ : ∃ R : Nat, r.toInt = R := ⟨r.toInt.toNat, by omega⟩
  refine ⟨Q, hQ, ?_⟩
  obtain ⟨Dq, hDq, hQD⟩ := Zdigits2_spec q Q hQ
  rw [fexp_toInt, Z.toInt_add, hDq]
  have hdx := digits2_pos_spec mx
  have hdy := digits2_pos_spec my
  obtain ⟨dx1, dx2, _⟩ := isDig_pos hdx (Pos.toNat_pos mx)
  obtain ⟨_, _, dy3⟩ := isDig_pos hdy hmy
  have hAeq : a.toNat = Q * my.toNat + R := by
    rw [hQ, hR] at h1
    have : ((Q * my.toNat + R : Nat) : Int) = (Q : Int) * (my.toNat : Int) + (R : Int) := by
      push_cast; rfl
    omega
  have hk : (digits2_pos mx).toNat + S - (digits2_pos my).toNat ≤ Dq := by
    by_cases hk : (digits2_pos my).toNat + 1 ≤ (digits2_pos mx).toNat + S
    · have hA2 : 2 ^ ((digits2_pos mx).toNat - 1 + S) ≤ a.toNat := by
        rw [ha, Nat.pow_add]; exact Nat.mul_le_mul_right _ dx2
      have := quot_digits_lower hAeq (by omega) dy3 hA2 dx1 hk
      have := isDig_lower hQD (by omega) this
      omega
    · omega
  omega

/-- The quotient of `SFdiv_core_binary` is nonnegative, with an exponent at most its canonical
one. -/
theorem SFdiv_core_binary_spec (prec emax : Z) (mx my : positive) (ex ey : Z) :
    ∃ Q : Nat, (SFdiv_core_binary prec emax (Zpos mx) ex (Zpos my) ey).1.1.toInt = Q ∧
      (SFdiv_core_binary prec emax (Zpos mx) ex (Zpos my) ey).1.2.toInt ≤
        (fexp prec emax
          (Z.add (Zdigits2 (SFdiv_core_binary prec emax (Zpos mx) ex (Zpos my) ey).1.1)
            (SFdiv_core_binary prec emax (Zpos mx) ex (Zpos my) ey).1.2)).toInt := by
  unfold SFdiv_core_binary
  simp only [show Zdigits2 (Zpos mx) = Zpos (digits2_pos mx) from rfl,
    show Zdigits2 (Zpos my) = Zpos (digits2_pos my) from rfl]
  have hF := fexp_toInt prec emax
    (Z.sub (Z.add (Zpos (digits2_pos mx)) ex) (Z.add (Zpos (digits2_pos my)) ey))
  generalize fexp prec emax
    (Z.sub (Z.add (Zpos (digits2_pos mx)) ex) (Z.add (Zpos (digits2_pos my)) ey)) = F at hF
  have he' := toInt_min F (Z.sub ex ey)
  generalize Z.min F (Z.sub ex ey) = e' at he'
  have hs : (Z.sub (Z.sub ex ey) e').toInt = ex.toInt - ey.toInt - e'.toInt := by
    simp only [Z.toInt_sub]
  generalize Z.sub (Z.sub ex ey) e' = s at hs
  simp only [Z.toInt_sub, Z.toInt_add, Z.toInt_Zpos] at hF he'
  cases s with
  | Zneg p => simp at hs; have := Pos.toNat_pos p; omega
  | Z0 =>
    simp at hs
    simp only [Z.div_eucl]
    exact div_valid_aux prec emax mx mx my 0 ex ey e' (by simp) (by simp; omega) (by omega)
  | Zpos p =>
    simp at hs
    simp only
    have hv := iter_mul2_toInt p (Zpos mx)
    simp only [Z.toInt_Zpos] at hv
    have hshift : Z.shiftl (Zpos mx) (Zpos p) = Pos.iter (Z.mul (Zpos (xO xH))) (Zpos mx) p := rfl
    rw [hshift]
    have hpos : (0 : Int) < ((2 ^ p.toNat : Nat) : Int) * (mx.toNat : Int) := by
      have := Nat.mul_pos (Nat.two_pow_pos p.toNat) (Pos.toNat_pos mx)
      exact_mod_cast this
    generalize Pos.iter (Z.mul (Zpos (xO xH))) (Zpos mx) p = m' at hv
    cases m' with
    | Z0 => rw [Z.toInt_Z0] at hv; omega
    | Zneg a => rw [Z.toInt_Zneg] at hv; have := Pos.toNat_pos a; omega
    | Zpos a =>
      rw [Z.toInt_Zpos] at hv
      simp only [Z.div_eucl]
      refine div_valid_aux prec emax a mx my p.toNat ex ey e' ?_ (by omega) (by omega)
      have : a.toNat = 2 ^ p.toNat * mx.toNat := by
        have : ((a.toNat : Nat) : Int) = ((2 ^ p.toNat * mx.toNat : Nat) : Int) := by
          rw [hv, Int.natCast_mul]
        exact_mod_cast this
      rw [this, Nat.mul_comm]

theorem sqrt_digits_lower {A s D Dq : Nat} (hA : A < (s + 1) * (s + 1)) (hAD : IsDig A D)
    (hA0 : 0 < A) (hsD : IsDig s Dq) : (D + 1) / 2 ≤ Dq := by
  obtain ⟨d1, d2, _⟩ := isDig_pos hAD hA0
  apply Nat.not_lt.mp
  intro hlt
  have hs : s + 1 ≤ 2 ^ Dq := by
    rcases hsD with ⟨h1, h2⟩ | ⟨_, _, h3⟩
    · subst h1; subst h2; simp
    · omega
  have h1 : (s + 1) * (s + 1) ≤ 2 ^ Dq * 2 ^ Dq := Nat.mul_le_mul hs hs
  have h2 : 2 ^ Dq * 2 ^ Dq ≤ 2 ^ (D - 1) := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem sqrt_valid_aux (prec emax : Z) (a mx : positive) (S : Nat) (ex e' : Z)
    (ha : a.toNat = mx.toNat * 2 ^ S)
    (hS : (S : Int) = ex.toInt - 2 * e'.toInt)
    (he' : e'.toInt ≤ max (((digits2_pos mx).toNat + ex.toInt + 1) / 2 - prec.toInt)
      (3 - emax.toInt - prec.toInt)) :
    ∃ Q : Nat, (Z.sqrtrem (Zpos a)).1.toInt = Q ∧
      e'.toInt ≤ (fexp prec emax (Z.add (Zdigits2 (Z.sqrtrem (Zpos a)).1) e')).toInt := by
  obtain ⟨s, hs1, hs2⟩ := Z_sqrtrem_pos a
  rw [hs1]
  refine ⟨s.toNat, rfl, ?_⟩
  rw [fexp_toInt, Z.toInt_add]
  simp only [show Zdigits2 (Zpos s) = Zpos (digits2_pos s) from rfl, Z.toInt_Zpos]
  have hdx := digits2_pos_spec mx
  have hda := isDig_mul_pow S hdx (Pos.toNat_pos mx)
  rw [← ha] at hda
  have := sqrt_digits_lower hs2 hda (Pos.toNat_pos a) (digits2_pos_spec s)
  omega

/-- The root of `SFsqrt_core_binary` is nonnegative, with an exponent at most its canonical one. -/
theorem SFsqrt_core_binary_spec (prec emax : Z) (mx : positive) (ex : Z) :
    ∃ Q : Nat, (SFsqrt_core_binary prec emax (Zpos mx) ex).1.1.toInt = Q ∧
      (SFsqrt_core_binary prec emax (Zpos mx) ex).1.2.toInt ≤
        (fexp prec emax (Z.add (Zdigits2 (SFsqrt_core_binary prec emax (Zpos mx) ex).1.1)
          (SFsqrt_core_binary prec emax (Zpos mx) ex).1.2)).toInt := by
  unfold SFsqrt_core_binary
  simp only [show Zdigits2 (Zpos mx) = Zpos (digits2_pos mx) from rfl]
  have hF := fexp_toInt prec emax (Z.div2 (Z.add (Z.add (Zpos (digits2_pos mx)) ex) (Zpos xH)))
  generalize fexp prec emax (Z.div2 (Z.add (Z.add (Zpos (digits2_pos mx)) ex) (Zpos xH))) = F at hF
  have he' := toInt_min F (Z.div2 ex)
  generalize Z.min F (Z.div2 ex) = e' at he'
  have hs : (Z.sub ex (Z.mul (Zpos (xO xH)) e')).toInt = ex.toInt - 2 * e'.toInt := by
    simp only [Z.toInt_sub, Z.toInt_mul]; simp
  generalize Z.sub ex (Z.mul (Zpos (xO xH)) e') = s at hs
  simp only [toInt_div2, Z.toInt_add, Z.toInt_Zpos] at hF he'
  simp only [positive.toNat] at hF
  cases s with
  | Zneg p => simp at hs; have := Pos.toNat_pos p; omega
  | Z0 =>
    simp at hs
    exact sqrt_valid_aux prec emax mx mx 0 ex e' (by simp) (by simp; omega) (by omega)
  | Zpos p =>
    simp at hs
    simp only
    have hv := iter_mul2_toInt p (Zpos mx)
    simp only [Z.toInt_Zpos] at hv
    have hshift : Z.shiftl (Zpos mx) (Zpos p) = Pos.iter (Z.mul (Zpos (xO xH))) (Zpos mx) p := rfl
    rw [hshift]
    have hpos : (0 : Int) < ((2 ^ p.toNat : Nat) : Int) * (mx.toNat : Int) := by
      have := Nat.mul_pos (Nat.two_pow_pos p.toNat) (Pos.toNat_pos mx)
      exact_mod_cast this
    generalize Pos.iter (Z.mul (Zpos (xO xH))) (Zpos mx) p = m' at hv
    cases m' with
    | Z0 => rw [Z.toInt_Z0] at hv; omega
    | Zneg a => rw [Z.toInt_Zneg] at hv; have := Pos.toNat_pos a; omega
    | Zpos a =>
      rw [Z.toInt_Zpos] at hv
      refine sqrt_valid_aux prec emax a mx p.toNat ex e' ?_ (by omega) (by omega)
      have : a.toNat = 2 ^ p.toNat * mx.toNat := by
        have : ((a.toNat : Nat) : Int) = ((2 ^ p.toNat * mx.toNat : Nat) : Int) := by
          rw [hv, Int.natCast_mul]
        exact_mod_cast this
      rw [this, Nat.mul_comm]

end Aux

end SpecFloat
