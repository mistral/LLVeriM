import Equiv.Bridge.Float
import FVM.Libraries.IEEEFloat.Agree

/-!
# The rounding bridge: Flocq at `mode_NE` against Lean core's / FVM's rounding

Vellvm's `double` / `float` arithmetic is Flocq's `Bplus`, `Bminus`, `Bmult`, `Bdiv` at
`mode_NE` (`DynamicValues.lean:944-958`: `b64_plus FT_Rounding` … with `FT_Rounding = mode_NE`,
`Flocq/IEEE754/Bits.lean:262-272`). LLVM2Lean's is `FBinOp.bits` (`LLVM2Lean/IR/Value/Float/Basic.lean:439`),
FVM's `IEEEFloat.add` … at `.rne`, which agrees with Lean core's `UnpackedFloat.add` …
(`FBinOp.bits_core`, FVM's `addU_rne` …). This file relates the two roundings.

Correspondence of the parameters: Flocq's `prec` is `spec.mantissaBits` (53 / 24, the implicit bit
included), `emax` is `2 ^ (spec.exponentBits - 1)` (1024 / 128), so Flocq's `emin = 3 - emax - prec`
is Lean's `spec.minExponent` and `fexp (digits + e)` is `spec.targetExponent (totalExponent m e)`
(`Zdigits2 m = m.log2 + 1`). Flocq's `shr_record` (`shr_m`, round bit, sticky bit) is Lean's
`ExtendedMantissa`, `loc_of_shr_record` is `ExtendedMantissa.accuracy` (`accOf`), and
`choice_mode mode_NE` is `roundToNearestEven`. Flocq decides overflow in `binary_fit_aux`
(`e > emax - prec`), Lean in `pack` (`2 ^ exponentBits ≤ biasedExponent + 1`): the same test, so
the results agree as encodings (`FVM.IEEEFloat.Agree`: the same NaN-ness and the same `pack`), not as
`UnpackedFloat`s (an overflowed Lean result stays `finite`).

Statements, generic over the format, then at `double` and `float`:
* `round_aux_agree`: `binary_round_aux mode_NE` (the core of every operation) against
  `roundWithAccuracy`, on a mantissa whose exponent is at most the canonical one (Flocq's own
  invariant, `binary_round_aux_valid`);
* `normalize_agree`: `binary_normalize mode_NE m e false` against `UnpackedFloat.normalize`;
* `plus_agree`, `minus_agree`, `mult_agree`, `div_agree`: the operations on all operands, the
  NaN-producing function `nan` arbitrary (the NaN *payload* is not a value: `toUnpacked` and
  `UnpackedFloat` forget it);
* `pack_toUnpacked64` / `32`: on non-NaN floats, Lean's `pack` of the value is Flocq's encoding;
* **the per-operation lemmas** `bits64` / `bits32`: LLVM2Lean's `FBinOp.bits` on the encodings of `f`, `g` is
  the encoding of Vellvm's result when that is not a NaN, and LLVM2Lean's NaN result `FP.nanRes`
  when it is; `nan64` / `nan32` say which NaN Vellvm returns then (`binop_nan_pl64`: the first NaN
  operand with its payload and sign, unquieted, else the default NaN `0x7FF8…0`). That NaN set is
  `Equiv/Ops/Float.lean`'s and D-0011's business; this file states only the facts;
* `nan64_mem` / `nan32_mem`: Vellvm's NaN is one of the candidates of LLVM2Lean's NaN result (not
  necessarily its default).

The real entry point is `fbinVal` → `pick fp (fbinCands …)` inside `Inst.exec`'s `fbinCVal`, where
the `nsz` operand candidates and the `nnan`/`ninf` flags (`flagCands`) wrap `FBinOp.bits`, and
contractions (`contr`) may apply: `Equiv/Ops/Float.lean` composes these lemmas through them.

`frem` is not here: Vellvm raises an error on `FRem` (`DynamicValues.lean:950`, `:958`).

Names: `Z`, `positive` are Rocq's; no broad `open`.
-/

namespace Equiv.Ops.FloatRound

open Float.Model (Format)
open Float.Model.UnpackedFloat (Sign Accuracy roundWithAccuracy)
open Float.Model (UnpackedFloat)
open SpecFloat (location spec_float)
open Equiv.Bridge.Float (toUnpacked toBits64 toBits32)

/-! ## Correspondences -/

/-- Flocq's sign bit (`true` = negative) as Lean's `Sign`. -/
def sgn (s : Bool) : Sign := if s then .negative else .positive

/-- Flocq's `location` as Lean's `Accuracy` (`loc_of_shr_record` against
`ExtendedMantissa.accuracy`). -/
def accOf : location → Accuracy
  | .loc_Exact => .exact
  | .loc_Inexact .Lt => .inexact .lt
  | .loc_Inexact .Eq => .inexact .eq
  | .loc_Inexact .Gt => .inexact .gt

/-- The value of a `spec_float` (Flocq's single-NaN floats without proofs), as `toUnpacked`. -/
def sfToUnpacked : spec_float → UnpackedFloat
  | .S754_zero s => .zero (sgn s)
  | .S754_infinity s => .infinity (sgn s)
  | .S754_nan => .notANumber
  | .S754_finite s m e => .finite (sgn s) m.toNat e.toInt (positive.toNat_pos m)

/-- The four operations Vellvm defines on floats (`FRem` is an error). -/
inductive AOp where
  | add | sub | mul | div
  deriving DecidableEq, Repr

namespace AOp

/-- LLVM2Lean's opcode. -/
def l : AOp → LLVM2Lean.IR.FBinOp
  | .add => .fadd | .sub => .fsub | .mul => .fmul | .div => .fdiv

/-- Vellvm's opcode. -/
def v : AOp → Vellvm.Syntax.LLVMAst.fbinop
  | .add => .FAdd | .sub => .FSub | .mul => .FMul | .div => .FDiv

/-- Vellvm's `double` operation (`double_op`, `DynamicValues.lean:944`). -/
def v64 : AOp → Bits.binary64 → Bits.binary64 → Bits.binary64
  | .add => Bits.b64_plus .mode_NE
  | .sub => Bits.b64_minus .mode_NE
  | .mul => Bits.b64_mult .mode_NE
  | .div => Bits.b64_div .mode_NE

/-- Vellvm's `float` operation (`float_op`, `DynamicValues.lean:952`). -/
def v32 : AOp → Bits.binary32 → Bits.binary32 → Bits.binary32
  | .add => Bits.b32_plus .mode_NE
  | .sub => Bits.b32_minus .mode_NE
  | .mul => Bits.b32_mult .mode_NE
  | .div => Bits.b32_div .mode_NE

/-- Lean core's operation on values. -/
def u : AOp → Format → UnpackedFloat → UnpackedFloat → UnpackedFloat
  | .add => UnpackedFloat.add | .sub => UnpackedFloat.sub
  | .mul => UnpackedFloat.mul | .div => UnpackedFloat.div

end AOp

/-! ## Proofs (helpers; the statements follow) -/

namespace Proofs
open SpecFloat (shr_record)
open Float.Model.UnpackedFloat (ExtendedMantissa)

/-! ## Proofs: the rounding loop, step by step -/

section RoundProofs

theorem repeat_succ' {α : Type} (f : α → α) (n : Nat) (a : α) :
    Nat.repeat f (n + 1) a = Nat.repeat f n (f a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg f (ih a)

theorem repeat_add {α : Type} (f : α → α) (m n : Nat) (a : α) :
    Nat.repeat f (m + n) a = Nat.repeat f m (Nat.repeat f n a) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.add_right_comm]; exact congrArg f ih

theorem iter_pos_eq_repeat {α : Type} (f : α → α) (p : positive) :
    ∀ x, SpecFloat.iter_pos f p x = Nat.repeat f p.toNat x := by
  induction p with
  | xH => intro x; rfl
  | xO p ih =>
    intro x; simp only [SpecFloat.iter_pos, Pos.toNat_xO]
    rw [ih, ih, ← repeat_add, Nat.two_mul]
  | xI p ih =>
    intro x; simp only [SpecFloat.iter_pos, Pos.toNat_xI]
    rw [ih, ih, ← repeat_add, ← repeat_succ', Nat.two_mul]

/-- `shr_record` simulates `ExtendedMantissa` (the mantissa as a natural number). -/
def R (r : shr_record) (em : ExtendedMantissa) : Prop :=
  r.shr_m.toInt = em.mantissa ∧ r.shr_r = em.roundBit ∧ r.shr_s = em.stickyBit

theorem shr_1_R {r : shr_record} {em : ExtendedMantissa} (h : R r em) :
    R (SpecFloat.shr_1 r) em.shiftRightOne := by
  obtain ⟨m, rb, sb⟩ := r
  obtain ⟨M, rb', sb'⟩ := em
  obtain ⟨hm, h1, h2⟩ := h
  simp only at hm h1 h2
  subst h1 h2
  cases m with
  | Z0 =>
    simp at hm
    have : M = 0 := by omega
    subst this
    simp [SpecFloat.shr_1, R, ExtendedMantissa.shiftRightOne]
  | Zpos p =>
    cases p with
    | xI p => simp at hm; simp [SpecFloat.shr_1, R, ExtendedMantissa.shiftRightOne]; omega
    | xO p => simp at hm; simp [SpecFloat.shr_1, R, ExtendedMantissa.shiftRightOne]; omega
    | xH => simp at hm; have : M = 1 := by omega
            subst this; simp [SpecFloat.shr_1, R, ExtendedMantissa.shiftRightOne]
  | Zneg p => simp at hm; have := positive.toNat_pos p; omega

theorem repeat_R {r : shr_record} {em : ExtendedMantissa} (h : R r em) (n : Nat) :
    R (Nat.repeat SpecFloat.shr_1 n r) (Nat.repeat ExtendedMantissa.shiftRightOne n em) := by
  induction n with
  | zero => exact h
  | succ n ih => exact shr_1_R ih

theorem repeat_mantissa (em : ExtendedMantissa) (n : Nat) :
    (Nat.repeat ExtendedMantissa.shiftRightOne n em).mantissa = em.mantissa / 2 ^ n := by
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih =>
    show (Nat.repeat ExtendedMantissa.shiftRightOne n em).mantissa / 2 = _
    rw [ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem loc_R {r : shr_record} {em : ExtendedMantissa} (h : R r em) :
    accOf (SpecFloat.loc_of_shr_record r) = em.accuracy := by
  obtain ⟨m, rb, sb⟩ := r
  obtain ⟨M, rb', sb'⟩ := em
  obtain ⟨_, h1, h2⟩ := h
  simp only at h1 h2
  subst h1 h2
  cases rb <;> cases sb <;> rfl

theorem of_loc_R (m : Z) (l : location) (M : Nat) (hm : m.toInt = M) :
    R (SpecFloat.shr_record_of_loc m l) (ExtendedMantissa.ofMantissaAndAccuracy M (accOf l)) := by
  rcases l with _ | c
  · exact ⟨hm, rfl, rfl⟩
  · cases c <;> exact ⟨hm, rfl, rfl⟩

theorem shr_fexp_R (prec emax m e : Z) (l : location) (M : Nat) (hm : m.toInt = M) :
    R (SpecFloat.shr_fexp prec emax m e l).1
      (Nat.repeat ExtendedMantissa.shiftRightOne
        ((SpecFloat.fexp prec emax (Z.add (SpecFloat.Zdigits2 m) e)).toInt - e.toInt).toNat
        (ExtendedMantissa.ofMantissaAndAccuracy M (accOf l))) ∧
    (SpecFloat.shr_fexp prec emax m e l).2.toInt =
      e.toInt + (((SpecFloat.fexp prec emax (Z.add (SpecFloat.Zdigits2 m) e)).toInt -
        e.toInt).toNat : Int) := by
  have h0 := of_loc_R m l M hm
  unfold SpecFloat.shr_fexp SpecFloat.shr
  generalize SpecFloat.fexp prec emax (Z.add (SpecFloat.Zdigits2 m) e) = F
  have hs : (Z.sub F e).toInt = F.toInt - e.toInt := Z.toInt_sub F e
  cases hn : Z.sub F e with
  | Z0 =>
    rw [hn] at hs; simp at hs
    rw [show (F.toInt - e.toInt).toNat = 0 by omega]
    exact ⟨h0, by simp⟩
  | Zpos p =>
    rw [hn] at hs; simp at hs
    simp only
    rw [iter_pos_eq_repeat, show (F.toInt - e.toInt).toNat = p.toNat by omega]
    refine ⟨repeat_R h0 _, ?_⟩
    simp [Z.toInt_add]
  | Zneg p =>
    rw [hn] at hs; simp at hs
    have := positive.toNat_pos p
    rw [show (F.toInt - e.toInt).toNat = 0 by omega]
    exact ⟨h0, by simp⟩

theorem choice_NE (sx : Bool) (m : Z) (M : Nat) (hm : m.toInt = M) (l : location) :
    (BinarySingleNaN.choice_mode .mode_NE sx m l).toInt = (accOf l).roundToNearestEven M := by
  simp only [BinarySingleNaN.choice_mode, Round.cond_incr]
  rcases l with _ | c
  · simp [Round.round_N, accOf, Accuracy.roundToNearestEven, hm]
  · cases c
    · simp only [Round.round_N, accOf, Accuracy.roundToNearestEven, Equiv.Bridge.Num.Z_even_toInt, hm]
      split <;> simp_all [Z.toInt_add] <;> omega
    · simp [Round.round_N, accOf, Accuracy.roundToNearestEven, hm]
    · simp [Round.round_N, accOf, Accuracy.roundToNearestEven, hm, Z.toInt_add]


theorem log2_of_isDig {M D : Nat} (h : SpecFloat.Aux.IsDig M D) (hM : 0 < M) : D = M.log2 + 1 := by
  obtain ⟨h1, h2, h3⟩ := SpecFloat.Aux.isDig_pos h hM
  have a := (Nat.le_log2 (by omega)).2 h2
  have b := (Nat.log2_lt (n := M) (k := D) (by omega)).2 h3
  omega

section G
variable (spec : Format) (prec emax : Z)
  (hprec : prec.toInt = spec.mantissaBits) (hemax : emax.toInt = 2 ^ (spec.exponentBits - 1))

include hprec hemax in
/-- `fexp` is `targetExponent` (`Zdigits2 m = log2 m + 1` for `m > 0`; for `m = 0` when the
exponent is small). -/
theorem fexp_eq_target (m e : Z) (M : Nat) (hm : m.toInt = M)
    (h0 : M = 0 → e.toInt + 1 - prec.toInt ≤ 3 - emax.toInt - prec.toInt) :
    (SpecFloat.fexp prec emax (Z.add (SpecFloat.Zdigits2 m) e)).toInt =
      spec.targetExponent (Float.Model.totalExponent M e.toInt) := by
  obtain ⟨D, hD, hMD⟩ := SpecFloat.Aux.Zdigits2_spec m M hm
  rw [SpecFloat.Aux.fexp_toInt, Z.toInt_add, hD]
  simp only [Format.targetExponent, Format.minExponent, Float.Model.totalExponent]
  rw [← hprec, ← hemax]
  rcases Nat.eq_zero_or_pos M with hz | hp
  · subst hz
    have : D = 0 := (SpecFloat.Aux.isDig_eq_zero hMD).1 rfl
    subst this
    have := h0 rfl
    simp; omega
  · rw [log2_of_isDig hMD hp]; push_cast; omega

include hprec hemax in
theorem shr_fexp_target (m e : Z) (l : location) (M : Nat) (hm : m.toInt = M)
    (h0 : M = 0 → e.toInt + 1 - prec.toInt ≤ 3 - emax.toInt - prec.toInt) :
    R (SpecFloat.shr_fexp prec emax m e l).1
      (Float.Model.UnpackedFloat.shiftToTargetExponent spec M e.toInt (accOf l)).1 ∧
    (SpecFloat.shr_fexp prec emax m e l).2.toInt =
      (Float.Model.UnpackedFloat.shiftToTargetExponent spec M e.toInt (accOf l)).2 := by
  have h := shr_fexp_R prec emax m e l M hm
  rw [fexp_eq_target spec prec emax hprec hemax m e M hm h0] at h
  exact h

include hprec hemax in
/-- Lean's `pack` of a finite value above Flocq's overflow threshold is the infinity. -/
theorem pack_overflow (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (he : emax.toInt - prec.toInt < e) :
    Float.Model.UnpackedFloat.pack spec (.finite s m e hm) =
      Float.Model.UnpackedFloat.packedInfinity spec s := by
  have h2 := spec.he
  have hb : (2 : Nat) ^ spec.exponentBits = 2 * 2 ^ (spec.exponentBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hp1 : 1 ≤ 2 ^ (spec.exponentBits - 1) := Nat.one_le_two_pow
  simp only [Format.mantissaBits] at hprec
  have hc : (((2 ^ (spec.exponentBits - 1) : Nat)) : Int) = (2 : Int) ^ (spec.exponentBits - 1) := by
    push_cast; rfl
  rw [← hc] at hemax
  simp only [Float.Model.UnpackedFloat.pack, Format.exponentBias]
  refine _root_.if_pos ?_
  rw [hb]
  generalize 2 ^ (spec.exponentBits - 1) = B at hp1 hemax
  omega


include hprec hemax in
theorem final_step (sx : Bool) (mrs'' : shr_record) (e'' : Z) (fm : Nat) (fe : Int)
    (hm3 : mrs''.shr_m.toInt = fm) (he2 : e''.toInt = fe) :
    FVM.IEEEFloat.Agree spec
      (sfToUnpacked (match mrs''.shr_m with
        | Z0 => SpecFloat.S754_zero sx
        | Zpos m => BinarySingleNaN.binary_fit_aux prec emax .mode_NE sx m e''
        | _ => SpecFloat.S754_nan))
      (if h : fm = 0 then .zero (sgn sx) else .finite (sgn sx) fm fe (Nat.pos_of_ne_zero h)) := by
  cases h3 : mrs''.shr_m with
  | Z0 =>
    rw [h3] at hm3; simp at hm3
    rw [dite_cond_eq_true (by simp; omega)]
    exact FVM.IEEEFloat.Agree.refl _ _
  | Zneg p => rw [h3] at hm3; simp at hm3; have := positive.toNat_pos p; omega
  | Zpos p =>
    rw [h3] at hm3; simp at hm3
    have hp := positive.toNat_pos p
    rw [dite_cond_eq_false (by simp; omega)]
    simp only [BinarySingleNaN.binary_fit_aux]
    split
    · have : fm = p.toNat := by omega
      subst this he2
      exact FVM.IEEEFloat.Agree.refl _ _
    · rename_i hle
      rw [Z.leb_iff_toInt, Z.toInt_sub] at hle
      simp only [BinarySingleNaN.binary_overflow, BinarySingleNaN.overflow_to_inf, if_true,
        sfToUnpacked]
      refine ⟨rfl, ?_⟩
      simp only [FVM.IEEEFloat.pack]
      rw [pack_overflow spec prec emax hprec hemax _ _ _ _ (by omega)]
      rfl

include hprec hemax in
theorem round_aux_agree_p (sx : Bool) (mx ex : Z) (lx : location) (M : Nat) (hm : mx.toInt = M)
    (hinv : ex.toInt ≤ (SpecFloat.fexp prec emax (Z.add (SpecFloat.Zdigits2 mx) ex)).toInt) :
    FVM.IEEEFloat.Agree spec
      (sfToUnpacked (BinarySingleNaN.binary_round_aux prec emax .mode_NE sx mx ex lx))
      (roundWithAccuracy spec (sgn sx) M ex.toInt (accOf lx)) := by
  have hmb := spec.hm
  have hP : 2 ≤ prec.toInt := by rw [hprec]; simp only [Format.mantissaBits]; omega
  obtain ⟨D, hD, hMD⟩ := SpecFloat.Aux.Zdigits2_spec mx M hm
  have h0 : M = 0 → ex.toInt + 1 - prec.toInt ≤ 3 - emax.toInt - prec.toInt := by
    intro hz; subst hz
    have : D = 0 := (SpecFloat.Aux.isDig_eq_zero hMD).1 rfl
    subst this
    rw [SpecFloat.Aux.fexp_toInt, Z.toInt_add, hD] at hinv
    omega
  obtain ⟨M1, hM1, hz1, -⟩ := SpecFloat.Aux.shr_fexp_post prec emax mx ex lx M D (by omega)
    hm hD hMD hinv
  have ⟨hR1, he1⟩ := shr_fexp_target spec prec emax hprec hemax mx ex lx M hm h0
  unfold BinarySingleNaN.binary_round_aux roundWithAccuracy
  generalize SpecFloat.shr_fexp prec emax mx ex lx = r1 at hM1 hz1 hR1 he1
  generalize Float.Model.UnpackedFloat.shiftToTargetExponent spec M ex.toInt (accOf lx) = l1
    at hR1 he1
  obtain ⟨mrs', e'⟩ := r1
  obtain ⟨em1, f1⟩ := l1
  simp only at hM1 hz1 hR1 he1 ⊢
  have hmant : em1.mantissa = M1 := by have := hR1.1; omega
  have hc := choice_NE sx mrs'.shr_m M1 hM1 (SpecFloat.loc_of_shr_record mrs')
  rw [loc_R hR1, hmant.symm] at hc
  generalize hm2 : BinarySingleNaN.choice_mode .mode_NE sx mrs'.shr_m
    (SpecFloat.loc_of_shr_record mrs') = m2 at hc
  have hM2ge : M1 ≤ em1.accuracy.roundToNearestEven em1.mantissa := by
    rw [hmant]; cases em1.accuracy with
    | exact => simp [Accuracy.roundToNearestEven]
    | inexact o => cases o <;> simp [Accuracy.roundToNearestEven] <;> omega
  have h02 : em1.accuracy.roundToNearestEven em1.mantissa = 0 →
      e'.toInt + 1 - prec.toInt ≤ 3 - emax.toInt - prec.toInt := by
    intro hz
    have := hz1 (by omega)
    omega
  have ⟨hR2, he2⟩ := shr_fexp_target spec prec emax hprec hemax m2 e' .loc_Exact _ hc h02
  rw [he1] at hR2 he2
  generalize SpecFloat.shr_fexp prec emax m2 e' .loc_Exact = r2 at hR2 he2
  obtain ⟨mrs'', e''⟩ := r2
  simp only [ExtendedMantissa.roundedMantissa]
  exact final_step spec prec emax hprec hemax sx mrs'' e'' _ _ hR2.1 he2

theorem toUnpacked_BSN2B' {prec emax : Z} (x : BinarySingleNaN.binary_float prec emax) (h) :
    Equiv.Bridge.Float.toUnpacked (Binary.BSN2B' prec emax x h) =
      sfToUnpacked (BinarySingleNaN.B2SF x) := by
  cases x with
  | B754_nan => exact absurd h (by simp [BinarySingleNaN.is_nan])
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e _ => rfl

theorem B2SF_SF2B {prec emax : Z} (x : spec_float) (h) :
    BinarySingleNaN.B2SF (BinarySingleNaN.SF2B (prec := prec) (emax := emax) x h) = x := by
  cases x <;> rfl

include hprec hemax in
theorem binary_round_agree [FLX.Prec_gt_0 prec] [BinarySingleNaN.Prec_lt_emax prec emax]
    (sx : Bool) (mx : positive) (ex : Z) :
    FVM.IEEEFloat.Agree spec (sfToUnpacked (BinarySingleNaN.binary_round prec emax .mode_NE sx mx ex))
      (Float.Model.UnpackedFloat.round spec (sgn sx) mx.toNat ex.toInt) := by
  have hle := BinarySingleNaN.shl_align_fexp_le prec emax mx ex
  have key : ((BinarySingleNaN.shl_align_fexp prec emax mx ex).1.toNat,
      (BinarySingleNaN.shl_align_fexp prec emax mx ex).2.toInt) =
      Float.Model.UnpackedFloat.decreaseExponent mx.toNat ex.toInt
        (spec.targetExponent (Float.Model.totalExponent mx.toNat ex.toInt)) := by
    have hT := fexp_eq_target spec prec emax hprec hemax (Zpos (SpecFloat.digits2_pos mx) |>.add Z0 |> fun _ => Zpos mx) ex mx.toNat rfl
      (fun h => absurd h (Nat.ne_of_gt (positive.toNat_pos mx)))
    simp only [SpecFloat.Zdigits2] at hT
    unfold BinarySingleNaN.shl_align_fexp SpecFloat.shl_align
    rw [← hT]
    generalize SpecFloat.fexp prec emax (Z.add (Zpos (SpecFloat.digits2_pos mx)) ex) = F
    have hs := Z.toInt_sub F ex
    unfold Float.Model.UnpackedFloat.decreaseExponent
    cases hn : Z.sub F ex with
    | Zneg d =>
      rw [hn] at hs; simp at hs
      simp only [SpecFloat.Aux.iter_xO_toNat, Nat.shiftLeft_eq]
      have : (ex.toInt - F.toInt).toNat = d.toNat := by omega
      rw [this]; simp; omega
    | Z0 =>
      rw [hn] at hs; simp at hs
      rw [show (ex.toInt - F.toInt).toNat = 0 by omega]; simp
    | Zpos d =>
      rw [hn] at hs; simp at hs
      rw [show (ex.toInt - F.toInt).toNat = 0 by omega]; simp
  unfold BinarySingleNaN.binary_round Float.Model.UnpackedFloat.round
  simp only
  rw [← key]
  generalize BinarySingleNaN.shl_align_fexp prec emax mx ex = r at hle
  obtain ⟨mz, ez⟩ := r
  exact round_aux_agree_p spec prec emax hprec hemax sx (Zpos mz) ez .loc_Exact mz.toNat rfl hle

include hprec hemax in
theorem normalize_bsn [hP : FLX.Prec_gt_0 prec] [hE : BinarySingleNaN.Prec_lt_emax prec emax]
    (m e : Z) (sz : Bool) :
    FVM.IEEEFloat.Agree spec
      (sfToUnpacked (BinarySingleNaN.B2SF
        (BinarySingleNaN.binary_normalize prec emax hP hE .mode_NE m e sz)))
      (Float.Model.UnpackedFloat.normalize spec m.toInt e.toInt (sgn sz)) := by
  unfold BinarySingleNaN.binary_normalize Float.Model.UnpackedFloat.normalize
  cases m with
  | Z0 => exact FVM.IEEEFloat.Agree.refl _ _
  | Zpos p =>
    have : compare ((Zpos p).toInt) 0 = .gt := by
      simp; have := positive.toNat_pos p; exact Int.compare_eq_gt.mpr (by omega)
    rw [this, B2SF_SF2B]
    exact binary_round_agree spec prec emax hprec hemax false p e
  | Zneg p =>
    have : compare ((Zneg p).toInt) 0 = .lt := by
      simp; have := positive.toNat_pos p; exact Int.compare_eq_lt.mpr (by omega)
    rw [this, B2SF_SF2B]
    have e1 : (-(Zneg p).toInt).toNat = p.toNat := by simp
    rw [e1]
    exact binary_round_agree spec prec emax hprec hemax true p e

include hprec hemax in
theorem normalize_agree_p [hP : FLX.Prec_gt_0 prec] [hE : BinarySingleNaN.Prec_lt_emax prec emax]
    (m e : Z) :
    FVM.IEEEFloat.Agree spec
      (Equiv.Bridge.Float.toUnpacked (Binary.binary_normalize prec emax hP hE .mode_NE m e false))
      (Float.Model.UnpackedFloat.normalize spec m.toInt e.toInt .positive) := by
  unfold Binary.binary_normalize
  rw [toUnpacked_BSN2B']
  exact normalize_bsn spec prec emax hprec hemax m e false

end G

/-! ### Operations, on Flocq's single-NaN floats -/

/-- The value of a single-NaN float. -/
def bsnU {prec emax : Z} (x : BinarySingleNaN.binary_float prec emax) : UnpackedFloat :=
  sfToUnpacked (BinarySingleNaN.B2SF x)

theorem toUnpacked_B2BSN {prec emax : Z} (x : Binary.binary_float prec emax) :
    Equiv.Bridge.Float.toUnpacked x = bsnU (Binary.B2BSN prec emax x) := by
  cases x <;> rfl

theorem toUnpacked_BSN2B {prec emax : Z} (nan) (z : BinarySingleNaN.binary_float prec emax) :
    Equiv.Bridge.Float.toUnpacked (Binary.BSN2B prec emax nan z) = bsnU z := by
  cases z <;> rfl

theorem sgn_beq (a b : Bool) : (sgn a == sgn b) = (a == b) := by cases a <;> cases b <;> rfl
theorem sgn_neg (a : Bool) : -sgn a = sgn (!a) := by cases a <;> rfl
theorem sgn_mul (a b : Bool) : sgn a * sgn b = sgn (xor a b) := by cases a <;> cases b <;> rfl
theorem sgn_div (a b : Bool) : sgn a / sgn b = sgn (xor a b) := by cases a <;> cases b <;> rfl

theorem cond_Zopp_toInt (s : Bool) (z : Z) :
    (SpecFloat.cond_Zopp s z).toInt = (sgn s).apply z.toInt := by
  cases s <;> simp [SpecFloat.cond_Zopp, sgn, Sign.apply, Z.toInt_opp]

theorem shl_align_toNat (mx : positive) (ex ez : Z) :
    ((SpecFloat.shl_align mx ex ez).1.toNat : Nat) =
      (Float.Model.UnpackedFloat.decreaseExponent mx.toNat ex.toInt ez.toInt).1 := by
  unfold SpecFloat.shl_align Float.Model.UnpackedFloat.decreaseExponent
  have hs := Z.toInt_sub ez ex
  cases hn : Z.sub ez ex with
  | Zneg d =>
    rw [hn] at hs; simp at hs
    simp only [SpecFloat.Aux.iter_xO_toNat, Nat.shiftLeft_eq]
    rw [show (ex.toInt - ez.toInt).toNat = d.toNat by omega]
  | Z0 =>
    rw [hn] at hs; simp at hs
    rw [show (ex.toInt - ez.toInt).toNat = 0 by omega]; simp
  | Zpos d =>
    rw [hn] at hs; simp at hs
    rw [show (ex.toInt - ez.toInt).toNat = 0 by omega]; simp

theorem Fplus_naive_toInt (sx : Bool) (mx : positive) (ex : Z) (sy : Bool) (my : positive)
    (ey ez : Z) :
    (BinarySingleNaN.Fplus_naive sx mx ex sy my ey ez).toInt =
      (sgn sx).apply (Float.Model.UnpackedFloat.decreaseExponent mx.toNat ex.toInt ez.toInt).1 +
      (sgn sy).apply (Float.Model.UnpackedFloat.decreaseExponent my.toNat ey.toInt ez.toInt).1 := by
  simp only [BinarySingleNaN.Fplus_naive, Z.toInt_add, cond_Zopp_toInt, Z.toInt_Zpos,
    shl_align_toNat]


theorem accOf_cmp (o : Ordering) : accOf (.loc_Inexact (Equiv.Bridge.Num.cmpOfOrdering o)) = .inexact o := by
  cases o <;> rfl

theorem cmp_nat_int (a b : Nat) : Ord.compare (a : Int) (b : Int) = compare a b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Int.compare_eq_lt.mpr (by omega), Nat.compare_eq_lt.mpr h]
  · subst h; rw [Int.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
  · rw [Int.compare_eq_gt.mpr (by omega), Nat.compare_eq_gt.mpr h]

theorem two_toNat : (xO xH).toNat = 2 := rfl

theorem new_location_acc (m2 r : Z) (M2 R : Nat) (hm : m2.toInt = M2) (hr : r.toInt = R) :
    accOf (SpecFloat.new_location m2 r) = Float.Model.UnpackedFloat.accuracyOfFraction R M2 := by
  unfold SpecFloat.new_location Float.Model.UnpackedFloat.accuracyOfFraction
  rw [Equiv.Bridge.Num.Z_even_toInt]
  by_cases hR : R = 0
  · have : Z.eqb r Z0 = true := by rw [Equiv.Bridge.Num.Z_eqb_toInt]; simp [hr, hR]
    split <;> simp [SpecFloat.new_location_even, SpecFloat.new_location_odd, this, accOf]
  · have h1 : Z.eqb r Z0 = false := by rw [Equiv.Bridge.Num.Z_eqb_toInt]; simp [hr, hR]
    rw [if_neg hR]
    split
    · simp only [SpecFloat.new_location_even, h1, Bool.false_eq_true, if_false]
      rw [Equiv.Bridge.Num.Z_compare_toInt, accOf_cmp]
      simp only [Z.toInt_mul, Z.toInt_Zpos, hm, hr, two_toNat]
      rw [show ((2 : Nat) : Int) * (R : Int) = ((2 * R : Nat) : Int) by push_cast; rfl, cmp_nat_int]
    · rename_i hodd
      simp only [SpecFloat.new_location_odd, h1, Bool.false_eq_true, if_false]
      rw [Equiv.Bridge.Num.Z_compare_toInt]
      simp only [Z.toInt_mul, Z.toInt_add, Z.toInt_Zpos, hm, hr, two_toNat] at hodd ⊢
      have hodd' : M2 % 2 = 1 := by simp at hodd; omega
      rw [show ((2 : Nat) : Int) * (R : Int) + ((xH).toNat : Int) = ((2 * R + 1 : Nat) : Int) by
        push_cast; rfl, cmp_nat_int]
      rcases Nat.lt_trichotomy (2 * R + 1) M2 with h | h | h
      · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (by omega)]; rfl
      · rw [Nat.compare_eq_eq.mpr h, Nat.compare_eq_lt.mpr (by omega)]; rfl
      · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (by omega)]; rfl

theorem divCore_agree (spec : Format) (prec emax : Z)
    (hprec : prec.toInt = spec.mantissaBits) (hemax : emax.toInt = 2 ^ (spec.exponentBits - 1))
    (mx my : positive) (ex ey : Z) :
    let c := SpecFloat.SFdiv_core_binary prec emax (Zpos mx) ex (Zpos my) ey
    let d := Float.Model.UnpackedFloat.divCore spec mx.toNat ex.toInt my.toNat ey.toInt
    c.1.1.toInt = d.1 ∧ c.1.2.toInt = d.2.1 ∧ accOf c.2 = d.2.2 := by
  intro c d
  have hdx := log2_of_isDig (SpecFloat.Aux.digits2_pos_spec mx) (positive.toNat_pos mx)
  have hdy := log2_of_isDig (SpecFloat.Aux.digits2_pos_spec my) (positive.toNat_pos my)
  have hmy := positive.toNat_pos my
  -- the common exponent
  have hE : (Z.min (SpecFloat.fexp prec emax (Z.sub (Z.add (SpecFloat.Zdigits2 (Zpos mx)) ex)
      (Z.add (SpecFloat.Zdigits2 (Zpos my)) ey))) (Z.sub ex ey)).toInt = d.2.1 := by
    rw [SpecFloat.Aux.toInt_min, SpecFloat.Aux.fexp_toInt]
    simp only [d, Float.Model.UnpackedFloat.divCore, Format.targetExponent, Format.minExponent,
      Float.Model.totalExponent, Z.toInt_sub, Z.toInt_add,
      show SpecFloat.Zdigits2 (Zpos mx) = Zpos (SpecFloat.digits2_pos mx) from rfl,
      show SpecFloat.Zdigits2 (Zpos my) = Zpos (SpecFloat.digits2_pos my) from rfl, Z.toInt_Zpos,
      hdx, hdy, ← hprec, ← hemax]
    push_cast; omega
  simp only [c, SpecFloat.SFdiv_core_binary]
  generalize Z.min (SpecFloat.fexp prec emax (Z.sub (Z.add (SpecFloat.Zdigits2 (Zpos mx)) ex)
      (Z.add (SpecFloat.Zdigits2 (Zpos my)) ey))) (Z.sub ex ey) = e' at hE
  have hs : (Z.sub (Z.sub ex ey) e').toInt = ex.toInt - ey.toInt - d.2.1 := by
    simp [Z.toInt_sub, hE]
  have hle : d.2.1 ≤ ex.toInt - ey.toInt := by
    simp only [d, Float.Model.UnpackedFloat.divCore]; omega
  -- the shifted dividend
  have hm' : ∀ s : Z, s.toInt = ex.toInt - ey.toInt - d.2.1 →
      (match s with | Zpos _ => Z.shiftl (Zpos mx) s | Z0 => Zpos mx | Zneg _ => Z0).toInt =
        ((mx.toNat <<< (ex.toInt - ey.toInt - d.2.1).toNat : Nat) : Int) := by
    intro s hs'
    cases s with
    | Z0 => simp at hs'; rw [← hs']; simp
    | Zneg p => simp at hs'; have := positive.toNat_pos p; omega
    | Zpos p =>
      simp only
      rw [Equiv.Bridge.Num.Z_shiftl_toInt_of_nonneg _ _ (by simp), ← hs']
      simp [Int.shiftLeft_eq, Nat.shiftLeft_eq]
  have hM := hm' _ hs
  have key : ∀ (m' : Z) (N : Nat), m'.toInt = N →
      (Z.div_eucl m' (Zpos my)).1.toInt = ((N / my.toNat : Nat) : Int) ∧
      accOf (SpecFloat.new_location (Zpos my) (Z.div_eucl m' (Zpos my)).2) =
        Float.Model.UnpackedFloat.accuracyOfFraction (N % my.toNat) my.toNat := by
    intro m' N hN
    obtain ⟨hq, hr⟩ := Equiv.Bridge.Num.Z_div_eucl_toInt m' (Zpos my)
    rw [hN, Z.toInt_Zpos] at hq hr
    rw [← Int.ofNat_fdiv] at hq
    rw [← Int.ofNat_fmod] at hr
    exact ⟨hq, new_location_acc _ _ _ _ (by simp) hr⟩
  have k := key _ _ hM
  simp only [d, Float.Model.UnpackedFloat.divCore] at hE k ⊢
  exact ⟨k.1, hE, k.2⟩

section Ops
variable (spec : Format) (prec emax : Z) [hP : FLX.Prec_gt_0 prec]
  [hE : BinarySingleNaN.Prec_lt_emax prec emax]
  (hprec : prec.toInt = spec.mantissaBits) (hemax : emax.toInt = 2 ^ (spec.exponentBits - 1))

include hprec hemax in
theorem plus_bsn (a b : BinarySingleNaN.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (bsnU (BinarySingleNaN.Bplus .mode_NE a b))
      (UnpackedFloat.add spec (bsnU a) (bsnU b)) := by
  cases a with
  | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
  | B754_zero sx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy =>
      cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy => exact FVM.IEEEFloat.Agree.refl _ _
  | B754_infinity sx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy => exact FVM.IEEEFloat.Agree.refl _ _
  | B754_finite sx mx ex hx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy =>
      have h := normalize_bsn spec prec emax hprec hemax
        (BinarySingleNaN.Fplus_naive sx mx ex sy my ey (Z.min ex ey)) (Z.min ex ey) false
      rw [Fplus_naive_toInt, SpecFloat.Aux.toInt_min] at h
      exact h

include hprec hemax in
theorem minus_bsn (a b : BinarySingleNaN.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (bsnU (BinarySingleNaN.Bminus .mode_NE a b))
      (UnpackedFloat.sub spec (bsnU a) (bsnU b)) := by
  cases a with
  | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
  | B754_zero sx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy => cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
  | B754_infinity sx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy => exact FVM.IEEEFloat.Agree.refl _ _
  | B754_finite sx mx ex hx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy =>
      have h := normalize_bsn spec prec emax hprec hemax
        (BinarySingleNaN.Fplus_naive sx mx ex (!sy) my ey (Z.min ex ey)) (Z.min ex ey) false
      rw [Fplus_naive_toInt, SpecFloat.Aux.toInt_min] at h
      have e : ∀ n : Int, (sgn (!sy)).apply n = -(sgn sy).apply n := by
        intro n; cases sy <;> simp [sgn, Sign.apply]
      rw [e, ← Int.sub_eq_add_neg] at h
      exact h

include hprec hemax in
theorem mult_bsn (a b : BinarySingleNaN.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (bsnU (BinarySingleNaN.Bmult .mode_NE a b))
      (UnpackedFloat.mul spec (bsnU a) (bsnU b)) := by
  cases a with
  | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
  | B754_zero sx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
  | B754_infinity sx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
  | B754_finite sx mx ex hx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy =>
      have hle : (Z.add ex ey).toInt ≤ (SpecFloat.fexp prec emax
          (Z.add (SpecFloat.Zdigits2 (Zpos (Pos.mul mx my))) (Z.add ex ey))).toInt := by
        have hPi := BinarySingleNaN.prec_gt_0_toInt prec
        rw [SpecFloat.Aux.bounded_iff] at hx hy
        have hdx := SpecFloat.Aux.digits2_pos_spec mx
        have hdy := SpecFloat.Aux.digits2_pos_spec my
        have hdxy := SpecFloat.Aux.digits2_pos_spec (Pos.mul mx my)
        rw [Pos.toNat_mul] at hdxy
        have hm := SpecFloat.Aux.isDig_mul hdx hdy hdxy (Pos.toNat_pos mx) (Pos.toNat_pos my)
        have := (SpecFloat.Aux.isDig_pos hdx (Pos.toNat_pos mx)).1
        have := (SpecFloat.Aux.isDig_pos hdy (Pos.toNat_pos my)).1
        simp only [SpecFloat.Zdigits2]
        rw [SpecFloat.Aux.fexp_toInt]
        simp only [Z.toInt_add, Z.toInt_Zpos]
        omega
      have h := round_aux_agree_p spec prec emax hprec hemax (xor sx sy) (Zpos (Pos.mul mx my))
        (Z.add ex ey) .loc_Exact _ rfl hle
      simp only [bsnU, BinarySingleNaN.Bmult]
      rw [B2SF_SF2B]
      show FVM.IEEEFloat.Agree spec _ (roundWithAccuracy spec (sgn sx * sgn sy)
        (mx.toNat * my.toNat) (ex.toInt + ey.toInt) .exact)
      rw [sgn_mul]
      rw [Pos.toNat_mul, Z.toInt_add] at h
      exact h

include hprec hemax in
theorem div_bsn (a b : BinarySingleNaN.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (bsnU (BinarySingleNaN.Bdiv .mode_NE a b))
      (UnpackedFloat.div spec (bsnU a) (bsnU b)) := by
  cases a with
  | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
  | B754_zero sx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
  | B754_infinity sx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
  | B754_finite sx mx ex hx =>
    cases b with
    | B754_nan => exact FVM.IEEEFloat.Agree.refl _ _
    | B754_infinity sy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_zero sy => cases sx <;> cases sy <;> exact FVM.IEEEFloat.Agree.refl _ _
    | B754_finite sy my ey hy =>
      simp only [bsnU, BinarySingleNaN.Bdiv]
      rw [B2SF_SF2B]
      show FVM.IEEEFloat.Agree spec _ (roundWithAccuracy spec (sgn sx / sgn sy)
        (Float.Model.UnpackedFloat.divCore spec mx.toNat ex.toInt my.toNat ey.toInt).1
        (Float.Model.UnpackedFloat.divCore spec mx.toNat ex.toInt my.toNat ey.toInt).2.1
        (Float.Model.UnpackedFloat.divCore spec mx.toNat ex.toInt my.toNat ey.toInt).2.2)
      rw [sgn_div]
      obtain ⟨Q, hQ, hinv⟩ := SpecFloat.Aux.SFdiv_core_binary_spec prec emax mx my ex ey
      obtain ⟨h1, h2, h3⟩ := divCore_agree spec prec emax hprec hemax mx my ex ey
      generalize SpecFloat.SFdiv_core_binary prec emax (Zpos mx) ex (Zpos my) ey = r at hQ hinv h1 h2 h3
      generalize Float.Model.UnpackedFloat.divCore spec mx.toNat ex.toInt my.toNat ey.toInt = u at h1 h2 h3
      obtain ⟨⟨mz, ez⟩, lz⟩ := r
      obtain ⟨M, E, A⟩ := u
      simp only at hQ hinv h1 h2 h3 ⊢
      have hM : mz.toInt = M := h1
      rw [← h2, ← h3]
      exact round_aux_agree_p spec prec emax hprec hemax (xor sx sy) mz ez lz M hM hinv

include hprec hemax in
theorem plus_agree_p (nan : Binary.binary_float prec emax → Binary.binary_float prec emax →
      {x : Binary.binary_float prec emax // Binary.is_nan prec emax x = true})
    (x y : Binary.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (Equiv.Bridge.Float.toUnpacked (Binary.Bplus prec emax hP hE nan .mode_NE x y))
      (UnpackedFloat.add spec (Equiv.Bridge.Float.toUnpacked x) (Equiv.Bridge.Float.toUnpacked y)) := by
  unfold Binary.Bplus
  rw [toUnpacked_BSN2B, toUnpacked_B2BSN x, toUnpacked_B2BSN y]
  exact plus_bsn spec prec emax hprec hemax _ _

include hprec hemax in
theorem minus_agree_p (nan : Binary.binary_float prec emax → Binary.binary_float prec emax →
      {x : Binary.binary_float prec emax // Binary.is_nan prec emax x = true})
    (x y : Binary.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (Equiv.Bridge.Float.toUnpacked (Binary.Bminus prec emax hP hE nan .mode_NE x y))
      (UnpackedFloat.sub spec (Equiv.Bridge.Float.toUnpacked x) (Equiv.Bridge.Float.toUnpacked y)) := by
  unfold Binary.Bminus
  rw [toUnpacked_BSN2B, toUnpacked_B2BSN x, toUnpacked_B2BSN y]
  exact minus_bsn spec prec emax hprec hemax _ _

include hprec hemax in
theorem mult_agree_p (nan : Binary.binary_float prec emax → Binary.binary_float prec emax →
      {x : Binary.binary_float prec emax // Binary.is_nan prec emax x = true})
    (x y : Binary.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (Equiv.Bridge.Float.toUnpacked (Binary.Bmult prec emax hP hE nan .mode_NE x y))
      (UnpackedFloat.mul spec (Equiv.Bridge.Float.toUnpacked x) (Equiv.Bridge.Float.toUnpacked y)) := by
  unfold Binary.Bmult
  rw [toUnpacked_BSN2B, toUnpacked_B2BSN x, toUnpacked_B2BSN y]
  exact mult_bsn spec prec emax hprec hemax _ _

include hprec hemax in
theorem div_agree_p (nan : Binary.binary_float prec emax → Binary.binary_float prec emax →
      {x : Binary.binary_float prec emax // Binary.is_nan prec emax x = true})
    (x y : Binary.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (Equiv.Bridge.Float.toUnpacked (Binary.Bdiv prec emax hP hE nan .mode_NE x y))
      (UnpackedFloat.div spec (Equiv.Bridge.Float.toUnpacked x) (Equiv.Bridge.Float.toUnpacked y)) := by
  unfold Binary.Bdiv
  rw [toUnpacked_BSN2B, toUnpacked_B2BSN x, toUnpacked_B2BSN y]
  exact div_bsn spec prec emax hprec hemax _ _

end Ops

end RoundProofs

section Enc
open Equiv.Bridge.Float (toUnpacked toBits64 toBits32)
theorem append_toNat {n m : Nat} (a : BitVec n) (b : BitVec m) :
    (a ++ b).toNat = a.toNat * 2 ^ m + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem packComponents_toNat (spec : Format) (s : UnpackedFloat.Sign) (E : BitVec spec.exponentBits)
    (F : BitVec spec.mantissaBitsWithoutImplicit) :
    (UnpackedFloat.packComponents spec s E F).toNat =
      (s.toBitVec.toNat * 2 ^ spec.exponentBits + E.toNat) * 2 ^ spec.mantissaBitsWithoutImplicit
        + F.toNat := by
  unfold UnpackedFloat.packComponents
  rw [append_toNat, append_toNat]


theorem sign_toNat (s : Bool) :
    (if s then UnpackedFloat.Sign.negative else .positive).toBitVec.toNat = if s then 1 else 0 := by
  cases s <;> rfl

theorem pack_toUnpacked64_p (f : Bits.binary64) (hf : Binary.is_nan 53 1024 f = false) :
    LLVM2Lean.IR.FP.pack .double (toUnpacked f) = toBits64 f := by
  have := Equiv.Bridge.Float.F64.toNat64 f
  apply BitVec.eq_of_toNat_eq
  refine Eq.trans ?_ this.symm
  simp only [LLVM2Lean.IR.FP.pack, BitVec.toNat_cast, FVM.IEEEFloat.pack]
  clear this
  cases f with
  | B754_nan => simp [Binary.is_nan] at hf
  | B754_zero s =>
    simp only [toUnpacked, UnpackedFloat.pack, UnpackedFloat.packedZero]
    rw [packComponents_toNat, sign_toNat]
    cases s <;> rfl
  | B754_infinity s =>
    simp only [toUnpacked, UnpackedFloat.pack, UnpackedFloat.packedInfinity]
    rw [packComponents_toNat, sign_toNat]
    cases s <;> rfl
  | B754_finite s m e h =>
    obtain ⟨k1, k2, k3, k4⟩ := Equiv.Bridge.Float.F64.finite64_facts h
    have hm := positive.toNat_pos m
    simp only [toUnpacked, UnpackedFloat.pack]
    have c1 : (LLVM2Lean.IR.FTy.double.fmt.exponentBias : Int) = 1023 := rfl
    have c2 : (LLVM2Lean.IR.FTy.double.fmt.mantissaBitsWithoutImplicit : Int) = 52 := rfl
    have c3 : LLVM2Lean.IR.FTy.double.fmt.exponentBits = 11 := rfl
    have c4 : LLVM2Lean.IR.FTy.double.fmt.mantissaBits = 53 := rfl
    have c5 : LLVM2Lean.IR.FTy.double.fmt.mantissaBitsWithoutImplicit = 52 := rfl
    simp only [c1, c2, c3, c4]
    rw [if_neg (by omega)]
    by_cases hn : 2 ^ 52 ≤ m.toNat
    · have hl : m.toNat.log2 + 1 = 53 := by
        have a := (Nat.le_log2 (n := m.toNat) (k := 52) (by omega)).2 hn
        have b := (Nat.log2_lt (n := m.toNat) (k := 53) (by omega)).2 k3
        omega
      rw [if_pos hl]
      rw [packComponents_toNat, sign_toNat]
      simp only [Binary.Bsign, Equiv.Bridge.Float.F64.expOf, Equiv.Bridge.Float.F64.fracOf, if_pos hn,
        BitVec.toNat_ofNat, c3, c5]
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · have hl : ¬ m.toNat.log2 + 1 = 53 := by
        have b := (Nat.log2_lt (n := m.toNat) (k := 52) (by omega)).2 (by omega)
        omega
      rw [if_neg hl]
      rw [packComponents_toNat, sign_toNat]
      simp only [Binary.Bsign, Equiv.Bridge.Float.F64.expOf, Equiv.Bridge.Float.F64.fracOf, if_neg hn,
        BitVec.toNat_ofNat, c3, c5]
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem pack_toUnpacked32_p (f : Bits.binary32) (hf : Binary.is_nan 24 128 f = false) :
    LLVM2Lean.IR.FP.pack .float (toUnpacked f) = toBits32 f := by
  have := Equiv.Bridge.Float.F32.toNat32 f
  apply BitVec.eq_of_toNat_eq
  refine Eq.trans ?_ this.symm
  simp only [LLVM2Lean.IR.FP.pack, BitVec.toNat_cast, FVM.IEEEFloat.pack]
  clear this
  cases f with
  | B754_nan => simp [Binary.is_nan] at hf
  | B754_zero s =>
    simp only [toUnpacked, UnpackedFloat.pack, UnpackedFloat.packedZero]
    rw [packComponents_toNat, sign_toNat]
    cases s <;> rfl
  | B754_infinity s =>
    simp only [toUnpacked, UnpackedFloat.pack, UnpackedFloat.packedInfinity]
    rw [packComponents_toNat, sign_toNat]
    cases s <;> rfl
  | B754_finite s m e h =>
    obtain ⟨k1, k2, k3, k4⟩ := Equiv.Bridge.Float.F32.finite32_facts h
    have hm := positive.toNat_pos m
    simp only [toUnpacked, UnpackedFloat.pack]
    have c1 : (LLVM2Lean.IR.FTy.float.fmt.exponentBias : Int) = 127 := rfl
    have c2 : (LLVM2Lean.IR.FTy.float.fmt.mantissaBitsWithoutImplicit : Int) = 23 := rfl
    have c3 : LLVM2Lean.IR.FTy.float.fmt.exponentBits = 8 := rfl
    have c4 : LLVM2Lean.IR.FTy.float.fmt.mantissaBits = 24 := rfl
    have c5 : LLVM2Lean.IR.FTy.float.fmt.mantissaBitsWithoutImplicit = 23 := rfl
    simp only [c1, c2, c3, c4]
    rw [if_neg (by omega)]
    by_cases hn : 2 ^ 23 ≤ m.toNat
    · have hl : m.toNat.log2 + 1 = 24 := by
        have a := (Nat.le_log2 (n := m.toNat) (k := 23) (by omega)).2 hn
        have b := (Nat.log2_lt (n := m.toNat) (k := 24) (by omega)).2 k3
        omega
      rw [if_pos hl]
      rw [packComponents_toNat, sign_toNat]
      simp only [Binary.Bsign, Equiv.Bridge.Float.F32.expOf, Equiv.Bridge.Float.F32.fracOf, if_pos hn,
        BitVec.toNat_ofNat, c3, c5]
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · have hl : ¬ m.toNat.log2 + 1 = 24 := by
        have b := (Nat.log2_lt (n := m.toNat) (k := 23) (by omega)).2 (by omega)
        omega
      rw [if_neg hl]
      rw [packComponents_toNat, sign_toNat]
      simp only [Binary.Bsign, Equiv.Bridge.Float.F32.expOf, Equiv.Bridge.Float.F32.fracOf, if_neg hn,
        BitVec.toNat_ofNat, c3, c5]
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

end Enc

section Entry
open Equiv.Bridge.Float (toUnpacked toBits64 toBits32)



instance i53 : FLX.Prec_gt_0 53 := ⟨rfl⟩
instance i1024 : BinarySingleNaN.Prec_lt_emax 53 1024 := ⟨rfl⟩
instance i24 : FLX.Prec_gt_0 24 := ⟨rfl⟩
instance i128 : BinarySingleNaN.Prec_lt_emax 24 128 := ⟨rfl⟩

theorem h53 : (53 : Z).toInt = (Format.binary64).mantissaBits := by decide
theorem h1024 : (1024 : Z).toInt = 2 ^ ((Format.binary64).exponentBits - 1) := by decide
theorem h24 : (24 : Z).toInt = (Format.binary32).mantissaBits := by decide
theorem h128 : (128 : Z).toInt = 2 ^ ((Format.binary32).exponentBits - 1) := by decide

theorem agree64 (op : AOp) (f g : Bits.binary64) :
    FVM.IEEEFloat.Agree Format.binary64 (toUnpacked (op.v64 f g))
      (op.u Format.binary64 (toUnpacked f) (toUnpacked g)) := by
  cases op
  · exact plus_agree_p _ _ _ h53 h1024 _ f g
  · exact minus_agree_p _ _ _ h53 h1024 _ f g
  · exact mult_agree_p _ _ _ h53 h1024 _ f g
  · exact div_agree_p _ _ _ h53 h1024 _ f g

theorem agree32 (op : AOp) (f g : Bits.binary32) :
    FVM.IEEEFloat.Agree Format.binary32 (toUnpacked (op.v32 f g))
      (op.u Format.binary32 (toUnpacked f) (toUnpacked g)) := by
  cases op
  · exact plus_agree_p _ _ _ h24 h128 _ f g
  · exact minus_agree_p _ _ _ h24 h128 _ f g
  · exact mult_agree_p _ _ _ h24 h128 _ f g
  · exact div_agree_p _ _ _ h24 h128 _ f g

theorem bits_l (op : AOp) (nd : LLVM2Lean.IR.NanDefault) (fty : LLVM2Lean.IR.FTy) (x y : BitVec fty.width) :
    LLVM2Lean.IR.FBinOp.bits op.l nd fty x y =
      LLVM2Lean.IR.FP.ofCore nd fty [x, y]
        (op.u fty.fmt (LLVM2Lean.IR.FP.unpack fty x) (LLVM2Lean.IR.FP.unpack fty y)) := by
  rw [LLVM2Lean.IR.FBinOp.bits_core]; cases op <;> rfl

theorem bits64_p (op : AOp) (nd : LLVM2Lean.IR.NanDefault) (f g : Bits.binary64) :
    LLVM2Lean.IR.FBinOp.bits op.l nd .double (toBits64 f) (toBits64 g) =
      if Binary.is_nan 53 1024 (op.v64 f g) then
        LLVM2Lean.IR.FP.nanRes nd .double [toBits64 f, toBits64 g]
      else .bits (toBits64 (op.v64 f g)) := by
  refine (bits_l op nd .double (toBits64 f) (toBits64 g)).trans ?_
  rw [Equiv.Bridge.Float.unpack_toBits64, Equiv.Bridge.Float.unpack_toBits64]
  refine (LLVM2Lean.IR.FP.ofCore_congr (nd := nd) (f := .double) (ins := [toBits64 f, toBits64 g])
    (apf := LLVM2Lean.IR.FP.apfNaN .double [toBits64 f, toBits64 g]) (agree64 op f g).symm).trans ?_
  have hn := Equiv.Bridge.Float.toUnpacked_eq_nan_iff (op.v64 f g)
  generalize op.v64 f g = z at hn ⊢
  cases h : Binary.is_nan 53 1024 z
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hz : toUnpacked z ≠ .notANumber := fun e => by rw [hn.1 e] at h; cases h
    rw [← pack_toUnpacked64_p z h]
    unfold LLVM2Lean.IR.FP.ofCore
    split
    · contradiction
    · rfl
  · simp only [↓reduceIte]
    rw [hn.2 h]; rfl

theorem bits32_p (op : AOp) (nd : LLVM2Lean.IR.NanDefault) (f g : Bits.binary32) :
    LLVM2Lean.IR.FBinOp.bits op.l nd .float (toBits32 f) (toBits32 g) =
      if Binary.is_nan 24 128 (op.v32 f g) then
        LLVM2Lean.IR.FP.nanRes nd .float [toBits32 f, toBits32 g]
      else .bits (toBits32 (op.v32 f g)) := by
  refine (bits_l op nd .float (toBits32 f) (toBits32 g)).trans ?_
  rw [Equiv.Bridge.Float.unpack_toBits32, Equiv.Bridge.Float.unpack_toBits32]
  refine (LLVM2Lean.IR.FP.ofCore_congr (nd := nd) (f := .float) (ins := [toBits32 f, toBits32 g])
    (apf := LLVM2Lean.IR.FP.apfNaN .float [toBits32 f, toBits32 g]) (agree32 op f g).symm).trans ?_
  have hn := Equiv.Bridge.Float.toUnpacked_eq_nan_iff (op.v32 f g)
  generalize op.v32 f g = z at hn ⊢
  cases h : Binary.is_nan 24 128 z
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hz : toUnpacked z ≠ .notANumber := fun e => by rw [hn.1 e] at h; cases h
    rw [← pack_toUnpacked32_p z h]
    unfold LLVM2Lean.IR.FP.ofCore
    split
    · contradiction
    · rfl
  · simp only [↓reduceIte]
    rw [hn.2 h]; rfl


theorem build_nan_eq {prec emax : Z} (x : {x : Binary.binary_float prec emax // Binary.is_nan prec emax x = true}) :
    Binary.build_nan prec emax x = x.1 := by
  obtain ⟨x, h⟩ := x
  cases x with
  | B754_nan s pl hpl => rfl
  | _ => simp [Binary.is_nan] at h

theorem BSN2B_nan {prec emax : Z} (nan) (z : BinarySingleNaN.binary_float prec emax)
    (h : Binary.is_nan prec emax (Binary.BSN2B prec emax nan z) = true) :
    Binary.BSN2B prec emax nan z = nan.1 := by
  cases z with
  | B754_nan => exact build_nan_eq nan
  | _ => simp [Binary.BSN2B, Binary.is_nan] at h

theorem nan64_p (op : AOp) (f g : Bits.binary64) (h : Binary.is_nan 53 1024 (op.v64 f g) = true) :
    op.v64 f g = (Bits.binop_nan_pl64 f g).1 := by
  cases op <;> exact BSN2B_nan _ _ h

theorem nan32_p (op : AOp) (f g : Bits.binary32) (h : Binary.is_nan 24 128 (op.v32 f g) = true) :
    op.v32 f g = (Bits.binop_nan_pl32 f g).1 := by
  cases op <;> exact BSN2B_nan _ _ h

theorem isNaN_notANumber (u : UnpackedFloat) : u.isNaN = true ↔ u = .notANumber := by
  cases u <;> simp [UnpackedFloat.isNaN]

theorem isNaN64_iff_p (op : AOp) (f g : Bits.binary64) :
    Binary.is_nan 53 1024 (op.v64 f g) = true ↔
      op.u Format.binary64 (toUnpacked f) (toUnpacked g) = .notANumber := by
  rw [← Equiv.Bridge.Float.toUnpacked_eq_nan_iff, ← isNaN_notANumber, ← isNaN_notANumber,
    (agree64 op f g).1]

theorem isNaN32_iff_p (op : AOp) (f g : Bits.binary32) :
    Binary.is_nan 24 128 (op.v32 f g) = true ↔
      op.u Format.binary32 (toUnpacked f) (toUnpacked g) = .notANumber := by
  rw [← Equiv.Bridge.Float.toUnpacked_eq_nan_iff, ← isNaN_notANumber, ← isNaN_notANumber,
    (agree32 op f g).1]

end Entry

/-! ### NaN membership -/

theorem self_abs_or {w : Nat} (x : BitVec w) :
    x = LLVM2Lean.IR.FP.fabs x ∨ x = LLVM2Lean.IR.FP.fneg (LLVM2Lean.IR.FP.fabs x) := by
  simp only [LLVM2Lean.IR.FP.fabs, LLVM2Lean.IR.FP.fneg, FVM.IEEEFloat.abs, FVM.IEEEFloat.neg,
    FVM.IEEEFloat.signMask]
  by_cases h : x.getLsbD (w - 1)
  · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_twoPow]
    by_cases e : i = w - 1
    · subst e; simp [h, hi]
    · have : ¬ (w - 1 = i) := by omega
      simp [this, hi]
  · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_twoPow]
    by_cases e : i = w - 1
    · subst e; simp at h; simp [h]
    · have : ¬ (w - 1 = i) := by omega
      simp [this, hi]

theorem mem_cons_filter {α} [BEq α] [LawfulBEq α] (d c : α) (cs : List α) (h : c ∈ cs) :
    c ∈ d :: cs.filter (· != d) := by
  by_cases e : c = d
  · exact e ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨h, by simpa using e⟩)

theorem mem_nanRes {nd : LLVM2Lean.IR.NanDefault} {f : LLVM2Lean.IR.FTy} {ins : List (BitVec f.width)} {apf c}
    (h : c ∈ LLVM2Lean.IR.FP.nanCands f ins) : c ∈ (LLVM2Lean.IR.FP.nanRes nd f ins apf).cands := by
  unfold LLVM2Lean.IR.FP.nanRes
  exact mem_cons_filter _ _ _ h

theorem mem_nanCands_of {f : LLVM2Lean.IR.FTy} {ins : List (BitVec f.width)} {p : BitVec f.width}
    (hn : LLVM2Lean.IR.FP.isNaN f p = true)
    (hp : p ∈ LLVM2Lean.IR.FP.preferredNaN f :: (ins.filter (LLVM2Lean.IR.FP.isNaN f)).flatMap (fun x => [x ||| LLVM2Lean.IR.FP.quietMask f, x])) :
    p ∈ LLVM2Lean.IR.FP.nanCands f ins := by
  unfold LLVM2Lean.IR.FP.nanCands
  simp only
  rw [List.mem_eraseDups, List.mem_filter]
  refine ⟨List.mem_flatMap.2 ⟨p, hp, ?_⟩, hn⟩
  rcases self_abs_or p with e | e
  · exact List.mem_cons.2 (Or.inl e)
  · exact List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl e))

theorem mem_nanCands_ins {f : LLVM2Lean.IR.FTy} {ins : List (BitVec f.width)} {x : BitVec f.width}
    (hx : x ∈ ins) (hn : LLVM2Lean.IR.FP.isNaN f x = true) : x ∈ LLVM2Lean.IR.FP.nanCands f ins :=
  mem_nanCands_of hn (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨hx, hn⟩, by simp⟩))

theorem binop_nan_pl64_left (f g : Bits.binary64) (h : Binary.is_nan 53 1024 f = true) :
    (Bits.binop_nan_pl64 f g).1 = f := by
  cases f <;> simp_all [Binary.is_nan, Bits.binop_nan_pl64]
theorem binop_nan_pl64_right (f g : Bits.binary64) (hf : Binary.is_nan 53 1024 f = false)
    (h : Binary.is_nan 53 1024 g = true) : (Bits.binop_nan_pl64 f g).1 = g := by
  cases f <;> cases g <;> simp_all [Binary.is_nan, Bits.binop_nan_pl64]
theorem binop_nan_pl64_none (f g : Bits.binary64) (hf : Binary.is_nan 53 1024 f = false)
    (hg : Binary.is_nan 53 1024 g = false) :
    (Bits.binop_nan_pl64 f g).1 = Bits.default_nan_pl64.1 := by
  cases f <;> cases g <;> simp_all [Binary.is_nan, Bits.binop_nan_pl64]

theorem default64 : Equiv.Bridge.Float.toBits64 Bits.default_nan_pl64.1 =
    (LLVM2Lean.IR.FP.preferredNaN .double : BitVec 64) := by
  apply BitVec.eq_of_toNat_eq; decide
theorem pref64 : LLVM2Lean.IR.FP.isNaN .double (LLVM2Lean.IR.FP.preferredNaN .double) = true := by decide

theorem nan64_mem' (nd : LLVM2Lean.IR.NanDefault) (f g : Bits.binary64) :
    Equiv.Bridge.Float.toBits64 (Bits.binop_nan_pl64 f g).1 ∈ (LLVM2Lean.IR.FP.nanRes nd .double [Equiv.Bridge.Float.toBits64 f, Equiv.Bridge.Float.toBits64 g]).cands := by
  apply mem_nanRes
  cases hf : Binary.is_nan 53 1024 f
  · cases hg : Binary.is_nan 53 1024 g
    · rw [binop_nan_pl64_none f g hf hg, default64]
      exact mem_nanCands_of pref64 List.mem_cons_self
    · rw [binop_nan_pl64_right f g hf hg]
      exact mem_nanCands_ins (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [Equiv.Bridge.Float.isNaN_toBits64, hg])
  · rw [binop_nan_pl64_left f g hf]
    exact mem_nanCands_ins List.mem_cons_self (by rw [Equiv.Bridge.Float.isNaN_toBits64, hf])

theorem binop_nan_pl32_left (f g : Bits.binary32) (h : Binary.is_nan 24 128 f = true) :
    (Bits.binop_nan_pl32 f g).1 = f := by
  cases f <;> simp_all [Binary.is_nan, Bits.binop_nan_pl32]
theorem binop_nan_pl32_right (f g : Bits.binary32) (hf : Binary.is_nan 24 128 f = false)
    (h : Binary.is_nan 24 128 g = true) : (Bits.binop_nan_pl32 f g).1 = g := by
  cases f <;> cases g <;> simp_all [Binary.is_nan, Bits.binop_nan_pl32]
theorem binop_nan_pl32_none (f g : Bits.binary32) (hf : Binary.is_nan 24 128 f = false)
    (hg : Binary.is_nan 24 128 g = false) :
    (Bits.binop_nan_pl32 f g).1 = Bits.default_nan_pl32.1 := by
  cases f <;> cases g <;> simp_all [Binary.is_nan, Bits.binop_nan_pl32]

theorem default32 : Equiv.Bridge.Float.toBits32 Bits.default_nan_pl32.1 =
    (LLVM2Lean.IR.FP.preferredNaN .float : BitVec 32) := by
  apply BitVec.eq_of_toNat_eq; decide
theorem pref32 : LLVM2Lean.IR.FP.isNaN .float (LLVM2Lean.IR.FP.preferredNaN .float) = true := by decide

theorem nan32_mem' (nd : LLVM2Lean.IR.NanDefault) (f g : Bits.binary32) :
    Equiv.Bridge.Float.toBits32 (Bits.binop_nan_pl32 f g).1 ∈ (LLVM2Lean.IR.FP.nanRes nd .float [Equiv.Bridge.Float.toBits32 f, Equiv.Bridge.Float.toBits32 g]).cands := by
  apply mem_nanRes
  cases hf : Binary.is_nan 24 128 f
  · cases hg : Binary.is_nan 24 128 g
    · rw [binop_nan_pl32_none f g hf hg, default32]
      exact mem_nanCands_of pref32 List.mem_cons_self
    · rw [binop_nan_pl32_right f g hf hg]
      exact mem_nanCands_ins (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [Equiv.Bridge.Float.isNaN_toBits32, hg])
  · rw [binop_nan_pl32_left f g hf]
    exact mem_nanCands_ins List.mem_cons_self (by rw [Equiv.Bridge.Float.isNaN_toBits32, hf])

end Proofs

open Proofs

/-! ## Rounding, generic over the format -/

section Generic

variable (spec : Format) (prec emax : Z) [hP : FLX.Prec_gt_0 prec]
  [hE : BinarySingleNaN.Prec_lt_emax prec emax]
  (hprec : prec.toInt = spec.mantissaBits) (hemax : emax.toInt = 2 ^ (spec.exponentBits - 1))

include hprec hemax

/-- **The core rounding.** Flocq's `binary_round_aux` at `mode_NE` of `mx * 2^ex` at location
`lx` (`mx = M ≥ 0`, `ex` at most the canonical exponent) agrees with Lean's `roundWithAccuracy`. -/
theorem round_aux_agree (sx : Bool) (mx ex : Z) (lx : location) (M : Nat) (hm : mx.toInt = M)
    (hinv : ex.toInt ≤ (SpecFloat.fexp prec emax (Z.add (SpecFloat.Zdigits2 mx) ex)).toInt) :
    FVM.IEEEFloat.Agree spec
      (sfToUnpacked (BinarySingleNaN.binary_round_aux prec emax .mode_NE sx mx ex lx))
      (roundWithAccuracy spec (sgn sx) M ex.toInt (accOf lx)) := by
  exact round_aux_agree_p _ _ _ hprec hemax sx mx ex lx M hm hinv

/-- `binary_normalize` at `mode_NE` (zero sign `+`) agrees with Lean's `normalize`. -/
theorem normalize_agree (m e : Z) :
    FVM.IEEEFloat.Agree spec
      (toUnpacked (Binary.binary_normalize prec emax hP hE .mode_NE m e false))
      (UnpackedFloat.normalize spec m.toInt e.toInt .positive) := by
  exact normalize_agree_p _ _ _ hprec hemax m e

/-- Addition at `mode_NE` agrees with Lean's `add`, whatever the NaN function. -/
theorem plus_agree (nan : Binary.binary_float prec emax → Binary.binary_float prec emax →
      {x : Binary.binary_float prec emax // Binary.is_nan prec emax x = true})
    (x y : Binary.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (toUnpacked (Binary.Bplus prec emax hP hE nan .mode_NE x y))
      (UnpackedFloat.add spec (toUnpacked x) (toUnpacked y)) := by
  exact plus_agree_p _ _ _ hprec hemax nan x y

/-- Subtraction at `mode_NE` agrees with Lean's `sub`. -/
theorem minus_agree (nan : Binary.binary_float prec emax → Binary.binary_float prec emax →
      {x : Binary.binary_float prec emax // Binary.is_nan prec emax x = true})
    (x y : Binary.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (toUnpacked (Binary.Bminus prec emax hP hE nan .mode_NE x y))
      (UnpackedFloat.sub spec (toUnpacked x) (toUnpacked y)) := by
  exact minus_agree_p _ _ _ hprec hemax nan x y

/-- Multiplication at `mode_NE` agrees with Lean's `mul`. -/
theorem mult_agree (nan : Binary.binary_float prec emax → Binary.binary_float prec emax →
      {x : Binary.binary_float prec emax // Binary.is_nan prec emax x = true})
    (x y : Binary.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (toUnpacked (Binary.Bmult prec emax hP hE nan .mode_NE x y))
      (UnpackedFloat.mul spec (toUnpacked x) (toUnpacked y)) := by
  exact mult_agree_p _ _ _ hprec hemax nan x y

/-- Division at `mode_NE` agrees with Lean's `div`. -/
theorem div_agree (nan : Binary.binary_float prec emax → Binary.binary_float prec emax →
      {x : Binary.binary_float prec emax // Binary.is_nan prec emax x = true})
    (x y : Binary.binary_float prec emax) :
    FVM.IEEEFloat.Agree spec (toUnpacked (Binary.Bdiv prec emax hP hE nan .mode_NE x y))
      (UnpackedFloat.div spec (toUnpacked x) (toUnpacked y)) := by
  exact div_agree_p _ _ _ hprec hemax nan x y

end Generic

/-! ## Encodings -/

/-- On a non-NaN `double`, Lean's `pack` of its value is Flocq's encoding. -/
theorem pack_toUnpacked64 (f : Bits.binary64) (hf : Binary.is_nan 53 1024 f = false) :
    LLVM2Lean.IR.FP.pack .double (toUnpacked f) = toBits64 f := by
  exact pack_toUnpacked64_p f hf

/-- On a non-NaN `float`, Lean's `pack` of its value is Flocq's encoding. -/
theorem pack_toUnpacked32 (f : Bits.binary32) (hf : Binary.is_nan 24 128 f = false) :
    LLVM2Lean.IR.FP.pack .float (toUnpacked f) = toBits32 f := by
  exact pack_toUnpacked32_p f hf

/-! ## The per-operation lemmas: `FBinOp.bits` against Vellvm's operations -/

/-- **`double`.** LLVM2Lean's result on the encodings of `f`, `g` is the encoding of Vellvm's when
that is not a NaN; when it is a NaN, LLVM2Lean's is its NaN result `FP.nanRes` (whatever `nd`). -/
theorem bits64 (op : AOp) (nd : LLVM2Lean.IR.NanDefault) (f g : Bits.binary64) :
    LLVM2Lean.IR.FBinOp.bits op.l nd .double (toBits64 f) (toBits64 g) =
      if Binary.is_nan 53 1024 (op.v64 f g) then
        LLVM2Lean.IR.FP.nanRes nd .double [toBits64 f, toBits64 g]
      else .bits (toBits64 (op.v64 f g)) := by
  exact bits64_p op nd f g

/-- **`float`.** The same at 32 bits. -/
theorem bits32 (op : AOp) (nd : LLVM2Lean.IR.NanDefault) (f g : Bits.binary32) :
    LLVM2Lean.IR.FBinOp.bits op.l nd .float (toBits32 f) (toBits32 g) =
      if Binary.is_nan 24 128 (op.v32 f g) then
        LLVM2Lean.IR.FP.nanRes nd .float [toBits32 f, toBits32 g]
      else .bits (toBits32 (op.v32 f g)) := by
  exact bits32_p op nd f g

/-- Vellvm's NaN result at `double` is `binop_nan_pl64`: the first NaN operand (sign and payload
kept, not quieted), else the default NaN (`+`, payload `2^51`: bits `0x7FF8000000000000`). -/
theorem nan64 (op : AOp) (f g : Bits.binary64) (h : Binary.is_nan 53 1024 (op.v64 f g) = true) :
    op.v64 f g = (Bits.binop_nan_pl64 f g).1 := by
  exact nan64_p op f g h

/-- The same at `float` (`binop_nan_pl32`, default bits `0x7FC00000`). -/
theorem nan32 (op : AOp) (f g : Bits.binary32) (h : Binary.is_nan 24 128 (op.v32 f g) = true) :
    op.v32 f g = (Bits.binop_nan_pl32 f g).1 := by
  exact nan32_p op f g h

/-- A NaN result has a NaN operand or is an invalid operation of Lean's (`∞ - ∞`, `0 * ∞`, `0 / 0`,
`∞ / ∞`): exactly when Lean's operation on the values is `notANumber`. -/
theorem isNaN64_iff (op : AOp) (f g : Bits.binary64) :
    Binary.is_nan 53 1024 (op.v64 f g) = true ↔
      op.u Format.binary64 (toUnpacked f) (toUnpacked g) = .notANumber := by
  exact isNaN64_iff_p op f g

theorem isNaN32_iff (op : AOp) (f g : Bits.binary32) :
    Binary.is_nan 24 128 (op.v32 f g) = true ↔
      op.u Format.binary32 (toUnpacked f) (toUnpacked g) = .notANumber := by
  exact isNaN32_iff_p op f g

/-- **Vellvm's NaN is one of LLVM2Lean's.** When Vellvm's `double` operation returns a NaN
(`nan64`: `binop_nan_pl64 f g`), its encoding is among the candidates of LLVM2Lean's NaN result
(`bits64`), for either `nd`. Not necessarily the default (index 0, `Orc.zero`'s pick): an E3 fact. -/
theorem nan64_mem (nd : LLVM2Lean.IR.NanDefault) (f g : Bits.binary64) :
    toBits64 (Bits.binop_nan_pl64 f g).1 ∈
      (LLVM2Lean.IR.FP.nanRes nd .double [toBits64 f, toBits64 g]).cands := by
  exact nan64_mem' nd f g

/-- The same at `float`. -/
theorem nan32_mem (nd : LLVM2Lean.IR.NanDefault) (f g : Bits.binary32) :
    toBits32 (Bits.binop_nan_pl32 f g).1 ∈
      (LLVM2Lean.IR.FP.nanRes nd .float [toBits32 f, toBits32 g]).cands := by
  exact nan32_mem' nd f g

/-! ## Non-vacuity (corpus) and mutations

`tests/llvm-arith/float/float_fdiv.ll` (Vellvm's corpus): `fdiv float 1.0, 1024.0`, then
`fmul float %frac, 0x3FCC71C720000000` (the `float` `0x3E638E39`). -/

/-- `fdiv float 1.0, 1024.0 = 2^-10` (`0x3A800000`), on both sides. -/
example : LLVM2Lean.IR.FBinOp.bits .fdiv .preferred .float 0x3F800000#32 0x44800000#32 =
    .bits 0x3A800000#32 ∧
    toBits32 (AOp.v32 .div (Equiv.Bridge.Float.ofBits32 0x3F800000#32)
      (Equiv.Bridge.Float.ofBits32 0x44800000#32)) = 0x3A800000#32 := by
  exact ⟨by decide, by decide⟩

/-- Mutation: the result with the last bit flipped is not Vellvm's. -/
example : toBits32 (AOp.v32 .div (Equiv.Bridge.Float.ofBits32 0x3F800000#32)
      (Equiv.Bridge.Float.ofBits32 0x44800000#32)) ≠ 0x3A800001#32 := by
  decide

/-! NaN branch: `fadd double sNaN(payload 1), 1.0`. Vellvm returns the operand, unquieted
(`0x7FF0000000000001`); LLVM2Lean's result is a NaN whose candidates contain it, while its default at
`.preferred` is the preferred NaN `0x7FF8…0`. Mutation: the NaN branch replaced by `.bits` of
Vellvm's result is not LLVM2Lean's. Overflow: `DBL_MAX + DBL_MAX = +∞` on both sides. -/

example : ((LLVM2Lean.IR.FBinOp.bits .fadd .preferred .double 0x7FF0000000000001#64 0x3FF0000000000000#64).isNaN && (LLVM2Lean.IR.FBinOp.bits .fadd .preferred .double 0x7FF0000000000001#64 0x3FF0000000000000#64).cands.contains 0x7FF0000000000001#64 &&
    (LLVM2Lean.IR.FBinOp.bits .fadd .preferred .double 0x7FF0000000000001#64 0x3FF0000000000000#64).dflt == 0x7FF8000000000000#64) = true := by decide
example : LLVM2Lean.IR.FBinOp.bits .fadd .preferred .double 0x7FF0000000000001#64 0x3FF0000000000000#64 ≠ .bits 0x7FF0000000000001#64 := by decide
example : Equiv.Bridge.Float.toBits64 (AOp.v64 .add (Equiv.Bridge.Float.ofBits64 0x7FF0000000000001#64) (Equiv.Bridge.Float.ofBits64 0x3FF0000000000000#64)) = 0x7FF0000000000001#64 := by decide
example : Equiv.Bridge.Float.toBits64 (AOp.v64 .add (Equiv.Bridge.Float.ofBits64 0x7FEFFFFFFFFFFFFF#64) (Equiv.Bridge.Float.ofBits64 0x7FEFFFFFFFFFFFFF#64)) = 0x7FF0000000000000#64 := by decide
example : LLVM2Lean.IR.FBinOp.bits .fadd .preferred .double 0x7FEFFFFFFFFFFFFF#64 0x7FEFFFFFFFFFFFFF#64 = .bits 0x7FF0000000000000#64 := by decide

end Equiv.Ops.FloatRound
