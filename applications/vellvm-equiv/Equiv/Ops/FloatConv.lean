import Equiv.Ops.Float
import LLVM2Lean.Kit.Values.Float
import Equiv.Differences.D0011Conv
import Equiv.Differences.D0033All

/-!
# Floating-point conversions: `fpext`, `fptrunc`, `uitofp`, `sitofp`, `fptoui`, `fptosi`

Vellvm: `convert_pure` (`Vellvm/Semantics/Operations/Conversion.lean:226`) on scalars, through
`convert_pure_base` (`:113-196`):
* `Uitofp nneg` (`:113-134`): `Float32.of_intu (repr 32 (unsigned x))` / `Float.of_longu (repr 64 …)`,
  poison when `nneg` and `x` is negative as a signed integer; `Sitofp` (`:136-148`):
  `of_int (repr 32 (signed x))` / `of_long (repr 64 …)`. Vellvm **wraps** the integer to 32 / 64 bits
  before rounding (D-0033).
* `Fptoui` / `Fptosi` (`:150-176`): `ZofB_range f 0 max_unsigned` / `[min_signed, max_signed]`
  (`Vellvm/Numeric/IEEE754_extra.lean:122-134`), poison when out of range, a NaN or an infinity.
* `Fpext fs` / `Fptrunc fs` (`:178-196`): `float_to_double` / `double_to_float` (Flocq `Bconv` at
  `mode_NE`, NaNs by `of_single_nan` / `to_single_nan`, `Vellvm/Numeric/Floats.lean:209-226`, `:320-322`).
  Vellvm ignores the fast-math flags `fs`. The statements quantify Vellvm's `fs` and LLVM2Lean's `fl`
  separately; the correspondence ties them to the same instruction, which is harmless here because
  Vellvm reads neither `fs` nor any flag of `uitofp`/`sitofp`/`fptoui`/`fptosi`.

LLVM2Lean: `fcastVal` (`LLVM2Lean/IR/Sem/Float.lean:259-291`) in `MG H`, run at an oracle by `runMG`
(`Equiv/Ops/MG.lean`): `fpcastCands` (`FP.fpcast`, `IEEEFloat.convert … .rne`) picked by the oracle;
`FP.fptoi` (`IEEEFloat.toInt … .rtz`) and `itofpVal` (`FP.itofp`, `IEEEFloat.ofInt … .rne`),
deterministic; with `nsz`, `itofpCands` (both zeros for the input `0`).

Values by `ValRel`, results by `ResultRel.Strict` (`Equiv/Ops/Result.lean`), as in
`Equiv/Ops/Float.lean`.

## Statements (evidence kind in each docstring)

* `fpext_agree` (**E1**), `fptrunc_agree` (**E1**): any fast-math flags but `nsz` and `ninf` (`nnan`
  is inert on a non-NaN operand, the others are never read), on a non-NaN operand
  (poison included), LLVM2Lean's result at **every** oracle is related to Vellvm's.
* `fpext_reach`, `fptrunc_reach` (**E3**): with `nsz` allowed and `nnan` / `ninf` excluded (D-0034),
  for **every** operand, NaNs included, some oracle gives a related result. On a NaN operand E1 fails
  at `Orc.zero`: that is **D-0011** (both-allowed), characterised exactly in
  `Equiv/Differences/D0011Conv.lean` (`ext_det_iff`, `trunc_det_iff`, `*_oracle_iff`), not weakened here.
* `itofp_agree_iff` (**E1 characterisation**): `uitofp` / `sitofp` to `float` / `double` from any width,
  any flags but `nsz` (`ninf` only matters out of range): related at every oracle **iff** the operand is in the 32-bit (`float`) / 64-bit (`double`)
  range Vellvm wraps to (`D0033.disagrees … = false`), or `nneg` makes both sides poison. Outside the
  range the two sides differ at every oracle: **D-0033** (V-deviation), from `D0033All.itofp_agree_iff`.
  `itofp_poison` (**E1**): a poison operand gives poison on both sides.
* `itofp_reach` (**E3**): any flags, `nsz` included (LLVM2Lean then also offers `-0.0` for the input
  `0`), in range (`ninf` is inert there: `|x| < 2^64` is finite in both formats): some oracle gives Vellvm's result.
* `fptoi_agree` (**E1**): `fptoui` / `fptosi` from `float` / `double` to any `iN`, any flags, every
  operand: NaN, infinities and out-of-range values are poison on both sides, otherwise both truncate
  toward zero (`ZofB` against `roundToInteger .rtz`). No difference is claimed or needed here.

## Scope

* Vectors (`convert_pure` on `DTYPE_Array true`).
* `half`, `bfloat`, `fp128`, `x86_fp80`: Vellvm has no values of these formats, so no operand is
  `ValRel`-related at them; `fptrunc`/`fpext` between `float` and `double` is the only pair.
* `fpext`/`fptrunc` with `nnan`/`ninf`: D-0034 (Vellvm ignores them, LLVM2Lean returns poison).

Status: **proved**, axioms `propext`, `Classical.choice`, `Quot.sound` only (no `sorry`,
`native_decide` or `bv_decide`). Section `Examples` (by `decide`): `fptrunc` at the `float`
overflow boundary, the largest finite value, the least subnormal and the zero below it, on both
sides; `fptoui`/`fptosi` out of range, truncation and `i1`; the D-0033 boundary `uitofp i33`
4294967297 / 4294967295; `uitofp nneg i8 -1` (poison on both sides); the `float` sNaN `0x7FA00000`
under `fpext` (E3 reached, `Orc.zero` not: D-0011); and mutations (`≠`) that `decide` refutes.
-/

namespace Equiv.Ops.FConv

open Equiv.Bridge
open Equiv.Bridge.Float (toBits64 toBits32 ofBits64 ofBits32)
open Equiv.Ops (runMG)
open Equiv.Ops.FOps (dtD dtF)
open Vellvm.Numeric
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst (fast_math pure_conversion)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open Vellvm.Semantics.Operations.Conversion (convert_pure)
open LLVM2Lean.IR (MG StG LHeap Outcome Val PVal FpCfg FFlags FTy fcastVal)

attribute [local instance] IPZ IPZTheory
local instance : Vellvm.Semantics.Interfaces.Params.Params :=
  @Vellvm.Semantics.Implementations.ParamsV.ParamsV IPZ IPZTheory

/-- The integer type `iN` as a `dtyp`. -/
abbrev dtI (sz : positive) : dtyp := .DTYPE_Base (.DTYPE_I sz)

/-- The operand is a defined `float` NaN. -/
def NaN32 (v : dvalue) : Prop :=
  ∃ f, v = .DVALUE_Base (.DVALUE_Float f) ∧ Binary.is_nan 24 128 f = true

/-- The operand is a defined `double` NaN. -/
def NaN64 (v : dvalue) : Prop :=
  ∃ f, v = .DVALUE_Base (.DVALUE_Double f) ∧ Binary.is_nan 53 1024 f = true

/-- The `float` / `double` (`dbl`) type on each side. -/
abbrev dtFP (dbl : Bool) : dtyp := if dbl then dtD else dtF
abbrev fty (dbl : Bool) : FTy := if dbl then .double else .float

/-- Vellvm's `uitofp nneg` / `sitofp` (`signed`). -/
def vItofp (signed nneg : Bool) : pure_conversion := if signed then .Sitofp else .Uitofp nneg
/-- Vellvm's `fptosi` / `fptoui` (`signed`). -/
def vFptoi (signed : Bool) : pure_conversion := if signed then .Fptosi else .Fptoui
/-- LLVM2Lean's `uitofp` / `sitofp`. -/
def lItofp (signed : Bool) : LLVM2Lean.IR.FCastOp := if signed then .sitofp else .uitofp
/-- LLVM2Lean's `fptosi` / `fptoui`. -/
def lFptoi (signed : Bool) : LLVM2Lean.IR.FCastOp := if signed then .fptosi else .fptoui

/-- The integer an `iN` operand denotes for `signed` / unsigned conversion. -/
def intOf (signed : Bool) (sz : positive) (i : Integers.bit_int sz) : Int :=
  if signed then (Integers.signed sz i).toInt else (Integers.unsigned sz i).toInt

section Statements
variable {H : Type} [LHeap H]

/-! ## Lemmas -/

theorem fcastVal_fptoi_run (fp : FpCfg) (signed : Bool) (fl : FFlags) (nneg : Bool) (src : FTy) (w : Nat)
    (hs : src.arith = true) (x : PVal src.width) (o : FVM.Orc) (s : StG H) :
    runMG o (fcastVal fp (lFptoi signed) fl nneg (.fp src) (.int w) (.int src.width x)) s
      = .ok (.int w (match x with
          | .val x => match LLVM2Lean.IR.FP.fptoi signed w src x with
            | some r => .val r
            | none => .poison
          | .poison => .poison)) := by
  have hf' : (!src.arith) = false := by simp [hs]
  cases signed <;>
  · simp only [lFptoi, ↓reduceIte, fcastVal, hf', LLVM2Lean.IR.Val.asInt_int, Bool.false_eq_true, ite_false, pure_bind]
    cases x <;> rfl

theorem fcastVal_itofp_run (fp : FpCfg) (signed : Bool) (fl : FFlags) (hnsz : fl.nsz = false) (nneg : Bool) (dst : FTy) (w : Nat)
    (hd : dst.arith = true) (x : PVal w) (o : FVM.Orc) (s : StG H) :
    runMG o (fcastVal fp (lItofp signed) fl nneg (.int w) (.fp dst) (.int w x)) s
      = .ok (.int dst.width (match x with
          | .val x => LLVM2Lean.IR.itofpVal signed (nneg && !signed) fl dst x
          | .poison => .poison)) := by
  have hf' : (!dst.arith) = false := by simp [hd]
  cases signed <;>
  · simp only [lItofp, ↓reduceIte, fcastVal, hf', hnsz, LLVM2Lean.IR.Val.asInt_int, Bool.false_eq_true, ite_false, pure_bind]
    cases x <;> rfl

open Float.Model (UnpackedFloat)
theorem pz (e : positive) : (Z.pow_pos (Zpos (xO xH)) e).toInt = 2 ^ e.toNat := by
  have := SpecFloat.Aux.pow2_toInt (Zpos e) (by simp; exact positive.toNat_pos e)
  simp only [Z.pow] at this; rw [this]; simp

theorem zofb_finite {prec emax : Z} (s : Bool) (m : positive) (e : Z) (h) :
    ∃ z, Vellvm.Numeric.IEEE754_extra.ZofB prec emax (.B754_finite s m e h) = some z ∧
      z.toInt = Float.Model.UnpackedFloat.roundToInt (if s then .negative else .positive) m.toNat e.toInt := by
  rw [LLVMKit.Values.roundToInt_eq]
  have hs : ∀ z : Z, (SpecFloat.cond_Zopp s z).toInt =
      (if s then Float.Model.UnpackedFloat.Sign.negative else .positive).apply z.toInt := by
    intro z; cases s <;> simp [SpecFloat.cond_Zopp, Float.Model.UnpackedFloat.Sign.apply, Z.toInt_opp]
  have hp := positive.toNat_pos m
  cases e with
  | Z0 => exact ⟨_, rfl, by rw [hs]; simp⟩
  | Zpos p =>
    refine ⟨_, rfl, ?_⟩
    rw [Z.toInt_mul, hs]
    cases s <;> simp [Float.Model.UnpackedFloat.Sign.apply, Zaux.radix2, pz, Int.neg_mul]
  | Zneg p =>
    refine ⟨_, rfl, ?_⟩
    rw [hs, Equiv.Bridge.Num.Z_div_toInt_of_nonneg _ _ (by simp only [Zaux.radix2, pz]; exact Int.le_of_lt (Int.pow_pos (by decide)))]
    simp [Zaux.radix2, pz]

/-- LLVM2Lean's `fptoi` on the unpacked form (`FP.fptoi_core`'s right-hand side). -/
def lfp (signed : Bool) (w : Nat) : Float.Model.UnpackedFloat → Option (BitVec w)
  | .zero _ => some 0
  | .finite s m e _ =>
    let n := Float.Model.UnpackedFloat.roundToInt s m e
    let fits := if signed then -((2 : Int) ^ (w - 1)) ≤ n ∧ n < (2 : Int) ^ (w - 1)
      else 0 ≤ n ∧ n < (2 : Int) ^ w
    if fits then some (BitVec.ofInt w n) else none
  | _ => none

theorem fptoi_lfp (signed : Bool) (w : Nat) (f : FTy) (x : BitVec f.width) :
    LLVM2Lean.IR.FP.fptoi signed w f x = lfp signed w (LLVM2Lean.IR.FP.unpack f x) := by
  rw [LLVM2Lean.IR.FP.fptoi_core]; rcases LLVM2Lean.IR.FP.unpack f x with _ | _ | _ | _ <;> rfl

theorem zofb_range_lfp {prec emax : Z} (f : Binary.binary_float prec emax) (signed : Bool) (sz : positive) :
    lfp signed sz.toNat (Equiv.Bridge.Float.toUnpacked f) =
      (IEEE754_extra.ZofB_range prec emax f (if signed then Integers.min_signed sz else (0 : Z))
        (if signed then Integers.max_signed sz else Integers.max_unsigned sz)).map
        (fun z => BitVec.ofInt sz.toNat z.toInt) := by
  have hp := positive.toNat_pos sz
  have hlo : (if signed then Integers.min_signed sz else (0 : Z)).toInt =
      if signed then -2 ^ (sz.toNat - 1) else 0 := by
    cases signed <;> simp [Equiv.Bridge.Int.min_signed_toInt]
  have hhi : (if signed then Integers.max_signed sz else Integers.max_unsigned sz).toInt =
      if signed then 2 ^ (sz.toNat - 1) - 1 else 2 ^ sz.toNat - 1 := by
    cases signed <;> simp [Equiv.Bridge.Int.max_signed_toInt, Equiv.Bridge.Int.max_unsigned_toInt]
  have hrange : ∀ z : Z, (Z.leb (if signed then Integers.min_signed sz else (0 : Z)) z &&
      Z.leb z (if signed then Integers.max_signed sz else Integers.max_unsigned sz)) = true ↔
      (if signed then -((2 : Int) ^ (sz.toNat - 1)) ≤ z.toInt ∧ z.toInt < (2 : Int) ^ (sz.toNat - 1)
        else 0 ≤ z.toInt ∧ z.toInt < (2 : Int) ^ sz.toNat) := by
    intro z
    rw [Bool.and_eq_true, Z.leb_iff_toInt, Z.leb_iff_toInt, hlo, hhi]
    cases signed <;> simp <;> omega
  cases f with
  | B754_nan => rfl
  | B754_infinity => rfl
  | B754_zero b =>
    have h0 := (hrange Z0).2 (by
      have : (0:Int) < 2 ^ (sz.toNat - 1) := Int.pow_pos (by decide)
      have : (0:Int) < 2 ^ sz.toNat := Int.pow_pos (by decide)
      cases signed <;> simp <;> omega)
    simp only [Equiv.Bridge.Float.toUnpacked, lfp, IEEE754_extra.ZofB_range, IEEE754_extra.ZofB, h0,
      ite_true, Option.map_some]
    rfl
  | B754_finite b m e hb =>
    obtain ⟨z, hz, hzi⟩ := zofb_finite (prec := prec) (emax := emax) b m e hb
    simp only [Equiv.Bridge.Float.toUnpacked, lfp, IEEE754_extra.ZofB_range, hz]
    rw [← hzi]
    by_cases hr : (if signed then -((2 : Int) ^ (sz.toNat - 1)) ≤ z.toInt ∧ z.toInt < (2 : Int) ^ (sz.toNat - 1)
        else 0 ≤ z.toInt ∧ z.toInt < (2 : Int) ^ sz.toNat)
    · rw [if_pos hr, if_pos ((hrange z).2 hr)]; rfl
    · rw [if_neg hr, if_neg (fun h => hr ((hrange z).1 h))]; rfl


section ItofpRange
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open Equiv.Differences.D0033All
theorem rb_exp (spec : Format) (z : Int) (hz : z.natAbs < 2 ^ 64)
    (h1 : 66 + spec.exponentBias < 2 ^ spec.exponentBits)
    (h2 : spec.exponentBias + spec.mantissaBitsWithoutImplicit + 2 < 2 ^ spec.exponentBits) :
    Rb spec z / 2 ^ spec.mantissaBitsWithoutImplicit % 2 ^ spec.exponentBits ≠ 2 ^ spec.exponentBits - 1 := by
  obtain ⟨hpd, heb, hb1⟩ := fmt_facts spec
  have key : ∀ (s : Sign) (N : Nat), 0 < N → N < 2 ^ 64 →
      (UnpackedFloat.pack spec (round spec s N 0)).toNat / 2 ^ spec.mantissaBitsWithoutImplicit
        % 2 ^ spec.exponentBits ≠ 2 ^ spec.exponentBits - 1 := by
    intro s N hN hN2
    obtain ⟨m, e, hm, hr, a1, a2, a3, a4⟩ := round_int spec s N hN
    have hp1 : spec.mantissaBits - 1 = spec.mantissaBitsWithoutImplicit := by omega
    rw [hp1] at a1; rw [hpd] at a2
    have hL : N.log2 < 64 := by
      have := (Nat.log2_lt (by omega)).2 hN2; exact this
    have hB : (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat + 2 < 2 ^ spec.exponentBits := by
      by_cases he : 0 ≤ e
      · obtain ⟨-, -, b2, -⟩ := a4 he
        have : 2 ^ (spec.mantissaBitsWithoutImplicit + e.toNat) ≤ 2 ^ (N.log2 + 1) := by
          rw [Nat.pow_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ a1) b2
        have := (Nat.pow_le_pow_iff_right (by decide)).1 this
        have : (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat =
            e.toNat + spec.exponentBias + spec.mantissaBitsWithoutImplicit := by omega
        omega
      · omega
    rw [hr, pack_fin spec s m e hm a1 a2, if_neg (by omega)]
    generalize hBv : (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat = B at hB
    have hq : 0 < 2 ^ spec.mantissaBitsWithoutImplicit := Nat.pow_pos (by decide)
    have hr1 : m - 2 ^ spec.mantissaBitsWithoutImplicit < 2 ^ spec.mantissaBitsWithoutImplicit := by
      rw [Nat.pow_succ] at a2; omega
    rw [Nat.pow_add]
    generalize 2 ^ spec.mantissaBitsWithoutImplicit = Q at *
    generalize 2 ^ spec.exponentBits = P at *
    generalize s.toBitVec.toNat = S
    have hX : S * (P * Q) + (B * Q + (m - Q)) = (m - Q) + Q * (S * P + B) := by
      rw [Nat.mul_add Q, Nat.mul_comm Q (S * P), Nat.mul_assoc, Nat.mul_comm Q B]; omega
    rw [hX, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr1, Nat.zero_add, Nat.mul_comm,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  rcases Int.lt_trichotomy z 0 with h | h | h
  · rw [Rb_neg spec z h]; exact key _ _ (by omega) (by omega)
  · subst h; rw [Rb_zero]; simp; have : 2 ≤ 2 ^ spec.exponentBits := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := spec.he; omega)
    omega
  · rw [Rb_pos spec z h]; exact key _ _ (by omega) (by omega)

theorem inf_bits (f : LLVM2Lean.IR.FTy) (b : BitVec f.width) (h : LLVM2Lean.IR.FP.isInf f b = true) :
    b.toNat / 2 ^ f.fmt.mantissaBitsWithoutImplicit % 2 ^ f.fmt.exponentBits = 2 ^ f.fmt.exponentBits - 1 := by
  simp only [LLVM2Lean.IR.FP.isInf, FVM.IEEEFloat.isInf, FVM.IEEEFloat.expField, Bool.and_eq_true, beq_iff_eq] at h
  have h2 := congrArg BitVec.toNat h.1
  rw [BitVec.toNat_neg] at h2
  simp only [UnpackedFloat.unpackExponent, BitVec.extractLsb'_toNat, LLVM2Lean.IR.FP.core, BitVec.toNat_cast,
    Nat.shiftRight_eq_div_pow] at h2
  rw [h2]
  have : 1 < 2 ^ f.fmt.exponentBits := Nat.one_lt_two_pow (by have := f.fmt.he; omega)
  rw [show BitVec.toNat (1 : BitVec f.fmt.exponentBits) = 1 from by
    show 1 % 2 ^ f.fmt.exponentBits = 1; exact Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]

theorem itofp_not_inf (signed dbl : Bool) {w : Nat} (x : BitVec w)
    (hx : (if signed then x.toInt else (x.toNat : Int)).natAbs < 2 ^ 64) :
    LLVM2Lean.IR.FP.isInf (if dbl then .double else .float) (LLVM2Lean.IR.FP.itofp signed (if dbl then .double else .float) x) = false := by
  cases hi : LLVM2Lean.IR.FP.isInf (if dbl then .double else .float) (LLVM2Lean.IR.FP.itofp signed (if dbl then .double else .float) x)
  · rfl
  have h2 := inf_bits _ _ hi
  have hb := l_bits (if dbl then .double else .float) (if signed then x.toInt else (x.toNat : Int))
  simp only [LLVM2Lean.IR.FP.itofp] at h2
  rw [hb] at h2
  cases dbl
  · exact absurd h2 (rb_exp Format.binary32 _ hx (by decide) (by decide))
  · exact absurd h2 (rb_exp Format.binary64 _ hx (by decide) (by decide))
end ItofpRange

theorem pos_succ (sz : positive) : Pos.of_succ_nat (sz.toNat - 1) = sz :=
  Pos.toNat_inj (by rw [Equiv.Bridge.Num.Pos_of_succ_nat_toNat]; have := Pos.toNat_pos sz; omega)

theorem repr_intOf (signed : Bool) (sz : positive) (i : Integers.bit_int sz) :
    Integers.repr sz (Z.ofInt (intOf signed sz i)) = i := by
  apply (Equiv.Bridge.Int.toBV_inj sz).1
  rw [Equiv.Bridge.Int.toBV_repr, Z.toInt_ofInt]
  cases signed
  · simp [intOf, Equiv.Bridge.Int.unsigned_toInt]
  · simp [intOf, Equiv.Bridge.Int.signed_toInt]

theorem ofInt_intOf (signed : Bool) (sz : positive) (i : Integers.bit_int sz) :
    BitVec.ofInt sz.toNat (intOf signed sz i) = Equiv.Bridge.Int.toBV sz i := by
  have := congrArg (Equiv.Bridge.Int.toBV sz) (repr_intOf signed sz i)
  rw [Equiv.Bridge.Int.toBV_repr, Z.toInt_ofInt] at this
  exact this

theorem msb_iff (sz : positive) (i : Integers.bit_int sz) :
    Z.ltb (Integers.signed sz i) Z0 = (Equiv.Bridge.Int.toBV sz i).msb := by
  rw [Equiv.Bridge.Num.Z_ltb_toInt, Equiv.Bridge.Int.signed_toInt]
  have : (Z0 : Z).toInt = 0 := rfl
  rw [this, BitVec.msb_eq_toInt]

theorem inRange_intOf (signed : Bool) (sz : positive) (i : Integers.bit_int sz) :
    Equiv.Differences.D0033.InRange signed sz.toNat (intOf signed sz i) := by
  have hp := Pos.toNat_pos sz
  cases signed
  · simp only [Equiv.Differences.D0033.InRange, intOf, Equiv.Bridge.Int.unsigned_toInt]
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨by omega, by exact_mod_cast (Equiv.Bridge.Int.toBV sz i).isLt⟩
  · simp only [Equiv.Differences.D0033.InRange, intOf, Equiv.Bridge.Int.signed_toInt, ite_true]
    exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩


open Vellvm.Semantics.Operations Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues in
theorem vBits_eq (signed dbl : Bool) (sz : positive) (i : Integers.bit_int sz) :
    Equiv.Differences.D0033.vBits signed dbl sz.toNat (intOf signed sz i) =
      match convert_pure_base (if signed then Sitofp else Uitofp false) (DTYPE_I sz) (DVALUE_I sz i)
          (DTYPE_FP (if dbl then FP_double else FP_float)) with
      | .raise_ret (DVALUE_Float f) => some (toBits32 f).toNat
      | .raise_ret (DVALUE_Double f) => some (toBits64 f).toNat
      | _ => none := by
  have h := repr_intOf signed sz i
  unfold Equiv.Differences.D0033.vBits
  generalize hz : Z.ofInt (intOf signed sz i) = z at h
  have hp := pos_succ sz
  generalize Pos.of_succ_nat (sz.toNat - 1) = p at hp
  subst hp; subst h; rfl


theorem strict_core32 (ι : PtrMap) (b : Bool) (F : Bits.binary32) (r : BitVec 32) (fl : FFlags) (D : Prop)
    (hD : (toBits32 F).toNat = r.toNat ↔ D) (hinf : D → LLVM2Lean.IR.FP.isInf .float r = false)
    (rv : Vellvm.Semantics.EOU.EOU dvalue)
    (hV : rv = if b then .raise_ret (.DVALUE_Base .DVALUE_Poison) else .raise_ret (.DVALUE_Base (.DVALUE_Float F)))
    (v : PVal 32) (hv : v = if b then .poison else
        if fl.ninf && LLVM2Lean.IR.FP.isInf .float r then .poison else .val r) :
    ResultRel.Strict ι dtF rv (.ok (.int 32 v)) ↔ b = true ∨ D := by
  subst hV hv
  cases b
  · simp only [Bool.false_eq_true, ite_false, false_or]
    constructor
    · intro h
      cases h with
      | val _ _ hr =>
        split at hr
        · cases hr
        · cases hr; exact hD.1 rfl
    · intro hd
      rw [hinf hd, Bool.and_false, if_neg (by simp)]
      have : r = toBits32 F := BitVec.eq_of_toNat_eq (hD.2 hd).symm
      subst this; exact .val _ _ (.float F)
  · simp only [ite_true, true_or, iff_true]
    exact .val _ _ (.poison dtF (.fp .float) rfl)

theorem strict_core64 (ι : PtrMap) (b : Bool) (F : Bits.binary64) (r : BitVec 64) (fl : FFlags) (D : Prop)
    (hD : (toBits64 F).toNat = r.toNat ↔ D) (hinf : D → LLVM2Lean.IR.FP.isInf .double r = false)
    (rv : Vellvm.Semantics.EOU.EOU dvalue)
    (hV : rv = if b then .raise_ret (.DVALUE_Base .DVALUE_Poison) else .raise_ret (.DVALUE_Base (.DVALUE_Double F)))
    (v : PVal 64) (hv : v = if b then .poison else
        if fl.ninf && LLVM2Lean.IR.FP.isInf .double r then .poison else .val r) :
    ResultRel.Strict ι dtD rv (.ok (.int 64 v)) ↔ b = true ∨ D := by
  subst hV hv
  cases b
  · simp only [Bool.false_eq_true, ite_false, false_or]
    constructor
    · intro h
      cases h with
      | val _ _ hr =>
        split at hr
        · cases hr
        · cases hr; exact hD.1 rfl
    · intro hd
      rw [hinf hd, Bool.and_false, if_neg (by simp)]
      have : r = toBits64 F := BitVec.eq_of_toNat_eq (hD.2 hd).symm
      subst this; exact .val _ _ (.double F)
  · simp only [ite_true, true_or, iff_true]
    exact .val _ _ (.poison dtD (.fp .double) rfl)

theorem pickRes_itofp (signed nn : Bool) (fl : FFlags) (d : FTy) {w : Nat} (x : BitVec w) :
    Equiv.Ops.PickRes (LLVM2Lean.IR.itofpCands signed nn fl d x) (LLVM2Lean.IR.itofpVal signed nn fl d x) := by
  unfold LLVM2Lean.IR.itofpCands
  split
  · rename_i h; exact .inl ⟨rfl, h⟩
  · rename_i r h; rw [h]; exact .inr ⟨r, by split <;> simp, rfl⟩

section ConvHelpers
open Float.Model (UnpackedFloat Format)
open Equiv.Ops.FloatRound.Proofs

/-- Flocq's `Bconv … mode_NE` on a non-NaN agrees with FVM's conversion core (`FP.fpcast_core`). -/
theorem bconv_agree {p1 e1 p2 e2 : Z} (spec : Format) (hprec : p2.toInt = spec.mantissaBits)
    (hemax : e2.toInt = 2 ^ (spec.exponentBits - 1)) (hP : FLX.Prec_gt_0 p2) (Hm : Z.lt p2 e2)
    (cn : Binary.binary_float p1 e1 → {x : Binary.binary_float p2 e2 // Binary.is_nan p2 e2 x = true})
    (f : Binary.binary_float p1 e1) (hf : Binary.is_nan p1 e1 f = false) :
    FVM.IEEEFloat.Agree spec
      (Equiv.Bridge.Float.toUnpacked (Vellvm.Numeric.IEEE754_extra.Bconv p1 e1 p2 e2 hP Hm cn .mode_NE f))
      (match Equiv.Bridge.Float.toUnpacked f with
        | .finite s m e _ => UnpackedFloat.round spec s m e
        | u => u) := by
  cases f with
  | B754_nan => simp [Binary.is_nan] at hf
  | B754_zero s => exact FVM.IEEEFloat.Agree.refl _ _
  | B754_infinity s => exact FVM.IEEEFloat.Agree.refl _ _
  | B754_finite s m e _ =>
    have := @normalize_bsn spec p2 e2 hprec hemax hP ⟨Hm⟩ (SpecFloat.cond_Zopp s (Zpos m)) e s
    show FVM.IEEEFloat.Agree spec (Equiv.Bridge.Float.toUnpacked (Binary.BSN2B' _ _ _ _)) _
    rw [toUnpacked_BSN2B']
    refine this.trans ?_
    simp only [Equiv.Bridge.Float.toUnpacked]
    unfold UnpackedFloat.normalize
    have hp := positive.toNat_pos m
    cases s
    · have h1 : compare ((Zpos m).toInt) 0 = .gt := by
        simp; exact Int.compare_eq_gt.mpr (by omega)
      simp only [SpecFloat.cond_Zopp, Bool.false_eq_true, ↓reduceIte, h1]
      try simp
      exact FVM.IEEEFloat.Agree.refl _ _
    · have h1 : compare (-(m.toNat : Int)) 0 = .lt := Int.compare_eq_lt.mpr (by omega)
      simp only [SpecFloat.cond_Zopp, ↓reduceIte, Z.opp]
      have h2 : (Zneg m).toInt = -(m.toNat : Int) := rfl
      rw [h2, h1]; simp only [Int.neg_neg, Int.toNat_natCast]
      exact FVM.IEEEFloat.Agree.refl _ _

/-- `BSN2B'` is never a NaN. -/
theorem bsn2b_not_nan {p e : Z} (x : BinarySingleNaN.binary_float p e) (h) :
    Binary.is_nan p e (Binary.BSN2B' p e x h) = false := by
  cases x with
  | B754_nan => simp [BinarySingleNaN.is_nan] at h
  | _ => rfl

theorem bconv_not_nan {p1 e1 p2 e2 : Z} (hP : FLX.Prec_gt_0 p2) (Hm : Z.lt p2 e2)
    (cn : Binary.binary_float p1 e1 → {x : Binary.binary_float p2 e2 // Binary.is_nan p2 e2 x = true})
    (f : Binary.binary_float p1 e1) (hf : Binary.is_nan p1 e1 f = false) :
    Binary.is_nan p2 e2 (Vellvm.Numeric.IEEE754_extra.Bconv p1 e1 p2 e2 hP Hm cn .mode_NE f) = false := by
  cases f with
  | B754_nan => simp [Binary.is_nan] at hf
  | B754_zero s => rfl
  | B754_infinity s => rfl
  | B754_finite s m e _ =>
    show Binary.is_nan p2 e2 (Binary.BSN2B' _ _ _ _) = false
    exact bsn2b_not_nan _ _

theorem fpext_bits (nd : LLVM2Lean.IR.NanDefault) (f : Bits.binary32) (hf : Binary.is_nan 24 128 f = false) :
    LLVM2Lean.IR.FP.fpcast nd .float .double (Equiv.Bridge.Float.toBits32 f) =
      .bits (Equiv.Bridge.Float.toBits64 (Vellvm.Numeric.Floats.Float.of_single f)) := by
  refine (LLVM2Lean.IR.FP.fpcast_core _ _ _ _).trans ?_
  erw [Equiv.Bridge.Float.unpack_toBits32]
  have hn : Binary.is_nan 53 1024 (Vellvm.Numeric.Floats.Float.of_single f) = false :=
    bconv_not_nan _ _ _ f hf
  have ha : FVM.IEEEFloat.Agree LLVM2Lean.IR.FTy.double.fmt
      (Equiv.Bridge.Float.toUnpacked (Vellvm.Numeric.Floats.Float.of_single f)) _ :=
    bconv_agree _ h53 h1024 _ _ _ f hf
  refine (LLVM2Lean.IR.FP.ofCore_congr (f := .double) ha.symm).trans ?_
  have hz : Equiv.Bridge.Float.toUnpacked (Vellvm.Numeric.Floats.Float.of_single f) ≠ .notANumber :=
    fun e => by rw [(Equiv.Bridge.Float.toUnpacked_eq_nan_iff _).1 e] at hn; cases hn
  rw [← pack_toUnpacked64_p _ hn]
  unfold LLVM2Lean.IR.FP.ofCore
  split
  · exact absurd ‹_› hz
  · rfl

theorem fptrunc_bits (nd : LLVM2Lean.IR.NanDefault) (f : Bits.binary64) (hf : Binary.is_nan 53 1024 f = false) :
    LLVM2Lean.IR.FP.fpcast nd .double .float (Equiv.Bridge.Float.toBits64 f) =
      .bits (Equiv.Bridge.Float.toBits32 (Vellvm.Numeric.Floats.Float.to_single f)) := by
  refine (LLVM2Lean.IR.FP.fpcast_core _ _ _ _).trans ?_
  erw [Equiv.Bridge.Float.unpack_toBits64]
  have hn : Binary.is_nan 24 128 (Vellvm.Numeric.Floats.Float.to_single f) = false :=
    bconv_not_nan _ _ _ f hf
  have ha : FVM.IEEEFloat.Agree LLVM2Lean.IR.FTy.float.fmt
      (Equiv.Bridge.Float.toUnpacked (Vellvm.Numeric.Floats.Float.to_single f)) _ :=
    bconv_agree _ h24 h128 _ _ _ f hf
  refine (LLVM2Lean.IR.FP.ofCore_congr (f := .float) ha.symm).trans ?_
  have hz : Equiv.Bridge.Float.toUnpacked (Vellvm.Numeric.Floats.Float.to_single f) ≠ .notANumber :=
    fun e => by rw [(Equiv.Bridge.Float.toUnpacked_eq_nan_iff _).1 e] at hn; cases hn
  rw [← pack_toUnpacked32_p _ hn]
  unfold LLVM2Lean.IR.FP.ofCore
  split
  · exact absurd ‹_› hz
  · rfl

theorem pickRes_single' {w : Nat} {b : BitVec w} {p : PVal w} (h : Equiv.Ops.PickRes [b] p) : p = .val b := by
  rcases h with ⟨h, _⟩ | ⟨x, hx, rfl⟩
  · cases h
  · simp at hx; subst hx; rfl

theorem pickRes_nil' {w : Nat} {p : PVal w} (h : Equiv.Ops.PickRes [] p) : p = .poison := by
  rcases h with ⟨_, rfl⟩ | ⟨x, hx, rfl⟩
  · rfl
  · cases hx

theorem fpcastCands_nonNaN (nd : LLVM2Lean.IR.NanDefault) (fl : FFlags) (hnsz : fl.nsz = false) (hninf : fl.ninf = false)
    (s d : FTy) (x : BitVec s.width) (y : BitVec d.width) (hx : LLVM2Lean.IR.FP.isNaN s x = false)
    (hy : LLVM2Lean.IR.FP.fpcast nd s d x = .bits y) :
    LLVM2Lean.IR.fpcastCands nd fl s d x = [y] := by
  simp [LLVM2Lean.IR.fpcastCands, LLVM2Lean.IR.flagCands, LLVM2Lean.IR.nszOpd, hnsz, hninf, hx, hy,
    LLVM2Lean.IR.FP.Res.isNaN, LLVM2Lean.IR.FP.Res.cands, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

theorem mem_fpcastCands_gen (nd : LLVM2Lean.IR.NanDefault) (fl : FFlags) (hnnan : fl.nnan = false)
    (hninf : fl.ninf = false) (s d : FTy) (x : BitVec s.width) {c : BitVec d.width}
    (hc : c ∈ (LLVM2Lean.IR.FP.fpcast nd s d x).cands) : c ∈ LLVM2Lean.IR.fpcastCands nd fl s d x := by
  simp only [LLVM2Lean.IR.fpcastCands, LLVM2Lean.IR.flagCands, hnnan, hninf, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ite_false, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  refine ⟨_, ⟨x, ?_, rfl⟩, hc⟩
  unfold LLVM2Lean.IR.nszOpd; split <;> simp

theorem nanCands_of_pref {f : FTy} {ins : List (BitVec f.width)} {apf c : BitVec f.width}
    (hp : LLVM2Lean.IR.FP.isNaN f (LLVM2Lean.IR.FP.preferredNaN f) = true)
    (h : c ∈ (LLVM2Lean.IR.FP.nanRes .preferred f ins apf).cands) : c ∈ LLVM2Lean.IR.FP.nanCands f ins := by
  unfold LLVM2Lean.IR.FP.nanRes at h
  simp only [LLVM2Lean.IR.FP.Res.cands, List.mem_cons, List.mem_filter] at h
  rcases h with rfl | ⟨h, -⟩
  · exact Equiv.Ops.FloatRound.Proofs.mem_nanCands_of hp List.mem_cons_self
  · exact h

/-- A NaN candidate under the `.preferred` default is one under any default. -/
theorem nan_mem_any (nd : LLVM2Lean.IR.NanDefault) (s d : FTy) (x : BitVec s.width)
    (hn : LLVM2Lean.IR.FP.isNaN s x = true)
    (hp : LLVM2Lean.IR.FP.isNaN d (LLVM2Lean.IR.FP.preferredNaN d) = true) {c : BitVec d.width}
    (hc : c ∈ LLVM2Lean.IR.fpcastCands .preferred {} s d x) :
    c ∈ (LLVM2Lean.IR.FP.fpcast nd s d x).cands := by
  rw [Equiv.Differences.D0011Conv.fpcastCands_nan _ s d x hn, List.mem_eraseDups] at hc
  rw [Equiv.Differences.D0011Conv.fpcast_nan nd s d x hn]
  exact Equiv.Ops.FloatRound.Proofs.mem_nanRes (nanCands_of_pref hp hc)

end ConvHelpers

/-! ## `fpext` (`float` → `double`) -/

/-- **E1.** Any LLVM2Lean flags but `nsz` and `ninf` (Vellvm ignores `fs`); a non-NaN `float` operand,
or poison: LLVM2Lean's result at every oracle is related to Vellvm's. `fpext` is exact. -/
theorem fpext_agree (ι : PtrMap) (fp : FpCfg) (fs : List fast_math) (fl : FFlags)
    (hnsz : fl.nsz = false) (hninf : fl.ninf = false) (v : dvalue) (x : Val)
    (h : ValRel ι dtF v x) (hn : ¬ NaN32 v) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι dtD (convert_pure (.Fpext fs) dtF v dtD)
      (runMG o (fcastVal fp .fpext fl false (.fp .float) (.fp .double) x) s) := by
  cases h with
  | float f =>
    have hf : Binary.is_nan 24 128 f = false := by
      cases e : Binary.is_nan 24 128 f
      · rfl
      · exact absurd ⟨f, rfl, e⟩ hn
    erw [Equiv.Ops.fcastVal_fp_run (H := H) fp .fpext (.inr rfl) fl false .float .double rfl rfl]
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 64) fp
      (Equiv.Ops.fpcastCandsP fp fl .float .double (.val (toBits32 f))) o s
    erw [hr]
    have key := fpcastCands_nonNaN fp.nan fl hnsz hninf .float .double (toBits32 f) _
      (by erw [Equiv.Bridge.Float.isNaN_toBits32]; exact hf) (fpext_bits fp.nan f hf)
    simp only [Equiv.Ops.fpcastCandsP] at hp
    rw [key] at hp
    rw [pickRes_single' hp]
    exact .val _ _ (.double _)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    erw [Equiv.Ops.fcastVal_fp_run (H := H) fp .fpext (.inr rfl) fl false .float .double rfl rfl]
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 64) fp
      (Equiv.Ops.fpcastCandsP fp fl .float .double .poison) o s
    erw [hr]; rw [pickRes_nil' hp]
    exact .val _ _ (.poison _ (.fp .double) rfl)

/-- **E3.** `nsz` allowed, `nnan`/`ninf` excluded (D-0034); every operand, NaNs included: some oracle
gives Vellvm's result. On a NaN operand the oracle is not `Orc.zero` in general: D-0011
(`D0011Conv.ext_det_iff`). -/
theorem fpext_reach (ι : PtrMap) (fp : FpCfg) (fs : List fast_math) (fl : FFlags)
    (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (v : dvalue) (x : Val)
    (h : ValRel ι dtF v x) (s : StG H) :
    ∃ o, ResultRel.Strict ι dtD (convert_pure (.Fpext fs) dtF v dtD)
      (runMG o (fcastVal fp .fpext fl false (.fp .float) (.fp .double) x) s) := by
  cases h with
  | float f =>
    have hv : convert_pure (.Fpext fs) dtF (.DVALUE_Base (.DVALUE_Float f)) dtD =
        .raise_ret (.DVALUE_Base (.DVALUE_Double (Vellvm.Numeric.Floats.Float.of_single f))) := rfl
    have hmem : toBits64 (Vellvm.Numeric.Floats.Float.of_single f) ∈
        (LLVM2Lean.IR.FP.fpcast fp.nan .float .double (toBits32 f)).cands := by
      cases hf : Binary.is_nan 24 128 f
      · rw [fpext_bits fp.nan f hf]; exact List.mem_singleton_self _
      · have hn : LLVM2Lean.IR.FP.isNaN .float (toBits32 f) = true := by
          erw [Equiv.Bridge.Float.isNaN_toBits32]; exact hf
        obtain ⟨g, hg, -, hb⟩ := Equiv.Differences.D0011Conv.vExt_nan (toBits32 f) hn
        have : g = Vellvm.Numeric.Floats.Float.of_single f := by
          simp only [Equiv.Differences.D0011Conv.vExt, Equiv.Bridge.Float.ofBits32_toBits32] at hg
          cases hg; rfl
        subst this
        rw [hb]
        exact nan_mem_any fp.nan .float .double _ hn (by decide)
          (Equiv.Differences.D0011Conv.ext_mem _ hn)
    obtain ⟨o, ho⟩ := Equiv.Ops.fcastVal_fp_reach (H := H) fp .fpext (.inr rfl) fl false .float .double rfl rfl
      (.val (toBits32 f)) s (p := .val (toBits64 (Vellvm.Numeric.Floats.Float.of_single f)))
      (.inr ⟨_, mem_fpcastCands_gen fp.nan fl hnnan hninf .float .double _ hmem, rfl⟩)
    refine ⟨o, ?_⟩
    rw [hv]; erw [ho]; exact .val _ _ (.double _)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    obtain ⟨o, ho⟩ := Equiv.Ops.fcastVal_fp_reach (H := H) fp .fpext (.inr rfl) fl false .float .double rfl rfl
      .poison s (p := .poison) (.inl ⟨rfl, rfl⟩)
    refine ⟨o, ?_⟩
    erw [ho]; exact .val _ _ (.poison _ (.fp .double) rfl)

/-! ## `fptrunc` (`double` → `float`) -/

/-- **E1.** As `fpext_agree`: Flocq's `Bconv … mode_NE` and FVM's `convert … .rne` round the same
way, overflow to infinity and underflow to subnormals and zeros included. -/
theorem fptrunc_agree (ι : PtrMap) (fp : FpCfg) (fs : List fast_math) (fl : FFlags)
    (hnsz : fl.nsz = false) (hninf : fl.ninf = false) (v : dvalue) (x : Val)
    (h : ValRel ι dtD v x) (hn : ¬ NaN64 v) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι dtF (convert_pure (.Fptrunc fs) dtD v dtF)
      (runMG o (fcastVal fp .fptrunc fl false (.fp .double) (.fp .float) x) s) := by
  cases h with
  | double f =>
    have hf : Binary.is_nan 53 1024 f = false := by
      cases e : Binary.is_nan 53 1024 f
      · rfl
      · exact absurd ⟨f, rfl, e⟩ hn
    erw [Equiv.Ops.fcastVal_fp_run (H := H) fp .fptrunc (.inl rfl) fl false .double .float rfl rfl]
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 32) fp
      (Equiv.Ops.fpcastCandsP fp fl .double .float (.val (toBits64 f))) o s
    erw [hr]
    have key := fpcastCands_nonNaN fp.nan fl hnsz hninf .double .float (toBits64 f) _
      (by erw [Equiv.Bridge.Float.isNaN_toBits64]; exact hf) (fptrunc_bits fp.nan f hf)
    simp only [Equiv.Ops.fpcastCandsP] at hp
    rw [key] at hp
    rw [pickRes_single' hp]
    exact .val _ _ (.float _)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    erw [Equiv.Ops.fcastVal_fp_run (H := H) fp .fptrunc (.inl rfl) fl false .double .float rfl rfl]
    obtain ⟨p, hr, hp⟩ := Equiv.Ops.runMG_map_pick_mem (H := H) (Val.int 32) fp
      (Equiv.Ops.fpcastCandsP fp fl .double .float .poison) o s
    erw [hr]; rw [pickRes_nil' hp]
    exact .val _ _ (.poison _ (.fp .float) rfl)

/-- **E3.** As `fpext_reach`; on a NaN operand: D-0011 (`D0011Conv.trunc_det_iff`). -/
theorem fptrunc_reach (ι : PtrMap) (fp : FpCfg) (fs : List fast_math) (fl : FFlags)
    (hnnan : fl.nnan = false) (hninf : fl.ninf = false) (v : dvalue) (x : Val)
    (h : ValRel ι dtD v x) (s : StG H) :
    ∃ o, ResultRel.Strict ι dtF (convert_pure (.Fptrunc fs) dtD v dtF)
      (runMG o (fcastVal fp .fptrunc fl false (.fp .double) (.fp .float) x) s) := by
  cases h with
  | double f =>
    have hv : convert_pure (.Fptrunc fs) dtD (.DVALUE_Base (.DVALUE_Double f)) dtF =
        .raise_ret (.DVALUE_Base (.DVALUE_Float (Vellvm.Numeric.Floats.Float.to_single f))) := rfl
    have hmem : toBits32 (Vellvm.Numeric.Floats.Float.to_single f) ∈
        (LLVM2Lean.IR.FP.fpcast fp.nan .double .float (toBits64 f)).cands := by
      cases hf : Binary.is_nan 53 1024 f
      · rw [fptrunc_bits fp.nan f hf]; exact List.mem_singleton_self _
      · have hn : LLVM2Lean.IR.FP.isNaN .double (toBits64 f) = true := by
          erw [Equiv.Bridge.Float.isNaN_toBits64]; exact hf
        obtain ⟨g, hg, -, hb⟩ := Equiv.Differences.D0011Conv.vTrunc_nan (toBits64 f) hn
        have : g = Vellvm.Numeric.Floats.Float.to_single f := by
          simp only [Equiv.Differences.D0011Conv.vTrunc, Equiv.Bridge.Float.ofBits64_toBits64] at hg
          cases hg; rfl
        subst this
        rw [hb]
        exact nan_mem_any fp.nan .double .float _ hn (by decide)
          (Equiv.Differences.D0011Conv.trunc_mem _ hn)
    obtain ⟨o, ho⟩ := Equiv.Ops.fcastVal_fp_reach (H := H) fp .fptrunc (.inl rfl) fl false .double .float rfl rfl
      (.val (toBits64 f)) s (p := .val (toBits32 (Vellvm.Numeric.Floats.Float.to_single f)))
      (.inr ⟨_, mem_fpcastCands_gen fp.nan fl hnnan hninf .double .float _ hmem, rfl⟩)
    refine ⟨o, ?_⟩
    rw [hv]; erw [ho]; exact .val _ _ (.float _)
  | poison _ t ht =>
    simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    obtain ⟨o, ho⟩ := Equiv.Ops.fcastVal_fp_reach (H := H) fp .fptrunc (.inl rfl) fl false .double .float rfl rfl
      .poison s (p := .poison) (.inl ⟨rfl, rfl⟩)
    refine ⟨o, ?_⟩
    erw [ho]; exact .val _ _ (.poison _ (.fp .float) rfl)

/-! ## `uitofp`, `sitofp` -/

/-- **E1 characterisation.** `uitofp` (`nneg` allowed) / `sitofp` from `iN`, any `N`, to `float` /
`double`, any flags but `nsz`, at every oracle: related **iff** `nneg` applies to a negative operand
(both poison) or the operand is in the range Vellvm wraps to (`D0033.disagrees`: `[0, 2^k)` for
`uitofp`, `[-2^(k-1), 2^(k-1))` for `sitofp`, `k` = 32 or 64). Otherwise: D-0033. -/
theorem itofp_agree_iff (ι : PtrMap) (fp : FpCfg) (fl : FFlags) (hnsz : fl.nsz = false)
    (signed nneg dbl : Bool) (sz : positive) (i : Integers.bit_int sz) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι (dtFP dbl)
        (convert_pure (vItofp signed nneg) (dtI sz) (.DVALUE_Base (.DVALUE_I sz i)) (dtFP dbl))
        (runMG o (fcastVal fp (lItofp signed) fl nneg (.int sz.toNat) (.fp (fty dbl))
          (.int sz.toNat (.val (Equiv.Bridge.Int.toBV sz i)))) s) ↔
      ((!signed && nneg && (Equiv.Bridge.Int.toBV sz i).msb) = true ∨
        Equiv.Differences.D0033.disagrees signed dbl (intOf signed sz i) = false) := by
  have hd : (fty dbl).arith = true := by cases dbl <;> rfl
  rw [fcastVal_itofp_run fp signed fl hnsz nneg (fty dbl) sz.toNat hd]
  have hD := Equiv.Differences.D0033All.itofp_agree_iff signed dbl sz.toNat (intOf signed sz i) (Pos.toNat_pos sz) (inRange_intOf signed sz i)
  simp only [Equiv.Differences.D0033.lBits, ofInt_intOf, vBits_eq] at hD
  have hm := msb_iff sz i
  have hr := inRange_intOf signed sz i
  have hinf : ∀ dbl', Equiv.Differences.D0033.disagrees signed dbl' (intOf signed sz i) = false →
      LLVM2Lean.IR.FP.isInf (if dbl' then .double else .float)
        (LLVM2Lean.IR.FP.itofp signed (if dbl' then .double else .float) (Equiv.Bridge.Int.toBV sz i)) = false := by
    intro dbl' hdis
    apply itofp_not_inf
    simp only [Equiv.Differences.D0033.disagrees, Equiv.Differences.D0033.InRange, intOf,
      Equiv.Bridge.Int.unsigned_toInt, Equiv.Bridge.Int.signed_toInt] at hdis hr
    cases signed <;> cases dbl' <;> simp at hdis hr ⊢ <;> omega
  cases signed <;> cases dbl
  all_goals
    open Vellvm.Semantics.Operations.Conversion in
    simp only [vItofp, convert_pure, convert_pure_base, dtFP, dtF, dtD, dtI, get_base_conversion_type, fty,
      Bool.false_eq_true, ↓reduceIte, (Pos.eqb_eq sz sz).mpr rfl, Bool.true_and, Bool.false_and] at hD ⊢
  · refine (strict_core32 ι (nneg && (Equiv.Bridge.Int.toBV sz i).msb) _ _ fl _ (Option.some_inj.symm.trans hD) (hinf false) _ ?_ _ ?_).trans (by simp)
    · have hm' : (Integers.signed sz i).ltb 0 = (Equiv.Bridge.Int.toBV sz i).msb := hm
      rw [hm']; cases nneg <;> cases (Equiv.Bridge.Int.toBV sz i).msb <;> rfl
    · unfold LLVM2Lean.IR.itofpVal; cases nneg <;> cases (Equiv.Bridge.Int.toBV sz i).msb <;> rfl
  · refine (strict_core64 ι (nneg && (Equiv.Bridge.Int.toBV sz i).msb) _ _ fl _ (Option.some_inj.symm.trans hD) (hinf true) _ ?_ _ ?_).trans (by simp)
    · have hm' : (Integers.signed sz i).ltb 0 = (Equiv.Bridge.Int.toBV sz i).msb := hm
      rw [hm']; cases nneg <;> cases (Equiv.Bridge.Int.toBV sz i).msb <;> rfl
    · unfold LLVM2Lean.IR.itofpVal; cases nneg <;> cases (Equiv.Bridge.Int.toBV sz i).msb <;> rfl
  · refine (strict_core32 ι false _ _ fl _ (Option.some_inj.symm.trans hD) (hinf false) _ rfl _ ?_).trans (by simp)
    unfold LLVM2Lean.IR.itofpVal; cases nneg <;> rfl
  · refine (strict_core64 ι false _ _ fl _ (Option.some_inj.symm.trans hD) (hinf true) _ rfl _ ?_).trans (by simp)
    unfold LLVM2Lean.IR.itofpVal; cases nneg <;> rfl

/-- **E1.** A poison operand: poison on both sides, any flags, every oracle. -/
theorem itofp_poison (ι : PtrMap) (fp : FpCfg) (fl : FFlags) (signed nneg dbl : Bool) (sz : positive)
    (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι (dtFP dbl)
        (convert_pure (vItofp signed nneg) (dtI sz) (.DVALUE_Base .DVALUE_Poison) (dtFP dbl))
        (runMG o (fcastVal fp (lItofp signed) fl nneg (.int sz.toNat) (.fp (fty dbl))
          (Val.poisonOf (.int sz.toNat))) s) := by
  have hv : convert_pure (vItofp signed nneg) (dtI sz) (.DVALUE_Base .DVALUE_Poison) (dtFP dbl)
      = .raise_ret (.DVALUE_Base .DVALUE_Poison) := by
    cases signed <;> cases dbl <;> rfl
  have hl : runMG o (fcastVal fp (lItofp signed) fl nneg (.int sz.toNat) (.fp (fty dbl))
          (Val.poisonOf (.int sz.toNat))) s = .ok (.int (fty dbl).width .poison) := by
    show runMG o (fcastVal fp (lItofp signed) fl nneg (.int sz.toNat) (.fp (fty dbl))
          (.int sz.toNat .poison)) s = _
    cases hn : fl.nsz
    · rw [fcastVal_itofp_run fp signed fl hn nneg (fty dbl) sz.toNat (by cases dbl <;> rfl)]
    · have hd : (!(fty dbl).arith) = false := by cases dbl <;> rfl
      cases signed <;>
      · simp only [lItofp, fcastVal, hd, hn, LLVM2Lean.IR.Val.asInt_int, Bool.false_eq_true, ite_false, ite_true, pure_bind, ↓reduceIte]
        rw [← map_eq_pure_bind]
        rw [Equiv.Ops.runMG_map_pick]; simp
  rw [hv, hl]
  exact .val _ _ (.poison _ (.fp (fty dbl)) (by cases dbl <;> rfl))

/-- **E3.** With any flags, in range (as in `itofp_agree_iff`; `ninf` is inert there): some oracle gives
Vellvm's result (with `nsz`, LLVM2Lean also offers `-0.0` for the operand `0`). -/
theorem itofp_reach (ι : PtrMap) (fp : FpCfg) (fl : FFlags) (signed nneg dbl : Bool) (sz : positive) (i : Integers.bit_int sz)
    (hr : (!signed && nneg && (Equiv.Bridge.Int.toBV sz i).msb) = true ∨
      Equiv.Differences.D0033.disagrees signed dbl (intOf signed sz i) = false) (s : StG H) :
    ∃ o, ResultRel.Strict ι (dtFP dbl)
        (convert_pure (vItofp signed nneg) (dtI sz) (.DVALUE_Base (.DVALUE_I sz i)) (dtFP dbl))
        (runMG o (fcastVal fp (lItofp signed) fl nneg (.int sz.toNat) (.fp (fty dbl))
          (.int sz.toNat (.val (Equiv.Bridge.Int.toBV sz i)))) s) := by
  have hd : (fty dbl).arith = true := by cases dbl <;> rfl
  let fl' : FFlags := { fl with nsz := false }
  have key := (itofp_agree_iff ι fp fl' rfl signed nneg dbl sz i FVM.Orc.zero s).2 hr
  rw [fcastVal_itofp_run fp signed fl' rfl nneg (fty dbl) sz.toNat hd] at key
  cases hn : fl.nsz
  · exact ⟨FVM.Orc.zero, by rw [fcastVal_itofp_run fp signed fl hn nneg (fty dbl) sz.toNat hd]; exact key⟩
  · have hd' : (!(fty dbl).arith) = false := by cases dbl <;> rfl
    obtain ⟨o, ho⟩ := Equiv.Ops.runMG_map_pick_reach (H := H) (Val.int (fty dbl).width) fp _ s
      (pickRes_itofp signed (nneg && !signed) fl (fty dbl) (Equiv.Bridge.Int.toBV sz i))
    refine ⟨o, ?_⟩
    have : runMG o (fcastVal fp (lItofp signed) fl nneg (.int sz.toNat) (.fp (fty dbl))
          (.int sz.toNat (.val (Equiv.Bridge.Int.toBV sz i)))) s =
        runMG o (Val.int (fty dbl).width <$> LLVM2Lean.IR.pick fp
          (LLVM2Lean.IR.itofpCands signed (nneg && !signed) fl (fty dbl) (Equiv.Bridge.Int.toBV sz i))) s := by
      cases signed <;>
      · simp only [lItofp, fcastVal, hd', hn, LLVM2Lean.IR.Val.asInt_int, Bool.false_eq_true, ite_false, ite_true, pure_bind, ↓reduceIte]
        rw [← map_eq_pure_bind]; rfl
    rw [this, ho]; exact key

/-! ## `fptoui`, `fptosi` -/

/-- **E1.** `fptoui` / `fptosi` (`signed`) from `float` / `double` (`dbl`) to `iN`, any `N`, any
flags (both sides ignore them), every operand and oracle: related. A NaN, an infinity or a value
whose truncation toward zero is out of `iN`'s range is poison on both sides. -/
theorem fptoi_agree (ι : PtrMap) (fp : FpCfg) (fl : FFlags) (signed dbl : Bool) (sz : positive)
    (v : dvalue) (x : Val) (h : ValRel ι (dtFP dbl) v x) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι (dtI sz) (convert_pure (vFptoi signed) (dtFP dbl) v (dtI sz))
      (runMG o (fcastVal fp (lFptoi signed) fl false (.fp (fty dbl)) (.int sz.toNat) x) s) := by
  have hI : ∀ z : Z, ValRel ι (dtI sz) (.DVALUE_Base (.DVALUE_I sz (Integers.repr sz z)))
      (.int sz.toNat (.val (BitVec.ofInt sz.toNat z.toInt))) := fun z => by
    have := ValRel.int (ι := ι) sz (Integers.repr sz z)
    rw [Equiv.Bridge.Int.toBV_repr] at this; exact this
  have hP : ValRel ι (dtI sz) (.DVALUE_Base .DVALUE_Poison) (.int sz.toNat .poison) :=
    .poison _ (.int sz.toNat) rfl
  cases dbl
  · simp only [dtFP, fty, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h with
    | float f =>
      erw [fcastVal_fptoi_run fp signed fl false .float sz.toNat rfl]
      dsimp only
      erw [fptoi_lfp, Equiv.Bridge.Float.unpack_toBits32, zofb_range_lfp]
      cases signed <;>
      · open Vellvm.Semantics.Operations.Conversion in simp only [vFptoi, convert_pure, convert_pure_base, dtF, dtI, get_base_conversion_type,
          Bool.false_eq_true, ↓reduceIte]
        cases IEEE754_extra.ZofB_range _ _ _ _ _ <;> exact .val _ _ (by first | exact hP | exact hI _)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      erw [fcastVal_fptoi_run fp signed fl false .float sz.toNat rfl]
      cases signed <;> exact .val _ _ hP
  · simp only [dtFP, fty, ↓reduceIte] at h ⊢
    cases h with
    | double f =>
      erw [fcastVal_fptoi_run fp signed fl false .double sz.toNat rfl]
      dsimp only
      erw [fptoi_lfp, Equiv.Bridge.Float.unpack_toBits64, zofb_range_lfp]
      cases signed <;>
      · open Vellvm.Semantics.Operations.Conversion in simp only [vFptoi, convert_pure, convert_pure_base, dtD, dtI, get_base_conversion_type,
          Bool.false_eq_true, ↓reduceIte]
        cases IEEE754_extra.ZofB_range _ _ _ _ _ <;> exact .val _ _ (by first | exact hP | exact hI _)
    | poison _ t ht =>
      simp only [toTy?, fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      erw [fcastVal_fptoi_run fp signed fl false .double sz.toNat rfl]
      cases signed <;> exact .val _ _ hP

end Statements

/-! ## Examples (F3: values on both sides, the boundaries and mutations; checked by `decide`) -/

section Examples

/-- `fptrunc` at the `float` overflow boundary, the largest finite value, the least subnormal and
the zero below it: Vellvm (`double_to_float`) and LLVM2Lean (`FP.fpcast`, default NaN choice irrelevant)
give the same bits. -/
example : toBits32 (Floats.Float.to_single (ofBits64 0x47EFFFFFF0000000#64)) = 0x7F800000#32 := by decide
example : LLVM2Lean.IR.FP.fpcast .preferred .double .float 0x47EFFFFFF0000000#64 = .bits 0x7F800000#32 := by decide
example : toBits32 (Floats.Float.to_single (ofBits64 0x47EFFFFFEFFFFFFF#64)) = 0x7F7FFFFF#32 := by decide
example : LLVM2Lean.IR.FP.fpcast .preferred .double .float 0x47EFFFFFEFFFFFFF#64 = .bits 0x7F7FFFFF#32 := by decide
example : toBits32 (Floats.Float.to_single (ofBits64 0x3690000000000001#64)) = 0x00000001#32 := by decide
example : LLVM2Lean.IR.FP.fpcast .preferred .double .float 0x3690000000000001#64 = .bits 0x00000001#32 := by decide
example : toBits32 (Floats.Float.to_single (ofBits64 0x3690000000000000#64)) = 0x00000000#32 := by decide
example : LLVM2Lean.IR.FP.fpcast .preferred .double .float 0x3690000000000000#64 = .bits 0x00000000#32 := by decide

/-- Mutation: the least-subnormal case does not round to `2^-148`. -/
example : toBits32 (Floats.Float.to_single (ofBits64 0x3690000000000001#64)) ≠ 0x00000002#32 := by decide

/-- `fptoui`/`fptosi` (LLVM2Lean side; `fptoi_agree` transfers it to Vellvm): 256.0 to `i8` is out
of range (poison), 255.9 truncates to 255, -0.5 to `i1` signed truncates to 0. Mutation: 256.0 is not 0. -/
example : LLVM2Lean.IR.FP.fptoi false 8 .double 0x4070000000000000#64 = none := by decide
example : LLVM2Lean.IR.FP.fptoi false 8 .double 0x406FFCCCCCCCCCCD#64 = some 255#8 := by decide
example : LLVM2Lean.IR.FP.fptoi true 1 .float 0xBF000000#32 = some 0#1 := by decide
example : LLVM2Lean.IR.FP.fptoi false 8 .double 0x4070000000000000#64 ≠ some 0#8 := by decide

/-- `intOf` reads the operand as unsigned / signed. -/
example : intOf false 33 (Integers.repr 33 4294967297) = 4294967297 := by decide
example : intOf true 64 (Integers.repr 64 (-9223372036854775808)) = -9223372036854775808 := by decide

/-- D-0033 boundary for `itofp_agree_iff`: `uitofp i33 4294967297 to float` is outside Vellvm's
32-bit range (D-0033), `4294967295` is inside. -/
example : Equiv.Differences.D0033.disagrees false false (intOf false 33 (Integers.repr 33 4294967297)) = true := by decide
example : Equiv.Differences.D0033.disagrees false false (intOf false 33 (Integers.repr 33 4294967295)) = false := by decide

variable {H : Type} [LHeap H]

/-- `uitofp nneg i8 -1`: `nneg` on a negative operand, related (poison on both sides) at every oracle. -/
example (ι : PtrMap) (fp : FpCfg) (fl : FFlags) (hnsz : fl.nsz = false) (dbl : Bool) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict ι (dtFP dbl)
      (convert_pure (vItofp false true) (dtI 8) (.DVALUE_Base (.DVALUE_I 8 (Integers.repr 8 (-1)))) (dtFP dbl))
      (runMG o (fcastVal fp (lItofp false) fl true (.int (8 : positive).toNat) (.fp (fty dbl))
        (.int (8 : positive).toNat (.val (Equiv.Bridge.Int.toBV 8 (Integers.repr 8 (-1)))))) s) :=
  (itofp_agree_iff ι fp fl hnsz false true dbl 8 _ o s).2 (.inl (by decide))

/-- The `float` sNaN `0x7FA00000`: Vellvm's `fpext` keeps the payload (`0x7FF4000000000000`); some
oracle reaches it (`fpext_reach`, `D0011Conv.ext_e3`), but `Orc.zero` (the preferred NaN) does not:
D-0011. -/
example : toBits64 (Floats.Float.of_single (ofBits32 0x7FA00000#32)) = 0x7FF4000000000000#64 := by decide
example (s : StG H) : ∃ o, ResultRel.Strict PtrMap.empty dtD (Equiv.Differences.D0011Conv.vExt 0x7FA00000#32)
    (Equiv.Differences.D0011Conv.extL o s 0x7FA00000#32) :=
  Equiv.Differences.D0011Conv.ext_e3 s _ (by decide)
example (s : StG H) : ¬ ResultRel.Strict PtrMap.empty dtD (Equiv.Differences.D0011Conv.vExt 0x7FA00000#32)
    (Equiv.Differences.D0011Conv.extL FVM.Orc.zero s 0x7FA00000#32) := by
  rw [Equiv.Differences.D0011Conv.ext_det_iff s _ (by decide)]; decide

end Examples

end Equiv.Ops.FConv
