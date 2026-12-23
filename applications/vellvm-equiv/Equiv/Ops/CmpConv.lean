import Equiv.Ops.IntArith
import Vellvm.Semantics.Operations.Compare
import Vellvm.Semantics.Operations.Select
import Vellvm.Semantics.Operations.Conversion
import LLVM2Lean.IR.Sem.Inst

/-!
# `icmp`, `select`, `trunc`/`zext`/`sext`

These cover the operations (`Equiv/Fragment.lean`: `OP_ICmp` with `samesign`, `trunc nuw/nsw`,
`zext nneg`, `sext`, `select` on an `i1` condition without fast-math flags). `freeze` is not here: it
is outside the scope.

## Entry points

* `icmp`. Vellvm: `OP_ICmp` → `eval_icmp samesign cmp dt v1 v2` (`Vellvm/Semantics/Denotation.lean:306`,
  `Vellvm/Semantics/Operations/Compare.lean:94`), through `eval_icmp_base` → `eval_icmp_int_base` →
  `eval_int_icmp` (`Vellvm/Semantics/DynamicValues.lean:912`). LLVM2Lean: `Inst.exec` `.icmp` →
  `icmpVal p s t` (`LLVM2Lean/IR/Sem/Inst.lean:194,476`), at `t = .int w` → `Val.icmp p s w`
  (`Value/Dyn.lean:190`) → `ICmpPred.eval` = `lift2 evalBits` (`Value/Int.lean:253-260`).
* `select`. Vellvm: `OP_Select` → `eval_select dcond dt1 v1 v2` (`Denotation.lean:365`,
  `Operations/Select.lean:50`). LLVM2Lean: `.select _ t c a b` → `Val.select t c a b`
  (`Sem/Inst.lean:482`, `Value/Dyn.lean:224`) → `Val.select1` → `PVal.selectWith (Val.poisonOf t)`.
* Integer conversions. Vellvm: `OP_Conversion (CONV_Pure ct)` → `convert` = `EOU_to_itree
  (convert_pure ct t_from dv t_to)` (`Denotation.lean:327`, `Operations/Conversion.lean:247`) →
  `convert_pure_base` (`:65`). LLVM2Lean: `.cast op fl src dst a` → `provRes ρ sl (castVal op fl src
  dst v)` (`Sem/Inst.lean:477`); at `.int a`, `.int b`, `castVal` is `Val.cast op fl a b`
  (`Sem/Operand.lean:383-386`, `Value/Dyn.lean:203`) → `CastOp.eval` = `lift1 evalBits`
  (`Value/Int.lean:280-315`), and `provRes` returns an integer unchanged (`Sem/Operand.lean:475`).

LLVM2Lean's operations are taken in `Except Outcome` (`Equiv/Ops/Result.lean`) and
the lift to `MG H` is proved (`icmp_MG`, `select_MG`, `cast_MG`).

## Statements

* `eval_int_icmp_bits` (composed lemma): on `bit_int sz`, Vellvm's `eval_int_icmp` is LLVM2Lean's
  `ICmpPred.evalBits`, for every predicate and `samesign`; Vellvm compares first and then tests
  `samesign`, LLVM2Lean does both at once (`poisonIf`): both are pure, so the order does not matter.
* `icmp_agree_int`, `icmp_agree`: `ResultRel.Strict` at the result type `i1`.
* `select_agree`: at any arm type `dt` with a counterpart `t` and not empty (`dtyp_is_empty dt =
  false`: Vellvm's poison of an empty type is `empty_dvalue_of_dtyp`), the
  condition at `i1`. This covers the `iN` arms, and also every other non-empty arm type with a
  counterpart (`ptr`, floating point, aggregates, vectors), so it can be reused for `ptr` arms.
* `convert_bits` (composed lemma): on defined operands, `convert_pure_base` of `trunc nuw nsw`,
  `zext nneg`, `sext` is LLVM2Lean's `CastOp.evalBits` with the same flags.
* `conv_agree_int`, `conv_agree`: `ResultRel.Strict` at the destination type, *when the widths are
  in the conversion's direction* (`ConvOp.WidthOK`: `trunc` narrows, `zext`/`sext` widen).
  Otherwise Vellvm raises an error on a defined operand (no claim, `conv_width_scope`) while
  LLVM2Lean's `Val.cast` does not check the widths (its checker does). Obligation for `Corr`: the
  programs in scope are well typed, so their conversions satisfy `WidthOK`.

## Scope

* `iptr` has no counterpart (`iptr_scope`, `Equiv/Ops/IntArith.lean`): Vellvm's signed predicates on
  `iptr` raise errors, that is outside.
* Pointer `icmp` (`ptrIcmp`, memory) and vectors are outside this scope.
* Obligation for `Corr`: LLVM2Lean's elaborated `CastFlags` agree with
  `ConvOp.lflags` on `nuw`, `nsw`, `nneg` (`nonnull` is `false`), and its `ICmpPred` with
  `icmpPred`.
-/

namespace Equiv.Ops

open Equiv.Bridge
open Equiv.Bridge.Int (toBV ofBV)
open Vellvm.Numeric
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst (icmp pure_conversion)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base eval_int_icmp dtyp_is_empty)
open Vellvm.Semantics.Operations.Compare (eval_icmp)
open Vellvm.Semantics.Operations.Select (eval_select)
open Vellvm.Semantics.Operations.Conversion (convert_pure convert_pure_base)
open Vellvm.Semantics.EOU (EOU)
open LLVM2Lean.IR (Val Outcome PVal ICmpPred CastOp CastFlags)

attribute [local instance] IPZ IPZTheory

/-! ## `icmp` -/

/-- LLVM2Lean's predicate of a Vellvm `icmp`. -/
def icmpPred : icmp → ICmpPred
  | .Eq => .eq | .Ne => .ne | .Ugt => .ugt | .Uge => .uge | .Ult => .ult | .Ule => .ule
  | .Sgt => .sgt | .Sge => .sge | .Slt => .slt | .Sle => .sle

private theorem icmp_tail (ss b m1 m2 : Bool) :
    (do let c ← (pure b : EOU Bool)
        pure (if (ss && !(m1 == m2)) = true then
            Vellvm.Semantics.DynamicValues.dvp (Vellvm.Syntax.DynamicTypes.DTYPE_I 1)
          else if c = true then Vellvm.Semantics.DynamicValues.DVALUE_I 1 (Integers.one 1)
            else Vellvm.Semantics.DynamicValues.DVALUE_I 1 (Integers.zero 1)) : EOU _)
      = pure (toDvb 1 (PVal.poisonIf (ss && m1 != m2) (BitVec.ofBool b))) := by
  cases ss <;> cases b <;> cases m1 <;> cases m2 <;> rfl

open Vellvm.Semantics.VellvmIntegers in
/-- **The composed lemma** for `icmp`: on `bit_int sz`, Vellvm's `eval_int_icmp` is LLVM2Lean's
`evalBits` on the bits, read back at `i1`, for every predicate, with and without `samesign`. -/
theorem eval_int_icmp_bits (ss : Bool) (c : icmp) (sz : positive) (x y : Integers.bit_int sz) :
    eval_int_icmp ss c x y
      = pure (toDvb 1 ((icmpPred c).evalBits ss (toBV sz x) (toBV sz y))) := by
  have hs : (msamesign x y : Bool) = ((toBV sz x).msb == (toBV sz y).msb) :=
    Equiv.Bridge.Int.samesign_bits sz x y
  have hu : ∀ c', (mcmpu c' x y : Bool) = (Equiv.Bridge.Int.uPred c').bits (toBV sz x) (toBV sz y) :=
    fun c' => Equiv.Bridge.Int.cmpu_bits sz x y c'
  have hc : ∀ c', (mcmp c' x y : Bool) = (Equiv.Bridge.Int.sPred c').bits (toBV sz x) (toBV sz y) :=
    fun c' => Equiv.Bridge.Int.cmp_bits sz x y c'
  have hp : (@mdtyp_of_int (Integers.bit_int sz) _) = .DTYPE_I sz := rfl
  cases c <;> simp only [eval_int_icmp, hs, hu, hc, hp, icmpPred, Equiv.Bridge.Int.uPred,
    Equiv.Bridge.Int.sPred, ICmpPred.evalBits]
  all_goals first
    | exact icmp_tail _ _ _ _
    | (rw [if_neg (by decide)]; exact icmp_tail _ _ _ _)


private theorem poisonOf_int' (w : Nat) : Val.poisonOf (.int w) = .int w .poison := rfl

/-- **`icmp` agrees** on integers of every width, defined or poison, every predicate, with and
without `samesign`. -/
theorem icmp_agree_int (ι : PtrMap) (c : icmp) (ss : Bool) (sz : positive)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₁ x₁ → ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₂ x₂ →
    ResultRel.Strict ι (.DTYPE_Base (.DTYPE_I 1))
      (eval_icmp ss c (.DTYPE_Base (.DTYPE_I sz)) v₁ v₂)
      (Val.icmp (m := Except Outcome) (icmpPred c) ss sz.toNat x₁ x₂) := by
  intro h1 h2
  cases h1 with
  | int _ a =>
    cases h2 with
    | int _ b =>
      have hE := eval_int_icmp_bits ss c sz a b
      have hR := toDvb_rel ι 1 ((icmpPred c).evalBits ss (toBV sz a) (toBV sz b))
      simp only [eval_icmp, Vellvm.Semantics.Operations.Compare.eval_icmp_base,
        Vellvm.Semantics.Operations.Compare.eval_icmp_int_base]
      split
      · rename_i e _
        have : e = rfl := rfl
        subst this
        rw [hE]
        simp only [Val.icmp_int, ICmpPred.eval_val_val]
        exact .val _ _ hR
      · rename_i hne _
        exact absurd rfl hne
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
      simp only [eval_icmp, Vellvm.Semantics.Operations.Compare.eval_icmp_base,
        Vellvm.Semantics.Operations.Compare.eval_icmp_int_base, poisonOf_int', Val.icmp_int]
      exact .val _ _ (.poison _ (.int 1) rfl)
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
    cases h2 with
    | int _ b =>
      simp only [eval_icmp, Vellvm.Semantics.Operations.Compare.eval_icmp_base,
        Vellvm.Semantics.Operations.Compare.eval_icmp_int_base, poisonOf_int', Val.icmp_int]
      exact .val _ _ (.poison _ (.int 1) rfl)
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
      simp only [eval_icmp, Vellvm.Semantics.Operations.Compare.eval_icmp_base,
        Vellvm.Semantics.Operations.Compare.eval_icmp_int_base, poisonOf_int', Val.icmp_int]
      exact .val _ _ (.poison _ (.int 1) rfl)


/-- **`icmp` agrees**, at any operand type `dt` whose counterpart is `iw`. -/
theorem icmp_agree (ι : PtrMap) (c : icmp) (ss : Bool) (dt : dtyp) (w : Nat)
    (hty : TyRel dt (.int w)) (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι dt v₁ x₁ → ValRel ι dt v₂ x₂ →
    ResultRel.Strict ι (.DTYPE_Base (.DTYPE_I 1)) (eval_icmp ss c dt v₁ v₂)
      (Val.icmp (m := Except Outcome) (icmpPred c) ss w x₁ x₂) := by
  cases hty with
  | int sz => exact icmp_agree_int ι c ss sz v₁ v₂ x₁ x₂

/-! ## `select` -/

private theorem eqb_one (c : Integers.bit_int 1) :
    Z.eqb (Integers.unsigned 1 c) 1 = decide (toBV 1 c = 1) := by
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Int.unsigned_toInt]
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]; omega

/-- **`select` agrees** on an `i1` condition, defined or poison, with arms of any non-empty type
`dt` with a counterpart `t` (the arms are passed through, so poison arms included): `iN` arms
for F0, and equally `ptr`, floating-point and aggregate arms, for reuse by P3b/P3c. -/
theorem select_agree (ι : PtrMap) (dt : dtyp) (t : LLVM2Lean.IR.Ty) (hty : TyRel dt t)
    (hne : dtyp_is_empty dt = false) (c v₁ v₂ : dvalue) (xc x₁ x₂ : Val) :
    ValRel ι (.DTYPE_Base (.DTYPE_I 1)) c xc → ValRel ι dt v₁ x₁ → ValRel ι dt v₂ x₂ →
    ResultRel.Strict ι dt (eval_select c dt v₁ v₂) (Val.select (m := Except Outcome) t xc x₁ x₂) := by
  intro hc h1 h2
  cases hc with
  | int _ b =>
    have hb := eqb_one b
    simp only [eval_select, Vellvm.Semantics.Operations.Select.eval_select_base_dvalue,
      Val.select, Val.select1]
    change ResultRel.Strict ι dt (if Z.eqb (Integers.unsigned 1 b) 1 = true then pure v₁ else pure v₂) _
    have hA : Val.asInt (m := Except Outcome) 1 (Val.int (positive.toNat 1) (PVal.val (toBV _ b)))
        = pure (PVal.val (toBV 1 b)) := rfl
    rw [hb, hA]
    by_cases h : toBV 1 b = 1
    · simp only [h, decide_true, ite_true, PVal.selectWith]
      exact .val _ _ h1
    · have e : PVal.selectWith (Val.poisonOf t) (PVal.val (toBV 1 b)) x₁ x₂ = x₂ := by
        show (if toBV 1 b = 1 then x₁ else x₂) = x₂
        simp only [h, ↓reduceIte]
      simp only [h, decide_false]
      show ResultRel.Strict ι dt (pure v₂) (pure (PVal.selectWith (Val.poisonOf t) (PVal.val (toBV 1 b)) x₁ x₂))
      rw [e]; exact .val _ _ h2
  | poison _ t' ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
    simp only [eval_select, Vellvm.Semantics.DynamicValues.poison_of_dtyp, hne, Val.select,
      Val.select1, poisonOf_int']
    exact .val _ _ (.poison _ _ (Equiv.Bridge.toTy?_complete hty))


/-! ## Integer conversions -/

/-- The integer conversions of F0, with their flags. -/
inductive ConvOp where
  | trunc (nuw nsw : Bool)
  | zext (nneg : Bool)
  | sext
  deriving DecidableEq, Repr

/-- Vellvm's conversion. -/
def ConvOp.vconv : ConvOp → pure_conversion
  | .trunc nuw nsw => .Trunc nuw nsw
  | .zext nneg => .Zext nneg
  | .sext => .Sext

/-- LLVM2Lean's conversion. -/
def ConvOp.lop : ConvOp → CastOp
  | .trunc .. => .trunc
  | .zext _ => .zext
  | .sext => .sext

/-- LLVM2Lean's flags: those of the operation, every other field (`nonnull`) at its default. -/
def ConvOp.lflags : ConvOp → CastFlags
  | .trunc nuw nsw => { nuw := nuw, nsw := nsw }
  | .zext nneg => { nneg := nneg }
  | .sext => {}

/-- The widths are in the conversion's direction: `trunc` narrows, `zext` and `sext` widen
(LangRef; Vellvm's `convert_pure_base` checks it with `Pos.ltb`). -/
def ConvOp.WidthOK : ConvOp → Nat → Nat → Prop
  | .trunc .., w, w' => w' < w
  | _, w, w' => w < w'

instance (op : ConvOp) (w w' : Nat) : Decidable (op.WidthOK w w') := by
  cases op <;> unfold ConvOp.WidthOK <;> infer_instance

private theorem pos_ltb_toNat' (p q : positive) : Pos.ltb p q = decide (p.toNat < q.toNat) := by
  unfold Pos.ltb
  rw [Equiv.Bridge.Num.pos_compare_toNat]
  rcases Nat.lt_trichotomy p.toNat q.toNat with h | h | h
  · simp [Nat.compare_eq_lt.2 h, Equiv.Bridge.Num.cmpOfOrdering, h]
  · simp [h, Equiv.Bridge.Num.cmpOfOrdering]
  · simp [Nat.compare_eq_gt.2 h, Equiv.Bridge.Num.cmpOfOrdering]; omega

open Vellvm.Semantics.DynamicValues in
/-- **The composed lemma** for conversions: on a defined operand, with the widths in the
conversion's direction, Vellvm's `convert_pure_base` is LLVM2Lean's `evalBits` read back. -/
theorem convert_bits (op : ConvOp) (sz sz' : positive) (hw : op.WidthOK sz.toNat sz'.toNat)
    (x : Integers.bit_int sz) :
    convert_pure_base op.vconv (.DTYPE_I sz) (.DVALUE_I sz x) (.DTYPE_I sz')
      = pure (toDvb sz' (op.lop.evalBits op.lflags sz'.toNat (toBV sz x))) := by
  open Equiv.Bridge.Int in
  have hu : Integers.repr sz' (Integers.unsigned sz x) = ofBV sz' ((toBV sz x).setWidth sz'.toNat) := by
    rw [← toBV_repr_unsigned, ofBV_toBV]
  have hs : Integers.repr sz' (Integers.signed sz x) = ofBV sz' ((toBV sz x).signExtend sz'.toNat) := by
    rw [← toBV_repr_signed, ofBV_toBV]
  have uE : ∀ (c : BitVec sz'.toNat), Z.eqb (Integers.unsigned sz' (ofBV sz' c)) (Integers.unsigned sz x)
      = (c.toNat == (toBV sz x).toNat) := by
    intro c
    rw [Equiv.Bridge.Num.Z_eqb_toInt, unsigned_toInt, unsigned_toInt, toBV_ofBV]
    rw [Bool.eq_iff_iff]; simp; omega
  have sE : ∀ (c : BitVec sz'.toNat), Z.eqb (Integers.signed sz' (ofBV sz' c)) (Integers.signed sz x)
      = (c.toInt == (toBV sz x).toInt) := by
    intro c
    rw [Equiv.Bridge.Num.Z_eqb_toInt, signed_toInt, signed_toInt, toBV_ofBV]
  cases op with
  | trunc nuw nsw =>
    simp only [ConvOp.WidthOK] at hw
    simp only [ConvOp.vconv, convert_pure_base, Equiv.Bridge.Num.pos_eqb_toNat, pos_ltb_toNat', hw,
      beq_self_eq_true, decide_true, Bool.and_true, ite_true, hu, uE, sE]
    have h1 : ((((toBV sz x).setWidth sz'.toNat).setWidth sz.toNat != toBV sz x))
        = !(((toBV sz x).setWidth sz'.toNat).toNat == (toBV sz x).toNat) := by
      rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.toNat_setWidth_of_le (Nat.le_of_lt hw)]
    have h2 : ((((toBV sz x).setWidth sz'.toNat).signExtend sz.toNat != toBV sz x))
        = !(((toBV sz x).setWidth sz'.toNat).toInt == (toBV sz x).toInt) := by
      rw [Bool.eq_iff_iff]; simp [← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le (Nat.le_of_lt hw)]
    simp only [ConvOp.lop, ConvOp.lflags, CastOp.evalBits, CastOp.poisonCond, CastOp.bits, h1, h2]
    cases (nuw && !(((toBV sz x).setWidth sz'.toNat).toNat == (toBV sz x).toNat) ||
        nsw && !(((toBV sz x).setWidth sz'.toNat).toInt == (toBV sz x).toInt)) <;> rfl
  | zext nneg =>
    simp only [ConvOp.WidthOK] at hw
    simp only [ConvOp.vconv, convert_pure_base, Equiv.Bridge.Num.pos_eqb_toNat, pos_ltb_toNat', hw,
      beq_self_eq_true, decide_true, Bool.and_true, ite_true, hu]
    have hm : Z.ltb (Integers.signed sz x) 0 = (toBV sz x).msb := by
      rw [Equiv.Bridge.Num.Z_ltb_toInt, signed_toInt, BitVec.msb_eq_toInt]; rfl
    simp only [hm, ConvOp.lop, ConvOp.lflags, CastOp.evalBits, CastOp.poisonCond, CastOp.bits]
    cases (nneg && (toBV sz x).msb) <;> rfl
  | sext =>
    simp only [ConvOp.WidthOK] at hw
    simp only [ConvOp.vconv, convert_pure_base, Equiv.Bridge.Num.pos_eqb_toNat, pos_ltb_toNat', hw,
      beq_self_eq_true, decide_true, Bool.and_true, ite_true, hs]
    rfl


/-- **Integer conversions agree**, at every pair of widths in the conversion's direction, on
defined and poison operands, with every flag. -/
theorem conv_agree_int (ι : PtrMap) (op : ConvOp) (sz sz' : positive) (hw : op.WidthOK sz.toNat sz'.toNat)
    (v : dvalue) (x : Val) :
    ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v x →
    ResultRel.Strict ι (.DTYPE_Base (.DTYPE_I sz'))
      (convert_pure op.vconv (.DTYPE_Base (.DTYPE_I sz)) v (.DTYPE_Base (.DTYPE_I sz')))
      (Val.cast (m := Except Outcome) op.lop op.lflags sz.toNat sz'.toNat x) := by
  intro h
  cases h with
  | int _ a =>
    have hE := convert_bits op sz sz' hw a
    simp only [convert_pure, Vellvm.Semantics.Operations.Conversion.get_base_conversion_type]
    rw [hE]
    simp only [Val.cast_int, CastOp.eval_val]
    exact .val _ _ (toDvb_rel ι sz' _)
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
    simp only [convert_pure, Vellvm.Semantics.Operations.Conversion.get_base_conversion_type,
      poisonOf_int', Val.cast_int, CastOp.eval_poison]
    cases op <;> exact .val _ _ (.poison _ (.int sz'.toNat) rfl)


/-- **Integer conversions agree**, at any source and destination types whose counterparts are `iw`
and `iw'`, in the conversion's direction. -/
theorem conv_agree (ι : PtrMap) (op : ConvOp) (dt dt' : dtyp) (w w' : Nat)
    (hty : TyRel dt (.int w)) (hty' : TyRel dt' (.int w')) (hw : op.WidthOK w w')
    (v : dvalue) (x : Val) :
    ValRel ι dt v x →
    ResultRel.Strict ι dt' (convert_pure op.vconv dt v dt')
      (Val.cast (m := Except Outcome) op.lop op.lflags w w' x) := by
  cases hty with
  | int sz => cases hty' with
    | int sz' => exact conv_agree_int ι op sz sz' hw v x

open Vellvm.Semantics.DynamicValues in
/-- Scope: against the direction, Vellvm raises an error on a defined operand (no claim). -/
theorem conv_width_scope (op : ConvOp) (sz sz' : positive) (hw : ¬ op.WidthOK sz.toNat sz'.toNat)
    (x : Integers.bit_int sz) :
    ∃ s, convert_pure_base op.vconv (.DTYPE_I sz) (.DVALUE_I sz x) (.DTYPE_I sz') = .raise_error s := by
  cases op <;> simp only [ConvOp.WidthOK] at hw <;>
    simp only [ConvOp.vconv, convert_pure_base, Equiv.Bridge.Num.pos_eqb_toNat, pos_ltb_toNat', hw,
      beq_self_eq_true, decide_false, Bool.and_false, Bool.false_eq_true, ite_false] <;>
    exact ⟨_, rfl⟩

/-! ## Lifting to `MG H`

`Val.icmp`, `Val.select` and `Val.cast` are generic in the monad; Lean gives no parametricity, so the
instances `Inst.exec` runs (`MG H`) are related to the `Except Outcome` instances of the statements
above here. `icmpVal`/`castVal` reduce to them at integer types and
`provRes` returns an integer unchanged. -/

section LiftMG
open LLVM2Lean.IR

theorem icmp_MG {H : Type} [HeapView H] (p : ICmpPred) (s : Bool) (w : Nat) (a b : PVal w) :
    Val.icmp (m := MG H) p s w (.int w a) (.int w b)
      = liftExcept (Val.icmp (m := Except Outcome) p s w (.int w a) (.int w b)) := by
  simp only [Val.icmp_int]; rfl

theorem icmpVal_int {H : Type} [LHeap H] [Who] (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    icmpVal (H := H) p s (.int w) a b = Val.icmp p s w a b := rfl

theorem select_MG {H : Type} [HeapView H] (t : Ty) (c : PVal 1) (a b : Val) :
    Val.select (m := MG H) t (.int 1 c) a b
      = liftExcept (Val.select (m := Except Outcome) t (.int 1 c) a b) := by
  simp [Val.select, Val.select1]; rfl

theorem cast_MG {H : Type} [HeapView H] (op : ConvOp) (w v : Nat) (x : PVal w) :
    Val.cast (m := MG H) op.lop op.lflags w v (.int w x)
      = liftExcept (Val.cast (m := Except Outcome) op.lop op.lflags w v (.int w x)) := by
  simp only [Val.cast_int]; rfl

theorem castVal_int {H : Type} [LHeap H] [Who] (op : ConvOp) (w v : Nat) (x : Val) :
    castVal (H := H) op.lop op.lflags (.int w) (.int v) x = Val.cast op.lop op.lflags w v x := by
  cases op <;> rfl

theorem provRes_int {H : Type} [LHeap H] [Who] (ρ : Env) (sl : I2PSlice) (w : Nat) (x : PVal w) :
    provRes (H := H) ρ sl (.int w x) = pure (.int w x) := by
  unfold provRes; split <;> first | rfl | simp_all

end LiftMG

/-! ## Non-vacuity, on corpus programs, and mutations -/

section Examples
open Vellvm.Numeric.Integers (repr)

/-- `third_party/vellvm/tests/ll/icmp.ll`: `icmp slt i32 -25, -17` is `true`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_icmp false .Slt (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-25)))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-17))))))
    (Val.icmp (m := Except Outcome) .slt false 32
      (.int 32 (.val (BitVec.ofInt 32 (-25)))) (.int 32 (.val (BitVec.ofInt 32 (-17))))) := by
  decide
/-- Mutation: `sgt` on LLVM2Lean's side is `false`, so the relation fails. (`ult` would not be a
mutation here: `0xFFFFFFE7 < 0xFFFFFFEF` is also true.) -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_icmp false .Slt (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-25)))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-17))))))
    (Val.icmp (m := Except Outcome) .sgt false 32
      (.int 32 (.val (BitVec.ofInt 32 (-25)))) (.int 32 (.val (BitVec.ofInt 32 (-17))))) := by
  decide

/-- `tests/llvm-arith/i1/cast-poison.ll`, `icmp samesign` at `i1`: `samesign eq i1 0, 1` is poison
(the signs differ). -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_icmp true .Eq (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0)))) (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))))
    (Val.icmp (m := Except Outcome) .eq true 1 (.int 1 (.val 0)) (.int 1 (.val 1))) := by
  decide
/-- Mutation: drop `samesign` on LLVM2Lean's side: `false`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_icmp true .Eq (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0)))) (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))))
    (Val.icmp (m := Except Outcome) .eq false 1 (.int 1 (.val 0)) (.int 1 (.val 1))) := by
  decide
/-- `samesign eq i1 0, 0` (`cast-poison.ll:634`) is `true`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_icmp true .Eq (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0)))) (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0)))))
    (Val.icmp (m := Except Outcome) .eq true 1 (.int 1 (.val 0)) (.int 1 (.val 0))) := by
  decide
/-- A poison operand: `icmp ult i32 poison, 3` is poison on both sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_icmp false .Ult (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base .DVALUE_Poison) (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3)))))
    (Val.icmp (m := Except Outcome) .ult false 32 (.int 32 .poison) (.int 32 (.val 3))) := by
  decide

/-- `tests/llvm-arith/i1/control-poison.ll` `@sel_i64`: `select i1 1, i64 10, i64 20` is `10`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 64))
    (eval_select (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))) (.DTYPE_Base (.DTYPE_I 64))
      (.DVALUE_Base (.DVALUE_I 64 (repr 64 (Z.ofInt 10))))
      (.DVALUE_Base (.DVALUE_I 64 (repr 64 (Z.ofInt 20)))))
    (Val.select (m := Except Outcome) (.int 64) (.int 1 (.val 1)) (.int 64 (.val 10))
      (.int 64 (.val 20))) := by
  decide
/-- Mutation: the other condition on LLVM2Lean's side: `20`. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 64))
    (eval_select (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))) (.DTYPE_Base (.DTYPE_I 64))
      (.DVALUE_Base (.DVALUE_I 64 (repr 64 (Z.ofInt 10))))
      (.DVALUE_Base (.DVALUE_I 64 (repr 64 (Z.ofInt 20)))))
    (Val.select (m := Except Outcome) (.int 64) (.int 1 (.val 0)) (.int 64 (.val 10))
      (.int 64 (.val 20))) := by
  decide
/-- `@sel_i64(i1 poison)` is poison on both sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 64))
    (eval_select (.DVALUE_Base .DVALUE_Poison) (.DTYPE_Base (.DTYPE_I 64))
      (.DVALUE_Base (.DVALUE_I 64 (repr 64 (Z.ofInt 10))))
      (.DVALUE_Base (.DVALUE_I 64 (repr 64 (Z.ofInt 20)))))
    (Val.select (m := Except Outcome) (.int 64) (.int 1 .poison) (.int 64 (.val 10))
      (.int 64 (.val 20))) := by
  -- `poison_of_dtyp` reads `dtyp_is_empty`, defined by well-founded recursion: unfold it first.
  simp only [eval_select, Vellvm.Semantics.DynamicValues.poison_of_dtyp, dtyp_is_empty.eq_1]
  decide
/-- Mutation: LLVM2Lean picks an arm (`i1 1`) where Vellvm's condition is poison: not related. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 64))
    (eval_select (.DVALUE_Base .DVALUE_Poison) (.DTYPE_Base (.DTYPE_I 64))
      (.DVALUE_Base (.DVALUE_I 64 (repr 64 (Z.ofInt 10))))
      (.DVALUE_Base (.DVALUE_I 64 (repr 64 (Z.ofInt 20)))))
    (Val.select (m := Except Outcome) (.int 64) (.int 1 (.val 1)) (.int 64 (.val 10))
      (.int 64 (.val 20))) := by
  simp only [eval_select, Vellvm.Semantics.DynamicValues.poison_of_dtyp, dtyp_is_empty.eq_1]
  decide
/-- The unchosen arm may be poison (`select i1 0, i64 poison, i64 20` is `20`). -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 64))
    (eval_select (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0)))) (.DTYPE_Base (.DTYPE_I 64))
      (.DVALUE_Base .DVALUE_Poison) (.DVALUE_Base (.DVALUE_I 64 (repr 64 (Z.ofInt 20)))))
    (Val.select (m := Except Outcome) (.int 64) (.int 1 (.val 0)) (.int 64 .poison)
      (.int 64 (.val 20))) := by
  decide

/-- `tests/llvm-arith/i1/cast-poison.ll:110-116`, `trunc nsw i8 to i1`: `-1` gives `1`, `1` gives
poison. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (convert_pure (.Trunc false true) (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-1))))) (.DTYPE_Base (.DTYPE_I 1)))
    (Val.cast (m := Except Outcome) .trunc { nsw := true } 8 1 (.int 8 (.val 0xFF))) := by
  decide
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (convert_pure (.Trunc false true) (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt 1)))) (.DTYPE_Base (.DTYPE_I 1)))
    (Val.cast (m := Except Outcome) .trunc { nsw := true } 8 1 (.int 8 (.val 1))) := by
  decide
/-- Mutation: `nuw` instead of `nsw` on LLVM2Lean's side: `trunc nuw i8 1` is `1`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (convert_pure (.Trunc false true) (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt 1)))) (.DTYPE_Base (.DTYPE_I 1)))
    (Val.cast (m := Except Outcome) .trunc { nuw := true } 8 1 (.int 8 (.val 1))) := by
  decide
/-- `cast-poison.ll:63-66`, `trunc nuw nsw i2 1 to i1` is poison. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (convert_pure (.Trunc true true) (.DTYPE_Base (.DTYPE_I 2))
      (.DVALUE_Base (.DVALUE_I 2 (repr 2 (Z.ofInt 1)))) (.DTYPE_Base (.DTYPE_I 1)))
    (Val.cast (m := Except Outcome) .trunc { nuw := true, nsw := true } 2 1 (.int 2 (.val 1))) := by
  decide

/-- `cast-poison.ll:352-360`, `zext nneg i1 1 to i2` is poison; `zext nneg i1 0` is `0`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 2))
    (convert_pure (.Zext true) (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))) (.DTYPE_Base (.DTYPE_I 2)))
    (Val.cast (m := Except Outcome) .zext { nneg := true } 1 2 (.int 1 (.val 1))) := by
  decide
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 2))
    (convert_pure (.Zext true) (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0)))) (.DTYPE_Base (.DTYPE_I 2)))
    (Val.cast (m := Except Outcome) .zext { nneg := true } 1 2 (.int 1 (.val 0))) := by
  decide
/-- Mutation: drop `nneg` on LLVM2Lean's side: `zext i1 1 to i2` is `1`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 2))
    (convert_pure (.Zext true) (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))) (.DTYPE_Base (.DTYPE_I 2)))
    (Val.cast (m := Except Outcome) .zext {} 1 2 (.int 1 (.val 1))) := by
  decide

/-- `cast-poison.ll:365-371`, `sext i1 1 to i2` is `-1`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 2))
    (convert_pure .Sext (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))) (.DTYPE_Base (.DTYPE_I 2)))
    (Val.cast (m := Except Outcome) .sext {} 1 2 (.int 1 (.val 1))) := by
  decide
/-- Mutation: `zext` on LLVM2Lean's side: `1`, not `-1`. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 2))
    (convert_pure .Sext (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))) (.DTYPE_Base (.DTYPE_I 2)))
    (Val.cast (m := Except Outcome) .zext {} 1 2 (.int 1 (.val 1))) := by
  decide
/-- A poison operand: `sext i32 poison to i64` is poison on both sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 64))
    (convert_pure .Sext (.DTYPE_Base (.DTYPE_I 32)) (.DVALUE_Base .DVALUE_Poison)
      (.DTYPE_Base (.DTYPE_I 64)))
    (Val.cast (m := Except Outcome) .sext {} 32 64 (.int 32 .poison)) := by
  decide

/-- The theorems instantiated with the `ValRel` hypotheses discharged: `icmp_agree_int`
on `icmp.ll`'s `slt -25, -17`, `icmp_agree` on `samesign`, `select_agree` on `@sel_i64`, and
`conv_agree_int`/`conv_agree` on `cast-poison.ll`'s `trunc nsw i8 -1 to i1` and a `sext i1 to i2`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_icmp false .Slt (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-25)))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-17))))))
    (Val.icmp (m := Except Outcome) (icmpPred .Slt) false (32 : positive).toNat
      (.int _ (.val (toBV _ (repr 32 (Z.ofInt (-25))))))
      (.int _ (.val (toBV _ (repr 32 (Z.ofInt (-17))))))) :=
  icmp_agree_int PtrMap.empty .Slt false 32 _ _ _ _ (.int 32 _) (.int 32 _)
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_icmp true .Ult (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-1)))))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt 1)))))
    (Val.icmp (m := Except Outcome) (icmpPred .Ult) true (8 : positive).toNat
      (.int _ (.val (toBV _ (repr 8 (Z.ofInt (-1))))))
      (.int _ (.val (toBV _ (repr 8 (Z.ofInt 1)))))) :=
  icmp_agree PtrMap.empty .Ult true _ _ (.int 8) _ _ _ _ (.int 8 _) (.int 8 _)
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 64))
    (eval_select (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))) (.DTYPE_Base (.DTYPE_I 64))
      (.DVALUE_Base (.DVALUE_I 64 (repr 64 (Z.ofInt 10))))
      (.DVALUE_Base (.DVALUE_I 64 (repr 64 (Z.ofInt 20)))))
    (Val.select (m := Except Outcome) (.int (64 : positive).toNat)
      (.int _ (.val (toBV _ (repr 1 (Z.ofInt 1)))))
      (.int _ (.val (toBV _ (repr 64 (Z.ofInt 10)))))
      (.int _ (.val (toBV _ (repr 64 (Z.ofInt 20)))))) :=
  select_agree PtrMap.empty _ _ (.int 64) (by simp [dtyp_is_empty]) _ _ _ _ _ _ (.int 1 _) (.int 64 _) (.int 64 _)
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (convert_pure (ConvOp.trunc false true).vconv (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-1))))) (.DTYPE_Base (.DTYPE_I 1)))
    (Val.cast (m := Except Outcome) (ConvOp.trunc false true).lop (ConvOp.trunc false true).lflags
      (8 : positive).toNat (1 : positive).toNat (.int _ (.val (toBV _ (repr 8 (Z.ofInt (-1))))))) :=
  conv_agree_int PtrMap.empty (.trunc false true) 8 1 (by decide) _ _ (.int 8 _)
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 2))
    (convert_pure ConvOp.sext.vconv (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))) (.DTYPE_Base (.DTYPE_I 2)))
    (Val.cast (m := Except Outcome) ConvOp.sext.lop ConvOp.sext.lflags
      (1 : positive).toNat (2 : positive).toNat (.int _ (.val (toBV _ (repr 1 (Z.ofInt 1)))))) :=
  conv_agree PtrMap.empty .sext _ _ _ _ (.int 1) (.int 2) (by decide) _ _ (.int 1 _)

end Examples

end Equiv.Ops
