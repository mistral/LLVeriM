import Equiv.Ops.Result
import Equiv.Bridge.Int
import LLVM2Lean.IR.Sem.State

/-!
# Integer arithmetic: `add`, `sub`, `mul` with `nuw`/`nsw`

Vellvm: `eval_iop` (`Vellvm/Semantics/DynamicValues.lean:890`), through `eval_iop_integer_base`
(`:762`) and `eval_int_op` (`:598-640`), at the interpreter's parameters `ParamsV IPZ IPZTheory`.
LLVM2Lean: `Val.binOp` (`LLVM2Lean/IR/Value/Dyn.lean:177`), through `IBinOp.run` = `ubDec` then
`eval` = `lift2 evalBits` (`LLVM2Lean/IR/Value/Int.lean:94-225`), taken in `Except Outcome`
(`Equiv/Ops/Result.lean`).

## Statements

* `eval_int_op_arith`: on defined operands of width `sz`,
  Vellvm's `eval_int_op` *is* LLVM2Lean's `evalBits`, read back through `toDvb`; tests in Vellvm's
  order (`nuw` then `nsw`, `||`) against LLVM2Lean's (`nsw` then `nuw`): both are pure, so the order
  does not matter. `ubDec_arith`: LLVM2Lean's UB check is `false` for these operations.
* `arith_agree_int`: at `DTYPE_I sz`, every width, every pair of related operands (defined or
  poison), both flags: `ResultRel.Strict`, i.e. both sides in scope and agreeing.
* `arith_agree`: `∀ dt`, at the LLVM2Lean width `w` that the type gives
  (`TyRel dt (.int w)`, as `Corr` relates the instruction's type).

## Scope

* `DTYPE_Iptr` (Vellvm's `iptr`, `eval_int_op` at `Int := Z`, `mul` raising OOM on overflow) has no
  LLVM2Lean counterpart (`TyRel.not_iptr`): no value of it is related to anything, so no theorem
  here speaks of it. `iptr_scope` records it.
-/

namespace Equiv.Ops

open Equiv.Bridge
open Equiv.Bridge.Int (toBV ofBV)
open Vellvm.Numeric
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst (ibinop)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base eval_iop eval_int_op)
open Vellvm.Semantics.EOU (EOU)
open LLVM2Lean.IR (Val Outcome IBinOp IFlags PVal)

attribute [local instance] IPZ IPZTheory

/-- The three operations of this family. -/
inductive ArithOp where
  | add | sub | mul
  deriving DecidableEq, Repr

/-- Vellvm's opcode, with its flags. -/
def ArithOp.vop : ArithOp → Bool → Bool → ibinop
  | .add, nuw, nsw => .Add nuw nsw
  | .sub, nuw, nsw => .Sub nuw nsw
  | .mul, nuw, nsw => .Mul nuw nsw

/-- LLVM2Lean's opcode. -/
def ArithOp.lop : ArithOp → IBinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul

/-- LLVM2Lean's flags: `nuw` and `nsw`, every other field at its default. For `add`, `sub` and `mul`
only `nuw` and `nsw` matter (`IBinOp.poisonCond` reads no other field). Obligation for the `Corr`
instruction case: the `IFlags` that LLVM2Lean's elaborator gives the instruction
agree with `arithFlags nuw nsw` on `nuw` and `nsw`. -/
def arithFlags (nuw nsw : Bool) : IFlags := { nuw := nuw, nsw := nsw }

/-- An LLVM2Lean scalar result as a Vellvm `dvalue_base` of width `sz`. -/
def toDvb (sz : positive) : PVal sz.toNat → dvalue_base
  | .poison => .DVALUE_Poison
  | .val b => .DVALUE_I sz (ofBV sz b)

open Vellvm.Semantics.VellvmIntegers in
private theorem eval_int_op_add (nuw nsw : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    eval_int_op (ArithOp.add.vop nuw nsw) x y
      = pure (toDvb sz (ArithOp.add.lop.evalBits (arithFlags nuw nsw) (toBV sz x) (toBV sz y))) := by
  have h1 : (equ (add_carry x y zero) one : Bool) = (toBV sz x).uaddOverflow (toBV sz y) :=
    Equiv.Bridge.Int.add_carry_bits sz x y
  have h2 : (equ (add_overflow x y zero) one : Bool) = (toBV sz x).saddOverflow (toBV sz y) :=
    Equiv.Bridge.Int.add_overflow_bits sz x y
  have h3 : ofBV sz (toBV sz x + toBV sz y) = add x y := by
    rw [← Equiv.Bridge.Int.toBV_add, Equiv.Bridge.Int.ofBV_toBV]; rfl
  simp only [ArithOp.vop, ArithOp.lop, eval_int_op]
  simp only [mequ, madd_carry, madd_overflow, mone, mzero, madd]
  rw [h1, h2]
  simp only [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, arithFlags]
  cases nuw <;> cases nsw <;>
    cases (toBV sz x).uaddOverflow (toBV sz y) <;>
    cases (toBV sz x).saddOverflow (toBV sz y) <;>
    simp [toDvb, Vellvm.Semantics.DynamicValues.dvp, Vellvm.Semantics.DynamicValues.tdb, h3] <;> rfl
open Vellvm.Semantics.VellvmIntegers in
private theorem eval_int_op_sub (nuw nsw : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    eval_int_op (ArithOp.sub.vop nuw nsw) x y
      = pure (toDvb sz (ArithOp.sub.lop.evalBits (arithFlags nuw nsw) (toBV sz x) (toBV sz y))) := by
  have h1 : (equ (sub_borrow x y zero) one : Bool) = (toBV sz x).usubOverflow (toBV sz y) :=
    Equiv.Bridge.Int.sub_borrow_bits sz x y
  have h2 : (equ (sub_overflow x y zero) one : Bool) = (toBV sz x).ssubOverflow (toBV sz y) :=
    Equiv.Bridge.Int.sub_overflow_bits sz x y
  have h3' : ofBV sz (toBV sz x - toBV sz y) = sub x y := by
    rw [← Equiv.Bridge.Int.toBV_sub, Equiv.Bridge.Int.ofBV_toBV]; rfl
  simp only [ArithOp.vop, ArithOp.lop, eval_int_op]
  simp only [mequ, msub_borrow, msub_overflow, mone, mzero, msub]
  rw [h1, h2]
  simp only [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, arithFlags]
  cases nuw <;> cases nsw <;>
    cases (toBV sz x).usubOverflow (toBV sz y) <;>
    cases (toBV sz x).ssubOverflow (toBV sz y) <;>
    simp [toDvb, Vellvm.Semantics.DynamicValues.dvp, Vellvm.Semantics.DynamicValues.tdb, h3'] <;> rfl

open Vellvm.Semantics.VellvmIntegers in
private theorem eval_int_op_mul (nuw nsw : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    eval_int_op (ArithOp.mul.vop nuw nsw) x y
      = pure (toDvb sz (ArithOp.mul.lop.evalBits (arithFlags nuw nsw) (toBV sz x) (toBV sz y))) := by
  have h1 : (((unsigned x).mul (unsigned y)).gtb (unsigned (mul x y)) : Bool)
      = (toBV sz x).umulOverflow (toBV sz y) := Equiv.Bridge.Int.mul_nuw_bits sz x y
  have h2 : (((min_signed (I := Integers.bit_int sz)).gtb ((signed x).mul (signed y)) ||
      ((signed x).mul (signed y)).gtb (max_signed (I := Integers.bit_int sz))) : Bool)
      = (toBV sz x).smulOverflow (toBV sz y) := Equiv.Bridge.Int.mul_nsw_bits sz x y
  have h3 : ofBV sz (toBV sz x * toBV sz y) = mul x y := by
    rw [← Equiv.Bridge.Int.toBV_mul, Equiv.Bridge.Int.ofBV_toBV]; rfl
  have hb : ∀ {β} (f : Integers.bit_int sz → EOU β), (pure (mul x y) >>= f) = f (mul x y) :=
    fun _ => rfl
  simp only [ArithOp.vop, ArithOp.lop, eval_int_op]
  simp only [mmul, munsigned, msigned, mmin_signed, mmax_signed, mdtyp_of_int]
  rw [hb]
  split
  · next h => simp at h
  have hmin : ∀ (f : Z → Bool), (f <$> (pure (min_signed (I := Integers.bit_int sz)) : Option Z))
      = some (f (min_signed (I := Integers.bit_int sz))) := fun _ => rfl
  have hmax : ∀ (f : Z → Bool), (f <$> (pure (max_signed (I := Integers.bit_int sz)) : Option Z))
      = some (f (max_signed (I := Integers.bit_int sz))) := fun _ => rfl
  simp only [hmin, hmax, h1, h2]
  simp only [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, arithFlags]
  cases nuw <;> cases nsw <;>
    cases (toBV sz x).umulOverflow (toBV sz y) <;>
    cases (toBV sz x).smulOverflow (toBV sz y) <;>
    simp [toDvb, Vellvm.Semantics.DynamicValues.dvp, Vellvm.Semantics.DynamicValues.tdb, h3] <;> rfl

/-- **The composed lemma**: Vellvm's `eval_int_op` on `bit_int sz` is LLVM2Lean's
`evalBits` on the bits, for `add`, `sub`, `mul` with every flag. -/
theorem eval_int_op_arith (op : ArithOp) (nuw nsw : Bool) (sz : positive)
    (x y : Integers.bit_int sz) :
    eval_int_op (op.vop nuw nsw) x y
      = pure (toDvb sz (op.lop.evalBits (arithFlags nuw nsw) (toBV sz x) (toBV sz y))) := by
  cases op
  · exact eval_int_op_add nuw nsw sz x y
  · exact eval_int_op_sub nuw nsw sz x y
  · exact eval_int_op_mul nuw nsw sz x y

/-- LLVM2Lean's UB check never fires on these operations. -/
theorem ubDec_arith (op : ArithOp) {w : Nat} (a b : PVal w) : op.lop.ubDec a b = false := by
  cases op <;> rfl

theorem toDvb_rel (ι : PtrMap) (sz : positive) (r : PVal sz.toNat) :
    ValRel ι (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base (toDvb sz r)) (.int sz.toNat r) := by
  cases r with
  | poison => exact .poison _ (.int sz.toNat) rfl
  | val b =>
    have := ValRel.int (ι := ι) sz (ofBV sz b)
    rwa [show toBV _ (ofBV sz b) = b from Equiv.Bridge.Int.toBV_ofBV sz b] at this

private theorem poisonOf_int (w : Nat) : Val.poisonOf (.int w) = .int w .poison := rfl

/-- **Integer arithmetic agrees**, at every width, on defined and poison operands, with every
combination of `nuw` and `nsw`: both sides are in scope and their results are related. -/
theorem arith_agree_int (ι : PtrMap) (op : ArithOp) (nuw nsw : Bool) (sz : positive)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₁ x₁ → ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₂ x₂ →
    ResultRel.Strict ι (.DTYPE_Base (.DTYPE_I sz))
      (eval_iop (op.vop nuw nsw) (.DTYPE_Base (.DTYPE_I sz)) v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (arithFlags nuw nsw) sz.toNat x₁ x₂) := by
  intro h1 h2
  cases h1 with
  | int _ a =>
    cases h2 with
    | int _ b =>
      have hE : eval_int_op (op.vop nuw nsw) a b
          = pure (toDvb sz (op.lop.evalBits (arithFlags nuw nsw) (toBV sz a) (toBV sz b))) := by
        exact eval_int_op_arith op nuw nsw sz a b
      have hR := toDvb_rel ι sz (op.lop.evalBits (arithFlags nuw nsw) (toBV sz a) (toBV sz b))
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base]
      split
      · rename_i e _
        have : e = rfl := rfl
        subst this
        rw [hE]
        have hu : op.lop.ubDec (PVal.val (toBV _ a)) (PVal.val (toBV _ b)) = false := by
          cases op <;> rfl
        simp only [Val.binOp_int, IBinOp.run, hu]
        exact .val _ _ hR
      · rename_i hne _
        exact absurd rfl hne
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
      have hu : ∀ (p : PVal sz.toNat), op.lop.ubDec p PVal.poison = false := by
        intro p; cases op <;> rfl
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, poisonOf_int,
        Val.binOp_int, IBinOp.run, hu]
      cases op <;> exact .val _ _ (.poison _ (.int sz.toNat) rfl)
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
    have hu : ∀ (p : PVal sz.toNat), op.lop.ubDec PVal.poison p = false := by
      intro p; cases op <;> rfl
    cases h2 with
    | int _ b =>
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, poisonOf_int,
        Val.binOp_int, IBinOp.run, hu]
      cases op <;> exact .val _ _ (.poison _ (.int sz.toNat) rfl)
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, poisonOf_int,
        Val.binOp_int, IBinOp.run, hu]
      cases op <;> exact .val _ _ (.poison _ (.int sz.toNat) rfl)

/-- **Integer arithmetic agrees**: at any Vellvm type `dt` whose
counterpart is `iw` (the instruction's type, as `Corr` relates it). -/
theorem arith_agree (ι : PtrMap) (op : ArithOp) (nuw nsw : Bool) (dt : dtyp) (w : Nat)
    (hty : TyRel dt (.int w)) (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι dt v₁ x₁ → ValRel ι dt v₂ x₂ →
    ResultRel.Strict ι dt (eval_iop (op.vop nuw nsw) dt v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (arithFlags nuw nsw) w x₁ x₂) := by
  cases hty with
  | int sz => exact arith_agree_int ι op nuw nsw sz v₁ v₂ x₁ x₂

/-- Scope: `iptr` has no counterpart, so no Vellvm value at `DTYPE_Iptr` is related. -/
theorem iptr_scope (ι : PtrMap) (v : dvalue) (x : Val) :
    ¬ ValRel ι (.DTYPE_Base .DTYPE_Iptr) v x := by
  intro h; cases h with
  | poison _ t ht => cases ht

/-! ## Lifting to LLVM2Lean's instruction monad

`Inst.exec` (`LLVM2Lean/IR/Sem/Inst.lean:475`) runs `Val.binOp` in `MG H`. `Val.binOp` is generic in
its monad, but Lean gives no parametricity, so the lift is proved: on scalar operands, `Val.binOp` in
`MG H` is `liftExcept` of `Val.binOp` in `Except Outcome`, the monad of the theorems above. -/

section LiftMG
open LLVM2Lean.IR (MG HeapView liftExcept liftExcept_ok)

private theorem asInt_MG {H : Type} [HeapView H] (w : Nat) (a : Val) :
    Val.asInt (m := MG H) w a = liftExcept (Val.asInt (m := Except Outcome) w a) := by
  cases a <;> simp [Val.asInt, LLVM2Lean.IR.throwIllFormed] <;> (try split) <;> rfl

private theorem run_MG {H : Type} [HeapView H] {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    op.run (m := MG H) fl a b = liftExcept (op.run (m := Except Outcome) fl a b) := by
  simp only [IBinOp.run]; split <;> rfl

/-- `Val.binOp` on a non-vector first operand, in `MG H`, is the `Except Outcome` one lifted. -/
theorem binOp_MG {H : Type} [HeapView H] (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val)
    (ha : ∀ as, a ≠ .vec as) :
    Val.binOp (m := MG H) op fl w a b
      = liftExcept (Val.binOp (m := Except Outcome) op fl w a b) := by
  have h : ∀ (m : Type → Type) [Monad m] [MonadExceptOf Outcome m],
      Val.binOp (m := m) op fl w a b
        = (do return .int w (← op.run fl (← a.asInt w) (← b.asInt w))) := by
    intro m _ _; cases a <;> simp_all [Val.binOp]
  rw [h, h, asInt_MG, asInt_MG]
  cases Val.asInt (m := Except Outcome) w a with
  | error e => rfl
  | ok x =>
    cases Val.asInt (m := Except Outcome) w b with
    | error e => rfl
    | ok y =>
      simp only [liftExcept_ok, pure_bind]
      show (do let r ← op.run (m := MG H) fl x y; pure (Val.int w r))
        = liftExcept (do let r ← op.run (m := Except Outcome) fl x y; pure (Val.int w r))
      rw [run_MG]; cases op.run (m := Except Outcome) fl x y <;> simp <;> rfl

/-- The arithmetic case of `binOp_MG`: what `Inst.exec` runs on scalar integer operands. -/
theorem arith_binOp_MG {H : Type} [HeapView H] (op : ArithOp) (nuw nsw : Bool) (w : Nat)
    (a b : PVal w) :
    Val.binOp (m := MG H) op.lop (arithFlags nuw nsw) w (.int w a) (.int w b)
      = liftExcept (Val.binOp (m := Except Outcome) op.lop (arithFlags nuw nsw) w
          (.int w a) (.int w b)) :=
  binOp_MG _ _ _ _ _ (fun _ h => by cases h)

end LiftMG

/-! ## Non-vacuity, on corpus programs, and mutations -/

section Examples
open Vellvm.Numeric.Integers (repr)

/-- `third_party/vellvm/tests/llvm-arith/i32/add_nsw.ll`: `add nsw i32 -2147483648, -1` is poison
on both sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Add false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-2147483648)))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) .add { nsw := true } 32
      (.int 32 (.val 0x80000000)) (.int 32 (.val 0xFFFFFFFF))) := by
  decide
/-- Mutation: drop LLVM2Lean's `nsw`; its result is then the defined `0x7FFFFFFF`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Add false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-2147483648)))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) .add {} 32
      (.int 32 (.val 0x80000000)) (.int 32 (.val 0xFFFFFFFF))) := by
  decide
/-- Mutation: another constant (`-2147483647`); no overflow, so not poison on LLVM2Lean's side. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Add false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-2147483648)))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) .add { nsw := true } 32
      (.int 32 (.val 0x80000001)) (.int 32 (.val 0xFFFFFFFF))) := by
  decide

/-- `third_party/vellvm/tests/llvm-arith/i32/sub_neg.ll`: `sub i32 9, 10` is `4294967295` on both
sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Sub false false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 9))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 10)))))
    (Val.binOp (m := Except Outcome) .sub {} 32 (.int 32 (.val 9)) (.int 32 (.val 10))) := by
  decide
/-- Mutation: add `nuw` on LLVM2Lean's side only; `9 - 10` borrows, so LLVM2Lean gives poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Sub false false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 9))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 10)))))
    (Val.binOp (m := Except Outcome) .sub { nuw := true } 32 (.int 32 (.val 9)) (.int 32 (.val 10))) := by
  decide

/-- `third_party/vellvm/tests/llvm-arith/i32/mul_nuw.ll`: `mul nuw i32 4294967295, 100000` is
poison on both sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Mul true false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4294967295))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 100000)))))
    (Val.binOp (m := Except Outcome) .mul { nuw := true } 32
      (.int 32 (.val 4294967295)) (.int 32 (.val 100000))) := by
  decide
/-- Mutation: the opcode (`add` for `mul`). -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Mul false false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4294967295))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 100000)))))
    (Val.binOp (m := Except Outcome) .add {} 32
      (.int 32 (.val 4294967295)) (.int 32 (.val 100000))) := by
  decide

/-- `third_party/vellvm/tests/llvm-arith/i32/mul_nsw.ll`: `mul nsw i32 2147483647, -2` is poison
on both sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Mul false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2147483647))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-2))))))
    (Val.binOp (m := Except Outcome) .mul { nsw := true } 32
      (.int 32 (.val 2147483647)) (.int 32 (.val 0xFFFFFFFE))) := by
  decide
/-- Mutation: drop `nsw` on LLVM2Lean's side; the wrapped product `2` is not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Mul false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2147483647))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-2))))))
    (Val.binOp (m := Except Outcome) .mul {} 32
      (.int 32 (.val 2147483647)) (.int 32 (.val 0xFFFFFFFE))) := by
  decide

/-- A poison operand (add_nsw.ll with its first operand replaced by poison): poison on both sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Add false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base .DVALUE_Poison) (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) .add { nsw := true } 32
      (.int 32 .poison) (.int 32 (.val 0xFFFFFFFF))) := by
  decide
/-- Mutation: LLVM2Lean's operand defined (`0`) where Vellvm's is poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Add false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base .DVALUE_Poison) (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) .add { nsw := true } 32
      (.int 32 (.val 0)) (.int 32 (.val 0xFFFFFFFF))) := by
  decide

/-- The theorems with hypotheses, discharged on add_nsw.ll: `arith_agree_int`
and `arith_agree` at `TyRel.int 32`, with the operands related by `ValRel.int`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (ArithOp.add.vop false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-2147483648)))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) ArithOp.add.lop (arithFlags false true) (32 : positive).toNat
      (.int (32 : positive).toNat (.val (toBV _ (repr 32 (Z.ofInt (-2147483648))))))
      (.int (32 : positive).toNat (.val (toBV _ (repr 32 (Z.ofInt (-1))))))) :=
  arith_agree_int PtrMap.empty .add false true 32 _ _ _ _ (.int 32 _) (.int 32 _)
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (ArithOp.add.vop false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-2147483648)))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) ArithOp.add.lop (arithFlags false true) (32 : positive).toNat
      (.int (32 : positive).toNat (.val (toBV _ (repr 32 (Z.ofInt (-2147483648))))))
      (.int (32 : positive).toNat (.val (toBV _ (repr 32 (Z.ofInt (-1))))))) :=
  arith_agree PtrMap.empty .add false true _ _ (TyRel.int 32) _ _ _ _ (.int 32 _) (.int 32 _)

end Examples

end Equiv.Ops
