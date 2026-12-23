import Equiv.Ops.IntArith

/-!
# Integer division and remainder: `udiv`, `sdiv` (with `exact`), `urem`, `srem`

Vellvm: `eval_iop` (`Vellvm/Semantics/DynamicValues.lean:890`), through `eval_iop_integer_base`
(`:762`, with its own poison-operand cases for division) and `eval_int_op` (`:679-736`), at
`ParamsV IPZ IPZTheory`. LLVM2Lean: `Val.binOp` (`LLVM2Lean/IR/Value/Dyn.lean:177`), through
`IBinOp.run` = `ubDec` (UB, decided before the value) then `eval` = `lift2 evalBits`
(`LLVM2Lean/IR/Value/Int.lean:94-216`), in `Except Outcome` (`Equiv/Ops/Result.lean`); the lift to
`MG H` is `binOp_MG` (`Equiv/Ops/IntArith.lean`).

## What each side says

| operands | Vellvm | LLVM2Lean |
|---|---|---|
| divisor `0` | `raise_ub` | `ub` (`ubBits`: `isDiv ∧ y = 0`) |
| `sdiv`/`srem` `INT_MIN, -1` | `raise_ub` | `ub` (`ubBits`: `isSDiv ∧ x = INT_MIN ∧ y = -1`) |
| `exact`, inexact `udiv`/`sdiv` | poison | poison (`poisonCond`) |
| poison divisor | `raise_ub` | `ub` (`ubDec`: divisor may be `0`) |
| poison dividend, divisor `0` | `raise_ub` | `ub` |
| `sdiv`/`srem` poison dividend, divisor `-1` | `raise_ub` | `ub` (dividend may be `INT_MIN`) |
| other poison dividend | poison | poison |

## Statements

* `eval_int_op_div` (the composed lemma, as `eval_int_op_arith`): on defined operands
  of width `sz`, Vellvm's `eval_int_op` is UB exactly when LLVM2Lean's `ubBits` holds, and is
  otherwise LLVM2Lean's `evalBits`, read back through `toDvb`. Vellvm's tests run in the order
  zero divisor, then overflow, then `exact`; LLVM2Lean's `ubDec` (both UB tests) before `evalBits`
  (the `exact` test): the same partition.
* `div_agree_int`: at `DTYPE_I sz`, every width, every pair of related operands (defined or poison),
  both values of `exact`: `ResultRel.Strict`.
* `div_agree`: at any `dt` with `TyRel dt (.int w)`.

## Scope

* `iptr`: no counterpart (`iptr_scope`); Vellvm raises an error on `sdiv`/`srem` at `iptr` anyway.
* `urem`/`srem` have no `exact` flag in LLVM; `DivOp.vop` ignores `ex` for them and LLVM2Lean's
  `poisonCond` ignores `exact` for them, so the theorems quantify over `ex` uniformly.
-/

namespace Equiv.Ops

open Equiv.Bridge
open Equiv.Bridge.Int (toBV ofBV)
open Vellvm.Numeric
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst (ibinop)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base eval_iop eval_int_op)
open Vellvm.Semantics.EOU (EOU)
open LLVM2Lean.IR (Val Outcome IBinOp IFlags PVal)

attribute [local instance] IPZ IPZTheory

/-- The four operations of this family. -/
inductive DivOp where
  | udiv | sdiv | urem | srem
  deriving DecidableEq, Repr

/-- Vellvm's opcode; `ex` is the `exact` flag of `udiv`/`sdiv`, ignored by the remainders. -/
def DivOp.vop : DivOp → Bool → ibinop
  | .udiv, ex => .UDiv ex
  | .sdiv, ex => .SDiv ex
  | .urem, _ => .URem
  | .srem, _ => .SRem

/-- LLVM2Lean's opcode. -/
def DivOp.lop : DivOp → IBinOp
  | .udiv => .udiv
  | .sdiv => .sdiv
  | .urem => .urem
  | .srem => .srem

/-- LLVM2Lean's flags: `exact`, every other field at its default (`poisonCond` of these operations
reads only `exact`, and only for `udiv`/`sdiv`). Obligation for the `Corr` instruction case: the
elaborated `IFlags` agree with `divFlags ex` on `exact`. -/
def divFlags (ex : Bool) : IFlags := { exact := ex }

open Vellvm.Semantics.VellvmIntegers in
private theorem eval_int_op_udiv (ex : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    (DivOp.udiv.lop.ubBits (toBV sz x) (toBV sz y) = true →
      ∃ s, eval_int_op (DivOp.udiv.vop ex) x y = .raise_ub s) ∧
    (DivOp.udiv.lop.ubBits (toBV sz x) (toBV sz y) = false →
      eval_int_op (DivOp.udiv.vop ex) x y
        = pure (toDvb sz (DivOp.udiv.lop.evalBits (divFlags ex) (toBV sz x) (toBV sz y)))) := by
  have h0 : Z.eqb (unsigned y) 0 = (toBV sz y == 0) := Equiv.Bridge.Int.unsigned_eqb_zero sz y
  have h1 : (!(Z.eqb (unsigned x % unsigned y) 0)) = ((toBV sz x).umod (toBV sz y) != 0) :=
    Equiv.Bridge.Int.udiv_exact_bits sz x y
  have h3 : ofBV sz (toBV sz x / toBV sz y) = divu x y := by
    show ofBV sz ((toBV sz x).udiv (toBV sz y)) = _
    rw [← Equiv.Bridge.Int.toBV_divu, Equiv.Bridge.Int.ofBV_toBV]; rfl
  simp only [DivOp.vop, DivOp.lop, eval_int_op]
  simp only [munsigned, mdivu, mdtyp_of_int]
  simp only [IBinOp.ubBits, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond,
    IBinOp.bits, divFlags]
  rw [h0, h1]
  cases ex <;> cases (toBV sz y == 0) <;> cases ((toBV sz x).umod (toBV sz y) != 0) <;>
    simp [toDvb, Vellvm.Semantics.DynamicValues.dvp, Vellvm.Semantics.DynamicValues.tdb, h3] <;> rfl

open Vellvm.Semantics.VellvmIntegers in
private theorem eval_int_op_urem (ex : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    (DivOp.urem.lop.ubBits (toBV sz x) (toBV sz y) = true →
      ∃ s, eval_int_op (DivOp.urem.vop ex) x y = .raise_ub s) ∧
    (DivOp.urem.lop.ubBits (toBV sz x) (toBV sz y) = false →
      eval_int_op (DivOp.urem.vop ex) x y
        = pure (toDvb sz (DivOp.urem.lop.evalBits (divFlags ex) (toBV sz x) (toBV sz y)))) := by
  have h0 : Z.eqb (unsigned y) 0 = (toBV sz y == 0) := Equiv.Bridge.Int.unsigned_eqb_zero sz y
  have h3 : ofBV sz (toBV sz x % toBV sz y) = modu x y := by
    show ofBV sz ((toBV sz x).umod (toBV sz y)) = _
    rw [← Equiv.Bridge.Int.toBV_modu, Equiv.Bridge.Int.ofBV_toBV]; rfl
  simp only [DivOp.vop, DivOp.lop, eval_int_op]
  simp only [munsigned, mmodu]
  simp only [IBinOp.ubBits, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond,
    IBinOp.bits]
  rw [h0]
  cases (toBV sz y == 0) <;>
    simp [toDvb, Vellvm.Semantics.DynamicValues.tdb, h3] <;> rfl

open Vellvm.Semantics.VellvmIntegers in
private theorem eval_int_op_sdiv (ex : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    (DivOp.sdiv.lop.ubBits (toBV sz x) (toBV sz y) = true →
      ∃ s, eval_int_op (DivOp.sdiv.vop ex) x y = .raise_ub s) ∧
    (DivOp.sdiv.lop.ubBits (toBV sz x) (toBV sz y) = false →
      eval_int_op (DivOp.sdiv.vop ex) x y
        = pure (toDvb sz (DivOp.sdiv.lop.evalBits (divFlags ex) (toBV sz x) (toBV sz y)))) := by
  have h0 : Z.eqb (signed y) 0 = (toBV sz y == 0) := Equiv.Bridge.Int.signed_eqb_zero sz y
  have h1 : (!(Z.eqb (signed x % signed y) 0)) = ((toBV sz x).srem (toBV sz y) != 0) :=
    Equiv.Bridge.Int.sdiv_exact_bits sz x y
  have h2 : (Z.eqb (min_signed (I := Integers.bit_int sz)) (signed x) && Z.eqb (signed y) (-1))
      = (toBV sz x == BitVec.intMin sz.toNat && toBV sz y == -1) :=
    Equiv.Bridge.Int.sdiv_overflow_bits sz x y
  have h3 : ofBV sz ((toBV sz x).sdiv (toBV sz y)) = divs x y := by
    rw [← Equiv.Bridge.Int.toBV_divs, Equiv.Bridge.Int.ofBV_toBV]; rfl
  have hmin : ∀ (f : Z → Bool), (f <$> (pure (min_signed (I := Integers.bit_int sz)) : Option Z))
      = some (f (min_signed (I := Integers.bit_int sz))) := fun _ => rfl
  simp only [DivOp.vop, DivOp.lop, eval_int_op]
  simp only [msigned, mdivs, mmin_signed, mdtyp_of_int]
  split
  · next h => simp at h
  simp only [hmin, Vellvm.Utils.OptionUtil.from_option]
  rw [h0, h1, h2]
  have hf : ∀ (d : Integers.bit_int sz),
      ((Vellvm.Semantics.DynamicValues.tdb <$> (pure d : EOU (Integers.bit_int sz))) : EOU dvalue_base)
      = pure (Vellvm.Semantics.DynamicValues.tdb d) := fun _ => rfl
  simp only [hf]
  simp only [IBinOp.ubBits, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond,
    IBinOp.bits, divFlags]
  cases ex <;> cases (toBV sz y == 0) <;> cases (toBV sz x == BitVec.intMin sz.toNat && toBV sz y == -1) <;>
    cases ((toBV sz x).srem (toBV sz y) != 0) <;>
    simp [toDvb, Vellvm.Semantics.DynamicValues.dvp, Vellvm.Semantics.DynamicValues.tdb, h3] <;> rfl

open Vellvm.Semantics.VellvmIntegers in
private theorem eval_int_op_srem (ex : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    (DivOp.srem.lop.ubBits (toBV sz x) (toBV sz y) = true →
      ∃ s, eval_int_op (DivOp.srem.vop ex) x y = .raise_ub s) ∧
    (DivOp.srem.lop.ubBits (toBV sz x) (toBV sz y) = false →
      eval_int_op (DivOp.srem.vop ex) x y
        = pure (toDvb sz (DivOp.srem.lop.evalBits (divFlags ex) (toBV sz x) (toBV sz y)))) := by
  have h0 : Z.eqb (signed y) 0 = (toBV sz y == 0) := Equiv.Bridge.Int.signed_eqb_zero sz y
  have h2 : (Z.eqb (min_signed (I := Integers.bit_int sz)) (signed x) && Z.eqb (signed y) (-1))
      = (toBV sz x == BitVec.intMin sz.toNat && toBV sz y == -1) :=
    Equiv.Bridge.Int.sdiv_overflow_bits sz x y
  have h3 : ofBV sz ((toBV sz x).srem (toBV sz y)) = mods x y := by
    rw [← Equiv.Bridge.Int.toBV_mods, Equiv.Bridge.Int.ofBV_toBV]; rfl
  have hmin : ∀ (f : Z → Bool), (f <$> (pure (min_signed (I := Integers.bit_int sz)) : Option Z))
      = some (f (min_signed (I := Integers.bit_int sz))) := fun _ => rfl
  simp only [DivOp.vop, DivOp.lop, eval_int_op]
  simp only [msigned, mmods, mmin_signed, mdtyp_of_int]
  split
  · next h => simp at h
  simp only [hmin, Vellvm.Utils.OptionUtil.from_option]
  rw [h0, h2]
  have hf : ∀ (d : Integers.bit_int sz),
      ((Vellvm.Semantics.DynamicValues.tdb <$> (pure d : EOU (Integers.bit_int sz))) : EOU dvalue_base)
      = pure (Vellvm.Semantics.DynamicValues.tdb d) := fun _ => rfl
  simp only [hf]
  simp only [IBinOp.ubBits, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond,
    IBinOp.bits]
  cases (toBV sz y == 0) <;> cases (toBV sz x == BitVec.intMin sz.toNat && toBV sz y == -1) <;>
    simp [toDvb, Vellvm.Semantics.DynamicValues.tdb, h3] <;> rfl

/-- **The composed lemma**: Vellvm's `eval_int_op` on `bit_int sz` is UB exactly where LLVM2Lean's
`ubBits` holds (the messages are not compared), and is otherwise `evalBits` on the bits. -/
theorem eval_int_op_div (op : DivOp) (ex : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    (op.lop.ubBits (toBV sz x) (toBV sz y) = true →
      ∃ s, eval_int_op (op.vop ex) x y = .raise_ub s) ∧
    (op.lop.ubBits (toBV sz x) (toBV sz y) = false →
      eval_int_op (op.vop ex) x y
        = pure (toDvb sz (op.lop.evalBits (divFlags ex) (toBV sz x) (toBV sz y)))) := by
  cases op
  · exact eval_int_op_udiv ex sz x y
  · exact eval_int_op_sdiv ex sz x y
  · exact eval_int_op_urem ex sz x y
  · exact eval_int_op_srem ex sz x y

private theorem toInt_neg_one_bv {n : Nat} (hn : 0 < n) : (-1 : BitVec n).toInt = -1 := by
  have : (-1 : BitVec n) = BitVec.allOnes n := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]
    have h1 : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
  rw [this, BitVec.toInt_allOnes]; simp [hn]

/-- A divisor of `-1` (`sdiv`/`srem` of a poison dividend). -/
theorem signed_eqb_neg_one (sz : positive) (y : Integers.bit_int sz) :
    Z.eqb (Integers.signed sz y) (-1) = (toBV sz y == -1) := by
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Int.signed_toInt]
  have hp := Pos.toNat_pos sz
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, ← BitVec.toInt_inj, show (-1 : Z).toInt = -1 from rfl]
  rw [toInt_neg_one_bv hp]

private theorem poisonOf_int (w : Nat) : Val.poisonOf (.int w) = .int w .poison := rfl

/-- **Division and remainder agree**, at every width, on defined and poison operands, with and
without `exact`: both sides are in scope, UB on the same operands, poison on the same operands, and
the same value otherwise. -/
theorem div_agree_int (ι : PtrMap) (op : DivOp) (ex : Bool) (sz : positive)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₁ x₁ → ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₂ x₂ →
    ResultRel.Strict ι (.DTYPE_Base (.DTYPE_I sz))
      (eval_iop (op.vop ex) (.DTYPE_Base (.DTYPE_I sz)) v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (divFlags ex) sz.toNat x₁ x₂) := by
  intro h1 h2
  cases h1 with
  | int _ a =>
    cases h2 with
    | int _ b =>
      have hE := eval_int_op_div op ex sz a b
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base]
      split
      · rename_i e _
        have : e = rfl := rfl
        subst this
        have hu : op.lop.ubDec (PVal.val (toBV _ a)) (PVal.val (toBV _ b))
            = op.lop.ubBits (toBV sz a) (toBV sz b) := by cases op <;> rfl
        simp only [Val.binOp_int, IBinOp.run, hu]
        cases hb : op.lop.ubBits (toBV sz a) (toBV sz b)
        · rw [hE.2 hb]
          exact .val _ _ (toDvb_rel ι sz _)
        · obtain ⟨s, hs⟩ := hE.1 hb
          rw [hs]
          exact .ub _ _
      · rename_i hne _
        exact absurd rfl hne
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
      have hu : op.lop.ubDec (PVal.val (toBV _ a)) PVal.poison = true := by cases op <;> rfl
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, poisonOf_int,
        Val.binOp_int, IBinOp.run, hu]
      cases op <;> exact .ub _ _
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
    cases h2 with
    | int _ b =>
      have hu : op.lop.ubDec PVal.poison (PVal.val (toBV _ b))
          = (op.lop.isDiv && toBV sz b == 0 || op.lop.isSDiv && toBV sz b == -1) := by
        cases op <;> simp [IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, PVal.mayBe] <;> rfl
      have h0 := Equiv.Bridge.Int.signed_eqb_zero sz b
      have h1 := signed_eqb_neg_one sz b
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, poisonOf_int,
        Val.binOp_int, IBinOp.run, hu]
      have hb : ∀ {β} (z : Z) (f : Z → EOU β), (pure z >>= f) = f z := fun _ _ => rfl
      cases op <;> simp only [DivOp.vop, DivOp.lop, Vellvm.Syntax.AstLib.iop_is_div,
          IBinOp.isDiv, IBinOp.isSDiv, hb, h0, h1] <;>
        cases (toBV sz b == 0) <;> cases (toBV sz b == -1) <;> simp <;>
        first | exact .ub _ _ | exact .val _ _ (.poison _ (.int sz.toNat) rfl)
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
      have hu : op.lop.ubDec (w := sz.toNat) PVal.poison PVal.poison = true := by cases op <;> rfl
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, poisonOf_int,
        Val.binOp_int, IBinOp.run, hu]
      cases op <;> exact .ub _ _


/-- **Division and remainder agree**. -/
theorem div_agree (ι : PtrMap) (op : DivOp) (ex : Bool) (dt : dtyp) (w : Nat)
    (hty : TyRel dt (.int w)) (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι dt v₁ x₁ → ValRel ι dt v₂ x₂ →
    ResultRel.Strict ι dt (eval_iop (op.vop ex) dt v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (divFlags ex) w x₁ x₂) := by
  cases hty with
  | int sz => exact div_agree_int ι op ex sz v₁ v₂ x₁ x₂

/-- The lift to `Inst.exec`'s monad (`binOp_MG`): on scalar integer operands,
`Val.binOp` in `MG H` is the `Except Outcome` one of the theorems above, lifted. -/
theorem div_binOp_MG {H : Type} [LLVM2Lean.IR.HeapView H] (op : DivOp) (ex : Bool) (w : Nat)
    (a b : PVal w) :
    Val.binOp (m := LLVM2Lean.IR.MG H) op.lop (divFlags ex) w (.int w a) (.int w b)
      = LLVM2Lean.IR.liftExcept (Val.binOp (m := Except Outcome) op.lop (divFlags ex) w
          (.int w a) (.int w b)) :=
  binOp_MG _ _ _ _ _ (fun _ h => by cases h)

/-! ## Non-vacuity, on corpus programs, and mutations -/

section Examples
open Vellvm.Numeric.Integers (repr)

/-- `third_party/vellvm/tests/llvm-arith/i32/udiv_ex.ll`: `udiv exact i32 4, 3` is poison on both
sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.UDiv true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3)))))
    (Val.binOp (m := Except Outcome) .udiv { exact := true } 32
      (.int 32 (.val 4)) (.int 32 (.val 3))) := by
  decide
/-- Mutation: drop `exact` on LLVM2Lean's side: `1`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.UDiv true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3)))))
    (Val.binOp (m := Except Outcome) .udiv {} 32 (.int 32 (.val 4)) (.int 32 (.val 3))) := by
  decide

/-- `third_party/vellvm/tests/llvm-arith/i32/sdiv_ex.ll`: `sdiv exact i32 -5, 2` is poison on both
sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.SDiv true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-5)))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))))
    (Val.binOp (m := Except Outcome) .sdiv { exact := true } 32
      (.int 32 (.val 0xFFFFFFFB)) (.int 32 (.val 2))) := by
  decide
/-- `third_party/vellvm/tests/llvm-arith/i32/sdiv.ll`: `sdiv i32 -5, 2` is `-2` (truncation) on both
sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.SDiv false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-5)))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))))
    (Val.binOp (m := Except Outcome) .sdiv {} 32
      (.int 32 (.val 0xFFFFFFFB)) (.int 32 (.val 2))) := by
  decide
/-- Mutation: LLVM2Lean's `udiv` for `sdiv`: `2147483645`, not `-2`. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.SDiv false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt (-5)))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))))
    (Val.binOp (m := Except Outcome) .udiv {} 32
      (.int 32 (.val 0xFFFFFFFB)) (.int 32 (.val 2))) := by
  decide

/-- `third_party/vellvm/tests/llvm-arith/i32/srem.ll`: `srem i32 4, 3` is `1`; `urem.ll`:
`urem i32 5, 2` is `1`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop .SRem (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3)))))
    (Val.binOp (m := Except Outcome) .srem {} 32 (.int 32 (.val 4)) (.int 32 (.val 3))) := by
  decide
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop .URem (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 5))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))))
    (Val.binOp (m := Except Outcome) .urem {} 32 (.int 32 (.val 5)) (.int 32 (.val 2))) := by
  decide

/-- `../../llvm2lean/corpus/stage1/expanded/divrem_ub3.r0.ll`: `sdiv i8 -128, -1`
is UB on both sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 8))
    (eval_iop (.SDiv false) (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-128)))))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) .sdiv {} 8 (.int 8 (.val 0x80)) (.int 8 (.val 0xFF))) := by
  decide
/-- Mutation: the dividend `-127`: defined (`127`) on LLVM2Lean's side, so no UB. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 8))
    (eval_iop (.SDiv false) (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-128)))))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) .sdiv {} 8 (.int 8 (.val 0x81)) (.int 8 (.val 0xFF))) := by
  decide

/-- `divrem_ub4.r1.ll`: `srem i8 poison, -1` is UB on both sides (the dividend may be `INT_MIN`). -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 8))
    (eval_iop .SRem (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base .DVALUE_Poison) (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) .srem {} 8 (.int 8 .poison) (.int 8 (.val 0xFF))) := by
  decide
/-- Mutation: `urem` on LLVM2Lean's side: unsigned, so `poison % 255` is poison, not UB. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 8))
    (eval_iop .SRem (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base .DVALUE_Poison) (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) .urem {} 8 (.int 8 .poison) (.int 8 (.val 0xFF))) := by
  decide

/-- `divrem_ub2.r0.ll`: `sdiv i32 10, poison` is UB on both sides (the divisor may be `0`). -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.SDiv false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 10)))) (.DVALUE_Base .DVALUE_Poison))
    (Val.binOp (m := Except Outcome) .sdiv {} 32 (.int 32 (.val 10)) (.int 32 .poison)) := by
  decide
/-- Mutation: a defined divisor `2` on LLVM2Lean's side: `5`, not UB. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.SDiv false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 10)))) (.DVALUE_Base .DVALUE_Poison))
    (Val.binOp (m := Except Outcome) .sdiv {} 32 (.int 32 (.val 10)) (.int 32 (.val 2))) := by
  decide

/-- A poison dividend with a divisor other than `0`, `-1`: poison on both sides (`udiv i32 poison,
3`). -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.UDiv false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base .DVALUE_Poison) (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3)))))
    (Val.binOp (m := Except Outcome) .udiv {} 32 (.int 32 .poison) (.int 32 (.val 3))) := by
  decide

/-- Width 1 (synthetic, not from a corpus): `sdiv i1 1, 1` is `INT_MIN / -1`, UB on both sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_iop (.SDiv false) (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1))))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))))
    (Val.binOp (m := Except Outcome) .sdiv {} 1 (.int 1 (.val 1)) (.int 1 (.val 1))) := by
  decide

/-- The theorems instantiated: `div_agree_int` and `div_agree` on the operands of
`divrem_ub3.r0.ll` (`sdiv i8 -128, -1`), with the `ValRel` hypotheses discharged. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 8))
    (eval_iop (.SDiv false) (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-128)))))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) .sdiv (divFlags false) (8 : positive).toNat
      (.int _ (.val (toBV _ (repr 8 (Z.ofInt (-128))))))
      (.int _ (.val (toBV _ (repr 8 (Z.ofInt (-1))))))) :=
  div_agree_int PtrMap.empty .sdiv false 8 _ _ _ _ (.int 8 _) (.int 8 _)
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 8))
    (eval_iop (.SDiv false) (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-128)))))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-1))))))
    (Val.binOp (m := Except Outcome) .sdiv (divFlags false) (8 : positive).toNat
      (.int _ (.val (toBV _ (repr 8 (Z.ofInt (-128))))))
      (.int _ (.val (toBV _ (repr 8 (Z.ofInt (-1))))))) :=
  div_agree PtrMap.empty .sdiv false _ _ (.int 8) _ _ _ _ (.int 8 _) (.int 8 _)

end Examples

end Equiv.Ops
