import Equiv.Ops.IntArith

/-!
# Bitwise operations: `and`, `or` (with `disjoint`), `xor`

Vellvm: `eval_iop` → `eval_iop_integer_base` → `eval_int_op` (`Vellvm/Semantics/DynamicValues.lean`,
cases `And`, `Or b`, `Xor`), at `ParamsV IPZ IPZTheory`. LLVM2Lean: `Val.binOp` → `IBinOp.run`
(`ubDec` is `false` for these) → `eval` = `lift2 evalBits`, with `poisonCond` reading
`fl.disjoint && x &&& y != 0` for `or` and nothing for `and`/`xor`
(`LLVM2Lean/IR/Value/Int.lean:79-96`).

## What each side says

| operands | Vellvm | LLVM2Lean |
|---|---|---|
| `and`, `xor`, `or` on defined operands | the bits | the bits |
| `or disjoint`, a one in the same position | poison (`mor x y ≠ mxor x y`) | poison (`x &&& y ≠ 0`) |
| a poison operand | poison | poison |

The two `or disjoint` tests are the same by the bridge lemma `or_disjoint_bits`
(`Equiv/Bridge/Int.lean`).

## Scope

* `iptr`: no counterpart (`iptr_scope`, `Equiv/Ops/IntArith.lean`).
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

/-- The three bitwise operations. -/
inductive BitOp where
  | and | or | xor
  deriving DecidableEq, Repr

/-- Vellvm's opcode, from the flag `disjoint` (read by `or` only; ignored by `and` and `xor`). -/
def BitOp.vop : BitOp → Bool → ibinop
  | .and, _ => .And
  | .or, dj => .Or dj
  | .xor, _ => .Xor

/-- LLVM2Lean's opcode. -/
def BitOp.lop : BitOp → IBinOp
  | .and => .and
  | .or => .or
  | .xor => .xor

/-- LLVM2Lean's flags (`poisonCond` of `or` reads `disjoint`; `and`/`xor` read none).
Obligation for the `Corr` instruction case: the elaborated `IFlags` agree with `bitFlags dj` on
`disjoint` (for `or`). -/
def bitFlags (dj : Bool) : IFlags := { disjoint := dj }

/-- **The composed lemma**: on `bit_int sz`, Vellvm's `eval_int_op` is LLVM2Lean's `evalBits`, for
`and`, `or` (with and without `disjoint`) and `xor` (no UB, no error). -/
theorem eval_int_op_bitwise (op : BitOp) (dj : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    eval_int_op (op.vop dj) x y
      = pure (toDvb sz (op.lop.evalBits (bitFlags dj) (toBV sz x) (toBV sz y))) := by
  have hand : ofBV sz (toBV sz x &&& toBV sz y) = Integers.and sz x y := by
    rw [← Equiv.Bridge.Int.toBV_and, Equiv.Bridge.Int.ofBV_toBV]
  have hor : ofBV sz (toBV sz x ||| toBV sz y) = Integers.or sz x y := by
    rw [← Equiv.Bridge.Int.toBV_or, Equiv.Bridge.Int.ofBV_toBV]
  have hxor : ofBV sz (toBV sz x ^^^ toBV sz y) = Integers.xor sz x y := by
    rw [← Equiv.Bridge.Int.toBV_xor, Equiv.Bridge.Int.ofBV_toBV]
  have hdj : Integers.eq sz (Integers.or sz x y) (Integers.xor sz x y)
      = (toBV sz x &&& toBV sz y == 0) := Equiv.Bridge.Int.or_disjoint_bits sz x y
  cases op
  · show pure (Vellvm.Semantics.DynamicValues.tdb (Integers.and sz x y)) = _
    simp [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, BitOp.lop, PVal.poisonIf, toDvb, hand] <;> rfl
  · show (if dj then (if Integers.eq sz (Integers.or sz x y) (Integers.xor sz x y)
        then pure (Vellvm.Semantics.DynamicValues.tdb (Integers.or sz x y))
        else pure (Vellvm.Semantics.DynamicValues.dvp _))
      else pure (Vellvm.Semantics.DynamicValues.tdb (Integers.or sz x y))) = _
    rw [hdj]
    by_cases h : toBV sz x &&& toBV sz y = 0#sz.toNat <;> cases dj <;>
      simp [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, BitOp.lop, bitFlags, PVal.poisonIf,
        toDvb, hor, h, Vellvm.Semantics.DynamicValues.dvp] <;> rfl
  · show pure (Vellvm.Semantics.DynamicValues.tdb (Integers.xor sz x y)) = _
    simp [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, BitOp.lop, PVal.poisonIf, toDvb, hxor] <;> rfl

/-- LLVM2Lean's UB check never fires on these operations. -/
theorem ubDec_bitwise (op : BitOp) {w : Nat} (a b : PVal w) : op.lop.ubDec a b = false := by
  cases op <;> rfl

/-- **Bitwise operations agree**, at every width, on defined and poison operands, with `disjoint`
either way: both sides are in scope and their results are related. -/
theorem bitwise_agree_int (ι : PtrMap) (op : BitOp) (dj : Bool) (sz : positive)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₁ x₁ → ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₂ x₂ →
    ResultRel.Strict ι (.DTYPE_Base (.DTYPE_I sz))
      (eval_iop (op.vop dj) (.DTYPE_Base (.DTYPE_I sz)) v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (bitFlags dj) sz.toNat x₁ x₂) := by
  intro h1 h2
  have hu : ∀ (p q : PVal sz.toNat), op.lop.ubDec p q = false := ubDec_bitwise op
  have hp : Val.poisonOf (.int sz.toNat) = .int sz.toNat .poison := rfl
  cases h1 with
  | int _ a =>
    cases h2 with
    | int _ b =>
      have hE := eval_int_op_bitwise op dj sz a b
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base]
      split
      · rename_i e _
        have : e = rfl := rfl
        subst this
        rw [hE]
        simp only [Val.binOp_int, IBinOp.run, hu]
        exact .val _ _ (toDvb_rel ι sz _)
      · rename_i hne _
        exact absurd rfl hne
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, hp,
        Val.binOp_int, IBinOp.run, hu]
      cases op <;> exact .val _ _ (.poison _ (.int sz.toNat) rfl)
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
    cases h2 with
    | int _ b =>
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, hp,
        Val.binOp_int, IBinOp.run, hu]
      cases op <;> exact .val _ _ (.poison _ (.int sz.toNat) rfl)
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, hp,
        Val.binOp_int, IBinOp.run, hu]
      cases op <;> exact .val _ _ (.poison _ (.int sz.toNat) rfl)

/-- **Bitwise operations agree**. -/
theorem bitwise_agree (ι : PtrMap) (op : BitOp) (dj : Bool) (dt : dtyp) (w : Nat)
    (hty : TyRel dt (.int w)) (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι dt v₁ x₁ → ValRel ι dt v₂ x₂ →
    ResultRel.Strict ι dt (eval_iop (op.vop dj) dt v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (bitFlags dj) w x₁ x₂) := by
  cases hty with
  | int sz => exact bitwise_agree_int ι op dj sz v₁ v₂ x₁ x₂

/-- The lift to `Inst.exec`'s monad (`binOp_MG`). -/
theorem bitwise_binOp_MG {H : Type} [LLVM2Lean.IR.HeapView H] (op : BitOp) (dj : Bool)
    (w : Nat) (a b : PVal w) :
    Val.binOp (m := LLVM2Lean.IR.MG H) op.lop (bitFlags dj) w (.int w a) (.int w b)
      = LLVM2Lean.IR.liftExcept (Val.binOp (m := Except Outcome) op.lop (bitFlags dj) w
          (.int w a) (.int w b)) :=
  binOp_MG _ _ _ _ _ (fun _ h => by cases h)

/-! ## Non-vacuity, on corpus programs, and mutations -/

section Examples
open Vellvm.Numeric.Integers (repr)

/-- `tests/llvm-arith/i32/and.ll`: `and i32 1, 0` is `0`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop .And (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 0)))))
    (Val.binOp (m := Except Outcome) .and {} 32 (.int 32 (.val 1)) (.int 32 (.val 0))) := by
  decide
/-- Mutation: the op `and` changed to `or` on LLVM2Lean's side, which gives `1`; Vellvm's `and` gives `0`. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop .And (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 0)))))
    (Val.binOp (m := Except Outcome) .or {} 32 (.int 32 (.val 1)) (.int 32 (.val 0))) := by
  decide
/-- `tests/llvm-arith/i32/or.ll`: `or i32 1, 0` is `1`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Or false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 0)))))
    (Val.binOp (m := Except Outcome) .or {} 32 (.int 32 (.val 1)) (.int 32 (.val 0))) := by
  decide
/-- Mutation: the op `or i32 1, 0` changed to `xor i32 1, 1` on LLVM2Lean's side, which gives `0`;
Vellvm's `or` gives `1`. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Or false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 0)))))
    (Val.binOp (m := Except Outcome) .xor {} 32 (.int 32 (.val 1)) (.int 32 (.val 1))) := by
  decide
/-- `tests/llvm-arith/i32/xor.ll`: `xor i32 0, 0` is `0`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop .Xor (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 0))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 0)))))
    (Val.binOp (m := Except Outcome) .xor {} 32 (.int 32 (.val 0)) (.int 32 (.val 0))) := by
  decide
/-- Mutation: the constant `1` for `0` on LLVM2Lean's side: `1`, not `0`. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop .Xor (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 0))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 0)))))
    (Val.binOp (m := Except Outcome) .xor {} 32 (.int 32 (.val 0)) (.int 32 (.val 1))) := by
  decide
/-- `tests/llvm-arith/i1/binop-poison.ll`: `or disjoint i1 1, 1` is poison (a common bit). -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_iop (.Or true) (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1))))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))))
    (Val.binOp (m := Except Outcome) .or { disjoint := true } 1 (.int 1 (.val 1)) (.int 1 (.val 1))) := by
  decide
/-- Mutation: drop `disjoint` on LLVM2Lean's side: `1`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_iop (.Or true) (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1))))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))))
    (Val.binOp (m := Except Outcome) .or {} 1 (.int 1 (.val 1)) (.int 1 (.val 1))) := by
  decide
/-- `binop-poison.ll`: `or disjoint i1 0, 1` is `1`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_iop (.Or true) (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0))))
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 1)))))
    (Val.binOp (m := Except Outcome) .or { disjoint := true } 1 (.int 1 (.val 0)) (.int 1 (.val 1))) := by
  decide
/-- `binop-poison.ll`: `or disjoint i1 poison, 0` is poison. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_iop (.Or true) (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base .DVALUE_Poison)
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0)))))
    (Val.binOp (m := Except Outcome) .or { disjoint := true } 1 (.int 1 .poison) (.int 1 (.val 0))) := by
  decide
/-- Mutation: a defined `0` for the poison operand on LLVM2Lean's side: `0`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 1))
    (eval_iop (.Or true) (.DTYPE_Base (.DTYPE_I 1))
      (.DVALUE_Base .DVALUE_Poison)
      (.DVALUE_Base (.DVALUE_I 1 (repr 1 (Z.ofInt 0)))))
    (Val.binOp (m := Except Outcome) .or { disjoint := true } 1 (.int 1 (.val 0)) (.int 1 (.val 0))) := by
  decide
/-- Synthetic: `or disjoint i32 12, 3` is `15` (no common bit; `ll/or.ll`'s `@or_disjoint` has
no call with constants). -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Or true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 12))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3)))))
    (Val.binOp (m := Except Outcome) .or { disjoint := true } 32 (.int 32 (.val 12)) (.int 32 (.val 3))) := by
  decide
/-- Synthetic, not a power-of-two split: `or disjoint i32 0xF0F0, 0x0F0F`
is `0xFFFF`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Or true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 61680))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3855)))))
    (Val.binOp (m := Except Outcome) .or { disjoint := true } 32 (.int 32 (.val 61680))
      (.int 32 (.val 3855))) := by
  decide
/-- Mutation: `0xF0F1` for `0xF0F0` on both sides: bit 0 is common, so both sides give poison, and
LLVM2Lean's value `0xFFFF` (the `or` without `disjoint`) is not related to it. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Or true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 61681))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3855)))))
    (Val.binOp (m := Except Outcome) .or {} 32 (.int 32 (.val 61681)) (.int 32 (.val 3855))) := by
  decide
/-- `and i32 poison, 0` is poison on both sides (LangRef: `and poison, 0` is poison). -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop .And (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base .DVALUE_Poison)
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 0)))))
    (Val.binOp (m := Except Outcome) .and {} 32 (.int 32 .poison) (.int 32 (.val 0))) := by
  decide

/-- The theorems with hypotheses, discharged on a corpus pair (`or disjoint i32 12, 3`, synthetic
constants for `ll/or.ll`'s `@or_disjoint`): `bitwise_agree_int` and `bitwise_agree` at
`TyRel.int 32`, with the operands related by `ValRel.int`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (BitOp.or.vop true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 12))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3)))))
    (Val.binOp (m := Except Outcome) BitOp.or.lop (bitFlags true) (32 : positive).toNat
      (.int (32 : positive).toNat (.val (toBV _ (repr 32 (Z.ofInt 12)))))
      (.int (32 : positive).toNat (.val (toBV _ (repr 32 (Z.ofInt 3)))))) :=
  bitwise_agree_int PtrMap.empty .or true 32 _ _ _ _ (.int 32 _) (.int 32 _)
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (BitOp.and.vop false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 0)))))
    (Val.binOp (m := Except Outcome) BitOp.and.lop (bitFlags false) (32 : positive).toNat
      (.int (32 : positive).toNat (.val (toBV _ (repr 32 (Z.ofInt 1)))))
      (.int (32 : positive).toNat (.val (toBV _ (repr 32 (Z.ofInt 0)))))) :=
  bitwise_agree PtrMap.empty .and false _ _ (TyRel.int 32) _ _ _ _ (.int 32 _) (.int 32 _)

end Examples

end Equiv.Ops
