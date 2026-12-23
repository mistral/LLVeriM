import Equiv.Ops.IntDiv

/-!
# Shifts: `shl` (with `nuw`, `nsw`), `lshr` and `ashr` (with `exact`)

Vellvm: `eval_iop` → `eval_iop_integer_base` → `eval_int_op` (`Vellvm/Semantics/DynamicValues.lean`,
cases `Shl`, `LShr`, `AShr`), at `ParamsV IPZ IPZTheory`. LLVM2Lean: `Val.binOp` → `IBinOp.run`
(`ubDec` is `false` for shifts) → `eval` = `lift2 evalBits`, with `poisonCond` = `shiftOOR y ||` the
flag tests (`LLVM2Lean/IR/Value/Int.lean:79-96`).

## What each side says

| operands | Vellvm | LLVM2Lean |
|---|---|---|
| amount `≥ w` (unsigned) | poison, tested first | poison (`shiftOOR`) |
| `shl nuw`, a one shifted out | poison (`Z.shiftl x y > unsigned (shl x y)`) | poison (`(x <<< y) >>> y ≠ x`) |
| `shl nsw`, a shifted-out bit ≠ the sign bit | poison (`shiftr x (w - y) ≠ unsigned (negative r) * (2^y - 1)`) | poison (`(x <<< y).sshiftRight y ≠ x`) |
| `lshr`/`ashr exact`, a one shifted out | poison (`x % 2^y ≠ 0`) | poison (`(x >>> y) <<< y ≠ x`) |
| a poison operand | poison | poison |

Vellvm tests the amount before computing anything (`option_pred … mbitwidth`), so the flag tests run
on in-range amounts only, which is where the bridge lemmas `shl_nuw_bits`, `shl_nsw_bits`,
`lshr_exact_bits`, `ashr_exact_bits` (`Equiv/Bridge/Int.lean`) hold.

## Scope

* `iptr`: no counterpart (`iptr_scope`); this is where H8 lives (Vellvm's `Z.shiftl` by a huge
  amount on `iptr`), so H8 is outside these theorems.
* Vectors are out of scope.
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

/-- The three shifts. -/
inductive ShiftOp where
  | shl | lshr | ashr
  deriving DecidableEq, Repr

/-- Vellvm's opcode, from the flags `nuw`, `nsw` (read by `shl`) and `exact` (read by `lshr`,
`ashr`); the flags that do not apply to an operation are ignored. -/
def ShiftOp.vop : ShiftOp → Bool → Bool → Bool → ibinop
  | .shl, nuw, nsw, _ => .Shl nuw nsw
  | .lshr, _, _, ex => .LShr ex
  | .ashr, _, _, ex => .AShr ex

/-- LLVM2Lean's opcode. -/
def ShiftOp.lop : ShiftOp → IBinOp
  | .shl => .shl
  | .lshr => .lshr
  | .ashr => .ashr

/-- LLVM2Lean's flags (`poisonCond` of the shifts reads `nuw`/`nsw` for `shl` and `exact` for
`lshr`/`ashr`). Obligation for the `Corr` instruction case: the elaborated `IFlags` agree with
`shiftFlags nuw nsw ex` on these three fields. -/
def shiftFlags (nuw nsw ex : Bool) : IFlags := { nuw := nuw, nsw := nsw, exact := ex }

private theorem inRange_of_not_oor {sz : positive} (y : Integers.bit_int sz)
    (h : IBinOp.shiftOOR (toBV sz y) = false) : (toBV sz y).toNat < sz.toNat := by
  simp [IBinOp.shiftOOR] at h; omega

open Vellvm.Semantics.VellvmIntegers in
private theorem eval_int_op_shl (nuw nsw ex : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    eval_int_op (ShiftOp.shl.vop nuw nsw ex) x y
      = pure (toDvb sz (ShiftOp.shl.lop.evalBits (shiftFlags nuw nsw ex) (toBV sz x) (toBV sz y))) := by
  have hO : Z.geb (unsigned y) (Zpos sz) = IBinOp.shiftOOR (toBV sz y) :=
    Equiv.Bridge.Int.shift_oor_bits sz y
  have h3 : ofBV sz (toBV sz x <<< (toBV sz y).toNat) = shl x y := by
    rw [← Equiv.Bridge.Int.toBV_shl, Equiv.Bridge.Int.ofBV_toBV]; rfl
  simp only [ShiftOp.vop, ShiftOp.lop, eval_int_op]
  simp only [munsigned, mshl, mbitwidth, mnegative, mdtyp_of_int]
  split
  · next h => simp at h
  simp only [Vellvm.Utils.BoolUtil.option_pred]
  have hbw : (pure (bitwidth (Integers.bit_int sz)) : Option positive) = some sz := rfl
  rw [hbw]
  simp only [hO]
  simp only [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, shiftFlags]
  cases hoor : IBinOp.shiftOOR (toBV sz y)
  · have hr := inRange_of_not_oor y hoor
    have hu : Z.gtb (Z.shiftl (unsigned x) (unsigned y)) (unsigned (shl x y))
        = ((toBV sz x <<< (toBV sz y).toNat) >>> (toBV sz y).toNat != toBV sz x) :=
      Equiv.Bridge.Int.shl_nuw_bits sz x y hr
    have hs : (!(Z.eqb (Z.shiftr (unsigned x) (Zpos sz - unsigned y))
        (unsigned (negative (shl x y)) * (Z.pow 2 (unsigned y) - 1))))
        = ((toBV sz x <<< (toBV sz y).toNat).sshiftRight (toBV sz y).toNat != toBV sz x) :=
      Equiv.Bridge.Int.shl_nsw_bits sz x y hr
    have hb : ∀ {β} (r : Integers.bit_int sz) (f : Integers.bit_int sz → EOU β),
        (pure r >>= f) = f r := fun _ _ => rfl
    simp only [hb]
    rw [hu, hs]
    cases nuw <;> cases nsw <;>
      cases (toBV sz x <<< (toBV sz y).toNat >>> (toBV sz y).toNat != toBV sz x) <;>
      cases ((toBV sz x <<< (toBV sz y).toNat).sshiftRight (toBV sz y).toNat != toBV sz x) <;>
      simp [toDvb, Vellvm.Semantics.DynamicValues.dvp, Vellvm.Semantics.DynamicValues.tdb, h3,
        PVal.poisonIf] <;> rfl
  · simp [toDvb, Vellvm.Semantics.DynamicValues.dvp, PVal.poisonIf] <;> rfl

open Vellvm.Semantics.VellvmIntegers in
private theorem eval_int_op_lshr (nuw nsw ex : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    eval_int_op (ShiftOp.lshr.vop nuw nsw ex) x y
      = pure (toDvb sz (ShiftOp.lshr.lop.evalBits (shiftFlags nuw nsw ex) (toBV sz x) (toBV sz y))) := by
  have hO : Z.geb (unsigned y) (Zpos sz) = IBinOp.shiftOOR (toBV sz y) :=
    Equiv.Bridge.Int.shift_oor_bits sz y
  have h3 : ofBV sz (toBV sz x >>> (toBV sz y).toNat) = shru x y := by
    rw [← Equiv.Bridge.Int.toBV_shru, Equiv.Bridge.Int.ofBV_toBV]; rfl
  simp only [ShiftOp.vop, ShiftOp.lop, eval_int_op]
  simp only [munsigned, mshru, mbitwidth, mdtyp_of_int]
  simp only [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, shiftFlags]
  simp only [Vellvm.Utils.BoolUtil.option_pred]
  have hbw : (pure (bitwidth (Integers.bit_int sz)) : Option positive) = some sz := rfl
  have hip : Vellvm.Syntax.DynamicTypes.dtyp_base_eqb
      (Vellvm.Syntax.DynamicTypes.DTYPE_I (bitwidth (Integers.bit_int sz)))
      Vellvm.Syntax.DynamicTypes.DTYPE_Iptr = false := rfl
  rw [hbw, hip]
  simp only [Bool.not_false, Bool.and_true, hO]
  cases hoor : IBinOp.shiftOOR (toBV sz y)
  · have hr := inRange_of_not_oor y hoor
    have he : (!(Z.eqb (unsigned x % Z.pow 2 (unsigned y)) 0))
        = (toBV sz x >>> (toBV sz y).toNat <<< (toBV sz y).toNat != toBV sz x) :=
      Equiv.Bridge.Int.lshr_exact_bits sz x y hr
    rw [he]
    cases ex <;> cases (toBV sz x >>> (toBV sz y).toNat <<< (toBV sz y).toNat != toBV sz x) <;>
      simp [toDvb, Vellvm.Semantics.DynamicValues.dvp, Vellvm.Semantics.DynamicValues.tdb, h3,
        PVal.poisonIf] <;> rfl
  · simp [toDvb, Vellvm.Semantics.DynamicValues.dvp, PVal.poisonIf] <;> rfl

open Vellvm.Semantics.VellvmIntegers in
private theorem eval_int_op_ashr (nuw nsw ex : Bool) (sz : positive) (x y : Integers.bit_int sz) :
    eval_int_op (ShiftOp.ashr.vop nuw nsw ex) x y
      = pure (toDvb sz (ShiftOp.ashr.lop.evalBits (shiftFlags nuw nsw ex) (toBV sz x) (toBV sz y))) := by
  have hO : Z.geb (unsigned y) (Zpos sz) = IBinOp.shiftOOR (toBV sz y) :=
    Equiv.Bridge.Int.shift_oor_bits sz y
  have h3 : ofBV sz ((toBV sz x).sshiftRight (toBV sz y).toNat) = shr x y := by
    rw [← Equiv.Bridge.Int.toBV_shr, Equiv.Bridge.Int.ofBV_toBV]; rfl
  simp only [ShiftOp.vop, ShiftOp.lop, eval_int_op]
  simp only [munsigned, mshr, mbitwidth, mdtyp_of_int]
  split
  · next h => simp at h
  simp only [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, shiftFlags]
  simp only [Vellvm.Utils.BoolUtil.option_pred]
  have hbw : (pure (bitwidth (Integers.bit_int sz)) : Option positive) = some sz := rfl
  rw [hbw]
  simp only [hO]
  cases hoor : IBinOp.shiftOOR (toBV sz y)
  · have hr := inRange_of_not_oor y hoor
    have he : (!(Z.eqb (unsigned x % Z.pow 2 (unsigned y)) 0))
        = ((toBV sz x).sshiftRight (toBV sz y).toNat <<< (toBV sz y).toNat != toBV sz x) :=
      Equiv.Bridge.Int.ashr_exact_bits sz x y hr
    rw [he]
    cases ex <;> cases ((toBV sz x).sshiftRight (toBV sz y).toNat <<< (toBV sz y).toNat != toBV sz x) <;>
      simp [toDvb, Vellvm.Semantics.DynamicValues.dvp, Vellvm.Semantics.DynamicValues.tdb, h3,
        PVal.poisonIf] <;> rfl
  · simp [toDvb, Vellvm.Semantics.DynamicValues.dvp, PVal.poisonIf] <;> rfl

/-- **The composed lemma**: on `bit_int sz`, Vellvm's `eval_int_op` is LLVM2Lean's `evalBits`, for
every shift and every flag (no UB, no error). -/
theorem eval_int_op_shift (op : ShiftOp) (nuw nsw ex : Bool) (sz : positive)
    (x y : Integers.bit_int sz) :
    eval_int_op (op.vop nuw nsw ex) x y
      = pure (toDvb sz (op.lop.evalBits (shiftFlags nuw nsw ex) (toBV sz x) (toBV sz y))) := by
  cases op
  · exact eval_int_op_shl nuw nsw ex sz x y
  · exact eval_int_op_lshr nuw nsw ex sz x y
  · exact eval_int_op_ashr nuw nsw ex sz x y

private theorem poisonOf_int' (w : Nat) : Val.poisonOf (.int w) = .int w .poison := rfl

/-- **Shifts agree**, at every width, on defined and poison operands, with every flag. -/
theorem shift_agree_int (ι : PtrMap) (op : ShiftOp) (nuw nsw ex : Bool) (sz : positive)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₁ x₁ → ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₂ x₂ →
    ResultRel.Strict ι (.DTYPE_Base (.DTYPE_I sz))
      (eval_iop (op.vop nuw nsw ex) (.DTYPE_Base (.DTYPE_I sz)) v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (shiftFlags nuw nsw ex) sz.toNat x₁ x₂) := by
  intro h1 h2
  have hu : ∀ (p q : PVal sz.toNat), op.lop.ubDec p q = false := by
    intro p q; cases op <;> rfl
  cases h1 with
  | int _ a =>
    cases h2 with
    | int _ b =>
      have hE := eval_int_op_shift op nuw nsw ex sz a b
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
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, poisonOf_int',
        Val.binOp_int, IBinOp.run, hu]
      cases op <;> exact .val _ _ (.poison _ (.int sz.toNat) rfl)
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
    cases h2 with
    | int _ b =>
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, poisonOf_int',
        Val.binOp_int, IBinOp.run, hu]
      cases op <;> exact .val _ _ (.poison _ (.int sz.toNat) rfl)
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
      simp only [eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base, poisonOf_int',
        Val.binOp_int, IBinOp.run, hu]
      cases op <;> exact .val _ _ (.poison _ (.int sz.toNat) rfl)

/-- **Shifts agree**. -/
theorem shift_agree (ι : PtrMap) (op : ShiftOp) (nuw nsw ex : Bool) (dt : dtyp) (w : Nat)
    (hty : TyRel dt (.int w)) (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι dt v₁ x₁ → ValRel ι dt v₂ x₂ →
    ResultRel.Strict ι dt (eval_iop (op.vop nuw nsw ex) dt v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (shiftFlags nuw nsw ex) w x₁ x₂) := by
  cases hty with
  | int sz => exact shift_agree_int ι op nuw nsw ex sz v₁ v₂ x₁ x₂

/-- The lift to `Inst.exec`'s monad (`binOp_MG`). -/
theorem shift_binOp_MG {H : Type} [LLVM2Lean.IR.HeapView H] (op : ShiftOp) (nuw nsw ex : Bool)
    (w : Nat) (a b : PVal w) :
    Val.binOp (m := LLVM2Lean.IR.MG H) op.lop (shiftFlags nuw nsw ex) w (.int w a) (.int w b)
      = LLVM2Lean.IR.liftExcept (Val.binOp (m := Except Outcome) op.lop (shiftFlags nuw nsw ex) w
          (.int w a) (.int w b)) :=
  binOp_MG _ _ _ _ _ (fun _ h => by cases h)

/-! ## Non-vacuity, on corpus programs, and mutations -/

section Examples
open Vellvm.Numeric.Integers (repr)

/-- `tests/llvm-arith/i32/shl.ll`: `shl i32 42, 2` is `168`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Shl false false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 42))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))))
    (Val.binOp (m := Except Outcome) .shl {} 32 (.int 32 (.val 42)) (.int 32 (.val 2))) := by
  decide
/-- Mutation: `lshr` on LLVM2Lean's side: `10`, not `168`. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Shl false false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 42))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))))
    (Val.binOp (m := Except Outcome) .lshr {} 32 (.int 32 (.val 42)) (.int 32 (.val 2))) := by
  decide

/-- `tests/llvm-arith/i32/shl_nsw.ll`: `shl nsw i32 1073741824, 4` is poison on both sides. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Shl false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1073741824))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4)))))
    (Val.binOp (m := Except Outcome) .shl { nsw := true } 32
      (.int 32 (.val 1073741824)) (.int 32 (.val 4))) := by
  decide
/-- Mutation: drop `nsw` on LLVM2Lean's side: `0`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Shl false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1073741824))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4)))))
    (Val.binOp (m := Except Outcome) .shl {} 32
      (.int 32 (.val 1073741824)) (.int 32 (.val 4))) := by
  decide

/-- `shl nuw i32 1073741824, 4` (synthetic: the corpus's `shl_nuw.ll` is an `add nuw`): poison. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Shl true false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1073741824))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4)))))
    (Val.binOp (m := Except Outcome) .shl { nuw := true } 32
      (.int 32 (.val 1073741824)) (.int 32 (.val 4))) := by
  decide
/-- Mutation (review N1): drop `nuw` on LLVM2Lean's side: `0`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Shl true false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1073741824))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4)))))
    (Val.binOp (m := Except Outcome) .shl {} 32
      (.int 32 (.val 1073741824)) (.int 32 (.val 4))) := by
  decide

/-- `tests/llvm-arith/i32/lshr.ll`: `lshr i32 4, 2` is `1`; `lshr_ex.ll`: `lshr exact i32 2, 2` is
poison; `lshr_und.ll`: `lshr i32 4, 32` is poison. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.LShr false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))))
    (Val.binOp (m := Except Outcome) .lshr {} 32 (.int 32 (.val 4)) (.int 32 (.val 2))) := by
  decide
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.LShr true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))))
    (Val.binOp (m := Except Outcome) .lshr { exact := true } 32
      (.int 32 (.val 2)) (.int 32 (.val 2))) := by
  decide
/-- Mutation (review N1): drop `exact` on LLVM2Lean's side: `0`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.LShr true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 2)))))
    (Val.binOp (m := Except Outcome) .lshr {} 32
      (.int 32 (.val 2)) (.int 32 (.val 2))) := by
  decide
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.LShr false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 32)))))
    (Val.binOp (m := Except Outcome) .lshr {} 32 (.int 32 (.val 4)) (.int 32 (.val 32))) := by
  decide
/-- Mutation: the amount `31` on LLVM2Lean's side: in range, `0`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.LShr false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 32)))))
    (Val.binOp (m := Except Outcome) .lshr {} 32 (.int 32 (.val 4)) (.int 32 (.val 31))) := by
  decide

/-- `tests/llvm-arith/i32/ashr.ll`: `ashr i32 42, 3` is `5`; `ashr_ex.ll`: `ashr exact i32 1, 3` is
poison; `ashr_und.ll`: `ashr i32 42, 32` is poison. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.AShr false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 42))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3)))))
    (Val.binOp (m := Except Outcome) .ashr {} 32 (.int 32 (.val 42)) (.int 32 (.val 3))) := by
  decide
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.AShr true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3)))))
    (Val.binOp (m := Except Outcome) .ashr { exact := true } 32
      (.int 32 (.val 1)) (.int 32 (.val 3))) := by
  decide
/-- Mutation (review N1): drop `exact` on LLVM2Lean's side: `0`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.AShr true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3)))))
    (Val.binOp (m := Except Outcome) .ashr {} 32
      (.int 32 (.val 1)) (.int 32 (.val 3))) := by
  decide
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.AShr false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 42))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 32)))))
    (Val.binOp (m := Except Outcome) .ashr {} 32 (.int 32 (.val 42)) (.int 32 (.val 32))) := by
  decide
/-- `ashr i8 -128, 7` is `-1` (sign fill); mutation: `lshr` gives `1`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 8))
    (eval_iop (.AShr false) (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-128)))))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt 7)))))
    (Val.binOp (m := Except Outcome) .ashr {} 8 (.int 8 (.val 0x80)) (.int 8 (.val 7))) := by
  decide
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 8))
    (eval_iop (.AShr false) (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt (-128)))))
      (.DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt 7)))))
    (Val.binOp (m := Except Outcome) .lshr {} 8 (.int 8 (.val 0x80)) (.int 8 (.val 7))) := by
  decide

/-- A poison amount: poison on both sides (`shl i32 1, poison`). -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (.Shl false false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1)))) (.DVALUE_Base .DVALUE_Poison))
    (Val.binOp (m := Except Outcome) .shl {} 32 (.int 32 (.val 1)) (.int 32 .poison)) := by
  decide

/-- The theorems instantiated: `shift_agree_int` on the operands of
`tests/llvm-arith/i32/shl_nsw.ll` (`shl nsw i32 1073741824, 4`) and `shift_agree` on those of
`ashr_ex.ll` (`ashr exact i32 1, 3`), with the `ValRel` hypotheses discharged. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (ShiftOp.shl.vop false true false) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1073741824))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 4)))))
    (Val.binOp (m := Except Outcome) ShiftOp.shl.lop (shiftFlags false true false)
      (32 : positive).toNat
      (.int _ (.val (toBV _ (repr 32 (Z.ofInt 1073741824)))))
      (.int _ (.val (toBV _ (repr 32 (Z.ofInt 4)))))) :=
  shift_agree_int PtrMap.empty .shl false true false 32 _ _ _ _ (.int 32 _) (.int 32 _)
example : ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
    (eval_iop (ShiftOp.ashr.vop false false true) (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))))
      (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 3)))))
    (Val.binOp (m := Except Outcome) ShiftOp.ashr.lop (shiftFlags false false true)
      (32 : positive).toNat
      (.int _ (.val (toBV _ (repr 32 (Z.ofInt 1)))))
      (.int _ (.val (toBV _ (repr 32 (Z.ofInt 3)))))) :=
  shift_agree PtrMap.empty .ashr false false true _ _ (.int 32) _ _ _ _ (.int 32 _) (.int 32 _)

end Examples

end Equiv.Ops
