import Equiv.Ops.Agg
import Equiv.Ops.Vector
/-!
# `select` at any arm type, empty types included

`select_agree` (`Equiv/Ops/CmpConv.lean`) takes `hne : dtyp_is_empty dt = false`. `tyD2`
admits empty arm types (`{}`, `[0 x T]`, `{ {} }`), where Vellvm's `eval_select` on a poison
condition gives `poison_of_dtyp dt = empty_dvalue_of_dtyp dt` (`Operations/Select.lean:52`,
`DynamicValues.lean:823`), not `DVALUE_Poison`. LLVM2Lean gives `Val.poisonOf t`.
`ValRel.poisonOfDtyp` (`Equiv/Ops/Agg.lean`) relates the two at every type, so the premise is
not needed:

* `select_agree_any`: `select_agree` with no `hne`.

The vector form `select_agree_vec` keeps its `hne`. Its arms are `<n x iN>` (`vecIntD`),
which is never empty when `0 < n`, and LLVM2Lean's `Inst.wf` requires `0 < n` of every vector
type (`Syntax/Wf.lean:70`, `:95`).
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base dtyp_is_empty)
open Vellvm.Semantics.Operations.Select (eval_select)
open LLVM2Lean.IR (Val Outcome PVal)
open Vellvm.Numeric
attribute [local instance] IPZ IPZTheory

private theorem eqb_one_any (c : Integers.bit_int 1) :
    Z.eqb (Integers.unsigned 1 c) 1 = decide (Equiv.Bridge.Int.toBV 1 c = 1) := by
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Int.unsigned_toInt]
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]; omega

/-- **`select` agrees at any arm type** (`select_agree` without `hne`): on an `i1` condition,
defined or poison, and arms of any type `dt` with a counterpart `t`, empty types included. -/
theorem select_agree_any (ι : PtrMap) (dt : dtyp) (t : LLVM2Lean.IR.Ty) (hty : TyRel dt t)
    (c v₁ v₂ : dvalue) (xc x₁ x₂ : Val) :
    ValRel ι (.DTYPE_Base (.DTYPE_I 1)) c xc → ValRel ι dt v₁ x₁ → ValRel ι dt v₂ x₂ →
    ResultRel.Strict ι dt (eval_select c dt v₁ v₂) (Val.select (m := Except Outcome) t xc x₁ x₂) := by
  intro hc h1 h2
  cases hc with
  | int _ b =>
    have hb := eqb_one_any b
    simp only [eval_select, Vellvm.Semantics.Operations.Select.eval_select_base_dvalue,
      Val.select, Val.select1]
    change ResultRel.Strict ι dt (if Z.eqb (Integers.unsigned 1 b) 1 = true then pure v₁ else pure v₂) _
    have hA : Val.asInt (m := Except Outcome) 1 (Val.int (positive.toNat 1) (PVal.val (Equiv.Bridge.Int.toBV _ b)))
        = pure (PVal.val (Equiv.Bridge.Int.toBV 1 b)) := rfl
    rw [hb, hA]
    by_cases h : Equiv.Bridge.Int.toBV 1 b = 1
    · simp only [h, decide_true, ite_true, PVal.selectWith]
      exact .val _ _ h1
    · have e : PVal.selectWith (Val.poisonOf t) (PVal.val (Equiv.Bridge.Int.toBV 1 b)) x₁ x₂ = x₂ := by
        show (if Equiv.Bridge.Int.toBV 1 b = 1 then x₁ else x₂) = x₂
        simp only [h, ↓reduceIte]
      simp only [h, decide_false]
      show ResultRel.Strict ι dt (pure v₂) (pure (PVal.selectWith (Val.poisonOf t) (PVal.val (Equiv.Bridge.Int.toBV 1 b)) x₁ x₂))
      rw [e]; exact .val _ _ h2
  | poison _ t' ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
    simp only [eval_select, Val.select, Val.select1]
    exact .val _ _ (ValRel.poisonOfDtyp hty)
/-- Instance: at the empty arm type `{}`, a poison condition gives Vellvm's empty struct
(`poison_of_dtyp {}`) and LLVM2Lean's `Val.poisonOf (.struct false [])`, related. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Struct false [])
    (eval_select (.DVALUE_Base .DVALUE_Poison) (.DTYPE_Struct false [])
      (.DVALUE_Struct false []) (.DVALUE_Struct false []))
    (Val.select (m := Except Outcome) (.struct false []) (Val.poisonOf (.int 1)) (.agg []) (.agg [])) :=
  select_agree_any _ _ _ (.struct false [] [] .nil) _ _ _ _ _ _
    (.poison _ _ rfl) (.struct _ _ _ _ .nil) (.struct _ _ _ _ .nil)

/-- Why `hne` mattered: Vellvm's value there is the empty struct, not `DVALUE_Poison`. -/
example : eval_select (.DVALUE_Base .DVALUE_Poison) (.DTYPE_Struct false [])
      (.DVALUE_Struct false []) (.DVALUE_Struct false []) = pure (.DVALUE_Struct false []) := by
  simp [eval_select, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.DynamicValues.empty_dvalue_of_dtyp, dtyp_is_empty]

end Equiv.Ops
