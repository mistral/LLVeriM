import Equiv.Ops.GInitF4
import Equiv.Ops.MainEntryF4Examples

/-! Instances of `GInitF4`. -/

open Vellvm.Syntax.DynamicTypes Equiv.Ops.MainEntryF4
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Ops.GInitF4
open Equiv.Ops.MainEntryF4Examples in
/-- `ginit_g`'s global `@g = global i32 7`, now from `ginit_of_const` rather than by unfolding. -/
example : ∃ v bs, GInit gG v bs := by
  letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
  obtain ⟨v, bs, -, -, h, -⟩ := ginit_of_const (H := LLVM2Lean.IR.Mem) (m := default) Equiv.Bridge.PtrMap.empty gG _
    _ rfl .int rfl (by decide)
  exact ⟨v, bs, h⟩

/-- A pointer-typed global is outside `byteTy` (F6), so `ginit_of_const` does not apply to it. -/
example : Equiv.Ops.LayoutMemTy.byteTy (.DTYPE_Base .DTYPE_Pointer) = false := rfl
open Equiv.Ops.MainEntryF4Examples in
/-- **`GInit gG` pins its value and bytes**: any witness is `ginit_g`'s
`(v7, bs7)`, by `GInit.unique`. -/
example (s : Vellvm.Semantics.InterpretationStack.FusedS) (v : Vellvm.Semantics.DynamicValues.dvalue)
    (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) (h : GInit gG v bs) : v = v7 ∧ bs = bs7 :=
  GInit.unique s h (ginit_g gG rfl)

open Equiv.Ops.MainEntryF4Examples in
/-- **Mutation**: at `i32 8` instead of `i32 7`, `GInit gG` fails. -/
example (s : Vellvm.Semantics.InterpretationStack.FusedS) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) :
    ¬ GInit gG (Vellvm.Semantics.DynamicValues.DVALUE_Base
      (Vellvm.Semantics.DynamicValues.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 8))) bs := fun h => by
  have h1 := (GInit.unique s (ginit_g gG rfl) h).1
  simp only [v7] at h1
  injection h1 with h1
  injection h1 with _ h1
  have h2 := congrArg (Vellvm.Numeric.Integers.unsigned 32) h1
  revert h2; with_unfolding_all decide

open Equiv.Ops.MainEntryF4Examples in
/-- **Mutation**: with no bytes, `GInit gG` fails (`i32`'s store size is 4). -/
example : ¬ GInit gG v7 [] := fun ⟨_, _, _, _, hl⟩ => by
  revert hl; with_unfolding_all decide

end Equiv.Ops.GInitF4
