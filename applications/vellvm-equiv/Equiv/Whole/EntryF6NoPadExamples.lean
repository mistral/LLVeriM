import Equiv.Whole.EntryF6NoPad
import Equiv.Whole.EntryF6Examples
import Equiv.Whole.UBFreeF4ConverseAllocSize

/-! # Rule 6 for `EntryF6NoPad`

`EntryF6NoPad` adds no definition. Its two theorems take away the `NoPtrGlob6` premise from
`EntryF6.noPadF4_of_F6` / `globalsNoTail_of_F6`. The examples below show that this matters and
that the facts are not vacuous where it matters.

* **Instance.** `entry_f4_ptrinit.ll` (`PB`, `@p = global ptr @g`) is `InF6`. It is outside
  `NoPtrGlob6` (`EntryF6Examples.not_noPtrGlob6_PB`), so the old lemmas do not apply to it. Both
  facts hold there (`noInitPad_PB`, `globalsNoTail_PB`), obtained from the new theorems and
  cross-checked by `decide`.
* **Mutation of `hnp`, at a pointer leaf.** `mB` with `@p` retyped to `{ptr, i32}` (`mBPad`):
  bytes 12-15 are tail padding, so `NoInitPad` fails (`not_noInitPad_ptrPad`). `globalOk 6`'s
  `padFree` is what excludes that type (`not_padFree_ptrI32`), so it is the clause the proof
  needs at `ptr`.
* **Mutation of `hnt`.** `allocEqD` fails at `<3 x i8>` (`UBFreeF4ConverseAllocSize.not_allocEqD_v3i8`,
  restated as `not_allocEqD_v3i8'`). It holds at `ptr` and `{ptr, i64}` (`allocEqD_ptr`,
  `allocEqD_ptrI64`).
-/

namespace Equiv.Whole.EntryF6NoPadExamples

open Equiv.Whole.EntryF6NoPad Equiv.Ops.MemInvInitF4ModExamples
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open LLVM2Lean.IR

/-- **Instance of `hnp`**, from `noInitPad_of_F6`, on the pointer-global probe. -/
theorem noInitPad_PB : Equiv.Ops.MemF3InitF4Live.NoInitPad mB :=
  noInitPad_of_F6 Equiv.Whole.EntryF6Examples.inF6_PB corrP_PB

/-- The same fact by evaluation (cross-check). -/
theorem noInitPad_PB_decide : Equiv.Ops.MemF3InitF4Live.NoInitPad mB := by
  unfold Equiv.Ops.MemF3InitF4Live.NoInitPad; decide +kernel

/-- **Instance of `hnt`**, from `globalsNoTail_of_F6'`, on the pointer-global probe. -/
theorem globalsNoTail_PB : Equiv.Ops.MemInvInitF4.GlobalsNoTail (Equiv.Corr.lower PB) :=
  globalsNoTail_of_F6' Equiv.Whole.EntryF6Examples.inF6_PB

/-- `PB` has a pointer-typed global: `NoPtrGlob6` fails, so `EntryF6.noPadF4_of_F6` and
`globalsNoTail_of_F6` do not apply to it. -/
theorem not_noPtrGlob6_PB' : Equiv.Whole.EntryF6.NoPtrGlob6 PB = false :=
  Equiv.Whole.EntryF6Examples.not_noPtrGlob6_PB

/-- `@p` retyped to `{ptr, i32}`: store size 16, with tail padding at bytes 12-15. -/
def gPtrPad : Global := { (mB.globals[0]!) with ty := .struct false [.ptr 0, .int 32] }
def mBPad : Module := { mB with globals := #[gPtrPad] }

/-- **Mutation of `hnp`**: a global with a pointer leaf and tail padding is not `NoInitPad`. -/
theorem not_noInitPad_ptrPad : ¬ Equiv.Ops.MemF3InitF4Live.NoInitPad mBPad := by
  intro h
  have := h gPtrPad (by simp [mBPad]) 12 (by decide +kernel)
  revert this; decide +kernel

/-- `globalOk 6`'s `padFree` excludes that type on the `Prog` side. -/
theorem not_padFree_ptrI32 :
    Equiv.FragX.padFree (TYPE_Struct [TYPE_Pointer TYPE_Void, TYPE_I 32]) = false := by
  decide +kernel

/-- `allocEqD` at `ptr`, and at `{ptr, i64}` (no tail padding). -/
theorem allocEqD_ptr : Equiv.Corr.allocEqD (.DTYPE_Base .DTYPE_Pointer) = true := by
  decide +kernel
theorem allocEqD_ptrI64 :
    Equiv.Corr.allocEqD (.DTYPE_Struct false [.DTYPE_Base .DTYPE_Pointer, .DTYPE_Base (.DTYPE_I 64)])
      = true := by
  decide +kernel

/-- **Mutation of `hnt`'s per-global clause**: `<3 x i8>` (store size 3, alloc size 4). -/
theorem not_allocEqD_v3i8' :
    Equiv.Corr.allocEqD (.DTYPE_Array true 3 (.DTYPE_Base (.DTYPE_I 8))) = false :=
  Equiv.Whole.UBFreeF4ConverseAllocSize.not_allocEqD_v3i8

end Equiv.Whole.EntryF6NoPadExamples
