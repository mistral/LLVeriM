import LLVM2Lean.Tests.CaseStudies.F6.NanCompare
import LLVM2Lean.IR.Own.Concrete

/-!
# F6 `nan_compare`: the contracts apply at a concrete state

`main`'s array `{3, 1, NaN, 2, 0.5, NaN}` (the quiet NaN `0x7FF8000000000000`) at a concrete state
(`st`: one global block holding the six doubles, aligned to 8, nothing active): `isort`'s contract
over the array by its values (`isort_local`) applies there, its empty-array contract
(`isort_local_nil`) at the null pointer, and the card's `isort_nan_spec`, re-derived with `Mem.Wf`,
gives `{1, 3, NaN, 0.5, 2, NaN}` and writes nothing else.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp
open LLVMKit.Arrays

namespace CaseStudies.OwnTests.NanCompare

open CaseStudies.F6.NanCompare (ncMod ncMod.f2 d3 d1 d2 dh)

/-- The quiet NaN. -/
def nan : BitVec 64 := 0x7FF8000000000000

/-- `main`'s array. -/
def xs : List (BitVec 64) := [d3, d1, nan, d2, dh, nan]

/-- One global block holding `xs`, aligned to 8. -/
def arrMem : Mem := globalsMem [GBlock.ints 64 xs 8]

/-- The caller state: `arrMem`, nothing active. -/
def st : St := { mem := arrMem }

section
variable {w : Who}

theorem arrMem_wf : arrMem.Wf := globalsMem_wf _ _

theorem arrMem_intArrW : IntArrW arrMem 64 8 8 (gptr 0) xs := by decide +kernel

theorem nan_isNaN : FP.isNaN .double nan = true := by decide

/-- **`isort_local` applies at `main`'s array**, owned by its values. -/
theorem isort_local_applies :
    Applies (CaseStudies.Ported.F6.NanCompare.isort_local (w := w) ncMod 2 ncMod.get_f2 (gptr 0)
      xs 6#32 rfl rfl [] arrMem st) st := by
  concrete_applies

/-- **`isort_local_nil` applies at the null pointer.** -/
theorem isort_local_nil_applies :
    Applies (CaseStudies.Ported.F6.NanCompare.isort_local_nil (w := w) ncMod 2 ncMod.get_f2
      Ptr.null [] rfl 0#32 rfl [] st) st := by
  concrete_applies

/-- **The card's `isort_nan_spec` at `main`'s array**: `{1, 3, NaN, 0.5, 2, NaN}`, nothing else
written. -/
example : wp (Module.call {} ncMod ⟨.fn 2, [.ptr (.val (gptr 0)), .int 32 (.val 6#32)], [], {}⟩ :
      M Ret) (fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (arrWSet (gptr 0) 6 8) st s ∧
        IntArrW s.mem 64 8 8 (gptr 0) [d1, d3, nan, dh, d2, nan]) ET Orc.zero st [] :=
  (CaseStudies.F6.NanCompare.isort_nan_spec (w := w) ncMod 2 ncMod.get_f2 (gptr 0) nan nan
    nan_isNaN nan_isNaN [] st).le_wp Orc.zero st []
    ⟨rfl, List.not_mem_nil,
      ⟨.of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false,
        .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl true⟩,
      arrMem_intArrW, by decide +kernel, arrMem_wf⟩

end

end CaseStudies.OwnTests.NanCompare
