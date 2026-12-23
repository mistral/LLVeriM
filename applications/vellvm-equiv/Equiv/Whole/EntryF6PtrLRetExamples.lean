import Equiv.Whole.EntryF6PtrLRet
import Equiv.Whole.EntryF6PtrExamples

/-! # Rule-6 instance of `EntryF6PtrLRet.premises6`

`entry_f4_ptrinit.ll` (`@p = global ptr @g`, `PB`/`mB`) is `InF6` and `CorrP`, and `ModF4` fails on
it (`MemInvInitF4ModExamples.not_modF4_PB`), so `InitModuleNoOomF4.premises` does not apply there.
`premises6` gives the set-up's premises at it: the F6 route is not vacuous at a pointer global. -/

namespace Equiv.Whole.EntryF6PtrLRetExamples

open Equiv.Ops.MemInvInitF4ModExamples

/-- **The set-up's premises at the pointer-global probe**, where `ModF4` fails. -/
theorem premises6_PB :
    (mB.kernels = [] ∧ (∀ g ∈ mB.globals.toList, g.kind = .plain) ∧
      (∀ g ∈ mB.globals.toList, g.blockAlign ≤ Equiv.Ops.PlaceOk.B) ∧
      Equiv.Ops.InitModuleNoOom.gsum mB.globals.toList + 44 ≤ Equiv.Ops.PlaceOk.B) ∧
    ¬ Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower PB) mB :=
  ⟨EntryF6PtrLRet.premises6 Equiv.Whole.EntryF6Examples.inF6_PB corrP_PB, not_modF4_PB⟩

/-- The probe has a global, so `premises6`' bounds are not about an empty module. -/
theorem globals_PB_ne : mB.globals.toList ≠ [] := by decide +kernel

end Equiv.Whole.EntryF6PtrLRetExamples
