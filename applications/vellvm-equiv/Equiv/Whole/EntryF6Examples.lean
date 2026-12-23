import Equiv.Whole.EntryF6
import Equiv.Ops.MemInvInitF4ModExamples

/-! # Rule-6 instances of `EntryF6.NoPtrGlob6`

`NoPtrGlob6` is the temporary scope premise of the F6 entry parts.
- Positive: `entry_f4_align.ll` (`@g = global i32 7`) is `InF6`, `NoPtrGlob6` holds, and
  `modF4_of_F6` gives `ModF4`.
- Negative: `entry_f4_ptrinit.ll` (`@p = global ptr @g`) is `InF6` but `NoPtrGlob6` fails, and
  `ModF4` is refuted (`MemInvInitF4ModExamples.not_modF4_PB`): the premise excludes exactly the
  pointer-initialised global that `ModF4` cannot carry. -/

namespace Equiv.Whole.EntryF6Examples

open Equiv.Whole.EntryF6 Equiv.Ops.MemInvInitF4ModExamples

theorem inF6_PA : Equiv.Fragment.InF6 PA := by decide +kernel
theorem noPtrGlob6_PA : NoPtrGlob6 PA = true := by decide +kernel
theorem modF4_PA' : Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower PA) mA :=
  modF4_of_F6 inF6_PA noPtrGlob6_PA corrP_PA

theorem inF6_PB : Equiv.Fragment.InF6 PB := by decide +kernel
theorem not_noPtrGlob6_PB : NoPtrGlob6 PB = false := by decide +kernel
/-- The excluded program has no `ModF4`, so the premise is needed for `modF4_of_F6`'s route. -/
theorem not_modF4_PB' : ¬ Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower PB) mB := not_modF4_PB

end Equiv.Whole.EntryF6Examples
