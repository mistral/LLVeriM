import Equiv.Ops.NoPadOfInF4
import Equiv.Ops.MemInvInitF4ModExamples
import Equiv.Ops.GlobalsLive4EntryExamples

/-!
# `noPadF4_of_inF4` on a program (rule-6 instance of `NoPadOfInF4`)

* **Instance.** `entry_f4_align.ll` (`MemInvInitF4ModExamples.PA`, with `@g = global i32`) is in F4
  (`inF4_PA`) and `CorrP PA mA` holds (`corrP_PA`), so `noPadF4_of_inF4` gives `NoPadF4 mA`.
* The conclusion is not vacuous: `GlobalsLive4EntryExamples.not_noPad_P` shows `NoPadF4` fails for
  `pad_global.ll` (`@s = global {i8, i32}`), whose type `FragmentX.padFree` rejects (D-0027).
  `noPadF4_of_inF4` adds no premise, so no other mutation is needed.
-/

namespace Equiv.Ops.NoPadOfInF4Examples

open Equiv.Ops.MemInvInitF4ModExamples Equiv.Ops.NoPadOfInF4 Equiv.Ops.GlobalsLive4Entry

theorem noPad_PA : NoPadF4 mA := noPadF4_of_inF4 inF4_PA corrP_PA

/-- The padded global of `pad_global.ll` is outside `padFree` (D-0027). -/
theorem not_padFree_s :
    Equiv.FragX.padFree (.TYPE_Struct [.TYPE_I 8, .TYPE_I 32]) = false := by decide

/-- info: 'Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms noPadF4_of_inF4
/-- info: 'Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4fr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms noPadF4_of_inF4fr
/-- info: 'Equiv.Ops.NoPadOfInF4Examples.noPad_PA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms noPad_PA

end Equiv.Ops.NoPadOfInF4Examples
