import Equiv.Whole.F0fr
import Equiv.Whole.ExamplesRun

/-!
# `equiv_F0fr` on a kernel instance (rule 6)

`freezepoison.ll` (`ExamplesRun.frzP`/`frzM`: `freeze i32 poison`, `and 7`, `ret`) meets
`equiv_F0fr`'s hypotheses (`inF0fr_frz`, `corrP_frz`, `fileOk_frz`), so the theorem gives `E2` on
it. `ExamplesRun.E2_frz` proves the same `E2` directly on the real runs, and `not_E1_frz` shows
that `E1` fails on it: the theorem's `E2` cannot be strengthened to `E1` on F0fr.
-/

namespace Equiv.Whole.F0frExamples

open Equiv.Whole.ExamplesRun

/-- `equiv_F0fr` (proved as `F0fr.equiv_F0fr'`) instantiated on `freezepoison.ll`. -/
theorem E2_frz_of_equiv (ι : Equiv.Bridge.PtrMap) : E2 ι frzP frzM "freezepoison.ll" :=
  Equiv.Whole.F0fr.equiv_F0fr' ι frzP frzM "freezepoison.ll" inF0fr_frz corrP_frz fileOk_frz

/-- The instance lies in F0fr but not in F0, and `E1` fails on it: `equiv_F0fr`'s conclusion is
`E2`, not `E1`, for a reason. -/
theorem frz_instance (ι : Equiv.Bridge.PtrMap) :
    Equiv.Fragment.InF0fr frzP ∧ ¬ Equiv.Fragment.InF0 frzP ∧
      E2 ι frzP frzM "freezepoison.ll" ∧ ¬ E1 ι frzP frzM "freezepoison.ll" :=
  ⟨inF0fr_frz, not_inF0_frz, E2_frz_of_equiv ι, not_E1_frz ι⟩

end Equiv.Whole.F0frExamples
