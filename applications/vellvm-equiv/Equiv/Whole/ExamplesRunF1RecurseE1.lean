import Equiv.Whole.ExamplesRunF1Recurse
import Equiv.Whole.RelF1RecurseExamples

/-!
# `recurse.ll` without `F1Hyp`

`RelF1RecurseExamples.e1_recurse_F1` proves `E1` for `recurse.ll` outright, through
`GlueF1.e1_main0_F1` and `RelF1.lock_main0_F1`. With `ExamplesRunF1Recurse.obs_recurse` (Vellvm's
observation, by induction on `@f`), the agreement of the two runs then holds with no hypothesis:

- `E1_recurse_noHyp`: `ExamplesRunF1.E1_recurse` without `F1Hyp`. Its program and module are the
  ones of `ExamplesRunF1` (`recurseP`/`recurseM`); they are the same terms as `FragmentExamples`'
  and `Corr.Examples`' (`recurseP_eq`, `recurseM_eq`, by `rfl`).
- `agree_recurse_noHyp`: `agree_recurse'` without `F1Hyp`.

`agree_recurse` and `agree_recurse'` stay: they are the forms `equiv_F1` applies to.
-/

namespace Equiv.Whole.ExamplesRunF1RecurseE1

open Equiv Equiv.Whole Equiv.Whole.ExamplesRunF1

theorem recurseP_eq : ExamplesRunF1.recurseP = Equiv.Corr.FragmentExamples.recurseP := rfl
theorem recurseM_eq : ExamplesRunF1.recurseM = Equiv.Corr.Examples.recurseM := rfl

/-- `E1` for `recurse.ll`, with no hypothesis. -/
theorem E1_recurse_noHyp (ι : Equiv.Bridge.PtrMap) :
    E1 ι ExamplesRunF1.recurseP ExamplesRunF1.recurseM "recurse.ll" := by
  rw [recurseP_eq, recurseM_eq]
  exact RelF1RecurseExamples.e1_recurse_F1 ι "recurse.ll"

/-- **`recurse.ll` agrees at every oracle**, with no hypothesis: `E1_recurse_noHyp`, the entry
`start_recurse` and Vellvm's observation `obs_recurse`. -/
theorem agree_recurse_noHyp (ι : Equiv.Bridge.PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) recurseObs (ObsL (runL ExamplesRunF1.recurseM 1 (pure []) o)) :=
  agree_of_E1 (E1_recurse_noHyp ι) start_recurse ExamplesRunF1Recurse.obs_recurse o

end Equiv.Whole.ExamplesRunF1RecurseE1
