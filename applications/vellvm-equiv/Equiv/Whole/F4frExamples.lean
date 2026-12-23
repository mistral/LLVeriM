import Equiv.Whole.RelF4fr
import Equiv.Whole.F3frExamples

/-!
# F4fr on corpus programs (rule 6: the fragment premise is not vacuous)

* **`InF4fr` is strictly larger than `InF4`.** `freezepoison.ll` (`ExamplesRun.frzP`) is in F4fr
  (`inF4fr_frz`) but not in F4 (`not_inF4_frz`), and satisfies `Equiv.Corr.scalarParamsD`
  (`scalarParams_frz`). All three are decided by the kernel.
* **`scalarParamsD` is not implied by `InF4fr`.** `F3frExamples.aggParamF3` (an `i32 @f({i32})`
  next to `@main`) is in F4fr (`inF4fr_aggParam`) and fails it (`not_scalarParams_aggParam`).

`equiv_F4fr`'s run premise is `GlueF4fr.RunHypF4fr`; a positive instance on a real file past
a `freeze` is `RunHypF4frUninit.runHypF4fr_uninit_load` (uninit_load.ll).
-/

namespace Equiv.Whole.F4frExamples

open Equiv.Whole.ExamplesRun Equiv.Whole.F3frExamples

theorem inF4fr_frz : Equiv.Fragment.InF4fr frzP := by decide +kernel
theorem not_inF4_frz : ¬ Equiv.Fragment.InF4 frzP := by decide +kernel
theorem scalarParams_frz : Equiv.Corr.scalarParamsD frzP = true := by decide +kernel

theorem inF4fr_aggParam : Equiv.Fragment.InF4fr aggParamF3 := by decide +kernel
theorem not_scalarParams_aggParam : Equiv.Corr.scalarParamsD aggParamF3 = false := by
  decide +kernel

end Equiv.Whole.F4frExamples
