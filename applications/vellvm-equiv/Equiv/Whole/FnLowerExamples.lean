import Equiv.Whole.FnLower
import Equiv.Whole.FnF4Examples
import Equiv.Whole.FnF4ExamplesRecurse
import Equiv.Whole.ExamplesRunF3

/-!
# Rule 6 for the per-call F1/F2/F3 corollaries (`FnLower`)

* **Instance**: `recurse.ll`'s `@f(i32 3)` (`FnF4Examples`) is in F1, so in F2, and satisfies
  `x3OkP`. `equiv_F1_call`'s fragment premises therefore hold, and `quietD_of_inF2` applies to it.
* **Mutation outside the lower fragments**: `fn_call.ll` (`FnF4Examples.fnCallP`, a global and a
  pointer parameter) is in F4 but not in F3, so only `equiv_F4_call` covers it.
* **A removed premise that matters**: `loop_sum.ll` is in F3 but not quiet (`alloca`, `load`,
  `store`). The F2 route (`quietD`) does not reach it, which is why `equiv_F3_call` keeps F3's `Bad`
  as a premise.
-/

set_option autoImplicit false

namespace Equiv.Whole.FnLowerExamples

open Equiv.Whole.ExamplesRunF1 (recurseP)
open Equiv.Whole.FnF4Examples (fnCallP)
open Equiv.Whole.ExamplesRunF3 (F3_loop_sumP F3_loop_sumV lower_F3_loop_sum)

theorem inF1_recurse : Equiv.Fragment.InF1 recurseP := by decide +kernel
theorem x3OkP_recurse : Equiv.FragX.x3OkP recurseP = true := by decide +kernel
theorem quietD_recurse' : Equiv.Whole.FnF4RunHypNoMem.quietD (Equiv.Corr.lower recurseP) = true :=
  Equiv.Whole.FnLower.quietD_of_inF2 inF1_recurse.inF2

theorem inF4_fnCall : Equiv.Fragment.InF4 fnCallP := by decide +kernel
theorem not_inF3_fnCall : ¬ Equiv.Fragment.InF3 fnCallP := by decide +kernel

theorem inF3_loop_sum : Equiv.Fragment.InF3 F3_loop_sumP := by decide +kernel
theorem not_inF2_loop_sum : ¬ Equiv.Fragment.InF2 F3_loop_sumP := by decide +kernel
theorem not_quietD_loop_sum :
    Equiv.Whole.FnF4RunHypNoMem.quietD (Equiv.Corr.lower F3_loop_sumP) = false := by
  rw [lower_F3_loop_sum]; decide +kernel

/-! ## The F1 corollary on recurse.ll's `@f(i32 3)`

Every premise of `equiv_F1_call` except `BadPutsByte` is discharged on the real program.
`BadPutsByte` stays a hypothesis of `agree_recurse_f1`, as it does in the theorem;
`agree_recurse_f1_uncond` discharges it on `recurse.ll` with
`RecurseRH.not_badPutsByte`, so the instance holds unconditionally. -/

open Equiv.Whole.FnF4Examples (i32 argsV3 argsL3 scalarCall_recurse_f argsRelEntry_recurse_f3
  scalarParams_recurse fnIdx_recurse_f) in
theorem agree_recurse_f1
    (hP : ∀ F x, Equiv.Whole.FnF4.Reach4Call recurseP i32 "f" argsV3 F x →
      ¬ Equiv.Whole.GlueF4.BadPutsByte F x) :
    Equiv.Whole.FnF4.E1okCall recurseP Equiv.Whole.ExamplesRunF1.recurseM i32 "f" argsV3 argsL3 := by
  obtain ⟨fn, h, hsc, hty, -⟩ := scalarCall_recurse_f
  obtain ⟨fn', h', hA⟩ := argsRelEntry_recurse_f3
  rw [h] at h'; cases h'
  exact Equiv.Whole.FnLower.equiv_F1_call recurseP _ inF1_recurse x3OkP_recurse scalarParams_recurse
    Equiv.Whole.ExamplesRunF1.corrP_recurse "f" 0 fn fnIdx_recurse_f h hsc i32 hty argsV3 argsL3 hA hP

open Equiv.Whole.FnF4Examples (i32 argsV3 argsL3) in
/-- **`recurse.ll`'s `@f(i32 3)` agrees under the F1 corollary, with no hypothesis**:
`agree_recurse_f1` with `BadPutsByte` discharged by `RecurseRH.not_badPutsByte`. -/
theorem agree_recurse_f1_uncond :
    Equiv.Whole.FnF4.E1okCall recurseP Equiv.Whole.ExamplesRunF1.recurseM i32 "f" argsV3 argsL3 :=
  agree_recurse_f1 fun _ _ h => Equiv.Whole.FnF4Examples.RecurseRH.not_badPutsByte h

end Equiv.Whole.FnLowerExamples
