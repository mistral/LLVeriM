import Equiv.Corr.FragmentF3
import Equiv.Whole.F2Examples
import Equiv.Examples.P3dF3

/-!
# `scalarParamsD`: instance and mutation

`equiv_F3`/`equiv_F3fr` take the decidable premise `scalarParamsD p`: `InF3` admits aggregate
non-main parameters, which LLVM2Lean's `argOK`/`ArgOK` reject and `CorrP` cannot exclude.

* Mutation: F2's `aggParamP` (`define i32 @f({i32} %x)`) is in `InF3` but fails `scalarParamsD`.
* Instance: `ptr_arg.ll` (`define void @inc(ptr %p)`), a pointer parameter, passes it.
-/

namespace Equiv.Corr.ScalarParamsF3Examples

open Equiv.Corr

theorem inF3_aggParam : Equiv.Fragment.InF3 Equiv.Whole.F2Examples.aggParamP := by decide +kernel
theorem not_scalarParams_aggParam : scalarParamsD Equiv.Whole.F2Examples.aggParamP = false := by
  decide +kernel

theorem scalarParams_ptr_arg : scalarParamsD Equiv.Examples.P3dF3.F3_ptr_argP = true := by
  decide +kernel

end Equiv.Corr.ScalarParamsF3Examples
