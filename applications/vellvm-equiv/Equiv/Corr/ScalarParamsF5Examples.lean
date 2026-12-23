import Equiv.Corr.ScalarParamsF5
import Equiv.Whole.F2Examples
import Equiv.Examples.P3dF5
import Equiv.FragmentXMono

/-!
# `scalarParamsD5`: instance and mutation (rule 6)

The corpus pairs of `ExamplesRunF5F6` define only `@main`, on
which `scalarParamsD5 = scalarParamsD`. These examples exercise the new `fpTy` disjunct and a
failure of the condition, as `ScalarParamsF3Examples` does for `scalarParamsD`.

* Instance: `fpParamP` adds to `fadd_double.ll` a definition `i32 @f(double %x)` (the body of
  `@main`); it is in F5, passes `scalarParamsD5` and fails F3/F4's `scalarParamsD`. Its
  whole-program instance (a call with a float argument) gets an `agree_*` theorem:
  `GlueF5.runHypF4_callFree` does not apply to calls.
* Mutation: F2's `aggParamP` (`define i32 @f({i32} %x)`) is in F5 and fails `scalarParamsD5`.
-/

namespace Equiv.Corr.ScalarParamsF5Examples

open Equiv.Corr Vellvm.Syntax.LLVMAst

/-- `fadd_double.ll` plus `define i32 @f(double %x)` (the body of `@main`). -/
def fpParamP : Equiv.Fragment.Prog :=
  Equiv.Examples.P3dF5.F5_fadd_doubleP ++ Equiv.Examples.P3dF5.F5_fadd_doubleP.filterMap fun
    | .TLE_Definition d => some (.TLE_Definition { d with
        df_prototype := { d.df_prototype with
          dc_name := Name (string% "f"),
          dc_type := TYPE_Function (TYPE_I 32) [TYPE_FP FP_double] false,
          dc_param_attrs := ([], [[]]) },
        df_args := [Name (string% "x")] })
    | _ => none

theorem inF5_fpParam : Equiv.Fragment.InF5 fpParamP := by decide +kernel
theorem scalarParams5_fpParam : scalarParamsD5 fpParamP = true := by decide +kernel
theorem not_scalarParams_fpParam : scalarParamsD fpParamP = false := by decide +kernel

theorem inF5_aggParam : Equiv.Fragment.InF5 Equiv.Whole.F2Examples.aggParamP := by decide +kernel
theorem not_scalarParams5_aggParam :
    scalarParamsD5 Equiv.Whole.F2Examples.aggParamP = false := by decide +kernel

end Equiv.Corr.ScalarParamsF5Examples
