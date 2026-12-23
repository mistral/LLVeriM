import Equiv.Whole.RelF3fr
import Equiv.Whole.ExamplesRun

/-!
# F3fr on corpus programs (rule 6: the premises are not vacuous)

* **`InF3fr` is strictly larger than `InF3`.** `freezepoison.ll` (`ExamplesRun.frzP`: `freeze i32
  poison`, `and 7`, `ret`) is in F3fr (`inF3fr_frz`) but not in F3 (`not_inF3_frz`), and satisfies
  `scalarParamsD` (`scalarParams_frz`). All three are decided by the kernel.
* **`scalarParamsD` is not implied by `InF3fr`.** `aggParamF3` adds to `freezepoison.ll` a function
  `i32 @f({i32} %x)` (the body of `@main`). It is in F3fr (`inF3fr_aggParam`) but fails
  `scalarParamsD` (`not_scalarParams_aggParam`).

* **`scalarParamsD` admits pointer parameters.** `ptrParamF3` (the same with `i32 @f(ptr %x)`) is
  in F3fr but not in F2fr, and satisfies `scalarParamsD` (`scalarParams_ptrParam`).

-/

namespace Equiv.Whole.F3frExamples

open Equiv.Whole.ExamplesRun Equiv.Whole.RelF3fr
open Equiv.Corr (scalarParamsD)
open Vellvm.Syntax.LLVMAst

theorem inF3fr_frz : Equiv.Fragment.InF3fr frzP := by decide +kernel
theorem not_inF3_frz : ¬ Equiv.Fragment.InF3 frzP := by decide +kernel
theorem scalarParams_frz : scalarParamsD frzP = true := by decide +kernel

/-- `freezepoison.ll` plus `define i32 @f({i32} %x)`, whose body is `@main`'s: an aggregate
parameter. -/
def aggParamF3 : Equiv.Fragment.Prog :=
  frzP ++ frzP.filterMap fun
    | .TLE_Definition d => some (.TLE_Definition { d with
        df_prototype := { d.df_prototype with
          dc_name := Name (string% "f"),
          dc_type := TYPE_Function (TYPE_I 32) [TYPE_Struct [TYPE_I 32]] false,
          dc_param_attrs := ([], [[]]) },
        df_args := [Name (string% "x")] })
    | _ => none

/-- `freezepoison.ll` plus `define i32 @f(ptr %x)`, whose body is `@main`'s: a pointer parameter,
which F3 admits and `scalarParamsD` accepts. -/
def ptrParamF3 : Equiv.Fragment.Prog :=
  frzP ++ frzP.filterMap fun
    | .TLE_Definition d => some (.TLE_Definition { d with
        df_prototype := { d.df_prototype with
          dc_name := Name (string% "f"),
          dc_type := TYPE_Function (TYPE_I 32) [TYPE_Pointer none] false,
          dc_param_attrs := ([], [[]]) },
        df_args := [Name (string% "x")] })
    | _ => none

theorem inF3fr_ptrParam : Equiv.Fragment.InF3fr ptrParamF3 := by decide +kernel
theorem not_inF2fr_ptrParam : ¬ Equiv.Fragment.InF2fr ptrParamF3 := by decide +kernel
theorem scalarParams_ptrParam : scalarParamsD ptrParamF3 = true := by decide +kernel

theorem inF3fr_aggParam : Equiv.Fragment.InF3fr aggParamF3 := by decide +kernel
theorem not_scalarParams_aggParam : scalarParamsD aggParamF3 = false := by decide +kernel

end Equiv.Whole.F3frExamples
