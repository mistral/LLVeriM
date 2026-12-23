import Equiv.Corr.FragmentF3

/-!
# F5's parameter condition `scalarParamsD5`

`Corr.scalarParamsD` (F3, F4) with `float`/`double` admitted: non-main definitions of an F5 program
may take floating-point parameters (`protoX 5`), which LLVM2Lean's `entryOKr`/`ArgsOKr` must
accept; that is `sigF5L`. A premise of `Whole.equiv_F5_stmt`.
-/

set_option autoImplicit false

namespace Equiv.Corr

open Vellvm.Syntax.LLVMAst
open Equiv.Fragment (defs isMain)

/-- **`scalarParamsD5 p`**: every definition of `p` other than `@main` has integer, pointer,
`float` or `double` parameters only. `Corr.scalarParamsD` (F3, F4) with `FragX.fpTy` added: F5's
`protoX 5` admits floating-point parameters, and so does LLVM2Lean (`FTy.float`/`.double`). -/
def scalarParamsD5 (p : Equiv.Fragment.Prog) : Bool :=
  (defs p).all fun d => isMain d.df_prototype.dc_name ||
    match d.df_prototype.dc_type with
    | TYPE_Function _ ps _ => ps.all fun t =>
        Equiv.Fragment.intTy t || Equiv.FragX.ptrTy t || Equiv.FragX.fpTy t
    | _ => true

/-- F4's parameter condition implies F5's. -/
theorem scalarParamsD5_of_scalarParamsD {p : Equiv.Fragment.Prog}
    (h : Equiv.Corr.scalarParamsD p = true) : scalarParamsD5 p = true := by
  unfold Equiv.Corr.scalarParamsD at h; unfold scalarParamsD5
  rw [List.all_eq_true] at h ⊢
  intro d hd
  have := h d hd
  revert this
  cases isMain d.df_prototype.dc_name
  · simp only [Bool.false_or]
    generalize d.df_prototype.dc_type = t
    cases t <;> try exact fun _ => rfl
    simp only [List.all_eq_true]; intro h x hx; simp [h x hx]
  · simp

end Equiv.Corr
