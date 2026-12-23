import Equiv.Corr.FragmentF3

/-!
# `aggParamsD`: the program-wide parameter premise for aggregate and vector parameters

`scalarParamsD p` (`FragmentF3.lean`), a premise of `equiv_F3`/`F3fr`/`F4`/`F4fr` and of the per-call
theorems, asks every parameter of a non-`main` definition to be an integer or a pointer.
`aggParamsD p` widens "an integer" to "no pointer leaf"; the premise lifts the whole-program theorems to
these parameters. Under `InF4 p` the parameter types it admits are `ptr` and the F2 register types
(integers, integer vectors, arrays and non-packed structs of those). It excludes only aggregates with a
pointer leaf.
-/

namespace Equiv.Corr

open Vellvm.Syntax.LLVMAst

set_option autoImplicit false

/-- **`aggParamsD p`**: every parameter of a definition of `p` other than `@main` is a pointer or has
no pointer leaf. `Corr.scalarParamsD` with "an integer" widened to "no pointer leaf"; under `InF4 p`
(`FragX.protoX 4`) the parameters it admits are `ptr` and the F2 register types (integers, integer
vectors, arrays and non-packed structs of those). Decidable, a check on the syntax. -/
def aggParamsD (p : Equiv.Fragment.Prog) : Bool :=
  (Equiv.Fragment.defs p).all fun d => Equiv.Fragment.isMain d.df_prototype.dc_name ||
    match d.df_prototype.dc_type with
    | TYPE_Function _ ps _ => ps.all fun t => Equiv.FragX.ptrTy t || !Equiv.FragX.hasPtr t
    | _ => true

/-- `aggParamsD` is weaker than `scalarParamsD`. -/
theorem aggParamsD_of_scalarParamsD {p : Equiv.Fragment.Prog} (h : scalarParamsD p = true) :
    aggParamsD p = true := by
  unfold scalarParamsD at h
  unfold aggParamsD
  rw [List.all_eq_true] at h ⊢
  intro d hd
  have h1 := h d hd
  revert h1
  cases Equiv.Fragment.isMain d.df_prototype.dc_name
  · cases d.df_prototype.dc_type <;> simp only [Bool.false_or, imp_self]
    simp only [List.all_eq_true, Bool.or_eq_true]
    intro hps t ht
    rcases hps t ht with hi | hp
    · right
      cases t <;> simp_all [Equiv.Fragment.intTy, Equiv.FragX.hasPtr]
    · left; exact hp
  · intro _; rfl

end Equiv.Corr
