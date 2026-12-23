import Equiv.Whole.GlueF6ArgsW

/-!
# Rule 6 for `GlueF6ArgsW.ArgsOKrP6`

`StepF6`'s alternative 4 reads the callee entry's argument check at `wild`
(`argsOk := GlueF6ArgsW.ArgsOKrP6 · · wild`).

* **Instance**: `argsOKrP6_true_noprov`: a call passing an `inttoptr` pointer (`noprov`, address 8)
  under empty attributes meets the check at `wild := true`, with no `StepF6 … true` alternative.
* **Default**: `argsOKrP6_false_eq`: at `false` the check is `GlueF3.ArgsOKrP` by `rfl`.
* **Mutations**: `not_argsOKrP6_false_noprov`: at `false` the same argument is rejected
  (`not_argsOKrP_noprov`), so `wild` is load-bearing; `not_argsOKrP6_true_noprov_attrs`: at `true`
  under non-empty entry attributes it is rejected, so the `forEntry = {}` conjunct is load-bearing.
-/

open LLVM2Lean.IR FVM

namespace Equiv.Whole.GlueF6ArgsWExamples
open Equiv.Whole.GlueF6ArgsW

set_option autoImplicit false

/-- The `inttoptr` argument: a pointer without provenance at address 8. -/
abbrev noprov8 : Val := .ptr (.noprov 8 none false none)

/-- **Instance**: the `noprov` argument under empty attributes passes at `wild := true`. -/
theorem argsOKrP6_true_noprov (m : Mem) : ArgsOKrP6 m [(noprov8, ({} : ParamAttrs))] true := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact Or.inr (Or.inr (Or.inr ⟨rfl, 8, none, false, none, rfl⟩))

/-- **Default**: at `false` the check is F6a's `ArgsOKrP`. -/
theorem argsOKrP6_false_eq (m : Mem) (ps : List (Val × ParamAttrs)) :
    ArgsOKrP6 m ps false = Equiv.Whole.GlueF3.ArgsOKrP m ps := rfl

/-- **Mutation** (`wild := false`): the same argument is rejected by F6a's check. -/
theorem not_argsOKrP6_false_noprov (m : Mem) :
    ¬ ArgsOKrP6 m [(noprov8, ({} : ParamAttrs))] false := by
  intro h
  rcases h _ (List.mem_singleton.2 rfl) with (h | ⟨-, p, hp, -⟩) | ⟨-, h⟩ | ⟨-, h⟩
  · simp [argOK] at h
  · cases hp
  · cases h
  · simp [Equiv.Sim.L.Val.ptrFreeTop] at h

/-- **Mutation** (`forEntry = {}`): at `true`, under entry attributes that are not empty, the
`noprov` argument is rejected. -/
theorem not_argsOKrP6_true_noprov_attrs (m : Mem) (a : ParamAttrs) (ha : a.forEntry ≠ {}) :
    ¬ ArgsOKrP6 m [(noprov8, a)] true := by
  intro h
  rcases h _ (List.mem_singleton.2 rfl) with (h | ⟨-, p, hp, -⟩) | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩
  · simp [argOK] at h
  · cases hp
  · exact ha he
  · exact ha he
  · exact ha he

end Equiv.Whole.GlueF6ArgsWExamples
