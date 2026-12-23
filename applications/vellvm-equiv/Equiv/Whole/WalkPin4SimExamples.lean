import Equiv.Whole.WalkPin4Sim
import Equiv.Whole.LibOkExactReachExamples

/-!
# Rule 6 for the pinned stretch

On `uninit_alloca_putchar.ll` (`alloca`, `load`, `call @putchar`, `ret`), at the reached cursors of
`LibOkExactReachExamples.Putchar` (oracle `o0`, kernel runs):

* **Instance** `run_alloca_load`: main's stretch `[alloca, load]` from the entry frame's `env` and
  state runs to the `load` cursor's (`reach3`), as `InstsRunL` (`.alloca` then `single_inst`).
  `curL_alloca_load` checks it against the cursor: the post-environment is the reached frame's
  own `fr3.env`.
* **Mutation** `not_run_load_other`: the `load`'s stretch does not run to any other pushed value
  (`InstsRunL` pins `ρ'`, which `CodeOk4A`'s block-step conjunct alone does not).
-/

namespace Equiv.Whole.WalkPin4SimExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.WalkPin4
open Equiv.Whole.LibOkExactReachExamples (o0 eq_of_okv)
open Equiv.Whole.LibOkExactReachExamples.Putchar

/-- **Instance**: the `alloca` then the `load` of `main`'s entry block, at the reached states. -/
theorem run_alloca_load :
    InstsRunL uM fn0 fr1.blk o0 fr1.env s1
      [.alloca (.int 32) 32 (.const (.int 32 1#32)) 4 false, iL] fr3.env s3 :=
  .alloca (eq_of_okv ia_eq)
    (InstsRunL.single_inst (by intro c h; cases h) (by intros _ _ _ _ _ h; cases h) (eq_of_okv il_eq))

/-- The instance's post-environment is the reached `load` cursor's own (`reach3`). -/
theorem curL_alloca_load : fr3.env = (fr1.env.push v2).push v3 := rfl

theorem nil_inv {m : Module} {fn : Func} {lb : Label} {o : Orc} {ρ ρ' : Env} {s s' : St}
    (h : InstsRunL m fn lb o ρ s [] ρ' s') : ρ' = ρ ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

/-- **Mutation**: the `load`'s one-instruction stretch reaches only the value its run gives. -/
theorem not_run_load_other {w : Val} (hw : w ≠ v3) :
    ¬ InstsRunL uM fn0 fr2.blk o0 fr2.env s2 [iL] (fr2.env.push w) s3 := by
  intro h
  cases h with
  | inst _ _ hrun hr =>
    obtain ⟨heq, -⟩ := nil_inv hr
    rw [eq_of_okv il_eq] at hrun
    simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hrun
    rw [← hrun.2.1] at heq
    have := congrArg Array.back? heq
    simp only [Array.back?_push, Option.some.injEq] at this
    exact hw this

end Equiv.Whole.WalkPin4SimExamples
