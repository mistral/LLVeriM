import LLVM2Lean.Tests.CaseStudies.F1.AbsInt
import LLVM2Lean.Kit.Eval.Tactic

/-! # Ported F1 `abs_int`: `abs_ub_presence` in one line (`llvm_eval`)

`show_abs(INT_MIN)` reaches `printf`'s `noundef` check on a poison argument before any read of
memory, so `llvm_eval` evaluates the run in the kernel; the original stated the fuel, the oracle,
the UB reason and a start-state lemma. -/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.Ported.F1.AbsInt

open CaseStudies.F1.AbsInt (absMod)

/-- `show_abs`'s call with `x`. -/
abbrev showAbs (x : BitVec 32) : CallTarget := ⟨.fn 0, [.int 32 (.val x)], [], {}⟩

/-- **`abs_ub_presence`: no safety from every state with nothing active.** `show_abs(INT_MIN)` is
not safe from every state with nothing active; the statement does not say which state fails. -/
theorem abs_ub_presence {T : AATable} :
    ∃ x : BitVec 32, ¬ ∀ s₀ : St, s₀.active = [] →
      haveI : Who := Who.main; SafeCall absMod T (showAbs x) s₀ := by
  llvm_eval using BitVec.intMin 32

section PortCheck
example : type_of% @CaseStudies.F1.AbsInt.abs_ub_presence = type_of% @abs_ub_presence := rfl
end PortCheck

end CaseStudies.Ported.F1.AbsInt
