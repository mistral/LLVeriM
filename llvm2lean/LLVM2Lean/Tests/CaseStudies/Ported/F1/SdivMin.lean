import LLVM2Lean.Tests.CaseStudies.F1.SdivMin
import LLVM2Lean.Kit.Eval.Tactic

/-! # Ported F1 `sdiv_min`: `quot_ub_presence` in one line (`llvm_eval`)

The original proved `quot(INT_MIN, -1)` unsafe by `not_safeCallAt_of_ubWhy` with the fuel, the oracle
and the UB reason spelled out, plus a lemma for the start state; `llvm_eval` finds the adequacy lemma
from the goal and evaluates the run in the kernel. `main`'s run, which prints before the UB, is
evaluated too (`CaseStudies.Eval.Memory.sdiv_main_not_safe`). -/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.Ported.F1.SdivMin

open CaseStudies.F1.SdivMin (sdivMod)

/-- `quot`'s call with `a`, `b`. -/
abbrev quotCall (a b : BitVec 32) : CallTarget := ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], [], {}⟩

/-- **`quot_ub_presence` (by evaluation): no safety from every state with nothing active.**
`quot(INT_MIN, -1)` is not safe from every state with nothing active; the statement does not say
which state fails. -/
theorem quot_ub_presence {T : AATable} :
    ∃ a b : BitVec 32, ¬ ∀ s₀ : St, s₀.active = [] →
      haveI : Who := Who.main; SafeCall sdivMod T (quotCall a b) s₀ := by
  llvm_eval using BitVec.intMin 32, -1

section PortCheck
example : type_of% @CaseStudies.F1.SdivMin.quot_ub_presence = type_of% @quot_ub_presence := rfl
end PortCheck

end CaseStudies.Ported.F1.SdivMin
