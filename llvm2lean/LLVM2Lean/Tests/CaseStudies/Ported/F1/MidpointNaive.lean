import LLVM2Lean.Tests.CaseStudies.F1.MidpointNaive
import LLVM2Lean.Kit.Eval.Tactic

/-! # Ported F1 `midpoint_naive`: three theorems by evaluation, one line each (`llvm_eval`)

`mid_naive_ub_presence` (the headline: `main` is not safe from every state with nothing active;
`main` calls `mid` three times, then passes poison to `printf`'s `noundef` argument before `printf`
reads memory), `mid_naive_poison` (`mid(INT_MAX, INT_MAX - 2)` returns poison) and
`mid_naive_ub_run` (the reference run `runAt` ends in that UB). -/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.Ported.F1.MidpointNaive

open CaseStudies.F1.MidpointNaive (naiveMod)
open LLVMKit.Eval (initState)

/-- `mid`'s call with `a`, `b`. -/
abbrev midCall (a b : BitVec 32) : CallTarget := ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], [], {}⟩

/-- A poison `i32` result. -/
def retPoison : MEnd → Bool
  | (.ok (.ret (.int 32 .poison)), _) => true
  | _ => false

/-- `main`'s call. -/
abbrev mainCall : CallTarget := ⟨.fn 1, [], [], {}⟩

/-- **`mid` returns poison** for `(INT_MAX, INT_MAX - 2)` from the state initialisation builds. -/
theorem mid_naive_poison :
    ∃ t y, retPoison y = true ∧ (haveI : Who := Who.main; SemM.machineStep (sem {} naiveMod) Orc.zero).Halts
      (.call (midCall (BitVec.intMax 32) (BitVec.intMax 32 - 2)) [], initState naiveMod) t y := by
  llvm_eval

/-- **The program's run ends in UB** at `printf`'s `noundef` argument (the reference run). -/
theorem mid_naive_ub_run :
    ∃ l s, runAt {} naiveMod 1 [] = .ret l (.error (.ub "argument 1 violates noundef"), s) := by
  llvm_eval

/-- **`mid_naive_ub_presence`: the safety facade is refuted.** Not every state with nothing active
makes `main` safe. -/
theorem mid_naive_ub_presence {T : AATable} :
    ¬ ∀ s₀ : St, s₀.active = [] → haveI : Who := Who.main; SafeCall naiveMod T mainCall s₀ := by
  llvm_eval

section PortCheck
example : type_of% @CaseStudies.F1.MidpointNaive.mid_naive_poison = type_of% @mid_naive_poison := rfl
example : type_of% @CaseStudies.F1.MidpointNaive.mid_naive_ub_run = type_of% @mid_naive_ub_run := rfl
example : type_of% @CaseStudies.F1.MidpointNaive.mid_naive_ub_presence =
    type_of% @mid_naive_ub_presence := rfl
end PortCheck

end CaseStudies.Ported.F1.MidpointNaive
