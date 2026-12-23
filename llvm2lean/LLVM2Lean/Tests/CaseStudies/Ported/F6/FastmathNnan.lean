import LLVM2Lean.Tests.CaseStudies.F6.FastmathNnan
import LLVM2Lean.Kit.Eval.Tactic

/-! # Ported F6 `fastmath_nnan`: `nnan_ub` and `nnan_ub_run` in one line each (`llvm_eval`)

From the state initialisation builds, `main(1, null)` at the zero oracle reaches `printf`'s
`noundef` check on a poison argument (`fmul nnan` on a NaN): `HasUB`, the facade fails, and the
reference run ends in that UB. The original spelled out the fuel, the oracle and the UB reason in
two `decide +kernel` applications; `llvm_eval` splits the conjunction and evaluates each part. -/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.Ported.F6.FastmathNnan

open CaseStudies.F6.FastmathNnan (nnanMod)
open LLVMKit.Eval (initState)

/-- `main(1, null)`: the runner's `argc`, and an `argv` `main` never reads. -/
abbrev mainCall : CallTarget := ⟨.fn 0, [.int 32 (.val 1#32), .ptr (.val Ptr.null)], [], {}⟩

/-- **The run ends in UB at `printf`'s `noundef` argument** (the reference run, zero oracle). -/
theorem nnan_ub_run :
    ∃ l s, runAt {} nnanMod 0 [.int 32 (.val 1#32), .ptr (.val Ptr.null)] =
      .ret l (.error (.ub "argument 1 violates noundef"), s) := by
  llvm_eval

/-- **`nnan_ub`** (UB presence): from the state initialisation builds, the run of `main(1, null)`
at the zero oracle has UB, so `main` is not safe there. -/
theorem nnan_ub {T : AATable} :
    haveI : Who := Who.main
    HasUB {} nnanMod Orc.zero .direct (.call mainCall [], initState nnanMod) ∧
      ¬ SafeCall nnanMod T mainCall (initState nnanMod) := by
  llvm_eval

section PortCheck
example : type_of% @CaseStudies.F6.FastmathNnan.nnan_ub_run = type_of% @nnan_ub_run := rfl
example : type_of% @CaseStudies.F6.FastmathNnan.nnan_ub = type_of% @nnan_ub := rfl
end PortCheck

end CaseStudies.Ported.F6.FastmathNnan
