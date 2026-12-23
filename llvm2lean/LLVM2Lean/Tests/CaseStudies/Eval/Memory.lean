import LLVM2Lean.Tests.CaseStudies.F1.AbsInt
import LLVM2Lean.Tests.CaseStudies.F1.SdivMin
import LLVM2Lean.Tests.CaseStudies.F2.Matmul2d
import LLVM2Lean.Kit.Eval.Tactic

/-!
# Case-study runs that read memory, proved by evaluation (`llvm_eval`)

`Mem.contents` is a tree map, so kernel reduction evaluates a load, a C string read and the
progress detector's comparison of two memories. Each claim is about one run of a case study's
`main` from the state initialisation builds, at the zero oracle, and takes one line.

* `matmul_2d` (`LLVM2Lean/Tests/CaseStudies/F2/Matmul2d.lean`): `main` returns 128. `matmul` loads the constant
  globals `a` and `b` and stores `c = a b` into `main`'s stack array; `main` loads `c` back
  (`4 + 2 · 5 + 3 · 10 + 4 · 11 = 88`) and adds `10 · at(a, 0, 3)`, a load of `a[1][0] = 4`.
* `sdiv_min` (`LLVM2Lean/Tests/CaseStudies/F1/SdivMin.lean`): `main`'s run ends in the `sdiv`'s UB, so `main` is
  not safe. `printf` reads its format string and prints `quot(7, -2)`; then `quot(INT_MIN, -1)` is
  UB. The UB reason is the `sdiv`'s, which the run reaches only after the first `printf` returned.
* `abs_int` (`LLVM2Lean/Tests/CaseStudies/F1/AbsInt.lean`): `main`'s run ends in UB at a `printf`'s `noundef`
  argument. The reason does not tell the two calls apart; of their arguments, only the second's,
  `llvm.abs(INT_MIN, true)`, is poison (the first is `abs(-5) = 5`).
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVMKit.Eval

namespace CaseStudies.Eval.Memory

open CaseStudies.F1.SdivMin (sdivMod sdivWhy)
open CaseStudies.F1.AbsInt (absMod)
open CaseStudies.F2.Matmul2d (matMod)

/-- **`matmul_2d`'s `main` returns 128**, through its stores and loads. -/
theorem matmul_main_returns : ∃ t s', (haveI : Who := Who.main; SemM.machineStep (sem {} matMod)
    Orc.zero).Halts (.call ⟨.fn 2, [], [], {}⟩ [], initState matMod) t
      (.ok (.ret (.int 32 (.val 128))), s') := by
  llvm_eval

/-- **`sdiv_min`'s `main` ends in the `sdiv`'s UB** (the reference run `runAt`, at the zero oracle):
it prints `quot(7, -2)`, then reaches `quot(INT_MIN, -1)`. -/
theorem sdiv_main_ub_run :
    ∃ l s, runAt {} sdivMod 1 [] = .ret l (.error (.ub sdivWhy), s) := by
  llvm_eval

/-- **`sdiv_min`'s `main` is not safe** from the state initialisation builds. -/
theorem sdiv_main_not_safe {T : AATable} :
    haveI : Who := Who.main; ¬ SafeCall sdivMod T ⟨.fn 1, [], [], {}⟩ (initState sdivMod) := by
  llvm_eval

/-- **`abs_int`'s `main` ends in UB at a `printf`'s `noundef` argument** (the reference run `runAt`,
at the zero oracle): `show_abs(INT_MIN)` passes `llvm.abs`'s poison to `printf`. The reason is the
same for both calls, so the statement does not say which one. -/
theorem abs_main_ub_run :
    ∃ l s, runAt {} absMod 1 [] = .ret l (.error (.ub "argument 1 violates noundef"), s) := by
  llvm_eval

end CaseStudies.Eval.Memory
