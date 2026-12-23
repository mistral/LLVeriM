import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0017: `noalias` arguments (DIFFERENCES.md)

Program `differences/D-0017.ll`, with the target lines `ll_def` requires; the rest is
unchanged (comments dropped). Form: whole program, as D-0001.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, the run ends in
  UB: `@accum` accesses the same object through both `noalias` arguments and modifies it (c46feed:1505-1540). Through the fuelled driver and `Exec.runAt_of_done`, evaluated in the kernel
  (`decide +kernel`).
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0017` (`Equiv/Sim/Examples/D0017.lean`).
-/

namespace Equiv.Differences.D0017
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define dso_local void @accum(ptr noalias noundef %dst, ptr noalias noundef %src) #0 {
entry:
  %0 = load i32, ptr %src, align 4
  %1 = load i32, ptr %dst, align 4
  %add = add nsw i32 %1, %0
  store i32 %add, ptr %dst, align 4
  %2 = load i32, ptr %src, align 4
  %3 = load i32, ptr %dst, align 4
  %add1 = add nsw i32 %3, %2
  store i32 %add1, ptr %dst, align 4
  ret void
}

define dso_local i32 @main() #0 {
entry:
  %x = alloca i32, align 4
  store i32 3, ptr %x, align 4
  call void @accum(ptr noundef %x, ptr noundef %x)
  %0 = load i32, ptr %x, align 4
  ret i32 %0
}

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)\"}
"

-- The control (rule 6): `@accum` on two distinct objects.
ll_def progControl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define dso_local void @accum(ptr noalias noundef %dst, ptr noalias noundef %src) #0 {
entry:
  %0 = load i32, ptr %src, align 4
  %1 = load i32, ptr %dst, align 4
  %add = add nsw i32 %1, %0
  store i32 %add, ptr %dst, align 4
  %2 = load i32, ptr %src, align 4
  %3 = load i32, ptr %dst, align 4
  %add1 = add nsw i32 %3, %2
  store i32 %add1, ptr %dst, align 4
  ret void
}

define dso_local i32 @main() #0 {
entry:
  %x = alloca i32, align 4
  %y = alloca i32, align 4
  store i32 3, ptr %x, align 4
  store i32 3, ptr %y, align 4
  call void @accum(ptr noundef %x, ptr noundef %y)
  %0 = load i32, ptr %x, align 4
  ret i32 %0
}

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)\"}
"

/-- `@main` is function 1. -/
abbrev mainFn : FnId := 1

/-- The returned value of a finished run of the fuelled driver, if it returned. -/
def retOf : Exec.Halt Event MCfg MEnd × Unit → Option Val
  | (.done _ (.ok (.ret v), _), _) => some v
  | _ => none

/-- Whether a finished run of the fuelled driver ended in UB. -/
def isUB : Exec.Halt Event MCfg MEnd × Unit → Bool
  | (.done _ (.error (.ub _), _), _) => true
  | _ => false

theorem retOf_some {r : Exec.Halt Event MCfg MEnd × Unit} {v : Val} (h : retOf r = some v) :
    ∃ out s, r = (.done out (.ok (.ret v), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok rr =>
      cases rr with
      | ret w => simp only [retOf, Option.some.injEq] at h; subst h; exact ⟨out, s, rfl⟩
      | _ => simp [retOf] at h
    | error _ => simp [retOf] at h
  | _ => simp [retOf] at h

theorem isUB_true {r : Exec.Halt Event MCfg MEnd × Unit} (h : isUB r = true) :
    ∃ out why s, r = (.done out (.error (.ub why), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok _ => simp [isUB] at h
    | error o =>
      cases o with
      | ub why => exact ⟨out, why, s, rfl⟩
      | _ => simp [isUB] at h
  | _ => simp [isUB] at h

set_option maxRecDepth 100000

/-- The run of `prog`, evaluated in the kernel. -/
theorem prog_run : isUB (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = true := by decide +kernel

/-- **LLVM2Lean**: the program is UB at the entry point. -/
theorem D0017_llvm2lean :
    ∃ evs why s, runAt {} prog mainFn [] Orc.zero = .ret evs (.error (.ub why), s) := by
  obtain ⟨out, why, s, hr⟩ := isUB_true prog_run
  exact ⟨out.toList, why, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- The run of `progControl`, evaluated in the kernel: `3 + 3 + 3`. -/
theorem progControl_run : retOf (Exec.run {} progControl (Exec.callSetup progControl mainFn [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 9)) := by decide +kernel

/-- **LLVM2Lean**, the control: on two distinct objects the program returns `i32 9`: the UB comes
from passing the same object as both `noalias` arguments. -/
theorem D0017_llvm2lean_control :
    ∃ evs s, runAt {} progControl mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 9))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progControl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progControl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0017
