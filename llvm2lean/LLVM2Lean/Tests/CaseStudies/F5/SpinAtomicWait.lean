import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety

/-!
# `spin_atomic_wait` (family F5, probe of F8): does a spin on an atomic count as progress?

`main` creates `setter` (`data = 42; flag = 1` with release), spins on an acquire load of
`flag`, then reads `data` and joins. Card `bench/cases/f5/spin_atomic_wait.yaml`, target
`saw_no_mp_viol` (level `O0`), and the module conditions of `saw_safe` (level `O0nfl`).

**Where the question stops** (link-blocked). LangRef counts synchronization as progress
(`LangRef c46feed:8785-8789`, the pilot's `Mp.lean`), and LLVM2Lean counts atomic accesses as memory
operations, not events (docs: readings of LangRef, "Atomic spins are silent"), so a sequential run
of the spin would be a silent cycle. But a spawning module has no `mustprogress` judgement at all:
the sequential `MPViol` is over one thread's machine, and the threaded judgement
`Module.SafeThreads` (`IR/Concurrency/Safety.lean:215`) does not judge infinite runs. It asks
instead, as a conjunct, that nothing owes progress (`Module.noProgressDuties`; "the conjunct goes
with a progress judgement over fair infinite runs", `Safety.lean:26-33`). So:

* at `-O0` Clang marks `@setter` and `@main` `mustprogress` (the IR's function attributes): the
  progress conjunct is decided false and `SafeThreads` is refuted (`saw_not_safeThreads`), before
  any link of the chain; whether the atomic spin is progress is never asked;
* at `-O0nfl` (no forward-progress assumption) nothing owes progress (`saw0nfl_noProgressDuties`),
  so the spin owes nothing and the question does not arise either.

The missing link is a progress judgement over fair infinite runs of the pool (per-thread
`MPViol` with synchronization as progress); the interpreter's silent-cycle detector cannot stand
in for it (it compares whole pool configurations, which never repeat, card notes).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

ll_def CaseStudies.F5.SpinAtomicWait.saw0 "; ModuleID = 'll/spin_atomic_wait.O0raw.ll'
source_filename = \"src/spin_atomic_wait.cpp\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@flag = dso_local global i32 0, align 4
@data = dso_local global i32 0, align 4

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local ptr @setter(ptr noundef %0) #0 {
entry:
  store i32 42, ptr @data, align 4
  store atomic i32 1, ptr @flag release, align 4
  ret ptr null
}

; Function Attrs: mustprogress noinline norecurse nounwind uwtable
define dso_local noundef i32 @main() #1 {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef @setter, ptr noundef null)
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %0 = load atomic i32, ptr @flag acquire, align 4
  %tobool = icmp ne i32 %0, 0
  %lnot = xor i1 %tobool, true
  br i1 %lnot, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %while.cond
  %1 = load i32, ptr @data, align 4
  %2 = load i64, ptr %t, align 8
  %call1 = call i32 @pthread_join(i64 noundef %2, ptr noundef null)
  ret i32 %1
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

declare i32 @pthread_join(i64 noundef, ptr noundef) #2

attributes #0 = { mustprogress noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { mustprogress noinline norecurse nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { \"frame-pointer\"=\"all\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
!5 = distinct !{!5, !6}
!6 = !{!\"llvm.loop.mustprogress\"}
"

ll_def CaseStudies.F5.SpinAtomicWait.saw0nfl "; ModuleID = 'll/spin_atomic_wait.O0nflraw.ll'
source_filename = \"src/spin_atomic_wait.cpp\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@flag = dso_local global i32 0, align 4
@data = dso_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @setter(ptr noundef %0) #0 {
entry:
  store i32 42, ptr @data, align 4
  store atomic i32 1, ptr @flag release, align 4
  ret ptr null
}

; Function Attrs: noinline norecurse nounwind uwtable
define dso_local noundef i32 @main() #1 {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef @setter, ptr noundef null)
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %0 = load atomic i32, ptr @flag acquire, align 4
  %tobool = icmp ne i32 %0, 0
  %lnot = xor i1 %tobool, true
  br i1 %lnot, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  br label %while.cond

while.end:                                        ; preds = %while.cond
  %1 = load i32, ptr @data, align 4
  %2 = load i64, ptr %t, align 8
  %call1 = call i32 @pthread_join(i64 noundef %2, ptr noundef null)
  ret i32 %1
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

declare i32 @pthread_join(i64 noundef, ptr noundef) #2

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { noinline norecurse nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { \"frame-pointer\"=\"all\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
"

namespace CaseStudies.F5.SpinAtomicWait

#guard saw0.funcs[0]!.name == "setter"
#guard saw0.funcs[1]!.name == "main"
#guard saw0.spawns
#guard saw0.funcs[0]!.attrs.mustprogress
#guard saw0.funcs[1]!.attrs.mustprogress
#guard !saw0.noProgressDuties
#guard saw0nfl.funcs[1]!.name == "main"
#guard saw0nfl.spawns
#guard !saw0nfl.funcs[1]!.attrs.owesProgress

theorem saw0_progressDuties : saw0.noProgressDuties = false := by decide

/-- **`saw_no_mp_viol` at `-O0`, refuted as a safety facade**: for every model, race rule
and observation, `Module.SafeThreads` of `main` is false, by its progress conjunct alone. -/
theorem saw_not_safeThreads {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (cfg : SemCfg) {T : AATable} :
    ¬ saw0.SafeThreads T sm race obs cfg 1 [] := by
  rintro ⟨-, -, hpd, -⟩
  rw [saw0_progressDuties] at hpd
  exact Bool.false_ne_true hpd

/-- At `-O0nfl` no function, declaration or call site owes progress: the progress conjunct of
`SafeThreads` holds, and the spin owes nothing. -/
theorem saw0nfl_noProgressDuties : saw0nfl.noProgressDuties = true := by decide

end CaseStudies.F5.SpinAtomicWait
