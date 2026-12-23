import LLVM2Lean.Tests.CaseStudies.Kit.Threads.Threads

/-!
# `deadlock_ab_fixed` (family F7), target `dl_free`: the statement, and where it stops

`bench/cases/f7/ll/deadlock_ab_fixed.O0nfl.ll` (`-O0 -fno-finite-loops`), card
`bench/cases/f7/deadlock_ab_fixed.yaml`: `main` spawns `t1` and `t2`, which both lock `a` then
`b`, increment `x`, unlock `b` then `a`; `main` joins both and returns `x` (`2`). Functions: 0
`@main`, 1 `@t1`, 2 `@t2`. Mutant `deadlock_ab` (card of that name): `t2` locks `b` then `a`.

**No judgement of deadlock exists in the library**, and `Module.SafeThreads` cannot express one:
over the guessing heap every wake-up condition holds (`Bind/Guess.lean`, "Wake-up conditions
always hold"), so a thread blocked on a held lock retries its compare-exchange forever and a
deadlocked run is an infinite run, which the judgement (finite prefixes) does not judge; and a
deadlock is not UB (POSIX's lock-order inversion is a hang). So `SafeThreads` does not tell this
module from its mutant.

**The statement** (`DlFree`, `Module.DeadlockFreeSC` in `CaseStudies.Kit.Threads`): over the SC pool
(`tprog`, whose blocked threads wait on conditions read off the memory, the interpreter's
semantics), in every schedule and at every oracle, no reachable configuration has no thread that
can move with the main thread unfinished; in a spawning module the main thread's return is an
`exit` fault, so: no reachable configuration has an empty ready list. This is deadlock freedom over
SC interleavings; the program is data-race free (the accesses of `x` under both locks), so SC
interleavings are its executions [inferred: DRF-SC, not a theorem over this module].

**Where it stops** (blocked; the theorem is stated with `sorry` in a scratch file, not here):
1. A proof needs an invariant over every reachable configuration of `tprog {} dfMod`: the per-step
   triples of the parsed module's machine steps (EndToEnd's `SeqProof` link, for `tprog`).
2. The pool logic has no adequacy theorem for stuck configurations: `PSpec.adequacy_done` and
   `fault_err` speak of finished threads and faults, none says what the invariants give at a
   configuration whose ready list is empty (each blocked thread's assertion with its wait
   condition false), which a lock-order argument needs (a thread blocked on `b` holds `a`, so the
   holder of `b` is not blocked on `a`).
3. Exhausting the schedules does not replace it: the statement ranges over every oracle (for
   example `pthread_create`'s failure choice), and the kernel does not reduce `runN` of a threaded
   module past a child's first steps.

**Runs** (`#guard`): the SC pool exits `2` under 300 pseudo-random schedules; the mutant stops with
both workers blocked under schedule `rnd 3` (scratch check, `stop`), which `Module.DeadlockFreeSC`
rejects (`not_deadlockFreeSC_of_runN`, given that run's equation).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races CaseStudies.Kit.Threads

ll_def CaseStudies.F7.DeadlockAb.dfMod "; ModuleID = 'll/deadlock_ab_fixed.O0nflraw.ll'
source_filename = \"src/deadlock_ab_fixed.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@x = dso_local global i32 0, align 4
@a = internal global { [40 x i8] } zeroinitializer, align 8
@b = internal global { [40 x i8] } zeroinitializer, align 8

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %u = alloca i64, align 8
  %v = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %u, ptr noundef null, ptr noundef @t1, ptr noundef null)
  %call1 = call i32 @pthread_create(ptr noundef %v, ptr noundef null, ptr noundef @t2, ptr noundef null)
  %0 = load i64, ptr %u, align 8
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %v, align 8
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i32, ptr @x, align 4
  ret i32 %2
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define internal ptr @t1(ptr noundef %p) #0 {
entry:
  %call = call i32 @pthread_mutex_lock(ptr noundef @a)
  %call1 = call i32 @pthread_mutex_lock(ptr noundef @b)
  %0 = load i32, ptr @x, align 4
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @x, align 4
  %call2 = call i32 @pthread_mutex_unlock(ptr noundef @b)
  %call3 = call i32 @pthread_mutex_unlock(ptr noundef @a)
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @t2(ptr noundef %p) #0 {
entry:
  %call = call i32 @pthread_mutex_lock(ptr noundef @a)
  %call1 = call i32 @pthread_mutex_lock(ptr noundef @b)
  %0 = load i32, ptr @x, align 4
  %add = add nsw i32 %0, 1
  store i32 %add, ptr @x, align 4
  %call2 = call i32 @pthread_mutex_unlock(ptr noundef @b)
  %call3 = call i32 @pthread_mutex_unlock(ptr noundef @a)
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @pthread_mutex_lock(ptr noundef) #1

declare i32 @pthread_mutex_unlock(ptr noundef) #1

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { \"frame-pointer\"=\"all\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
"

namespace CaseStudies.F7.DeadlockAb

#guard dfMod.funcs[0]!.name == "main"
#guard dfMod.spawns
#guard dfMod.noForeignLimits
#guard dfMod.noProgressDuties

theorem df_noForeignLimits : dfMod.noForeignLimits = true := by decide
theorem df_noProgressDuties : dfMod.noProgressDuties = true := by decide

-- The runs: the SC pool exits 2 under every schedule tried, never a `stop`.
#guard (List.range 300).all fun s => scEnd dfMod 0 (rnd s) 400 == "exit 2 by 0"

/-- **`dl_free`** (blocked: see the module doc): no reachable configuration of the SC pool where
no thread can move with the main thread unfinished. -/
abbrev DlFree : Prop := DeadlockFreeSC {} dfMod 0 []

end CaseStudies.F7.DeadlockAb
