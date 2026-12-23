import LLVM2Lean.Tests.CaseStudies.Kit.Threads.Threads

/-!
# `dangling_retval` (family F7), target `dr_ub`: UB presence, stated two ways, run-blocked

`bench/cases/f7/ll/dangling_retval.O0nfl.ll` (`-O0 -fno-finite-loops`), card
`bench/cases/f7/dangling_retval.yaml`: the worker returns a pointer to its own `alloca`; `main`
joins it and loads through the pointer (UB: the object's lifetime ended with the worker's frame,
`LangRef c46feed:12320-12326`), then prints the value. Functions: 0 `@main`, 1 `@worker`. Both
module conditions hold (the card omits `module_conditions`; decided below).

**The statements.**
* Over the SC pool (`DrUBSC`, `Module.ReachesUBSC`): some schedule reaches a fault of kind `ub`.
  The run at the zero oracles faults at `printf`'s `noundef` argument: `main`'s load through the
  dangling pointer reads poison, the worker's frame being dead, not freed (`#guard`); with that
  run's equation (`DrRun`, named) it is proved (`dr_ub_sc`, through `runN_sound`).
* Under LLVM's judgement (`DrReports`, `CaseStudies.Kit.Threads.ReportsUB`): at some redrawable
  choice function (`Pick.Redraw`, the ones the judgement ranges over) the judgement reports UB,
  which refutes `Module.SafeThreads` (`dr_not_safe`). Stated as a report, not as `¬ SafeThreads`:
  the latter also follows from `printf`'s `unsupported` end, so it would hold of the mutant
  `create_join_arg` too. Over the guessing heap at `pickSC` the worker's frame
  pop leaves its `alloca` dead, not freed (the end of a frame frees nothing): `main`'s load reads
  the block's liveness bytes and finds its lifetime byte written dead by the pop (`main` reads
  the pop off the log, not off shared records). That load reads poison unless an alive
  block has taken the dead block's addresses (`Mem.reused`), which a step of the guessing heap
  cannot see, so the run is `unsupported` there after 67 memory events (`deadReadMsg`, `#guard`),
  at every choice function: `DrReports` does not hold until the graph decides that reuse.
* `DrRun` is the one missing piece of `dr_ub_sc`: the kernel does not reduce `runN` of this module
  past 9 pool steps (the worker's first steps; the fault comes well after them), so `decide`
  cannot prove the run's equation that `#guard` evaluates. `DrReports` needs that and the log's acceptance by
  LLVM's whole-run judgement (`llvmWhole`: `WCons`, decided only in `Tests`, and the graph's
  judgements of address reuse and `nofree`).

**Mutant** `create_join_arg` (the worker returns `malloc`'d memory): its SC pool run exits `63`,
so the `#guard` and `DrRun` fail on it (scratch check).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races CaseStudies.Kit.Threads

ll_def CaseStudies.F7.DanglingRetval.drMod "; ModuleID = 'll/dangling_retval.O0nflraw.ll'
source_filename = \"src/dangling_retval.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [4 x i8] c\"%d\\0A\\00\", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %t = alloca i64, align 8
  %r = alloca ptr, align 8
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef @worker, ptr noundef inttoptr (i64 21 to ptr))
  %0 = load i64, ptr %t, align 8
  %call1 = call i32 @pthread_join(i64 noundef %0, ptr noundef %r)
  %1 = load ptr, ptr %r, align 8
  %2 = load i32, ptr %1, align 4
  %call2 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %2)
  ret i32 %2
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define internal ptr @worker(ptr noundef %p) #0 {
entry:
  %local = alloca i32, align 4
  %0 = ptrtoint ptr %p to i64
  %conv = trunc i64 %0 to i32
  %mul = mul nsw i32 %conv, 2
  store i32 %mul, ptr %local, align 4
  ret ptr %local
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

declare i32 @printf(ptr noundef, ...) #1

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

namespace CaseStudies.F7.DanglingRetval

#guard drMod.funcs[0]!.name == "main"
#guard drMod.spawns
#guard drMod.noForeignLimits
#guard drMod.noProgressDuties

-- The runs: UB at `printf`'s `noundef` argument over the SC pool under every schedule tried: the
-- load through the dangling pointer reads poison (the worker's frame is dead, not freed, and no
-- alive block took its addresses). Over the guessing heap at `pickSC` that load is `unsupported`.
#guard scEnd drMod 0 (fun _ => 0) 400 == "ub in 0: argument 1 violates noundef"
#guard (List.range 40).all fun s => scEnd drMod 0 (rnd s) 400 == "ub in 0: argument 1 violates noundef"
#guard gEnd pickSC drMod 0 (fun _ => 0) 400 == s!"unsupported in 0: {deadReadMsg}, 67 memory events"

/-- **`dr_ub` over the SC pool**: a schedule reaches UB. -/
abbrev DrUBSC : Prop := ReachesUBSC {} drMod 0 []

/-- **The run** (named hypothesis; `#guard` above): at the zero oracles and schedule `0`, the SC
pool's run ends with a fault of kind `ub`. Closed by a kernel-reducible run of the pool. -/
def DrRun : Prop :=
  ∃ n l i e k', runN (tprog {} drMod) ⟨fun _ => Orc.zero, fun _ => 0⟩ n (0, scStart drMod 0 []) =
      .ret l (.inr (.error (i, e), k')) ∧
      e.kind (tprog {} drMod).kind (tprog {} drMod).poolKinds = .ub

/-- **`dr_ub` over the SC pool, from the run.** -/
theorem dr_ub_sc (h : DrRun) : DrUBSC :=
  let ⟨_, _, _, _, _, hr, hk⟩ := h
  reachesUBSC_of_runN hr hk

/-- **`dr_ub` under LLVM's judgement**: a report of UB at some redrawable choice function
(`Pick.Redraw`). -/
abbrev DrReports {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : Event → Option O) : Prop :=
  ReportsUB drMod sm race obs 0 []

theorem dr_not_safe {O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : Event → Option O} (h : DrReports sm race obs) {T : AATable} :
    ¬ drMod.SafeThreads T sm race obs {} 0 [] :=
  not_safeThreads_of_reportsUB h

end CaseStudies.F7.DanglingRetval
