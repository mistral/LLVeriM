import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety

/-!
# Pilot `mp` (family F8): message passing, release/acquire

```c
int payload; int flag; int seen;
void *writer(void *arg) { payload = 42; __atomic_store_n(&flag, 1, __ATOMIC_RELEASE); return 0; }
void *reader(void *arg) {
  while (__atomic_load_n(&flag, __ATOMIC_ACQUIRE) == 0) { }
  seen = payload; return 0;
}
int main(void) { /* create writer, reader; join both */ return seen; }   /* 42 */
```

`bench/cases/pilot/ll/mp.O1.ll` (clang 23.1.5, `-O1`), card `bench/cases/pilot/mp.yaml`.
Functions: 0 `@writer`, 1 `@reader`, 2 `@main`.

**Where the chain stops.** LLVM's safety judgement for threads, `Module.SafeThreads`
(`IR/Concurrency/Safety.lean:215`), has `Module.noProgressDuties` as a conjunct: no function,
declaration or call site may owe progress, since the judgement does not judge runs that never end.
This module owes progress twice: clang marks the reader's spin loop `llvm.loop.mustprogress` (C11, a
non-constant condition), so that loop owes progress (`Module.owesLoopProgress`), and `-O1` infers
`mustprogress willreturn` on `@writer`. So `SafeThreads` is false for this module
(`mp_not_safeThreads`), before any link of the chain of `LLVM2Lean/Tests/IR/Concurrency/EndToEnd.lean`
(`SeqProof`, `CjRealizes`, `CjDrfSc`, `CjSim`, `CjSimUnsupported`) is reached, although LangRef
gives the program no UB and no race: the reader's acquire loads are synchronization, which
`mustprogress` counts as progress (`LangRef c46feed:8785-8789`). The duty is decided, not assumed,
so it cannot be a named hypothesis of a safety theorem: a theorem with it would be vacuous.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

namespace CaseStudies.Pilot.Mp

ll_def mpMod "; ModuleID = 'src/mp.c'
source_filename = \"src/mp.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@payload = dso_local local_unnamed_addr global i32 0, align 4
@flag = dso_local local_unnamed_addr global i32 0, align 4
@seen = dso_local local_unnamed_addr global i32 0, align 4

; Function Attrs: mustprogress norecurse nounwind willreturn uwtable
define dso_local noalias noundef ptr @writer(ptr nofree readnone captures(none) %arg) #0 {
entry:
  store i32 42, ptr @payload, align 4, !tbaa !9
  store atomic i32 1, ptr @flag release, align 4
  ret ptr null
}

; Function Attrs: norecurse nounwind uwtable
define dso_local noalias noundef ptr @reader(ptr nofree readnone captures(none) %arg) #1 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.cond, %entry
  %0 = load atomic i32, ptr @flag acquire, align 4
  %cmp = icmp eq i32 %0, 0
  br i1 %cmp, label %while.cond, label %while.end, !llvm.loop !10

while.end:                                        ; preds = %while.cond
  %1 = load i32, ptr @payload, align 4, !tbaa !9
  store i32 %1, ptr @seen, align 4, !tbaa !9
  ret ptr null
}

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #2 {
entry:
  %w = alloca i64, align 8
  %r = alloca i64, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %w) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %r) #5
  %call = call i32 @pthread_create(ptr noundef nonnull %w, ptr noundef null, ptr noundef nonnull @writer, ptr noundef null) #5
  %call1 = call i32 @pthread_create(ptr noundef nonnull %r, ptr noundef null, ptr noundef nonnull @reader, ptr noundef null) #5
  %0 = load i64, ptr %w, align 8, !tbaa !13
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null) #5
  %1 = load i64, ptr %r, align 8, !tbaa !13
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null) #5
  %2 = load i32, ptr @seen, align 4, !tbaa !9
  call void @llvm.lifetime.end.p0(ptr nonnull %r) #5
  call void @llvm.lifetime.end.p0(ptr nonnull %w) #5
  ret i32 %2
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #3

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) local_unnamed_addr #4

declare i32 @pthread_join(i64 noundef, ptr noundef) local_unnamed_addr #4

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #3

attributes #0 = { mustprogress norecurse nounwind willreturn uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { norecurse nounwind uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { nounwind uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #3 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #4 = { \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #5 = { nounwind }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
!4 = !{!5, !6, i64 0}
!5 = !{!\"__libc_errno\", !6, i64 0}
!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!9 = !{!6, !6, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!\"llvm.loop.mustprogress\"}
!12 = !{!\"llvm.loop.unroll.disable\"}
!13 = !{!14, !14, i64 0}
!14 = !{!\"long\", !7, i64 0}
"

#guard mpMod.funcs[2]!.name == "main"
-- The module spawns, so the guessing heap's start is its default.
#guard mpMod.spawns
-- At `-O1` the thread functions' parameter is `nofree readnone captures(none)`: its `nofree` and
-- `captures` are judged across threads on the graph (`NoXViol`) and its `readnone` on the thread's
-- own step, each through the pointer's roots, which no thread's step drops while another thread
-- may use them (`HeapReg.unseenActs`), so the first conjunct of `SafeThreads` holds.
#guard mpMod.noForeignLimits
-- The progress duties: `@writer` (`mustprogress willreturn`, inferred at `-O1`) and `@reader`'s
-- spin loop (`llvm.loop.mustprogress` on its latch: the loop owes progress, not the function).
#guard mpMod.funcs[0]!.attrs.owesProgress
#guard !mpMod.funcs[1]!.attrs.owesProgress
#guard !(mpMod.mpHeaders 1).isEmpty
#guard !mpMod.funcs[2]!.attrs.owesProgress
#guard !mpMod.noProgressDuties

theorem mp_progressDuties : mpMod.noProgressDuties = false := by decide

/-- **LLVM's safety judgement for threads does not hold of `mp` at `-O1`** (a proved over-report):
for every model, race rule and observation, `Module.SafeThreads` of `main` is false, by its
progress conjunct alone, although LangRef gives the program no UB and no data race (card `mp`). -/
theorem mp_not_safeThreads {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (cfg : SemCfg) {T : AATable} :
    ¬ mpMod.SafeThreads T sm race obs cfg 2 [] := by
  rintro ⟨-, -, hpd, -⟩
  rw [mp_progressDuties] at hpd
  exact Bool.false_ne_true hpd

end CaseStudies.Pilot.Mp

/-! ## At `-O0`: the loop's metadata alone

`bench/cases/pilot/ll/mp.O0.ll` (`-O0 -disable-O0-optnone`, then `mem2reg`). No attribute is
inferred: the parameter limits hold, and the only
duty is `@reader`'s, from `llvm.loop.mustprogress` on its spin loop. -/

ll_def CaseStudies.Pilot.Mp.mpMod0 "; ModuleID = 'll/mp.O0raw.ll'
source_filename = \"src/mp.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@payload = dso_local global i32 0, align 4
@flag = dso_local global i32 0, align 4
@seen = dso_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @writer(ptr noundef %arg) #0 {
entry:
  store i32 42, ptr @payload, align 4
  store atomic i32 1, ptr @flag release, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @reader(ptr noundef %arg) #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %0 = load atomic i32, ptr @flag acquire, align 4
  %cmp = icmp eq i32 %0, 0
  br i1 %cmp, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %while.cond
  %1 = load i32, ptr @payload, align 4
  store i32 %1, ptr @seen, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %w = alloca i64, align 8
  %r = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %w, ptr noundef null, ptr noundef @writer, ptr noundef null)
  %call1 = call i32 @pthread_create(ptr noundef %r, ptr noundef null, ptr noundef @reader, ptr noundef null)
  %0 = load i64, ptr %w, align 8
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %r, align 8
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i32, ptr @seen, align 4
  ret i32 %2
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i64 noundef, ptr noundef) #1

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { \"frame-pointer\"=\"all\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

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

namespace CaseStudies.Pilot.Mp

#guard mpMod0.funcs[2]!.name == "main"
#guard mpMod0.spawns
#guard mpMod0.noForeignLimits
#guard !mpMod0.funcs[0]!.attrs.owesProgress
#guard !mpMod0.funcs[1]!.attrs.owesProgress
#guard mpMod0.owesLoopProgress
#guard !mpMod0.noProgressDuties

theorem mp0_progressDuties : mpMod0.noProgressDuties = false := by decide

/-- **At `-O0` too**, `SafeThreads` is false for `mp`, by the reader's spin loop alone. -/
theorem mp0_not_safeThreads {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (cfg : SemCfg) {T : AATable} :
    ¬ mpMod0.SafeThreads T sm race obs cfg 2 [] := by
  rintro ⟨-, -, hpd, -⟩
  rw [mp0_progressDuties] at hpd
  exact Bool.false_ne_true hpd

end CaseStudies.Pilot.Mp
