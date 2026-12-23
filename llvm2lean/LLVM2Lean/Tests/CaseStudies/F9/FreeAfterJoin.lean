import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.Tests.CaseStudies.Kit.Refute.Refute

/-!
# F9 `free_after_join`: the reader joined before the block is freed (`faj_ubfree`)

```c
int seen;
static void *rd(void *a) { int *q = a; seen = *q; return 0; }
int main(void) {
  pthread_t t;
  int *q = malloc(sizeof *q);
  if (!q) return 1;
  *q = 42;
  pthread_create(&t, 0, rd, q);
  pthread_join(t, 0);
  free(q);
  printf("%d\n", seen);
  return 0;
}
```

The module below is this C program's. The card's file, `bench/cases/f9/ll/free_after_join.O0.ll`
(clang 23.1.5, `-O0 -disable-O0-optnone`, then `mem2reg`), differs: its `main` creates the thread
through `create_thread`, which aborts when `pthread_create` fails, so the UB of a failing create
below (`faj_not_safeThreads`, `faj_threadsUB`) is this module's, not that file's. Card
`bench/cases/f9/free_after_join.yaml`. Functions: 0 `@main`, 1 `@rd`. Both module conditions of
`Module.SafeThreads` hold (`#guard`s below).

**UB under every reading** (`faj_threadsUB`, so refuted, `faj_not_safeThreads`), as
`write_only_race` (`LLVM2Lean/Tests/CaseStudies/F9/WriteOnlyRace.lean`):
`malloc` may fail (the program tests it: exit `1`, an allowed end), and so may `pthread_create`
(`IR/Concurrency/ThreadLib.lean`, `threadCall`), which the program does not test: `%0 = load i64,
ptr %t` reads the unspecified value the failing call left there (POSIX: "undefined"; the
oracle's, `0` on this run) and `pthread_join` of it is UB. Hypotheses: the
run's evaluation (`fajFailB = true`, checked by `#guard`) and the acceptance of its one-thread log
by LLVM's whole-run judgement (`FajFailAccepted`, `llvmWhole`). The faulting move, `pthread_join`'s
step, logs nothing (`fajFailStepB`, the run's first 18 steps and the faulting step evaluated apart),
so every reading of what a faulting move keeps judges it alike: the UB is the exact verdict
(`Module.ThreadsUB`), not a report of one reading only. Under POSIX the failure is allowed, so the
UB is real; the card's `ub-free` assumes both calls succeed. With the zero oracle the run
reaches `printf`, `unsupported` over the guessing heap. The property the card targets, the free
ordered after the reader by the join (mutant `free_race`: use after free on 2 of 17 schedules), is
reached by neither run.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

namespace CaseStudies.F9.FreeAfterJoin

ll_def fajMod "; ModuleID = 'll/free_after_join.O0raw.ll'
source_filename = \"src/free_after_join.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [4 x i8] c\"%d\\0A\\00\", align 1
@seen = dso_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %t = alloca i64, align 8
  %call = call ptr @malloc(i64 noundef 4) #3
  %tobool = icmp ne ptr %call, null
  br i1 %tobool, label %if.end, label %if.then

if.then:                                          ; preds = %entry
  br label %return

if.end:                                           ; preds = %entry
  store i32 42, ptr %call, align 4
  %call1 = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef @rd, ptr noundef %call)
  %0 = load i64, ptr %t, align 8
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  call void @free(ptr noundef %call)
  %1 = load i32, ptr @seen, align 4
  %call3 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %1)
  br label %return

return:                                           ; preds = %if.end, %if.then
  %retval.0 = phi i32 [ 0, %if.end ], [ 1, %if.then ]
  ret i32 %retval.0
}

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

; Function Attrs: noinline nounwind uwtable
define internal ptr @rd(ptr noundef %a) #0 {
entry:
  %0 = load i32, ptr %a, align 4
  store i32 %0, ptr @seen, align 4
  ret ptr null
}

declare i32 @pthread_join(i64 noundef, ptr noundef) #2

declare void @free(ptr noundef) #2

declare i32 @printf(ptr noundef, ...) #2

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { allocsize(0) \"frame-pointer\"=\"all\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { \"frame-pointer\"=\"all\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #3 = { allocsize(0) }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
"

#guard fajMod.funcs[0]!.name == "main"
#guard fajMod.funcs[1]!.name == "rd"
#guard fajMod.spawns
#guard fajMod.noForeignLimits
#guard fajMod.noProgressDuties

/-! ## `pthread_create` fails: the ub-free judgement is refuted -/

/-- **The oracle**: `main`'s internal choice at position `39`, a `pthread_create`'s, is `1`: the call
fails with `EAGAIN` (`threadCall`), `*t` holds an unspecified value (the oracle's `0`); every other choice answers `0`. (Position
`38` before a store read its block's liveness bytes.) -/
def poFail : POrc :=
  POrc.ofList (fun t => if t = .root then (List.replicate 39 0 ++ [1], []) else ([], [])) []

/-! The compiler specialises the thread step at `GMem pickSCO` once, and charges it to the first
definition that runs there, against that definition's heartbeats. The definitions below take
it a part each (they only stage the compilation), so that each definition here stays well
within the limit. -/

/-- The machine step at `GMem pickSCO`, as the main thread (compilation staged). -/
def scMachMain (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG (GMem pickSCO) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `GMem pickSCO` (compilation staged). -/
def scSeqStep (cfg : SemCfg) (m : Module) (c : TCtlG (GMem pickSCO)) :
    MG (GMem pickSCO) (TCtlG (GMem pickSCO) ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `GMem pickSCO` (compilation staged). -/
def scMachThread (cfg : SemCfg) (m : Module) (t : Tid)
    (s : MState CallTarget CallFrame Ret) :
    MG (GMem pickSCO) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- **The run**: 40 pool steps from the judgement's start, over the guessing heap with the SC
choices, drawn by the redrawable `pickSCO` (`pickSCO_redraw`; the judgement ranges over redrawable
picks, `Pick.Redraw`), which runs as `pickSC` where the oracle answers `0`. -/
def fajFailRun :=
  runN (tprogG (H := GMem pickSCO) {} fajMod) poFail 40
    (0, gThreadsInit pickSCO (entrySetup fajMod 0 []) fajMod.spawns)

/-- The run ends at `main`'s fault, UB at `pthread_join` of `0`, the unspecified value the failing call left at `*t`. -/
def fajFailB : Bool :=
  match fajFailRun with
  | .ret _ (.inr (.error (i, .err (.ub w)), _)) => i == .root && w == "pthread_join: 0 is no thread's id"
  | _ => false

-- Its log: 51 events, all of the main thread (39 before a store read its block's liveness bytes).
-- At `malloc`'s internal choice instead, `1` makes `malloc` fail and `main` exit `1`.
#guard match fajFailRun with
  | .ret l (.inr (.error (_, .err (.ub _)), _)) => l.length == 51 && l.all (·.1 == .root)
  | _ => false
-- The run's evaluation (compiled; the kernel does not reduce the guessing heap's reads).
#guard fajFailB

/-- **LLVM's whole-run judgement accepts the failing run's log** (named hypothesis, `llvmWhole`): a
log of the main thread alone. The model's part is true of SC, RC11 and coherence-only [inferred];
no decision procedure for a binding's model on a concrete log is in the library. The graph's
judgements of address reuse and `nofree` accept every log the guessing heap writes today, which
holds no allocation marker, no write of an end byte and no `nofree` fence (`Bind/Judge.lean`). -/
def FajFailAccepted {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : Event → Option O) : Prop :=
  ∀ l o, fajFailRun = .ret l o → llvmWhole sm race obs (.fin l)

/-- **`free_after_join` is not safe for LLVM's judgement** (refuted): the run where
`pthread_create` fails reaches UB at `pthread_join` (`h`, the run's evaluation, which `#guard
fajFailB` checks), for every model whose judgement accepts its one-thread log (`hacc`). -/
theorem faj_not_safeThreads {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (h : fajFailB = true)
    (hacc : FajFailAccepted sm race obs) {T : AATable} :
    ¬ fajMod.SafeThreads T sm race obs {} 0 [] := by
  unfold fajFailB at h
  split at h
  · next l i w k' hrun =>
    exact Kit.Refute.not_safeThreads_of_runN pickSCO pickSCO_redraw poFail hrun rfl (hacc _ _ hrun)
  · cases h

/-! ## The UB is the exact verdict: every reading reports it -/

/-- **The faulting step, apart**: the run's first 18 pool steps, then `main`'s step, UB at
`pthread_join` of `0`, which logs no event, so no reading of what a faulting move keeps drops any of
it. -/
def fajFailStepB : Bool :=
  match runN (tprogG (H := GMem pickSCO) {} fajMod) poFail 18
      (0, gThreadsInit pickSCO (entrySetup fajMod 0 []) fajMod.spawns) with
  | .ret _ (.inl y) =>
    match poolStep (tprogG (H := GMem pickSCO) {} fajMod) poFail y with
    | .ret l₂ (.inr (.error (i, .err (.ub w)), _)) =>
      i == .root && w == "pthread_join: 0 is no thread's id" && l₂.isEmpty
    | _ => false
  | _ => false

-- The split's evaluation (compiled).
#guard fajFailStepB

/-- **`free_after_join` has UB under every reading** (`Module.ThreadsUB`): the run where
`pthread_create` fails reaches UB at `pthread_join`, whose step logs nothing (`h`, the split's
evaluation, which `#guard fajFailStepB` checks), for every model whose judgement accepts the run's
one-thread log (`hacc`, on the 40-step run, which ends with the same events). -/
theorem faj_threadsUB {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (h : fajFailStepB = true)
    (hacc : FajFailAccepted sm race obs) :
    fajMod.ThreadsUB sm race obs {} 0 [] := by
  unfold fajFailStepB at h
  split at h
  · next l₁ y hrun =>
    split at h
    · next l₂ i w k' hs =>
      have hl₂ : l₂ = [] := by simp at h; exact h.2
      subst hl₂
      obtain ⟨j, k⟩ := y
      have h40 : fajFailRun = .ret (l₁ ++ []) (.inr (.error (i, .err (.ub w)), k')) :=
        Kit.Refute.runN_add_of_inr (Kit.Refute.runN_succ_of_step hrun hs) 21
      exact Kit.Refute.threadsUB_of_runN_step pickSCO pickSCO_redraw poFail hrun hs rfl rfl (hacc _ _ h40)
    · cases h
  · cases h

end CaseStudies.F9.FreeAfterJoin
