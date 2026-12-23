import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety

/-!
# F9 `race_after_join`: ordered by the create and the join, no race (`raj_racefree`)

```c
int x;
static void *t(void *p) { x = x + 40; return 0; }
int main(void) {
  pthread_t th;
  x = 2;
  pthread_create(&th, 0, t, 0);
  pthread_join(th, 0);
  int v = x;
  printf("%d\n", v);
  return 0;
}
```

`bench/cases/f9/ll/race_after_join.O0.ll` (clang 23.1.5, `-O0 -disable-O0-optnone`,
then `mem2reg`; the `O0nfl` file is the same but its `ModuleID`), card `bench/cases/f9/race_after_join.yaml`.
Functions: 0 `@main`, 1 `@t`. Both module conditions of `Module.SafeThreads` hold
(`#guard`s below).

**The claim**: every run of the guessing heap that LLVM's judgement judges, consistent as a whole,
has no race of either kind under RC11's happens-before over `rs20` (`raj_racefree`, `ConsRF` with
`RaceFreeA`). `main`'s write of `@x` happens before the child's accesses by the spawn, and the child's
before `main`'s read by the join (`LangRef c46feed:4110-4117`; POSIX, C17 7.26.2.1 [recalled]).

**Where the chain stops** (the race step of `LLVM2Lean/Tests/IR/Concurrency/EndToEnd.lean`, `cj_consRF`): two
named links, at every choice function:
* `RaceAfterJoinScFree`: the SC executions of the judged logs' label functions are race-free. `SeqProof`
  gives it with `CjRealizes` (`PSpec.scRaceFreeA_modes`); neither exists for an LLVM program, so it
  is the link itself;
* `RaceAfterJoinDrfSc` (= `CjDrfSc`): DRF-SC over the judged logs; no theorem states it in this plain form.
The theorem is `Binding.consRF_of_drfSc`; all its content is in the two links.

**The mutant** `race_before_join`: `main` reads `@x` before the join, unordered with the child's write. So `RaceAfterJoinScFree` is false for it [inferred]; the theorem,
whose links are hypotheses, holds of it by the same term, as `spinlock_tas_consRF`
(`F8/Spinlock.lean`) does.

**Its ub-free form is refuted**, as `write_only_race`'s (`LLVM2Lean/Tests/CaseStudies/F9/WriteOnlyRace.lean`,
`wor_not_safeThreads`): `pthread_create` may fail and the program joins the unspecified id it left
(`rajFailB`, below).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

namespace CaseStudies.F9.RaceAfterJoin

ll_def rajMod "; ModuleID = 'll/race_after_join.O0raw.ll'
source_filename = \"src/race_after_join.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@x = dso_local global i32 0, align 4
@.str = private unnamed_addr constant [4 x i8] c\"%d\\0A\\00\", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %th = alloca i64, align 8
  store i32 2, ptr @x, align 4
  %call = call i32 @pthread_create(ptr noundef %th, ptr noundef null, ptr noundef @t, ptr noundef null)
  %0 = load i64, ptr %th, align 8
  %call1 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i32, ptr @x, align 4
  %call2 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %1)
  ret i32 0
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define internal ptr @t(ptr noundef %p) #0 {
entry:
  %0 = load i32, ptr @x, align 4
  %add = add nsw i32 %0, 40
  store i32 %add, ptr @x, align 4
  ret ptr null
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

#guard rajMod.funcs[0]!.name == "main"
#guard rajMod.funcs[1]!.name == "t"
#guard rajMod.spawns
#guard rajMod.noForeignLimits
#guard rajMod.noProgressDuties

theorem raj_noForeignLimits : rajMod.noForeignLimits = true := by decide

theorem raj_noProgressDuties : rajMod.noProgressDuties = true := by decide

section Chain

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O) (src : Sourceless)

/-- The logs the judgement judges at `pick` (`Module.threadLogs`). -/
abbrev rajLogs (pick : Pick) := rajMod.threadLogs sm race obs {} 0 [] pick

/-- **The race freedom of the SC executions of the judged logs** (named hypothesis; what
`SeqProof` and `CjRealizes` give by `PSpec.scRaceFreeA_modes`). -/
def RaceAfterJoinScFree (pick : Pick) : Prop :=
  ScFree ((llvmBinding sm race obs).LogLabs (rajLogs sm race obs pick)) src
    (fun H => H.RaceFreeA RC11.rs20)

/-- **DRF-SC over the judged logs** (named hypothesis, `CjDrfSc`). -/
def RaceAfterJoinDrfSc (pick : Pick) : Prop :=
  (llvmBinding sm race obs).DrfSc (rajLogs sm race obs pick) src (fun H => H.RaceFreeA RC11.rs20)
    (fun L => ((llvmBinding sm race obs).graph L).RaceFreeA RC11.rs20)

variable {sm race obs src}

/-- **`race_after_join` is race-free** (proved with named hypotheses): every consistent judged run's graph
has no race of either kind, from `RaceAfterJoinScFree` and `RaceAfterJoinDrfSc` (`Binding.consRF_of_drfSc`). -/
theorem raj_racefree (pick : Pick) (hfree : RaceAfterJoinScFree sm race obs src pick)
    (hdrf : RaceAfterJoinDrfSc sm race obs src pick) :
    ConsRF Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) {} rajMod) (gThreadsInit pick (entrySetup rajMod 0 []) rajMod.spawns)
      (fun L => ((llvmBinding sm race obs).graph L).RaceFreeA RC11.rs20) :=
  Binding.consRF_of_drfSc hdrf hfree

end Chain

/-! ## `pthread_create` fails: the ub-free judgement is refuted -/

/-- **The oracle**: `main`'s internal choice at position `25`, a `pthread_create`'s, is `1`: the call
fails with `EAGAIN` (`threadCall`), `*t` holds an unspecified value (the oracle's `0`); every other choice answers `0`. (Position
`24` before a store read its block's liveness bytes.) -/
def poFail : POrc :=
  POrc.ofList (fun t => if t = .root then (List.replicate 25 0 ++ [1], []) else ([], [])) []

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
def rajFailRun :=
  runN (tprogG (H := GMem pickSCO) {} rajMod) poFail 40
    (0, gThreadsInit pickSCO (entrySetup rajMod 0 []) rajMod.spawns)

/-- The run ends at `main`'s fault, UB at `pthread_join` of `0`, the unspecified value the failing call left at `*t`. -/
def rajFailB : Bool :=
  match rajFailRun with
  | .ret _ (.inr (.error (i, .err (.ub w)), _)) => i == .root && w == "pthread_join: 0 is no thread's id"
  | _ => false

-- Its log: 45 events, all of the main thread (33 before a store read its block's liveness bytes).
#guard match rajFailRun with
  | .ret l (.inr (.error (_, .err (.ub _)), _)) => l.length == 45 && l.all (·.1 == .root)
  | _ => false
-- The run's evaluation (compiled; the kernel does not reduce the guessing heap's reads).
#guard rajFailB

end CaseStudies.F9.RaceAfterJoin
