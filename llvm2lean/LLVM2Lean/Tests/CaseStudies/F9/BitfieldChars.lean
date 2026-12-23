import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety

/-!
# F9 `bitfield_chars`: adjacent chars written by two threads, no race (`bfc_racefree`)

```c
struct S { char a; char b; };
struct S s;
static void *ta(void *p) { s.a = 1; return 0; }
static void *tb(void *p) { s.b = 2; return 0; }
int main(void) {
  pthread_t x, y;
  pthread_create(&x, 0, ta, 0);
  pthread_create(&y, 0, tb, 0);
  pthread_join(x, 0);
  pthread_join(y, 0);
  printf("%d %d\n", (int)s.a, (int)s.b);
  return 0;
}
```

`bench/cases/f9/ll/bitfield_chars.O0.ll` (clang 23.1.5, `-O0 -disable-O0-optnone`,
then `mem2reg`; the `O0nfl` file is the same but its `ModuleID`), card `bench/cases/f9/bitfield_chars.yaml`.
Functions: 0 `@main`, 1 `@ta`, 2 `@tb`. Both module conditions of `Module.SafeThreads` hold
(`#guard`s below).

**The claim**: every run of the guessing heap that LLVM's judgement judges, consistent as a whole,
has no race of either kind under RC11's happens-before over `rs20` (`bfc_racefree`, `ConsRF` with
`RaceFreeA`). The two threads store one byte each, at offsets 0 and 1 of `@s`: distinct memory locations
(`LangRef c46feed:4138-4146`, races are per byte), and `main`'s reads come after both joins.

**Where the chain stops** (the race step of `LLVM2Lean/Tests/IR/Concurrency/EndToEnd.lean`, `cj_consRF`): two
named links, at every choice function:
* `BitfieldCharsScFree`: the SC executions of the judged logs' label functions are race-free. `SeqProof`
  gives it with `CjRealizes` (`PSpec.scRaceFreeA_modes`); neither exists for an LLVM program, so it
  is the link itself;
* `BitfieldCharsDrfSc` (= `CjDrfSc`): DRF-SC over the judged logs; no theorem states it in this plain form.
The theorem is `Binding.consRF_of_drfSc`; all its content is in the two links.

**The mutant** `bitfield_race`: with 4-bit fields Clang lowers each store to an `i8` read-modify-write of byte 0 of `@s`, so the two threads' accesses to that byte race. So `BitfieldCharsScFree` is false for it [inferred]; the theorem,
whose links are hypotheses, holds of it by the same term, as `spinlock_tas_consRF`
(`F8/Spinlock.lean`) does.

**Its ub-free form is refuted**, as `write_only_race`'s (`LLVM2Lean/Tests/CaseStudies/F9/WriteOnlyRace.lean`,
`wor_not_safeThreads`): `pthread_create` may fail and the program joins the unspecified id it left
(`bfcFailB`, below).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

namespace CaseStudies.F9.BitfieldChars

ll_def bfcMod "; ModuleID = 'll/bitfield_chars.O0raw.ll'
source_filename = \"src/bitfield_chars.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

%struct.S = type { i8, i8 }

@.str = private unnamed_addr constant [7 x i8] c\"%d %d\\0A\\00\", align 1
@s = dso_local global %struct.S zeroinitializer, align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %x = alloca i64, align 8
  %y = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %x, ptr noundef null, ptr noundef @ta, ptr noundef null)
  %call1 = call i32 @pthread_create(ptr noundef %y, ptr noundef null, ptr noundef @tb, ptr noundef null)
  %0 = load i64, ptr %x, align 8
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %y, align 8
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i8, ptr @s, align 1
  %conv = sext i8 %2 to i32
  %3 = load i8, ptr getelementptr inbounds nuw (i8, ptr @s, i64 1), align 1
  %conv4 = sext i8 %3 to i32
  %call5 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %conv, i32 noundef %conv4)
  ret i32 0
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define internal ptr @ta(ptr noundef %p) #0 {
entry:
  store i8 1, ptr @s, align 1
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define internal ptr @tb(ptr noundef %p) #0 {
entry:
  store i8 2, ptr getelementptr inbounds nuw (i8, ptr @s, i64 1), align 1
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

#guard bfcMod.funcs[0]!.name == "main"
#guard bfcMod.funcs[1]!.name == "ta"
#guard bfcMod.funcs[2]!.name == "tb"
#guard bfcMod.spawns
#guard bfcMod.noForeignLimits
#guard bfcMod.noProgressDuties

theorem bfc_noForeignLimits : bfcMod.noForeignLimits = true := by decide

theorem bfc_noProgressDuties : bfcMod.noProgressDuties = true := by decide

section Chain

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O) (src : Sourceless)

/-- The logs the judgement judges at `pick` (`Module.threadLogs`). -/
abbrev bfcLogs (pick : Pick) := bfcMod.threadLogs sm race obs {} 0 [] pick

/-- **The race freedom of the SC executions of the judged logs** (named hypothesis; what
`SeqProof` and `CjRealizes` give by `PSpec.scRaceFreeA_modes`). -/
def BitfieldCharsScFree (pick : Pick) : Prop :=
  ScFree ((llvmBinding sm race obs).LogLabs (bfcLogs sm race obs pick)) src
    (fun H => H.RaceFreeA RC11.rs20)

/-- **DRF-SC over the judged logs** (named hypothesis, `CjDrfSc`). -/
def BitfieldCharsDrfSc (pick : Pick) : Prop :=
  (llvmBinding sm race obs).DrfSc (bfcLogs sm race obs pick) src (fun H => H.RaceFreeA RC11.rs20)
    (fun L => ((llvmBinding sm race obs).graph L).RaceFreeA RC11.rs20)

variable {sm race obs src}

/-- **`bitfield_chars` is race-free** (proved with named hypotheses): every consistent judged run's graph
has no race of either kind, from `BitfieldCharsScFree` and `BitfieldCharsDrfSc` (`Binding.consRF_of_drfSc`). -/
theorem bfc_racefree (pick : Pick) (hfree : BitfieldCharsScFree sm race obs src pick)
    (hdrf : BitfieldCharsDrfSc sm race obs src pick) :
    ConsRF Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) {} bfcMod) (gThreadsInit pick (entrySetup bfcMod 0 []) bfcMod.spawns)
      (fun L => ((llvmBinding sm race obs).graph L).RaceFreeA RC11.rs20) :=
  Binding.consRF_of_drfSc hdrf hfree

end Chain

/-! ## `pthread_create` fails: the ub-free judgement is refuted -/

/-- **The oracle**: `main`'s internal choice at position `29`, a `pthread_create`'s, is `1`: the call
fails with `EAGAIN` (`threadCall`), `*t` holds an unspecified value (the oracle's `0`); every other choice answers `0`. -/
def poFail : POrc :=
  POrc.ofList (fun t => if t = .root then (List.replicate 29 0 ++ [1], []) else ([], [])) []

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
def bfcFailRun :=
  runN (tprogG (H := GMem pickSCO) {} bfcMod) poFail 40
    (0, gThreadsInit pickSCO (entrySetup bfcMod 0 []) bfcMod.spawns)

/-- The run ends at `main`'s fault, UB at `pthread_join` of `0`, the unspecified value the failing call left at `*t`. -/
def bfcFailB : Bool :=
  match bfcFailRun with
  | .ret _ (.inr (.error (i, .err (.ub w)), _)) => i == .root && w == "pthread_join: 0 is no thread's id"
  | _ => false

-- Its log: 54 events, all of the main thread (the first `pthread_create` fails; 42 before a store
-- read its block's liveness bytes).
#guard match bfcFailRun with
  | .ret l (.inr (.error (_, .err (.ub _)), _)) => l.length == 54 && l.all (·.1 == .root)
  | _ => false
-- The run's evaluation (compiled; the kernel does not reduce the guessing heap's reads).
#guard bfcFailB

end CaseStudies.F9.BitfieldChars
