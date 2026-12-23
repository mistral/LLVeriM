import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.IR.Concurrency.Bind.LogShape
import LLVM2Lean.Tests.CaseStudies.Kit.Atomics.Atomics

/-!
# F8 `spinlock_tas`: a test-and-test-and-set lock protecting a plain counter (`spinlock_tas_race_free`)

```c
int lk; int count;
static void lockit(void) {
  while (__atomic_exchange_n(&lk, 1, __ATOMIC_ACQUIRE)) { while (__atomic_load_n(&lk, __ATOMIC_RELAXED)) { } }
}
static void unlockit(void) { __atomic_store_n(&lk, 0, __ATOMIC_RELEASE); }
void *worker(void *a) { for (int i = 0; i < 2; i++) { lockit(); count++; unlockit(); } return 0; }
int main(void) { /* create two workers, join both */ return count; }   /* 4 */
```

`bench/cases/f8/ll/spinlock_tas.O0nfl.ll` (clang 23.1.5, `-O0
-fno-finite-loops -disable-O0-optnone`, then `mem2reg`), card `bench/cases/f8/spinlock_tas.yaml`.
Functions: 0 `@worker`, 1 `@lockit`, 2 `@unlockit`, 3 `@main`. `O0nfl` is the only level at which
both module conditions of `Module.SafeThreads` hold (`#guard`s below).

**Where the chain stops.** The route of `LLVM2Lean/Tests/IR/Concurrency/EndToEnd.lean` (`cj_safe`, through
`Module.safeThreads_of_chain_guarded`) takes its race step from a proof of the sequential program
with the guard discipline (`SeqProof`, `PSpec.Guarded`). That discipline asks every write to a guard
to be an update and every deposit to come with a releasing *update* of the guard
(`PSpec.Guarded.upd`, `.dep`, `FVM/Libraries/Memory/Binding/LogicRace.lean`). This lock releases with
a release *store* (`store atomic i32 0, ptr @lk release`), so no `PSpec` of a sequential program
that makes the module's accesses is guarded: `SeqProof` cannot hold of a faithful `p` [inferred].
The route of the rule (`cj_safe_rule`) needs every atomic access SC (`RuleFrag`), and this lock
is acquire, monotonic and release. So the claim goes through the unguarded chain
(`Module.safeThreads_of_chain`), with the race freedom of the SC executions as its own link:
* `SlSeqSafe`: the sequential program `p` reports no UB and ends no run `unsupported` (what
  `SeqProof` gives through `PSpec.not_reportsJ_ubAlways`, `PSpec.noFault`, without the guard discipline);
* `SlRealizes` (= `CjRealizes`): `p`'s runs realize the SC executions of the judged logs;
* `SlScFree` (new; `SeqProof` gives it under the guard discipline by `PSpec.scRaceFreeA_modes`):
  the SC executions of the judged logs' label functions have no race of either kind;
* `SlDrfSc` (= `CjDrfSc`): every judged log consistent as a whole is `RF` when those SC
  executions are race-free; for this program, outside the SC fragment, it is a race-freedom
  transfer that no DRF-SC theorem of the library covers;
* `SlSim`, `SlSimUnsupported` (= `CjSim`, `CjSimUnsupported`).
The race freedom of the consistent runs (`spinlock_tas_consRF`) needs only `SlScFree` and
`SlDrfSc`; the safety claim (`spinlock_tas_safe`) all six.

**The mutant** `spinlock_rlx` (relaxed exchange and unlock) breaks `SlScFree` [inferred]: in an SC
execution a monotonic exchange that reads the monotonic unlock store does not synchronise with it,
so the two critical sections' plain accesses to `@count` are unordered by happens-before; `--races`
reports them on every schedule (card `spinlock_rlx`). The theorems below are proved for it by the
same terms (scratch check): a statement whose links are hypotheses cannot be broken by its mutant.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

namespace CaseStudies.F8.Spinlock

ll_def slMod "; ModuleID = 'll/spinlock_tas.O0nflraw.ll'
source_filename = \"src/spinlock_tas.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@count = dso_local global i32 0, align 4
@lk = dso_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @worker(ptr noundef %a) #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.inc, %entry
  %i.0 = phi i32 [ 0, %entry ], [ %inc1, %for.inc ]
  %cmp = icmp slt i32 %i.0, 2
  br i1 %cmp, label %for.body, label %for.end

for.body:                                         ; preds = %for.cond
  call void @lockit()
  %0 = load i32, ptr @count, align 4
  %inc = add nsw i32 %0, 1
  store i32 %inc, ptr @count, align 4
  call void @unlockit()
  br label %for.inc

for.inc:                                          ; preds = %for.body
  %inc1 = add nsw i32 %i.0, 1
  br label %for.cond

for.end:                                          ; preds = %for.cond
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define internal void @lockit() #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.end, %entry
  %0 = atomicrmw xchg ptr @lk, i32 1 acquire, align 4
  %tobool = icmp ne i32 %0, 0
  br i1 %tobool, label %while.body, label %while.end5

while.body:                                       ; preds = %while.cond
  br label %while.cond1

while.cond1:                                      ; preds = %while.body4, %while.body
  %1 = load atomic i32, ptr @lk monotonic, align 4
  %tobool3 = icmp ne i32 %1, 0
  br i1 %tobool3, label %while.body4, label %while.end

while.body4:                                      ; preds = %while.cond1
  br label %while.cond1

while.end:                                        ; preds = %while.cond1
  br label %while.cond

while.end5:                                       ; preds = %while.cond
  ret void
}

; Function Attrs: noinline nounwind uwtable
define internal void @unlockit() #0 {
entry:
  store atomic i32 0, ptr @lk release, align 4
  ret void
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %a, ptr noundef null, ptr noundef @worker, ptr noundef null)
  %call1 = call i32 @pthread_create(ptr noundef %b, ptr noundef null, ptr noundef @worker, ptr noundef null)
  %0 = load i64, ptr %a, align 8
  %call2 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i64, ptr %b, align 8
  %call3 = call i32 @pthread_join(i64 noundef %1, ptr noundef null)
  %2 = load i32, ptr @count, align 4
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
"

/-! ## The module conditions, decided -/

#guard slMod.funcs[3]!.name == "main"
#guard slMod.funcs[1]!.name == "lockit"
-- The module spawns, so the guessing heap's start is its default.
#guard slMod.spawns
-- The bridges' step shapes (`Module.logOk`).
#guard slMod.logOk
-- No parameter attribute the guessing heap may not judge across threads.
#guard slMod.noForeignLimits
-- No activation takes an id (`Module.rootsNoParam`): the runs log no mark the clauses across threads
-- read.
#guard slMod.rootsNoParam
-- No progress duty: at `-O0` without `-fno-finite-loops` the spin loops' latches would carry
-- `llvm.loop.mustprogress`, and those loops would owe progress (the pilot's `mp0_not_safeThreads`).
#guard slMod.noProgressDuties
-- The lock's orderings: the exchange acquires, the inner spin is monotonic, the unlock a release
-- store. Outside the SC fragment of the rule's route (`RuleFrag`), and the release is no update
-- (`PSpec.Guarded.upd`).
#guard CaseStudies.Kit.Atomics.atomicOrds slMod == [.acquire, .monotonic, .release]

theorem sl_spawns : slMod.spawns = true := by decide

theorem sl_noForeignLimits : slMod.noForeignLimits = true := by decide

theorem sl_noProgressDuties : slMod.noProgressDuties = true := by decide

/-! ## The links -/

section Chain

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O) {σ' μ' ε' E' C' R' : Type}
  (p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode))
  (k₀' : Cfg σ' μ' E' C' R') (obs' : E' → Option O) (src : Sourceless)
  (RF : List (Ev Event BAcc) → Prop)

/-- The logs the claim judges at `pick`: `main` (function `3`) with no arguments. -/
abbrev slLogs (pick : Pick) := slMod.threadLogs sm race obs {} 3 [] pick

/-- **The sequential program's safety** (named hypothesis; `SeqProof` without the guard
discipline): `p` reports no UB and none of its consistent runs ends `unsupported`. -/
def SlSeqSafe : Prop :=
  (∀ po, ¬ ReportsJ (Judge.ubAlways (fun _ => true) (fun _ => true) p po) (fun _ => True) p po k₀') ∧
    NoFault .unsupported (fun _ => true) (fun _ => true) (fun _ => True) p k₀'

/-- **`Realizes` for an LLVM program** (named hypothesis, `CjRealizes`). -/
def SlRealizes (pick : Pick) : Prop :=
  ScRealized p k₀' obs' ((llvmBinding sm race obs).LogLabs (slLogs sm race obs pick)) src

/-- **The SC executions of the judged logs are race-free** (named hypothesis): no race of either
kind under RC11's `rs20` in any well-formed graph SC accepts with the label functions of the logs
the claim judges at `pick`. The lock's argument: an acquire exchange that reads `0` reads the
release unlock store or the initialiser and synchronises with it, so the critical sections are
ordered by happens-before (card, `LangRef c46feed:4216-4227`, `:4255-4269`). -/
def SlScFree (pick : Pick) : Prop :=
  ScFree ((llvmBinding sm race obs).LogLabs (slLogs sm race obs pick)) src
    (fun H => H.RaceFreeA RC11.rs20)

/-- **The race-freedom transfer over the judged logs** (named hypothesis, `CjDrfSc`). -/
def SlDrfSc (pick : Pick) : Prop :=
  (llvmBinding sm race obs).DrfSc (slLogs sm race obs pick) src (fun H => H.RaceFreeA RC11.rs20)
    RF

/-- **The simulation from the guessing heap to the sequential one** (named hypothesis, `CjSim`). -/
def SlSim (pick : Pick) : Prop :=
  SimUB Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel RF
    (tprogG (H := GMem pick) {} slMod) (gThreadsInit pick (entrySetup slMod 3 []) slMod.spawns)
    (fun _ => true) (fun _ => true) (fun _ => True) p k₀'

/-- **The simulation for the runs that end `unsupported`** (named hypothesis,
`CjSimUnsupported`). The module calls no `printf`; what is left is the simulation's own
argument. -/
def SlSimUnsupported (pick : Pick) : Prop :=
  SimFault .unsupported Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel RF
    (tprogG (H := GMem pick) {} slMod) (gThreadsInit pick (entrySetup slMod 3 []) slMod.spawns)
    (fun _ => true) (fun _ => true) (fun _ => True) p k₀'

/-- **No consistent run violates a parameter's clause across threads** (named hypothesis,
EndToEnd's `CjNoXViol`; `NoXViol`, `IR/Concurrency/Bind/XThread.lean`). The module roots no
parameter (`Module.rootsNoParam`, `#guard` above), so no step logs a parameter mark or a window,
and no graph of its runs violates (`not_xviol_of_noMarks`); closed by
`CaseStudies.ThreadWalk.Spinlock.sl_noXViol` (`noXLink_of_rootsNoParam`: no activation takes an id,
so no move logs either mark). -/
def SlNoXViol (pick : Pick) : Prop :=
  NoXViol sm race obs (tprogG (H := GMem pick) {} slMod)
    (gThreadsInit pick (entrySetup slMod 3 []) slMod.spawns)

/-- **No localized run has a read GlobalOpt's localization can tell** (named hypothesis,
`NoLocUnsup`, `IR/Concurrency/Bind/LocViol.lean`). Two threads run `@worker` (spawned twice), and
with it `@lockit` and `@unlockit`, at once, so their windows overlap; it would close because no
such window reads a global byte it wrote first: `@worker` loads `@count` before storing it, the
first access to `@lk` of `@worker` and `@lockit` is the `atomicrmw xchg` (an update, which never
arms), and `@unlockit` reads nothing; closed by `CaseStudies.ThreadWalk.Spinlock.sl_noLocUnsup`
(`noLocLink_of_armedChildren`: the root's functions apart, children with no armed read). -/
def SlNoLocUnsup (pick : Pick) : Prop :=
  NoLocUnsup sm race obs (tprogG (H := GMem pick) {} slMod)
    (gThreadsInit pick (entrySetup slMod 3 []) slMod.spawns)

variable {sm race obs p k₀' obs' src RF}

/-- **`spinlock_tas_race_free`: the consistent runs are race-free** (`Binding.consRF_of_drfSc`):
every run of the guessing heap from `main`'s start, consistent as a whole for the binding, has a
log with no race of either kind, from the race freedom of the SC executions (`SlScFree`) and its
transfer (`SlDrfSc`). -/
theorem spinlock_tas_consRF (pick : Pick) (hfree : SlScFree sm race obs src pick)
    (hdrf : SlDrfSc sm race obs src (fun L => ((llvmBinding sm race obs).graph L).RaceFreeA
      RC11.rs20) pick) :
    ConsRF Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) {} slMod) (gThreadsInit pick (entrySetup slMod 3 []) slMod.spawns)
      (fun L => ((llvmBinding sm race obs).graph L).RaceFreeA RC11.rs20) :=
  Binding.consRF_of_drfSc hdrf hfree

/-- **The safety claim** (`Module.safeThreads_of_chain`): `spinlock_tas` is safe for `llvmBinding
sm race obs`, from the sequential program's safety and, at every redrawable choice function
(`Pick.Redraw`, the ones the claim ranges over), the realizability, the race freedom of the SC
executions, its transfer, the simulations, no run violating a parameter's clause across threads
(`SlNoXViol`) and no localized run GlobalOpt's localization can tell (`SlNoLocUnsup`). -/
theorem spinlock_tas_safe (hseq : SlSeqSafe p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → SlRealizes sm race obs p k₀' obs' src pick)
    (hfree : ∀ pick, Pick.Redraw pick → SlScFree sm race obs src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → SlDrfSc sm race obs src RF pick)
    (hsim : ∀ pick, Pick.Redraw pick → SlSim sm race obs p k₀' RF pick)
    (hsimU : ∀ pick, Pick.Redraw pick → SlSimUnsupported sm race obs p k₀' RF pick)
    (hx : ∀ pick, Pick.Redraw pick → SlNoXViol sm race obs pick)
    (hloc : ∀ pick, Pick.Redraw pick → SlNoLocUnsup sm race obs pick)
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    slMod.SafeThreads slMod.aa sm race obs {} 3 [] :=
  Module.safeThreads_of_chain rfl sl_noForeignLimits sl_noProgressDuties hseq.1 hseq.2 hreal
    (fun pick hpk _ => hfree pick hpk) hdrf hsim hsimU hx hloc hrule

/-- **At LLVM's default** (`Module.SafeThreadsDefault`): the same links at the split model the
default binding judges with (`llvmDefaultRule`: the race rule over the default's model, with
`LlvmUpdNoneOk` beside it). -/
theorem spinlock_tas_safe_default (hseq : SlSeqSafe p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → SlRealizes (llvmDefaultRule (O := O))
      (llvmRaceRule RC11.rs20) obs p k₀' obs' src pick)
    (hfree : ∀ pick, Pick.Redraw pick → SlScFree (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20)
      obs src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → SlDrfSc (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20) obs
      src RF pick)
    (hsim : ∀ pick, Pick.Redraw pick → SlSim (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20) obs p
      k₀' RF pick)
    (hsimU : ∀ pick, Pick.Redraw pick → SlSimUnsupported (llvmDefaultRule (O := O))
      (llvmRaceRule RC11.rs20) obs p k₀' RF pick)
    (hx : ∀ pick, Pick.Redraw pick → SlNoXViol (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20)
      obs pick)
    (hloc : ∀ pick, Pick.Redraw pick → SlNoLocUnsup (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20)
      obs pick) :
    slMod.SafeThreadsDefault slMod.aa obs {} 3 [] :=
  spinlock_tas_safe hseq hreal hfree hdrf hsim hsimU hx hloc

end Chain

end CaseStudies.F8.Spinlock
