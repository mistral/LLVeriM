import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.IR.Concurrency.Bind.LogShape
import LLVM2Lean.IR.Concurrency.Bind.Poison
import LLVM2Lean.Tests.CaseStudies.Kit.Atomics.Atomics

/-!
# F8 `peterson_sc`: Peterson's mutual exclusion with SC flags (`peterson_sc_mutex`)

```c
int flag0, flag1, turn; int count;
void *p0(void *a) {
  __atomic_store_n(&flag0, 1, SC); __atomic_store_n(&turn, 1, SC);
  while (__atomic_load_n(&flag1, SC) && __atomic_load_n(&turn, SC) == 1) { }
  count++; __atomic_store_n(&flag0, 0, SC); return 0;
}
/* p1: the same with flag1, flag0 and turn 0 */
int main(void) { /* create p0, p1; join both */ return count; }   /* 2 */
```

`bench/cases/f8/ll/peterson_sc.O0nfl.ll` (clang 23.1.5, `-O0
-fno-finite-loops -disable-O0-optnone`, then `mem2reg`), card `bench/cases/f8/peterson_sc.yaml`.
Functions: 0 `@p0`, 1 `@p1`, 2 `@main`.

**Two routes, and where each stops.** Peterson's lock has no read-modify-write, so the guard
discipline of `LLVM2Lean/Tests/IR/Concurrency/EndToEnd.lean`'s `SeqProof` (`PSpec.Guarded`: every write to a
guard an update, taking and depositing through acquiring and releasing updates) has nothing to
hold on [inferred]: the claim goes through the unguarded chain or the race rule's.
* **The plain route** (`peterson_sc_safe`, `Module.safeThreads_of_chain`): the sequential
  program's safety (`PtSeqSafe`), `PtRealizes` (`CjRealizes`), the race freedom of the SC
  executions (`PtScFree`; Peterson's interleaving argument), its transfer to every consistent log
  (`PtDrfSc`, `CjDrfSc`), and the simulations (`PtSim`, `PtSimUnsupported`).
* **The race rule's route** (`peterson_sc_safe_rule`, RC11 under the rule, `cj_safe_rule`'s):
  every atomic access of the module is `seq_cst` (`#guard` below), the fragment in which the
  library's DRF-SC under the rule holds (`Binding.drf_sc_ruleAOf`). The race step needs the race
  freedom of the SC executions under the rule (`PtScRuleFree`, `CjScRuleFree`) and the fragment's
  conditions on each judged log (`PtRuleFrag`, `CjRuleFrag`), no realizability and no plain DRF-SC;
  `peterson_sc_mutex_rule` gives the consistent runs race-free and SC from those two alone.

**The mutant** `peterson_ra` (release stores, acquire loads) has the same SC executions up to
modes, and they are race-free too [inferred: `llvm2lean-run --races` reports no race on any SC
schedule at any level, card `peterson_ra`], so `PtScFree` does not separate them. What fails for
it [inferred]: on the plain route `PtDrfSc` (RC11 and coherence-only reach a consistent execution in
which both threads read the other's flag as `0`, store buffering, and the counter races: Dartagnan
reports it, card `peterson_ra`); on the rule's route `PtRuleFrag`, whose `LockModes` asks every
atomic access SC (the mutant's `atomicOrds` are release and acquire). The theorems below are proved
for the mutant by the same terms (scratch check).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

namespace CaseStudies.F8.Peterson

ll_def ptMod "; ModuleID = 'll/peterson_sc.O0nflraw.ll'
source_filename = \"src/peterson_sc.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@flag0 = dso_local global i32 0, align 4
@turn = dso_local global i32 0, align 4
@flag1 = dso_local global i32 0, align 4
@count = dso_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @p0(ptr noundef %a) #0 {
entry:
  store atomic i32 1, ptr @flag0 seq_cst, align 4
  store atomic i32 1, ptr @turn seq_cst, align 4
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %0 = load atomic i32, ptr @flag1 seq_cst, align 4
  %tobool = icmp ne i32 %0, 0
  br i1 %tobool, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %while.cond
  %1 = load atomic i32, ptr @turn seq_cst, align 4
  %cmp = icmp eq i32 %1, 1
  br label %land.end

land.end:                                         ; preds = %land.rhs, %while.cond
  %2 = phi i1 [ false, %while.cond ], [ %cmp, %land.rhs ]
  br i1 %2, label %while.body, label %while.end

while.body:                                       ; preds = %land.end
  br label %while.cond

while.end:                                        ; preds = %land.end
  %3 = load i32, ptr @count, align 4
  %inc = add nsw i32 %3, 1
  store i32 %inc, ptr @count, align 4
  store atomic i32 0, ptr @flag0 seq_cst, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @p1(ptr noundef %a) #0 {
entry:
  store atomic i32 1, ptr @flag1 seq_cst, align 4
  store atomic i32 0, ptr @turn seq_cst, align 4
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %0 = load atomic i32, ptr @flag0 seq_cst, align 4
  %tobool = icmp ne i32 %0, 0
  br i1 %tobool, label %land.rhs, label %land.end

land.rhs:                                         ; preds = %while.cond
  %1 = load atomic i32, ptr @turn seq_cst, align 4
  %cmp = icmp eq i32 %1, 0
  br label %land.end

land.end:                                         ; preds = %land.rhs, %while.cond
  %2 = phi i1 [ false, %while.cond ], [ %cmp, %land.rhs ]
  br i1 %2, label %while.body, label %while.end

while.body:                                       ; preds = %land.end
  br label %while.cond

while.end:                                        ; preds = %land.end
  %3 = load i32, ptr @count, align 4
  %inc = add nsw i32 %3, 1
  store i32 %inc, ptr @count, align 4
  store atomic i32 0, ptr @flag1 seq_cst, align 4
  ret ptr null
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i64, align 8
  %b = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %a, ptr noundef null, ptr noundef @p0, ptr noundef null)
  %call1 = call i32 @pthread_create(ptr noundef %b, ptr noundef null, ptr noundef @p1, ptr noundef null)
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

#guard ptMod.funcs[2]!.name == "main"
#guard ptMod.spawns
#guard ptMod.logOk
#guard ptMod.noForeignLimits
-- No activation takes an id (`Module.rootsNoParam`): the runs log no mark the clauses across threads
-- read.
#guard ptMod.rootsNoParam
#guard ptMod.noProgressDuties
-- Every atomic instruction is `seq_cst`: ten of them, five per thread (two entry stores, two
-- loads in the loop, the exit store).
#guard CaseStudies.Kit.Atomics.atomicOrds ptMod == List.replicate 10 .seqCst

theorem pt_spawns : ptMod.spawns = true := by decide

theorem pt_noForeignLimits : ptMod.noForeignLimits = true := by decide

theorem pt_noProgressDuties : ptMod.noProgressDuties = true := by decide

/-! ## The plain route -/

section Chain

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O) {σ' μ' ε' E' C' R' : Type}
  (p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode))
  (k₀' : Cfg σ' μ' E' C' R') (obs' : E' → Option O) (src : Sourceless)
  (RF : List (Ev Event BAcc) → Prop)

/-- The logs the claim judges at `pick`: `main` (function `2`) with no arguments. -/
abbrev ptLogs (pick : Pick) := ptMod.threadLogs sm race obs {} 2 [] pick

/-- **The sequential program's safety** (named hypothesis; `SeqProof` without the guard
discipline). -/
def PtSeqSafe : Prop :=
  (∀ po, ¬ ReportsJ (Judge.ubAlways (fun _ => true) (fun _ => true) p po) (fun _ => True) p po k₀') ∧
    NoFault .unsupported (fun _ => true) (fun _ => true) (fun _ => True) p k₀'

/-- **`Realizes` for an LLVM program** (named hypothesis, `CjRealizes`). -/
def PtRealizes (pick : Pick) : Prop :=
  ScRealized p k₀' obs' ((llvmBinding sm race obs).LogLabs (ptLogs sm race obs pick)) src

/-- **The SC executions of the judged logs are race-free** (named hypothesis): Peterson's argument
over interleavings. A thread enters its critical section only after reading the other's exit
store of its flag, or the other's later store of `turn`, both `seq_cst` and so synchronising; the
critical sections are ordered by happens-before (card, `LangRef c46feed:4110-4118`,
`:4255-4284`). -/
def PtScFree (pick : Pick) : Prop :=
  ScFree ((llvmBinding sm race obs).LogLabs (ptLogs sm race obs pick)) src
    (fun H => H.RaceFreeA RC11.rs20)

/-- **The race-freedom transfer over the judged logs** (named hypothesis, `CjDrfSc`). -/
def PtDrfSc (pick : Pick) : Prop :=
  (llvmBinding sm race obs).DrfSc (ptLogs sm race obs pick) src (fun H => H.RaceFreeA RC11.rs20)
    RF

/-- **The simulation** (named hypothesis, `CjSim`). -/
def PtSim (pick : Pick) : Prop :=
  SimUB Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel RF
    (tprogG (H := GMem pick) {} ptMod) (gThreadsInit pick (entrySetup ptMod 2 []) ptMod.spawns)
    (fun _ => true) (fun _ => true) (fun _ => True) p k₀'

/-- **The simulation for the runs that end `unsupported`** (named hypothesis,
`CjSimUnsupported`). -/
def PtSimUnsupported (pick : Pick) : Prop :=
  SimFault .unsupported Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel RF
    (tprogG (H := GMem pick) {} ptMod) (gThreadsInit pick (entrySetup ptMod 2 []) ptMod.spawns)
    (fun _ => true) (fun _ => true) (fun _ => True) p k₀'

/-- **No consistent run violates a parameter's clause across threads** (named hypothesis,
EndToEnd's `CjNoXViol`; `NoXViol`, `IR/Concurrency/Bind/XThread.lean`). The module roots no
parameter (`Module.rootsNoParam`, `#guard` above), so no step logs a parameter mark or a window,
and no graph of its runs violates (`not_xviol_of_noMarks`); closed by
`CaseStudies.ThreadWalk.Peterson.pt_noXViol` (`noXLink_of_rootsNoParam`: no activation takes an id,
so no move logs either mark). -/
def PtNoXViol (pick : Pick) : Prop :=
  NoXViol sm race obs (tprogG (H := GMem pick) {} ptMod)
    (gThreadsInit pick (entrySetup ptMod 2 []) ptMod.spawns)

/-- **No localized run has a read GlobalOpt's localization can tell** (named hypothesis,
`NoLocUnsup`, `IR/Concurrency/Bind/LocViol.lean`). No function runs on two threads at once (`@p0`
and `@p1` each spawned once, neither called from `@main`), so no two windows of one function
overlap across threads; closed by `CaseStudies.ThreadWalk.Peterson.pt_noLocUnsup`
(`noLocLink_of_oneThreadFns`: one thread per function and whole accesses, with no hypothesis on
happens-before). -/
def PtNoLocUnsup (pick : Pick) : Prop :=
  NoLocUnsup sm race obs (tprogG (H := GMem pick) {} ptMod)
    (gThreadsInit pick (entrySetup ptMod 2 []) ptMod.spawns)

variable {sm race obs p k₀' obs' src RF}

/-- **`peterson_sc_mutex` on the plain route: the consistent runs are race-free**
(`Binding.consRF_of_drfSc`), from `PtScFree` and `PtDrfSc`. -/
theorem peterson_sc_consRF (pick : Pick) (hfree : PtScFree sm race obs src pick)
    (hdrf : PtDrfSc sm race obs src (fun L => ((llvmBinding sm race obs).graph L).RaceFreeA
      RC11.rs20) pick) :
    ConsRF Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) {} ptMod) (gThreadsInit pick (entrySetup ptMod 2 []) ptMod.spawns)
      (fun L => ((llvmBinding sm race obs).graph L).RaceFreeA RC11.rs20) :=
  Binding.consRF_of_drfSc hdrf hfree

/-- **The safety claim on the plain route** (`Module.safeThreads_of_chain`), the links named, no run
violating a parameter's clause across threads (`PtNoXViol`) and no localized run GlobalOpt's
localization can tell (`PtNoLocUnsup`) among them, each at every redrawable pick (`Pick.Redraw`,
the ones the claim ranges over). -/
theorem peterson_sc_safe (hseq : PtSeqSafe p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → PtRealizes sm race obs p k₀' obs' src pick)
    (hfree : ∀ pick, Pick.Redraw pick → PtScFree sm race obs src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → PtDrfSc sm race obs src RF pick)
    (hsim : ∀ pick, Pick.Redraw pick → PtSim sm race obs p k₀' RF pick)
    (hsimU : ∀ pick, Pick.Redraw pick → PtSimUnsupported sm race obs p k₀' RF pick)
    (hx : ∀ pick, Pick.Redraw pick → PtNoXViol sm race obs pick)
    (hloc : ∀ pick, Pick.Redraw pick → PtNoLocUnsup sm race obs pick)
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    ptMod.SafeThreads ptMod.aa sm race obs {} 2 [] :=
  Module.safeThreads_of_chain rfl pt_noForeignLimits pt_noProgressDuties hseq.1 hseq.2 hreal
    (fun pick hpk _ => hfree pick hpk) hdrf hsim hsimU hx hloc hrule

/-- **At LLVM's default** (`Module.SafeThreadsDefault`): the same links at the split model the
default binding judges with (`llvmDefaultRule`). -/
theorem peterson_sc_safe_default (hseq : PtSeqSafe p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → PtRealizes (llvmDefaultRule (O := O))
      (llvmRaceRule RC11.rs20) obs p k₀' obs' src pick)
    (hfree : ∀ pick, Pick.Redraw pick → PtScFree (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20)
      obs src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → PtDrfSc (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20) obs
      src RF pick)
    (hsim : ∀ pick, Pick.Redraw pick → PtSim (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20) obs p
      k₀' RF pick)
    (hsimU : ∀ pick, Pick.Redraw pick → PtSimUnsupported (llvmDefaultRule (O := O))
      (llvmRaceRule RC11.rs20) obs p k₀' RF pick)
    (hx : ∀ pick, Pick.Redraw pick → PtNoXViol (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20)
      obs pick)
    (hloc : ∀ pick, Pick.Redraw pick → PtNoLocUnsup (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20)
      obs pick) :
    ptMod.SafeThreadsDefault ptMod.aa obs {} 2 [] :=
  peterson_sc_safe hseq hreal hfree hdrf hsim hsimU hx hloc

end Chain

/-! ## RC11 under the race rule -/

section Rule

variable {O : Type} (obs : Event → Option O) {σ' μ' ε' E' C' R' : Type}
  {p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode)}
  {k₀' : Cfg σ' μ' E' C' R'}

/-- The LLVM binding to RC11 over `rs20` before the race rule, bytes starting poison. -/
abbrev ptRC11 : Binding BReq Empty Event ByteMode ByteLoc Byte O :=
  llvmBinding (llvmModel (BIx.rc11 RC11.rs20)) RaceRule.none obs

/-- The logs RC11 under the rule judges at `pick`. -/
abbrev ptRuleLogs (pick : Pick) :=
  ((ptRC11 obs).raceVal RC11.rs20 poisonRead).SafeLogs (tprogG (H := GMem pick) {} ptMod)
    (gThreadsInit pick (entrySetup ptMod 2 []) ptMod.spawns)

/-- What the rule's DRF-SC gives a judged log: race-free, and SC. -/
abbrev ptRuleRF (L : List (Ev Event BAcc)) : Prop :=
  ((ptRC11 obs).graph L).RaceFreeA RC11.rs20 ∧
    (InitConv.init llvmInit).ScOn (fun _ => ¬ False) ((ptRC11 obs).graph L)

/-- **The race freedom of the SC executions under the rule** (named hypothesis, `CjScRuleFree`). -/
def PtScRuleFree (pick : Pick) : Prop :=
  ScRuleGateFreeA ((ptRC11 obs).LogLabs (ptRuleLogs obs pick)) (fun _ _ => False) (.init llvmInit)
    RC11.rs20 poisonRead ((InitConv.init llvmInit).rc11 RC11.rs20).cons

/-- **The fragment's conditions on each judged log** (named hypothesis, `CjRuleFrag`): every
atomic, releasing or acquiring access or fence is SC. The module's atomic instructions are all
`seq_cst` (the `#guard` above); spawns and joins are not accesses [inferred]. -/
def PtRuleFrag (pick : Pick) : Prop :=
  ∀ L, ptRuleLogs obs pick L → ((ptRC11 obs).raceVal RC11.rs20 poisonRead).WCons L →
    (ptRC11 obs).RuleFrag (.init llvmInit) RC11.rs20 poisonRead (fun _ => false)
      (fun _ _ => False) L

/-- **`peterson_sc_mutex` under RC11 and the race rule**: every consistent run is race-free (races
of either kind) and SC, from the two links of the rule's race step alone
(`Binding.consRF_of_ruleA`). -/
theorem peterson_sc_mutex_rule (pick : Pick) (hrule : PtScRuleFree obs pick)
    (hfrag : PtRuleFrag obs pick) :
    ConsRF Binding.notWrite Binding.notAccess
      ((ptRC11 obs).raceVal RC11.rs20 poisonRead).wholeModel (tprogG (H := GMem pick) {} ptMod)
      (gThreadsInit pick (entrySetup ptMod 2 []) ptMod.spawns) (ptRuleRF obs) :=
  Binding.consRF_of_ruleA (.init llvmInit) (fun _ _ => False) rfl rs20_lock rs20_rule hrule hfrag

/-- **The safety claim under RC11 and the race rule** (`Binding.safe_of_chain_rule`, safety under
the model alone, which is safety under LLVM's whole-run judgement, `LlvmSafe.of_safe`), its links at
every redrawable pick (`Pick.Redraw`, the ones the claim ranges over). -/
theorem peterson_sc_safe_rule (hseq : PtSeqSafe p k₀')
    (hrule : ∀ pick, Pick.Redraw pick → PtScRuleFree obs pick)
    (hfrag : ∀ pick, Pick.Redraw pick → PtRuleFrag obs pick)
    (hsim : ∀ pick, Pick.Redraw pick → PtSim ((llvmModel (BIx.rc11 RC11.rs20)).raceVal RC11.rs20 poisonRead)
      (llvmRaceRule RC11.rs20) obs p k₀' (ptRuleRF obs) pick)
    (hsimU : ∀ pick, Pick.Redraw pick → PtSimUnsupported
      ((llvmModel (BIx.rc11 RC11.rs20)).raceVal RC11.rs20 poisonRead) (llvmRaceRule RC11.rs20) obs
      p k₀' (ptRuleRF obs) pick)
    (hx : ∀ pick, Pick.Redraw pick → PtNoXViol ((llvmModel (BIx.rc11 RC11.rs20)).raceVal RC11.rs20
      poisonRead) (llvmRaceRule RC11.rs20) obs pick)
    (hloc : ∀ pick, Pick.Redraw pick → PtNoLocUnsup ((llvmModel (BIx.rc11 RC11.rs20)).raceVal RC11.rs20
      poisonRead) (llvmRaceRule RC11.rs20) obs pick) :
    ptMod.SafeThreads ptMod.aa
      ((llvmModel (BIx.rc11 RC11.rs20)).raceVal RC11.rs20 poisonRead) (llvmRaceRule RC11.rs20) obs
      {} 2 [] :=
  ⟨rfl, pt_noForeignLimits, pt_noProgressDuties, fun pick hpk => LlvmSafe.of_safe
    (Binding.safe_of_chain_rule (b := ptRC11 obs) (keep' := fun _ => true) (drop' := fun _ => true)
      (Mdl' := fun _ => True) (.init llvmInit) (fun _ _ => False) rfl rs20_lock rs20_rule
      hseq.1 hseq.2 (hrule pick hpk) (hfrag pick hpk) (hsim pick hpk) (hsimU pick hpk)
      fun _ _ h => h.elim) (hx pick hpk) (hloc pick hpk)⟩

end Rule

end CaseStudies.F8.Peterson
