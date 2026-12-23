import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.Tests.CaseStudies.Kit.Refute.Refute

/-!
# F9 `write_only_race`: a write/write race nobody reads (`wor_ubfree`)

```c
int x;
static void *w(void *p) { x = 1; return 0; }
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, w, 0);
  x = 2;
  pthread_join(t, 0);
  printf("done\n");
  return 0;
}
```

The module below is this C program's. The card's file, `bench/cases/f9/ll/write_only_race.O0.ll`
(clang 23.1.5, `-O0 -disable-O0-optnone`, then `mem2reg`), differs: its `main` creates the thread
through `create_thread`, which aborts when `pthread_create` fails, so the UB of a failing create
below (`wor_not_safeThreads`, `wor_threadsUB`) is this module's, not that file's. Card
`bench/cases/f9/write_only_race.yaml`. Functions: 0 `@main`, 1 `@w`. Both module conditions of
`Module.SafeThreads` hold (`#guard`s below).

**Does LLVM's safety judgement ask more race freedom than LangRef?** Not by itself:
* it does not read its race rule (`wor_safeThreads_race_indep`, by `Iff.rfl`): `LlvmSafe` asks of
  the runs LLVM's whole-run judgement accepts (the model, address reuse and `nofree` on the graph)
  no UB, no `unsupported` fault, no parameter clause broken across threads and no localized read
  GlobalOpt can tell, never `Binding.Racy`; a race is UB only in `BehavesW`'s `race` case, which the
  judgement does not use;
* at LLVM's default (`SafeThreadsDefault`, the race rule `SplitModel.raceVal`) the rule constrains
  only a read that races or may see racing writes (`Graph.RaceValOk`, `Graph.RacyRead` asks
  `G.isR r`); no instruction reads `@x`, so the rule is the base model on these runs
  (`Graph.raceValOk_iff`), as LangRef says (`c46feed:4138-4161`);
* the chain closes it without race freedom (`wor_safe_of_simAll`: `Free` and `RF` trivial), the
  whole weight then on a simulation of every consistent run, racy ones included (`WorSimAll`).
The route of `LLVM2Lean/Tests/IR/Concurrency/EndToEnd.lean` (`cj_safe`) does ask race freedom: `SeqProof`
with `CjRealizes` gives `ScFree (RaceFreeA rs20)` (`PSpec.scRaceFreeA_modes`), false for this
program's SC executions (the two stores to `@x` are unordered by happens-before), so for a faithful
`p` its hypotheses cannot hold together [inferred]. That route over-approximates; the judgement
does not.

**The judgement is false for this module anyway** (`wor_not_safeThreads`), for a reason that has
nothing to do with races: `pthread_create` may fail (`IR/Concurrency/ThreadLib.lean`, `threadCall`:
the thread's oracle chooses, `EAGAIN`, an unspecified value at `*t`, the oracle's), the program
does not test its result, so `%0 = load i64, ptr %t` reads that value (`0` on this run) and
`pthread_join` of it is UB ("pthread_join: 0 is no thread's id"). The run: main alone, 40 pool
steps at most, 47 events of thread `[]`.
Two hypotheses: the run's evaluation (`worFailB = true`, checked by `#guard`; the kernel does not
reduce the guessing heap's read at step 9), and the acceptance of that one-thread log by LLVM's
whole-run judgement (`WorFailAccepted`, `llvmWhole`). Under POSIX the failure is allowed, so this
is UB LangRef and C agree on, not an over-report: the card's `ub-free` assumes `pthread_create`
succeeds, which `SafeThreads` (every oracle) cannot assume. The faulting move, `pthread_join`'s
step, logs nothing (`worFailStepB`, the run's first 12 steps and the faulting step evaluated
apart), so every reading of what a faulting move keeps judges it alike: the UB is the exact verdict
(`wor_threadsUB`, `Module.ThreadsUB`), not a report of one reading only. With the zero oracle the run reaches
`printf` instead, `unsupported` over the guessing heap (`LHeap.wholeL = none`), the other way
`SafeThreads` fails here (`CjSimUnsupported`'s failure).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

namespace CaseStudies.F9.WriteOnlyRace

ll_def worMod "; ModuleID = 'll/write_only_race.O0raw.ll'
source_filename = \"src/write_only_race.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@x = dso_local global i32 0, align 4
@.str = private unnamed_addr constant [6 x i8] c\"done\\0A\\00\", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef @w, ptr noundef null)
  store i32 2, ptr @x, align 4
  %0 = load i64, ptr %t, align 8
  %call1 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %call2 = call i32 (ptr, ...) @printf(ptr noundef @.str)
  ret i32 0
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define internal ptr @w(ptr noundef %p) #0 {
entry:
  store i32 1, ptr @x, align 4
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

#guard worMod.funcs[0]!.name == "main"
#guard worMod.funcs[1]!.name == "w"
#guard worMod.spawns
#guard worMod.noForeignLimits
-- No activation takes an id (`Module.rootsNoParam`): the runs log no mark the clauses across threads
-- read.
#guard worMod.rootsNoParam
#guard worMod.noProgressDuties

theorem wor_noForeignLimits : worMod.noForeignLimits = true := by decide

theorem wor_noProgressDuties : worMod.noProgressDuties = true := by decide

/-! ## The judgement does not read its race rule -/

/-- **`SafeThreads` is the same judgement at every race rule**: `LlvmSafe` reads the
binding's model, the graph's judgements and the program, never `race`. -/
theorem wor_safeThreads_race_indep {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O)
    (r r' : LlvmRule O) (obs : Event → Option O) (cfg : SemCfg) (T : AATable) :
    worMod.SafeThreads T sm r obs cfg 0 [] ↔ worMod.SafeThreads T sm r' obs cfg 0 [] :=
  Iff.rfl

/-! ## The chain without race freedom -/

section Chain

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O) {σ' μ' ε' E' C' R' M' : Type} (p : Prog σ' μ' ε' E' C' R' M')
  (k₀' : Cfg σ' μ' E' C' R') (keep' drop' : Ev E' M' → Bool) (Mdl' : RunModel (Ev E' M'))

/-- **The simulation of every consistent run that reports UB** (named hypothesis; `CjSim` with `RF`
trivial): racy runs included, which `CjSim` leaves out. -/
def WorSimAll (pick : Pick) : Prop :=
  SimUB Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel (fun _ => True)
    (tprogG (H := GMem pick) {} worMod) (gThreadsInit pick (entrySetup worMod 0 []) worMod.spawns)
    keep' drop' Mdl' p k₀'

/-- **The same for the runs that end `unsupported`** (named hypothesis; `CjSimUnsupported` with
`RF` trivial). False today: the zero oracle's run ends `unsupported` at `printf`. -/
def WorSimAllUnsupported (pick : Pick) : Prop :=
  SimFault .unsupported Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel
    (fun _ => True) (tprogG (H := GMem pick) {} worMod)
    (gThreadsInit pick (entrySetup worMod 0 []) worMod.spawns) keep' drop' Mdl' p k₀'

/-- **No consistent run violates a parameter's clause across threads** (named hypothesis,
EndToEnd's `CjNoXViol`; `NoXViol`, `IR/Concurrency/Bind/XThread.lean`). The module roots no
parameter (`Module.rootsNoParam`, `#guard` above), so no step logs a parameter mark or a window,
and no graph of its runs violates (`not_xviol_of_noMarks`); closed by
`CaseStudies.ThreadWalk.WriteOnlyRace.wor_noXViol` (`noXLink_of_rootsNoParam`: no activation takes an
id, so no move logs either mark). -/
def WorNoXViol (pick : Pick) : Prop :=
  NoXViol sm race obs (tprogG (H := GMem pick) {} worMod)
    (gThreadsInit pick (entrySetup worMod 0 []) worMod.spawns)

/-- **No localized run has a read GlobalOpt's localization can tell** (named hypothesis,
`NoLocUnsup`, `IR/Concurrency/Bind/LocViol.lean`). No function runs on two threads at once (`@w`
spawned once, `@main` on the main thread only, neither calling the other), so no two windows of one
function overlap across threads; closed by `CaseStudies.ThreadWalk.WriteOnlyRace.wor_noLocUnsup`
(`noLocLink_of_oneThreadFns`: one thread per function and whole accesses, with no hypothesis on
happens-before). -/
def WorNoLocUnsup (pick : Pick) : Prop :=
  NoLocUnsup sm race obs (tprogG (H := GMem pick) {} worMod)
    (gThreadsInit pick (entrySetup worMod 0 []) worMod.spawns)

variable {sm race obs p k₀' keep' drop' Mdl'}

/-- **The claim from a safe sequential program and the simulations of all consistent runs**: no
race freedom, no DRF-SC, no realizability. Safety under the model alone, which is safety under
LLVM's whole-run judgement (`LlvmSafe.of_safe`) given no run violating a parameter's clause across
threads (`WorNoXViol`) and no localized run GlobalOpt's localization can tell (`WorNoLocUnsup`),
each at every redrawable pick (`Pick.Redraw`, the ones the claim ranges over). -/
theorem wor_safe_of_simAll (hseq : ∀ po, ¬ ReportsJ (Judge.ubAlways keep' drop' p po) Mdl' p po k₀')
    (hseqU : NoFault .unsupported keep' drop' Mdl' p k₀')
    (hsim : ∀ pick, Pick.Redraw pick → WorSimAll sm race obs p k₀' keep' drop' Mdl' pick)
    (hsimU : ∀ pick, Pick.Redraw pick → WorSimAllUnsupported sm race obs p k₀' keep' drop' Mdl' pick)
    (hx : ∀ pick, Pick.Redraw pick → WorNoXViol sm race obs pick)
    (hloc : ∀ pick, Pick.Redraw pick → WorNoLocUnsup sm race obs pick)
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    worMod.SafeThreads worMod.aa sm race obs {} 0 [] :=
  ⟨rfl, wor_noForeignLimits, wor_noProgressDuties, fun pick hpk => LlvmSafe.of_safe
    ⟨no_reports_ubAlways_of_sim hseq (hsim pick hpk) (ConsRF.of_model fun _ _ => trivial),
      NoFault.of_sim hseqU (hsimU pick hpk) (ConsRF.of_model fun _ _ => trivial),
      Binding.NoGraphErr.of_allowed hrule fun _ _ h => h.elim⟩ (hx pick hpk) (hloc pick hpk)⟩

end Chain

/-! ## The refutation: `pthread_create` fails -/

/-- **The oracle**: `main`'s twenty-fourth internal choice (position `23`), `pthread_create`'s, is `1`:
the call fails with `EAGAIN`; every other choice and the scheduler answer `0`. -/
def poFail : POrc :=
  POrc.ofList (fun t => if t = .root then (List.replicate 23 0 ++ [1], []) else ([], [])) []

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
def worFailRun :=
  runN (tprogG (H := GMem pickSCO) {} worMod) poFail 40
    (0, gThreadsInit pickSCO (entrySetup worMod 0 []) worMod.spawns)

/-- The run ends at `main`'s fault, UB at `pthread_join` of `0`, the unspecified value the failing call left at `*t`. -/
def worFailB : Bool :=
  match worFailRun with
  | .ret _ (.inr (.error (i, .err (.ub w)), _)) => i == .root && w == "pthread_join: 0 is no thread's id"
  | _ => false

-- Its log: 47 events, all of the main thread (`@x` and `@.str` set up, `x = 2` after its liveness
-- read, the read of `%t`).
#guard match worFailRun with
  | .ret l (.inr (.error (_, .err (.ub _)), _)) => l.length == 47 && l.all (·.1 == .root)
  | _ => false

-- The run's evaluation (compiled; the kernel stops at step 9, the first read of the guessing heap,
-- so `wor_not_safeThreads` takes it as a hypothesis, as `LLVM2Lean/Tests/IR/Concurrency/Bind/Letter.lean`'s
-- `race_reportsTU` does).
#guard worFailB

/-- **LLVM's whole-run judgement accepts the failing run's log** (named hypothesis, `llvmWhole`): a
log of the main thread alone, every read of an uninitialised byte sourceless. The model's part is
true of SC, RC11 and coherence-only [inferred]; no decision procedure for a binding's model on a
concrete log is in the library. The graph's judgements of address reuse and `nofree` accept every
log the guessing heap writes today, which holds no allocation marker, no write of an end byte and
no `nofree` fence (`Bind/Judge.lean`). -/
def WorFailAccepted {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : Event → Option O) : Prop :=
  ∀ l o, worFailRun = .ret l o → llvmWhole sm race obs (.fin l)

/-- **`write_only_race` is not safe for LLVM's judgement** (refuted): the run where
`pthread_create` fails reaches UB at `pthread_join` (`h`, the run's evaluation, which `#guard
worFailB` checks), for every model whose judgement accepts its one-thread log (`hacc`). -/
theorem wor_not_safeThreads {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (h : worFailB = true)
    (hacc : WorFailAccepted sm race obs) {T : AATable} :
    ¬ worMod.SafeThreads T sm race obs {} 0 [] := by
  unfold worFailB at h
  split at h
  · next l i w k' hrun =>
    exact Kit.Refute.not_safeThreads_of_runN pickSCO pickSCO_redraw poFail hrun rfl (hacc _ _ hrun)
  · cases h

/-! ## The UB is the exact verdict: every reading reports it -/

/-- **The faulting step, apart**: the run's first 12 pool steps, then `main`'s step, UB at
`pthread_join` of `0`, which logs no event, so no reading of what a faulting move keeps drops any of
it. -/
def worFailStepB : Bool :=
  match runN (tprogG (H := GMem pickSCO) {} worMod) poFail 12
      (0, gThreadsInit pickSCO (entrySetup worMod 0 []) worMod.spawns) with
  | .ret _ (.inl y) =>
    match poolStep (tprogG (H := GMem pickSCO) {} worMod) poFail y with
    | .ret l₂ (.inr (.error (i, .err (.ub w)), _)) =>
      i == .root && w == "pthread_join: 0 is no thread's id" && l₂.isEmpty
    | _ => false
  | _ => false

-- The split's evaluation (compiled).
#guard worFailStepB

/-- **`write_only_race` has UB under every reading** (`Module.ThreadsUB`): the run where
`pthread_create` fails reaches UB at `pthread_join`, whose step logs nothing (`h`, the split's
evaluation, which `#guard worFailStepB` checks), for every model whose judgement accepts the run's
one-thread log (`hacc`, on the 40-step run, which ends with the same events). The UB is not the
race's: the program's write/write race is not UB (module doc). -/
theorem wor_threadsUB {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (h : worFailStepB = true)
    (hacc : WorFailAccepted sm race obs) :
    worMod.ThreadsUB sm race obs {} 0 [] := by
  unfold worFailStepB at h
  split at h
  · next l₁ y hrun =>
    split at h
    · next l₂ i w k' hs =>
      have hl₂ : l₂ = [] := by simp at h; exact h.2
      subst hl₂
      obtain ⟨j, k⟩ := y
      have h40 : worFailRun = .ret (l₁ ++ []) (.inr (.error (i, .err (.ub w)), k')) :=
        Kit.Refute.runN_add_of_inr (Kit.Refute.runN_succ_of_step hrun hs) 27
      exact Kit.Refute.threadsUB_of_runN_step pickSCO pickSCO_redraw poFail hrun hs rfl rfl (hacc _ _ h40)
    · cases h
  · cases h

end CaseStudies.F9.WriteOnlyRace
