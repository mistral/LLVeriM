import LLVM2Lean.Tests.CaseStudies.Kit.Threads.Threads

/-!
# `create_join` (family F7), target `cj_safe`: refuted at B1, the chain carried with its links

```c
int g;
static void *worker(void *arg) { g = 42; return 0; }
int main(void) { pthread_t t; pthread_create(&t, 0, worker, 0); pthread_join(t, 0);
  printf("g = %d\n", g); return g; }
```

The module below is this C program's, `LLVM2Lean/Tests/IR/Concurrency/EndToEnd.lean`'s `cjMod` up to
its `!llvm.ident` string. The card's file, `bench/cases/f7/ll/create_join.O0nfl.ll` (clang 23.1.5,
`-O0 -fno-finite-loops`), differs: its `main` creates the thread through `create_thread`, which
aborts when `pthread_create` fails. Card `bench/cases/f7/create_join.yaml`. Functions: 0 `@main`, 1
`@worker`.

**The claim** (`CjSafe`): `Module.SafeThreads` of `main`'s call. Both module conditions hold
(`cj_noForeignLimits`, `cj_noProgressDuties`).

**Refuted, by a run.** The judgement's second conjunct asks that no run LLVM's whole-run judgement
accepts (`llvmWhole`) end `unsupported`, and over the guessing heap `printf` is `unsupported`
(`wholeMem_gmem`: the heap is not the whole memory). At the redrawable SC choice function
`pickSCO` (`pickSCO_redraw`; the judgement ranges over redrawable picks, `Pick.Redraw`) and the
zero oracles, where it runs as `pickSC`, the run spawns, joins, loads `g` and ends `unsupported` at
`printf` after 50 memory events (`#guard` below);
`pickSC` reads every byte from the log's last write, so the run's log is the SC execution of an
SC interleaving [inferred]. LLVM's safety judgement does not hold of such a module (docs: limits,
"Unproved links for threaded programs"; memory model and atomic orderings, "Safety of a threaded
run"). The refutation as a theorem (`cj_not_safe`) takes the run as a named hypothesis
(`CjUnsupportedRun`): its two halves are missing from the library, the run's equation (the kernel
does not reduce `runN` of a threaded module past a child's first steps; `CaseStudies.Kit.Threads`)
and its log's acceptance by `llvmWhole`: its consistency (no decision procedure for `Binding.WCons`
outside `Tests`, where `LLVM2Lean/Tests/IR/Concurrency/Bind/Key.lean`'s `cgB` decides it for
`llvmSC`), and the graph's judgements of address reuse and `nofree`, decidable when the model's
happens-before is (`Binding.decAddrOk`, `decLlvmNofreeOk`).

**The chain, carried** (`cj_safe`, `cj_consRF`): EndToEnd's chain over this module, its links named
as there (`SeqProof`, `CjRealizes`, `CjDrfSc`, `CjSim`, `CjSimUnsupported`). With the run, the
links are inconsistent (`cj_links_refuted`): `SeqProof` gives the sequential program no
`unsupported` end, so `CjSimUnsupported` cannot hold while a run LLVM's judgement accepts reaches
`printf`.
`cj_safe` holds vacuously at B1; `cj_consRF` (race freedom of the consistent runs) does not depend
on `CjSimUnsupported` and stays meaningful.

**Runs** (`#guard`): over the SC pool every schedule tried exits `42`.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races CaseStudies.Kit.Threads

ll_def CaseStudies.F7.CreateJoin.cjMod "; ModuleID = 'll/create_join.O0nflraw.ll'
source_filename = \"src/create_join.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [8 x i8] c\"g = %d\\0A\\00\", align 1
@g = dso_local global i32 0, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef @worker, ptr noundef null)
  %0 = load i64, ptr %t, align 8
  %call1 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  %1 = load i32, ptr @g, align 4
  %call2 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %1)
  %2 = load i32, ptr @g, align 4
  ret i32 %2
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define internal ptr @worker(ptr noundef %arg) #0 {
entry:
  store i32 42, ptr @g, align 4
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

namespace CaseStudies.F7.CreateJoin

#guard cjMod.funcs[0]!.name == "main"
#guard cjMod.spawns
#guard cjMod.noForeignLimits
-- No activation takes an id (`Module.rootsNoParam`).
#guard cjMod.rootsNoParam
#guard cjMod.noProgressDuties

theorem cj_spawns : cjMod.spawns = true := by decide
theorem cj_noForeignLimits : cjMod.noForeignLimits = true := by decide
theorem cj_noProgressDuties : cjMod.noProgressDuties = true := by decide

-- The runs: the SC pool exits 42 under every schedule tried; the guessing heap at `pickSCO`
-- (redrawable; at the zero oracles it runs as `pickSC`) ends `unsupported` at `printf`, under every
-- schedule tried.
#guard scEnd cjMod 0 (fun _ => 0) 400 == "exit 42 by 0"
#guard (List.range 40).all fun s => scEnd cjMod 0 (rnd s) 400 == "exit 42 by 0"
#guard gEnd pickSCO cjMod 0 (fun _ => 0) 400 ==
  "unsupported in 0: printf: the heap is not the whole memory, 57 memory events"
#guard (List.range 12).all fun s => (gEnd pickSCO cjMod 0 (rnd s) 400).startsWith
  "unsupported in 0: printf"

section Claim

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- **The claim** (`cj_safe`): `main`'s call is safe for `llvmBinding sm race obs`. -/
abbrev CjSafe : Prop := cjMod.SafeThreads cjMod.aa sm race obs {} 0 []

/-- **The run that refutes it** (named hypothesis; `#guard` above): at `pick`, a run LLVM's
whole-run judgement accepts (`llvmWhole`) that ends `unsupported` (at `printf`). Closed by a
kernel-reducible pool run with its adequacy (`runN_sound` gives the rest), a decision procedure for
`WCons` under the binding, and the graph's judgements decided on the run's log. -/
abbrev CjUnsupportedRun (pick : Pick) : Prop := UnsupportedRun cjMod 0 [] sm race obs pick

/-- **`cj_safe` is refuted** by such a run at a redrawable `pick` (`Pick.Redraw`, the ones the
claim ranges over), such as `pickSCO` (`#guard` above). -/
theorem cj_not_safe {pick : Pick} (hpk : Pick.Redraw pick) (h : CjUnsupportedRun sm race obs pick) :
    ¬ CjSafe sm race obs :=
  not_safeThreads_of_unsupportedRun hpk h

end Claim

section Chain

open FVM.Memory FVM.Memory.MemModel

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O) {σ' μ' ε' E' C' R' : Type} {Blk Cell Info Γ : Type}
  {Op : Type → Type} {Err' : Type} [MemModel μ' Blk ByteLoc Cell Info Γ Op Err']
  (p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode))
  (k₀' : Cfg σ' μ' E' C' R') (obs' : E' → Option O) (src : Sourceless)
  (RF : List (Ev Event BAcc) → Prop)

/-- EndToEnd's `CjRealizes`, over this module. -/
abbrev CjRealizes (pick : Pick) : Prop := Realizes cjMod 0 [] sm race obs p k₀' obs' src pick
/-- EndToEnd's `CjDrfSc`, over this module. -/
abbrev CjDrfSc (pick : Pick) : Prop := DrfSc cjMod 0 [] sm race obs src RF pick
/-- EndToEnd's `CjSim`, over this module. -/
abbrev CjSim (pick : Pick) : Prop := Sim cjMod 0 [] sm race obs p k₀' RF pick
/-- EndToEnd's `CjSimUnsupported`, over this module. -/
abbrev CjSimUnsupported (pick : Pick) : Prop := SimUnsupported cjMod 0 [] sm race obs p k₀' RF pick
/-- **No localized run has a read GlobalOpt's localization can tell** (named hypothesis,
`NoLocUnsup`, `IR/Concurrency/Bind/LocViol.lean`; the kit's `NoLocLink` over this module). No
function runs on two threads at once (`@worker` spawned once, not called from `@main`), so no two
windows of one function overlap across threads; closed by
`CaseStudies.ThreadWalk.CreateJoin.cj_noLocUnsup` (`noLocLink_of_oneThreadFns`: one thread per
function and whole accesses, with no hypothesis on happens-before). -/
abbrev CjNoLocUnsup (pick : Pick) : Prop := NoLocLink cjMod 0 [] sm race obs pick

variable {sm race obs p k₀' obs' src RF}

/-- **Race freedom of the consistent runs** (EndToEnd's `cj_consRF`), from `SeqProof`,
`CjRealizes`, `CjDrfSc`. -/
theorem cj_consRF (hp : SeqProof p k₀') (pick : Pick)
    (hreal : CjRealizes sm race obs p k₀' obs' src pick) (hdrf : CjDrfSc sm race obs src RF pick) :
    ConsRF Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) {} cjMod) (gThreadsInit pick (entrySetup cjMod 0 []) cjMod.spawns)
      RF :=
  consRF_of_links hp pick hreal hdrf

/-- **`cj_safe` through the chain** (EndToEnd's `cj_safe`), the links named at every redrawable
pick (`Pick.Redraw`, the ones the claim ranges over). Vacuous at B1: see `cj_links_refuted`. -/
theorem cj_safe (hp : SeqProof p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → CjRealizes sm race obs p k₀' obs' src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → CjDrfSc sm race obs src RF pick)
    (hsim : ∀ pick, Pick.Redraw pick → CjSim sm race obs p k₀' RF pick)
    (hsimU : ∀ pick, Pick.Redraw pick → CjSimUnsupported sm race obs p k₀' RF pick)
    (hx : ∀ pick, Pick.Redraw pick → NoXLink cjMod 0 [] sm race obs pick)
    (hloc : ∀ pick, Pick.Redraw pick → CjNoLocUnsup sm race obs pick)
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    CjSafe sm race obs :=
  safeThreads_of_links rfl cj_noForeignLimits cj_noProgressDuties hp hreal hdrf hsim hsimU hx hloc
    hrule

/-- **The links are inconsistent with the run**: `SeqProof`, `CjRealizes`, `CjDrfSc` and
`CjSimUnsupported` at `pick` exclude a run LLVM's judgement accepts that ends `unsupported`
there. -/
theorem cj_links_refuted (hp : SeqProof p k₀') {pick : Pick}
    (hreal : CjRealizes sm race obs p k₀' obs' src pick) (hdrf : CjDrfSc sm race obs src RF pick)
    (hsimU : CjSimUnsupported sm race obs p k₀' RF pick)
    (hrun : CjUnsupportedRun sm race obs pick) : False :=
  links_refuted hp hreal hdrf hsimU hrun

end Chain

end CaseStudies.F7.CreateJoin
