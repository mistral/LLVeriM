import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.IR.Concurrency.Bind.LogShape
import LLVM2Lean.IR.Concurrency.Bind.Poison
import LLVM2Lean.IR.Concurrency.Bind.Ticks

/-!
# `create_join` end to end: the chain to LLVM's safety judgement, its links named

The smallest threaded program of the corpus (`threads/ll/create_join.O0.ll`: `main` spawns
`@worker`, which stores `42` into the global `@g`; `main` joins it, prints `@g` and returns it),
from its parsed module to LLVM's safety judgement (`Module.SafeThreads`), one theorem per step of
the proof, each missing link a named hypothesis. The test pins the statements of the chain; no
link is proved here.

**The route pinned.** The claim is proved through the Core chain from a proof of the sequential
program (`Binding.safe_of_chain_guarded`, at every redrawable choice function by
`Module.safeThreads_of_chain_guarded`): a `PSpec` of a program over a memory that logs LLVM's byte
accesses, with the guard discipline, gives that program's freedom from UB and from `unsupported`
ends and the race freedom of the SC executions its runs realize; with the realizability and DRF-SC,
the judged runs are race-free; the simulations of the guessing heap's runs that report UB or end
`unsupported` by the sequential program's give the claim. The other route, through the whole-run
→ in-order bridge, is shown at its first step on this module (`cj_whole_iff_inorder`,
`cj_inorder_of_report`); its two links, the closure of `tprogG`'s runs under whole-move
re-orderings (`CjStopClosed`) and the bridge from a report of the safety judgement
(`ReportsJ (Judge.ubAlways notWrite notAccess p po)`) to
a truncating one (`CjLetterInOrder`), are not on the claim's route: re-ordering a guessing run
into the order of an SC execution is part of the simulation's proof.

**The steps.**
0. The module, from its text (`ll_def`); the module conditions the theorems use, decided
   (`#guard`).
1. The claim (`CjSafe`), and its form over the guessing heap's default start (`cjSafe_iff`).
2. The whole-run → in-order bridge under SC (`cj_whole_iff_inorder`, the route not taken).
3. Race freedom of the consistent runs (`cj_consRF`): from the race freedom the proof of the
   sequential program gives, its runs' realizing the SC executions of the judged logs
   (`CjRealizes`), and DRF-SC for the model over those logs (`CjDrfSc`).
4. The proof of the sequential program (`SeqProof`): a `PSpec` with the guard discipline.
5. The transfer through the simulations (`CjSim` for UB, `CjSimUnsupported` for the runs that end
   `unsupported`), with no run violating a parameter's clause across threads (`CjNoXViol`) and no
   localized run GlobalOpt's localization can tell (`CjNoLocUnsup`), to the claim (`cj_safe`); at
   LLVM's default (`cj_safe_default`).
6. For RC11 under the race rule, the race step through DRF-SC under the rule (`cj_safe_rule`,
   `Binding.safe_of_chain_rule`): no realizability and no plain DRF-SC link, but the race freedom
   of the SC executions under the rule (`CjScRuleFree`) and the fragment's conditions on each judged
   log (`CjRuleFrag`).

**The links** (each a named hypothesis; the docstring says what closes it):
* `SeqProof`: the local triples per machine step, with the guard discipline;
* `CjRealizes`: `Realizes` for an LLVM program;
* `CjDrfSc`: DRF-SC for the binding's model over the judged logs, from the race freedom of their
  plain SC executions, which no theorem states over a set of logs; at the default it rests on
  DRF-SC for the default model;
* `CjScRuleFree`, `CjRuleFrag` (RC11 under the rule): the race freedom of the SC executions under
  the rule, and the fragment's conditions;
* `CjSim`: the simulation from the guessing heap to the sequential one;
* `CjSimUnsupported`: the same for the runs that end `unsupported`, which needs the guessing heap to
  support `printf` and the other steps that act on the whole memory;
* `CjNoXViol`: no consistent run's graph violates a parameter's clause across threads (`NoXViol`);
  the module roots no parameter, so its runs log no mark the clauses read;
* `CjNoLocUnsup`: no localized run has a read GlobalOpt's localization can tell (`NoLocUnsup`);
  no function runs on two threads at once, so `noLocLink_of_oneThreadFns` closes it
  (`EndToEndLinks.lean`'s `e2e_noLocUnsup`);
* `CjStopClosed`, `CjLetterInOrder`: the links of the other route (the first the bridges'
  hypothesis; the second has no Core counterpart for any model), the second over
  the claim's judgement `llvmWhole` on both sides. Through the relabelled bridge
  (`cj_inorder_relabel`) `CjStopClosed` gives way to the draws from every shared part
  (`Prog.RedrawOn`; it holds over a redrawable pick, `tprogG_redrawOn`) and the moves' acyclicity
  with the fault last along `po ∪ rf` and an order of address reuse (`hA`,
  `Binding.BlockAcyclicLive`), each a hypothesis; the graph judgements carry over by themselves
  (`hbLocal_llvmSC`). With `CjLetterInOrder` it closes that route from a report of the claim to an
  in-order one under `llvmRun` as a chain of named hypotheses (`cj_inorder_of_report_relabel`).
* The sequential program itself (`p`, a parameter): no LLVM program over a memory that logs the
  byte accesses (`Concurrency.Access ByteLoc Byte ByteMode`) exists; the logging SC heap logs
  access labels (`LogMem`, `LogEv`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.EndToEnd

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-! ## Step 0: the module -/

ll_def cjMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [8 x i8] c\"g = %d\\0A\\00\", align 1
@g = dso_local global i32 0, align 4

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
!4 = !{!\"Homebrew clang version 23.1.5\"}
"

-- Function `0` is `main`, the entry `entrySetup cjMod 0 []` calls.
#guard cjMod.funcs[0]!.name == "main"
-- The module spawns, so the guessing heap's start is its default (`gThreadsInit`'s `spawns`).
#guard cjMod.spawns
-- The predicate of the bridges' step shapes (`Module.logOk`, `ModOk`).
#guard cjMod.logOk
-- No thread-library function of this module that spawns carries the function's `nofree`
-- (`Module.noForeignLimits`).
#guard cjMod.noForeignLimits
-- No activation takes an id (`Module.rootsNoParam`): no definition's parameter is rooted, at the
-- default and the exact configurations, and no definition or call site has a `memory(...)` that
-- tells `argmem` apart, so no step logs a window, a parameter mark or a root mark
-- (`Bind/XThread.lean`).
#guard cjMod.rootsNoParam
-- No function, declaration or call site owes progress (`Module.noProgressDuties`).
#guard cjMod.noProgressDuties

theorem cj_spawns : cjMod.spawns = true := by decide

theorem cj_logOk : cjMod.logOk = true := by decide

theorem cj_noForeignLimits : cjMod.noForeignLimits = true := by decide

theorem cj_noProgressDuties : cjMod.noProgressDuties = true := by decide

/-! The function's own `nofree` in a module that spawns passes `Module.noForeignLimits` on a
defined function and on a built-in's declaration: their activations log their entries and exits,
which the graph's `nofree` judgement judges across threads. On a call site that may reach the thread
library it fails (`Module.hasThreadNofree`): the library's steps do not log an activation around
`pthread_join`'s synchronisation. Without the spawn it passes. -/

/-- `cjMod` with `nofree` on the defined function `@worker`. -/
def cjNofreeFn : Module :=
  { cjMod with
    funcs := cjMod.funcs.modify 1 fun fn => { fn with attrs := { fn.attrs with nofree := true } } }

/-- `cjMod` with `nofree` on the declaration `@printf`. -/
def cjNofreeDecl : Module :=
  { cjMod with
    decls := cjMod.decls.map fun d =>
      if d.name == "printf" then { d with attrs := { d.attrs with nofree := true } } else d }

/-- `cjMod` with `nofree` on `main`'s call sites. -/
def cjNofreeSite : Module :=
  { cjMod with
    funcs := cjMod.funcs.modify 0 fun fn =>
      { fn with blocks := fn.blocks.map fun b =>
        { b with insts := b.insts.map fun i => match i with
          | .call c => .call { c with attrs := { c.attrs with nofree := true } }
          | i => i } } }

/-- `cjNofreeFn` without the declaration of `pthread_create`: one thread. -/
def cjNofreeOne : Module :=
  { cjNofreeFn with decls := cjNofreeFn.decls.filter (·.name != "pthread_create") }

#guard cjMod.funcs[1]!.name == "worker"
#guard !cjMod.hasThreadNofree
#guard !cjNofreeFn.hasThreadNofree && !cjNofreeDecl.hasThreadNofree && cjNofreeSite.hasThreadNofree
#guard cjNofreeFn.noForeignLimits
#guard cjNofreeDecl.noForeignLimits
#guard !cjNofreeSite.noForeignLimits
#guard !cjNofreeOne.spawns && cjNofreeOne.noForeignLimits

/-! The declarations' clause of `Module.noForeignLimits` (`Module.declUnjudged`): a `noalias`,
`nofree` or `nofreeobj` parameter on any declaration (here `@printf`'s) fails it, in a module that
spawns or not; a `readonly` or `captures(none)` parameter fails it on a thread-library declaration
(`@pthread_join`'s), whose steps judge no argument effect, and not on a built-in's, which judges it
against its accesses (`Libc.prelude`). -/

/-- `cjMod` with the parameter attributes `a` on the first parameter of declaration `n`. -/
def cjDeclParam (n : String) (a : ParamAttrs) : Module :=
  { cjMod with
    decls := cjMod.decls.map fun d =>
      if d.name == n then { d with paramAttrs := a :: d.paramAttrs.drop 1 } else d }

#guard [({ noalias := true } : ParamAttrs), { nofree := true }, { nofreeobj := true }].all fun a =>
  !(cjDeclParam "printf" a).noForeignLimits &&
    !{ cjDeclParam "printf" a with
      decls := (cjDeclParam "printf" a).decls.filter (·.name != "pthread_create") }.noForeignLimits
#guard [({ readonly := true } : ParamAttrs), { captures := { provenance := .none } }].all fun a =>
  !(cjDeclParam "pthread_join" a).noForeignLimits && (cjDeclParam "printf" a).noForeignLimits

/-! ## Step 1: the claim -/

section Claim

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- **The claim**: `create_join`'s `main`, run with no arguments under the default configuration,
is safe for `llvmBinding sm race obs` (`Module.SafeThreads`). -/
abbrev CjSafe : Prop := cjMod.SafeThreads cjMod.aa sm race obs {} 0 []

/-- **The claim over the guessing heap's default start**, with today's names: at every redrawable
pick (`Pick.Redraw`, the ones the claim ranges over), no report of UB, no consistent run that ends
`unsupported`, none that violates a parameter's clause across threads, and no localized run with a
read GlobalOpt's localization can tell. -/
theorem cjSafe_iff :
    CjSafe sm race obs ↔ ∀ pick : Pick, Pick.Redraw pick →
      (∀ po : POrc, ¬ ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) {} cjMod) po)
        (llvmWhole sm race obs) (tprogG (H := GMem pick) {} cjMod) po
        (gThreadsInit pick (entrySetup cjMod 0 []))) ∧
      NoFault .unsupported Binding.notWrite Binding.notAccess (llvmWhole sm race obs)
        (tprogG (H := GMem pick) {} cjMod) (gThreadsInit pick (entrySetup cjMod 0 [])) ∧
      NoXViol sm race obs (tprogG (H := GMem pick) {} cjMod)
        (gThreadsInit pick (entrySetup cjMod 0 [])) ∧
      NoLocUnsup sm race obs (tprogG (H := GMem pick) {} cjMod)
        (gThreadsInit pick (entrySetup cjMod 0 [])) :=
  (Module.safeThreads_iff_of_spawns cj_spawns).trans
    ((and_iff_right (show cjMod.aa.noTags = true from rfl)).trans
      ((and_iff_right cj_noForeignLimits).trans (and_iff_right cj_noProgressDuties)))

/-- **The judgement does not read the race rule** (`Module.SafeThreads`'s module doc): of any
module, it is the same judgement at every `race`, `RaceRule.none` included. -/
example (m : Module) (T : AATable) (race' : LlvmRule O) (cfg : SemCfg) (f : FnId)
    (args : List Val) :
    m.SafeThreads T sm race obs cfg f args ↔ m.SafeThreads T sm race' obs cfg f args :=
  Iff.rfl

end Claim

/-! ## Step 2: the whole-run → in-order bridge (the route not taken) -/

section Bridge

/-- **`StopBlockClosed` for `tprogG` at `cjMod`** (named hypothesis): every run of the guessing
heap's program that ends at its first fault of kind `ub` has whole moves whose re-orderings that
keep each block's order are runs of arbitrary continuation with such a fault. Today's guessing heap
makes almost the whole log ordered (`Bind/Whole.lean`), so it holds of no spawning module that is
known; it is the bridges' hypothesis (`llvm_reports_stop_whole_iff`). -/
def CjStopClosed (pick : Pick) (po : POrc) : Prop :=
  StopBlockClosedBy (ε := Outcome) SameFacetBlocks
    (StopMoves (tprogG (H := GMem pick) {} cjMod) po (gThreadsInit pick (entrySetup cjMod 0 [])))
    (tprogG (H := GMem pick) {} cjMod) po (gThreadsInit pick (entrySetup cjMod 0 []))

/-- **The bridge from a report of the safety judgement to a truncating one, for `cjMod`** (named
hypothesis): a report of the safety judgement (`ReportsJ (Judge.ubAlways notWrite notAccess p po)`
under LLVM's whole-run judgement `llvmWhole`, whole runs, which reports all that letter-first
`LetterFirst.Reports` reports and more, `reports_ubAlways_whole`) is a report of a run that ends at its
first UB, at some oracle, under
the same judgement (`PostUB.Reports .stop`): the claim's judgement on both sides, so that the link feeds
both the bridge under the model alone (`cj_inorder_of_report`, through `llvmWhole_le`) and the
relabelled one (`cj_inorder_of_report_relabel`). Not built for LLVM (docs: limits, "Unproved links
for threaded programs"). Core has no such link for any model, truncation-exact ones included: the
theorems that reach `.stop` from letter-first (`rules_coincide_letterFirst`,
`rules_coincide_letterFirst'`) start from `LetterFirst.Reports`, not `ReportsJ (Judge.keep …)` or
`ReportsJ (Judge.ubAlways …)`, and ask a model prefix-closed or prefix-reachable, which the
whole-run judgement is not, even over SC (`not_prefixReachable`,
`FVM/Tests/Memory/Binding/Whole.lean`). For the filtered judgements it is false of truncation-exact
models in general: a model that admits no write is truncation-exact and
cannot be extended by the dropped writes, and even under SC a faulting move whose dropped events
come before its kept ones has no `.stop` counterpart. It holds when the model can be extended by
groups of events, the dropped events of a faulting move come after its kept ones, and that move can
be redrawn so that its dropped events are sinks. With no event dropped
(`keep = drop = fun _ => true`, the letter-first form) none of the three is needed: there the link
holds of truncation-exact models, given the closure on the program and the causal order the bridges
already assume. -/
def CjLetterInOrder {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : Event → Option O) (pick : Pick) : Prop :=
  ∀ po, ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) {} cjMod) po) (llvmWhole sm race obs)
      (tprogG (H := GMem pick) {} cjMod) po (gThreadsInit pick (entrySetup cjMod 0 [])) →
    ∃ po', PostUB.Reports (ε := Outcome) .stop (llvmWhole sm race obs)
      (tprogG (H := GMem pick) {} cjMod) po' (gThreadsInit pick (entrySetup cjMod 0 []))

variable {O : Type} {obs : Event → Option O}

/-- **The whole-run and in-order judgements agree on `cjMod` under SC**
(`llvmSC_reports_stop_whole_iff_logShape`), given the closure (`CjStopClosed`) and that no
read-modify-write races with what it reads at a later byte; the module predicate and the setup's
shape are decided. -/
theorem cj_whole_iff_inorder (pick : Pick) {po : POrc} (hcl : CjStopClosed pick po)
    (hfree : LlvmStopGraphs llvmSCModel RaceRule.none obs pick {} cjMod po (entrySetup cjMod 0 [])
      fun G => UpdRaceFree G ((RC11.hb RC11.rs20).den G)) :
    PostUB.Reports (ε := Outcome) .stop (llvmSC obs).wholeModel (tprogG (H := GMem pick) {} cjMod) po
        (gThreadsInit pick (entrySetup cjMod 0 [])) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmSC obs).runModel (tprogG (H := GMem pick) {} cjMod) po
        (gThreadsInit pick (entrySetup cjMod 0 [])) :=
  llvmSC_reports_stop_whole_iff_logShape rs20_ok.back (Module.logOk_iff.mp cj_logOk)
    ((entrySetup_appends cjMod 0 []).mono (by decide)) hcl hfree

/-- **On that route, a report of the claim under SC is an in-order report**: through the bridge from
the safety judgement's report to a truncating one (`CjLetterInOrder`), whose report, under fewer
runs than the model alone accepts, is one under the model (`llvmWhole_le`), then the whole-run →
in-order bridge under the model alone. What is left of the route is the in-order judgement's own
chain to the sequential program. -/
theorem cj_inorder_of_report (pick : Pick) (hlo : CjLetterInOrder llvmSCModel RaceRule.none obs pick)
    (hcl : ∀ po, CjStopClosed pick po)
    (hfree : ∀ po, LlvmStopGraphs llvmSCModel RaceRule.none obs pick {} cjMod po (entrySetup cjMod 0 [])
      fun G => UpdRaceFree G ((RC11.hb RC11.rs20).den G))
    {po : POrc}
    (h : ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) {} cjMod) po) (llvmWhole (llvmSCModel (O := O)) RaceRule.none obs)
      (tprogG (H := GMem pick) {} cjMod) po (gThreadsInit pick (entrySetup cjMod 0 []))) :
    ∃ po', PostUB.Reports (ε := Outcome) .arb (llvmSC obs).runModel (tprogG (H := GMem pick) {} cjMod) po'
      (gThreadsInit pick (entrySetup cjMod 0 [])) :=
  let ⟨po', L, i, f, hk, hr, hm⟩ := hlo po h
  ⟨po', (cj_whole_iff_inorder pick (hcl po') (hfree po')).mp ⟨L, i, f, hk, hr, llvmWhole_le hm⟩⟩

/-- **The other route's first step through the relabelled bridge, in place of `CjStopClosed`**
(`llvm_reports_relabel_entry`, with no keys): under SC a whole-run report of `cjMod`, LLVM's graph
judgements intersected, is an in-order one at a re-labelled oracle, given the draws from every
shared part (`Prog.RedrawOn`, which the guessing heap meets for every module, `tprogG_redrawOn`) and
the moves of each accepted log acyclic with the faulting move a sink along `po ∪ rf` and an order of
address reuse (`hA`, `Binding.BlockAcyclicLive`). The graph judgements carry over by themselves
(SC's happens-before is local, `hbLocal_llvmSC`). -/
theorem cj_inorder_relabel (pick : Pick) {V : Type} {ekey : Event → Empty → Bool}
    {mkey : BAcc → Empty → Bool} {view : GSh → Empty → V}
    (hD : (tprogG (H := GMem pick) {} cjMod).RedrawOn ekey mkey view
      (CtlCond (· = entrySetup cjMod 0 [])))
    {po : POrc}
    (hA : ∀ ms mv, StopMoves (tprogG (H := GMem pick) {} cjMod) po
        (gThreadsInit pick (entrySetup cjMod 0 [])) (ms ++ [mv]) →
        (llvmBinding (llvmSCModel (O := O)) RaceRule.none obs).WCons (logOf (ms ++ [mv])) →
        llvmAddrOk (llvmSCModel (O := O)) RaceRule.none obs (.fin (logOf (ms ++ [mv]))) →
      (llvmBinding (llvmSCModel (O := O)) RaceRule.none obs).BlockAcyclicLive llvmLive llvmReuse ms mv)
    (h : PostUB.Reports (ε := Outcome) .stop (llvmWhole (llvmSCModel (O := O)) RaceRule.none obs)
      (tprogG (H := GMem pick) {} cjMod) po (gThreadsInit pick (entrySetup cjMod 0 []))) :
    ∃ po', PostUB.Reports (ε := Outcome) .stop (llvmRun (llvmSCModel (O := O)) RaceRule.none obs)
      (tprogG (H := GMem pick) {} cjMod) po' (gThreadsInit pick (entrySetup cjMod 0 [])) :=
  llvm_reports_relabel_entry (llvmModel_truncExact _) (llvmModel_readsEvents (by intro h; cases h))
    hbLocal_llvmSC hD hA h

/-- **The relabelled route from a report of the claim, as a chain of named hypotheses**: under SC a
report of the safety judgement on `cjMod` (`ReportsJ (Judge.ubAlways notWrite notAccess p po)` under
`llvmWhole`, what `CjSafe` excludes) is an in-order report under LLVM's in-order judgement
(`llvmRun`) at some
oracle, given the bridge to a truncating report (`CjLetterInOrder`), the draws from every shared
part (`hD`, `Prog.RedrawOn`) and the moves' acyclicity with the fault last (`hA`,
`Binding.BlockAcyclicLive`) at every oracle: `CjLetterInOrder` then `cj_inorder_relabel`. -/
theorem cj_inorder_of_report_relabel (pick : Pick) {V : Type} {ekey : Event → Empty → Bool}
    {mkey : BAcc → Empty → Bool} {view : GSh → Empty → V}
    (hlo : CjLetterInOrder (llvmSCModel (O := O)) RaceRule.none obs pick)
    (hD : (tprogG (H := GMem pick) {} cjMod).RedrawOn ekey mkey view
      (CtlCond (· = entrySetup cjMod 0 [])))
    (hA : ∀ po ms mv, StopMoves (tprogG (H := GMem pick) {} cjMod) po
        (gThreadsInit pick (entrySetup cjMod 0 [])) (ms ++ [mv]) →
        (llvmBinding (llvmSCModel (O := O)) RaceRule.none obs).WCons (logOf (ms ++ [mv])) →
        llvmAddrOk (llvmSCModel (O := O)) RaceRule.none obs (.fin (logOf (ms ++ [mv]))) →
      (llvmBinding (llvmSCModel (O := O)) RaceRule.none obs).BlockAcyclicLive llvmLive llvmReuse ms mv)
    {po : POrc}
    (h : ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) {} cjMod) po) (llvmWhole (llvmSCModel (O := O)) RaceRule.none obs)
      (tprogG (H := GMem pick) {} cjMod) po (gThreadsInit pick (entrySetup cjMod 0 []))) :
    ∃ po', PostUB.Reports (ε := Outcome) .stop (llvmRun (llvmSCModel (O := O)) RaceRule.none obs)
      (tprogG (H := GMem pick) {} cjMod) po' (gThreadsInit pick (entrySetup cjMod 0 [])) :=
  let ⟨po', h'⟩ := hlo po h
  cj_inorder_relabel pick hD (hA po') h'

end Bridge

/-! ## Steps 3 to 5: the chain, over a sequential program `p` -/

section Chain

open FVM.Memory FVM.Memory.MemModel

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O) {σ' μ' ε' E' C' R' : Type} {Blk Cell Info Γ : Type}
  {Op : Type → Type} {Err' : Type} [MemModel μ' Blk ByteLoc Cell Info Γ Op Err']
  (p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode))
  (k₀' : Cfg σ' μ' E' C' R') (obs' : E' → Option O) (src : Sourceless)
  (RF : List (Ev Event BAcc) → Prop)

/-- The label functions of the logs the claim judges at `pick` (`Module.threadLogs`). -/
abbrev cjLabs (pick : Pick) : (Eid → Option (Lab ByteMode ByteLoc Byte O)) → Prop :=
  (llvmBinding sm race obs).LogLabs (cjMod.threadLogs sm race obs {} 0 [] pick)

/-- **A proof of the sequential program in the pool's logic, with the guard discipline** (named
hypothesis: the local triples per machine step). `p` runs `cjMod` over a memory that logs its byte
accesses; a `PSpec` of it has one local triple per machine step, proved site by site, and not every
machine step's memory sites are lawful operations yet (`IR/Spec/MemModel/Coverage.lean`). Its
error assertion is `kindQE` and its invariant holds at the start at every oracle; it follows the
ownership-transfer discipline (`PSpec.Guarded`: the accesses to the shared cells atomic, every write
to a guard an update, taking and depositing through acquiring and releasing updates of the guard),
the atomic accesses to each byte are in one class of modes no two of which are apart
(`PSpec.AtomIn`, which with the discipline writes the guards in modes that act together,
`PSpec.AtomIn.guardModes`), and no block is reused (`NoReuse`). From it, by theorems: no UB
and no `unsupported` end (`PSpec.not_reportsJ_ubAlways`, `PSpec.noFault`), and the race freedom of the SC
executions its runs realize (`PSpec.scRaceFreeA_modes`). -/
def SeqProof : Prop :=
  ∃ (X : Type) (sp : PSpec p X) (tp : SEAssn Blk ByteLoc Cell Info ε' σ' E'),
    (∀ i x v c, sp.QE i x v c = kindQE p.kind tp) ∧ (∀ po, ∃ g₀ : Ghost X, PInv sp po g₀ k₀') ∧
    (∃ (Sh : ByteLoc → Prop) (gd : ByteLoc → ByteLoc), sp.Guarded Sh gd) ∧
    (∃ ms : ByteLoc → ByteMode → Prop,
      (∀ l md md', ms l md → ms l md' → ModeClass.apart md md' = false) ∧ sp.AtomIn ms) ∧
    ∀ po, NoReuse p po k₀'

/-- **`Realizes` for an LLVM program** (named hypothesis): `p`'s runs realize every SC execution of
the label functions of the logs the claim judges at `pick`. Not discharged for any SC graph of a
program with a shared resource (docs: limits, "Unproved links for threaded programs"). It needs a
guessing run re-ordered into the execution's SC order and read over the sequential memory, which is
the simulation's argument. -/
def CjRealizes (pick : Pick) : Prop :=
  ScRealized p k₀' obs' (cjLabs sm race obs pick) src

/-- **DRF-SC for the binding's model over the judged logs** (named hypothesis): when the SC
executions of their label functions are race-free (races of either kind under RC11's `rs20`), every
judged log consistent as a whole is race-free and SC (`RF`). No theorem states it in this plain form
over a set of logs: the DRF-SC forms over a binding's logs are those under the race rule
(`Binding.drf_sc_ruleAOf`), whose hypothesis is over the SC executions under the rule. For RC11
under the rule the route without this link is `cj_safe_rule`. At the default
(`cj_safe_default`) the rule's forms ask the base model to be RC11's (`b.model = i.rc11 rs`) or
inside coherence-only (`Binding.drf_sc_ruleAOf_coh`), which the default's (coherence-only with
every update atomic towards the write it reads, updates that read no write read in two parts, no
tearing in coherence) is not. Its DRF-SC theorem holds on one graph, to SC
(`llvmDrfScNoTear`, for a graph that meets `LlvmUpdNoneOk`, as every log the default accepts does);
this link, over the judged logs, is not stated at the default. -/
def CjDrfSc (pick : Pick) : Prop :=
  (llvmBinding sm race obs).DrfSc (cjMod.threadLogs sm race obs {} 0 [] pick) src
    (fun H => H.RaceFreeA RC11.rs20) RF

/-- **The simulation from the guessing heap to the sequential one** (named hypothesis): every run of
`tprogG` over `GMem pick` judged by the claim, consistent as a whole and race-free (`RF`), that
silences a thread with UB is matched by a run of `p` that does (`SimUB`). Not proved
(`Binding/Sim.lean`, "Realizability is a simulation"); on the in-order route its proof is
`CjStopClosed` and `CjLetterInOrder` with the simulation of in-order runs. At the default its
argument is expected to use the binding's lawfulness on whole runs (`llvmDefault_lawfulW`, with no
hypothesis) and the graph half of the group bridge (`llvmDefault_grpAcyclic`, from the
graphs' acyclicity and `JointFirstSame`); the bridge from whole runs to in-order runs does not
apply to the default's model under the rule (`llvmDefaultRC11Model_truncExact` says why), nor to
its base model, coherence-only, which admits load buffering. On a log with an acyclic accepted
revaluation the default judges as its RC11 variant does (`llvmDefault_wcons_iff_rc11`), and on a
log with no race of either kind the RC11 variant's rule is its base model (`llvmPoison_wcons_iff`),
which is truncation-exact. -/
def CjSim (pick : Pick) : Prop :=
  SimUB Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel RF
    (tprogG (H := GMem pick) {} cjMod) (gThreadsInit pick (entrySetup cjMod 0 []) cjMod.spawns)
    (fun _ => true) (fun _ => true) (fun _ => True) p k₀'

/-- **The simulation for the runs that end `unsupported`** (named hypothesis): every run of `tprogG`
over `GMem pick` judged by the claim, consistent as a whole and race-free (`RF`), that ends with a
fault of kind `unsupported` is matched by a run of `p` that does (`SimFault .unsupported`). With
the sequential program's freedom from `unsupported` ends it says that the guessing heap supports
every step of these runs. Over today's guessing heap `printf` is `unsupported` (`Bind/Guess.lean`:
the heap offers no whole memory, `LHeap.wholeL`), and `main` calls it after the join, so a run that reaches it
ends `unsupported` while `p` cannot. It holds once the guessing heap supports the steps that act on
the whole memory (`printf`, the environment step), with the simulation's own argument. -/
def CjSimUnsupported (pick : Pick) : Prop :=
  SimFault .unsupported Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel RF
    (tprogG (H := GMem pick) {} cjMod) (gThreadsInit pick (entrySetup cjMod 0 []) cjMod.spawns)
    (fun _ => true) (fun _ => true) (fun _ => True) p k₀'

/-- **No consistent run violates a parameter's clause across threads** (named hypothesis,
`NoXViol`): the graph of no run of `tprogG` over `GMem pick` that the claim judges violates a
parameter's `noalias`, `nofreeobj`, `nofree` or `captures` (`Bind/XThread.lean`). The module roots
no parameter (`Module.rootsNoParam`, `#guard` above), so no activation takes an id, no step logs a
parameter mark or a window, and no graph of its runs violates (`not_xviol_of_noMarks`, which needs
no parameter mark and no window exit); closed by `EndToEndLinks.lean`'s `e2e_noXViol`
(`noXLink_of_rootsNoParam`: every activation's id stays `0`, so no move logs either mark). -/
def CjNoXViol (pick : Pick) : Prop :=
  NoXViol sm race obs (tprogG (H := GMem pick) {} cjMod)
    (gThreadsInit pick (entrySetup cjMod 0 []) cjMod.spawns)

/-- **No localized run has a read GlobalOpt's localization can tell** (named hypothesis,
`NoLocUnsup`, `IR/Concurrency/Bind/LocViol.lean`). No function runs on two threads at once
(`@worker` spawned once, `@main` on the main thread only, neither calling the other), so no two
windows of one function overlap across threads; closed by `EndToEndLinks.lean`'s `e2e_noLocUnsup`
(`noLocLink_of_oneThreadFns`: one thread per function and whole accesses, with no
hypothesis on happens-before). -/
def CjNoLocUnsup (pick : Pick) : Prop :=
  NoLocUnsup sm race obs (tprogG (H := GMem pick) {} cjMod)
    (gThreadsInit pick (entrySetup cjMod 0 []) cjMod.spawns)

variable {sm race obs p k₀' obs' src RF}

/-- **Steps 3 and 4: the consistent runs of the claim are race-free** (`Binding.consRF_of_drfSc`):
the race freedom of the SC executions `p`'s runs realize, from its proof
(`PSpec.scRaceFreeA_modes`), the realizability, and DRF-SC. -/
theorem cj_consRF (hp : SeqProof p k₀') (pick : Pick)
    (hreal : CjRealizes sm race obs p k₀' obs' src pick) (hdrf : CjDrfSc sm race obs src RF pick) :
    ConsRF Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) {} cjMod) (gThreadsInit pick (entrySetup cjMod 0 []) cjMod.spawns)
      RF :=
  let ⟨_, sp, _, _, h₀, ⟨_, _, hG⟩, ⟨_, hms, hA⟩, hNR⟩ := hp
  Binding.consRF_of_drfSc hdrf (sp.scRaceFreeA_modes hG hms hA h₀ hNR obs' rs20_chain hreal)

/-- **Step 5 at one choice function: the transfer** (`Binding.safe_of_chain_guarded`). -/
theorem cj_safe_at (hp : SeqProof p k₀') (pick : Pick)
    (hreal : CjRealizes sm race obs p k₀' obs' src pick) (hdrf : CjDrfSc sm race obs src RF pick)
    (hsim : CjSim sm race obs p k₀' RF pick) (hsimU : CjSimUnsupported sm race obs p k₀' RF pick)
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    (llvmBinding sm race obs).Safe (tprogG (H := GMem pick) {} cjMod)
      (gThreadsInit pick (entrySetup cjMod 0 []) cjMod.spawns) :=
  let ⟨_, sp, _, hQE, h₀, ⟨_, _, hG⟩, ⟨_, hms, hA⟩, hNR⟩ := hp
  Binding.safe_of_chain_guarded (keep' := fun _ => true) (drop' := fun _ => true)
    (Mdl' := fun _ => True) sp hQE h₀ hG hms hA hNR rs20_chain hreal hdrf hsim hsimU
    (Binding.NoGraphErr.of_allowed hrule fun _ _ h => h.elim)

/-- **The claim** (`Module.safeThreads_of_chain_guarded`): `create_join` is safe for `llvmBinding sm
race obs`, from the proof of a sequential program `p` (`SeqProof`) and, at every redrawable choice
function (`Pick.Redraw`, the ones the claim ranges over), the realizability (`CjRealizes`), DRF-SC
(`CjDrfSc`), the simulations (`CjSim`, `CjSimUnsupported`), no cross-thread violation
(`CjNoXViol`) and no localized run GlobalOpt's localization can tell (`CjNoLocUnsup`). -/
theorem cj_safe (hp : SeqProof p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → CjRealizes sm race obs p k₀' obs' src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → CjDrfSc sm race obs src RF pick)
    (hsim : ∀ pick, Pick.Redraw pick → CjSim sm race obs p k₀' RF pick)
    (hsimU : ∀ pick, Pick.Redraw pick → CjSimUnsupported sm race obs p k₀' RF pick)
    (hx : ∀ pick, Pick.Redraw pick → CjNoXViol sm race obs pick)
    (hloc : ∀ pick, Pick.Redraw pick → CjNoLocUnsup sm race obs pick)
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    CjSafe sm race obs :=
  let ⟨_, sp, _, hQE, h₀, ⟨_, _, hG⟩, ⟨_, hms, hA⟩, hNR⟩ := hp
  Module.safeThreads_of_chain_guarded (keep' := fun _ => true) (drop' := fun _ => true)
    (Mdl' := fun _ => True) rfl cj_noForeignLimits cj_noProgressDuties sp hQE h₀ hG hms hA hNR
    rs20_chain hreal hdrf hsim hsimU hx hloc hrule

/-- **At LLVM's default** (`Module.SafeThreadsDefault`, `llvmDefault obs`, the split model
`llvmDefaultRule`): the same links, the race step `CjDrfSc` (the default's DRF-SC theorem,
`llvmDrfScNoTear`, is on one graph), the simulations expected to use its lawfulness and the
bridge's graph condition (`llvmDefault_lawfulW`, `JointFirstSame` on acyclic graphs). -/
theorem cj_safe_default (hp : SeqProof p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → CjRealizes (llvmDefaultRule (O := O))
      (llvmRaceRule RC11.rs20) obs p k₀' obs' src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → CjDrfSc (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20) obs
      src RF pick)
    (hsim : ∀ pick, Pick.Redraw pick → CjSim (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20) obs p
      k₀' RF pick)
    (hsimU : ∀ pick, Pick.Redraw pick → CjSimUnsupported (llvmDefaultRule (O := O))
      (llvmRaceRule RC11.rs20) obs p k₀' RF pick)
    (hx : ∀ pick, Pick.Redraw pick → CjNoXViol (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20) obs
      pick)
    (hloc : ∀ pick, Pick.Redraw pick → CjNoLocUnsup (llvmDefaultRule (O := O)) (llvmRaceRule RC11.rs20) obs
      pick) :
    cjMod.SafeThreadsDefault cjMod.aa obs {} 0 [] :=
  cj_safe hp hreal hdrf hsim hsimU hx hloc

/-- **And what it gives** (`Module.SafeThreads.not_reportsJ_keep`, `not_reports_letterFirst`, `no_reportsUnexec`): no
UB under `ReportsJ (Judge.keep notWrite)`, letter-first, nor LangRef's letter
(`ReportsJ (Judge.unexec notWrite notAccess p po)`), at every redrawable pick (`Pick.Redraw`). -/
example (h : CjSafe sm race obs) (pick : Pick) (hpk : Pick.Redraw pick) (po : POrc) :
    ¬ ReportsJ (Judge.keep Binding.notWrite) (llvmWhole sm race obs)
        (tprogG (H := GMem pick) {} cjMod) po (gThreadsInit pick (entrySetup cjMod 0 [])
          cjMod.spawns) ∧
      ¬ LetterFirst.Reports (llvmWhole sm race obs) (tprogG (H := GMem pick) {} cjMod) po
        (gThreadsInit pick (entrySetup cjMod 0 []) cjMod.spawns) ∧
      ¬ ReportsJ (Judge.unexec Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) {} cjMod) po) (llvmWhole sm race obs)
        (tprogG (H := GMem pick) {} cjMod) po (gThreadsInit pick (entrySetup cjMod 0 [])
          cjMod.spawns) :=
  ⟨h.not_reportsJ_keep pick hpk po, h.not_reports_letterFirst pick hpk po,
    h.no_reportsUnexec pick hpk po⟩

end Chain

/-! ## RC11 under the race rule: the race step through DRF-SC under the rule -/

section Rule

open FVM.Memory FVM.Memory.MemModel

variable {O : Type} (obs : Event → Option O) {σ' μ' ε' E' C' R' : Type} {Blk Cell Info Γ : Type}
  {Op : Type → Type} {Err' : Type} [MemModel μ' Blk ByteLoc Cell Info Γ Op Err']
  {p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode)}
  {k₀' : Cfg σ' μ' E' C' R'}

/-- The LLVM binding to RC11 over `rs20` before the race rule, bytes starting poison. -/
abbrev cjRC11 : Binding BReq Empty Event ByteMode ByteLoc Byte O :=
  llvmBinding (llvmModel (BIx.rc11 RC11.rs20)) RaceRule.none obs

/-- The race freedom and SC property the rule's DRF-SC gives a judged log. -/
abbrev cjRuleRF (L : List (Ev Event BAcc)) : Prop :=
  ((cjRC11 obs).graph L).RaceFreeA RC11.rs20 ∧
    (InitConv.init llvmInit).ScOn (fun _ => ¬ False) ((cjRC11 obs).graph L)

/-- **The race freedom of the SC executions under the rule** (named hypothesis): the executions SC
accepts under the rule with the label functions of the logs the claim judges at `pick`, their
racing reads reading poison, have no race of either kind (`ScRuleGateFreeA`, no gate read), among
those that are causal (`Cat.causalAx`) and that RC11 accepts with another coherence order. From a
proof of `p` with `PSpec.AtomIn`, given that each such execution is the graph of a run of `p` whose
updates read the last write: `PSpec.race_free_graph_atom` gives it no race of either kind (with
`raceFreeA_iff`, as `PSpec.scRaceFreeA_modes` does for plain SC graphs), which is `ScRuleFreeA` at
SC under the convention, and `ScRuleFreeA.gateFree` gives this form; `PSpec.scRuleFree_modes` is
only the data-race half, at one oracle. That hypothesis fails for a program whose racing reads
justify themselves (`Binding/Sim.lean`, "Under the race rule this route stops"). -/
def CjScRuleFree (pick : Pick) : Prop :=
  ScRuleGateFreeA ((cjRC11 obs).LogLabs (((cjRC11 obs).raceVal RC11.rs20 poisonRead).SafeLogs
    (tprogG (H := GMem pick) {} cjMod) (gThreadsInit pick (entrySetup cjMod 0 []) cjMod.spawns)))
    (fun _ _ => False) (.init llvmInit) RC11.rs20 poisonRead
    ((InitConv.init llvmInit).rc11 RC11.rs20).cons

/-- **The fragment's conditions on each judged log** (named hypothesis, `Binding.RuleFrag` with no
ordered location and no gate read): every atomic, releasing or acquiring access or fence is SC.
`create_join` has no atomic instruction, and spawns and joins are not accesses [inferred]; a
decision procedure over the judged logs' labels would discharge it. -/
def CjRuleFrag (pick : Pick) : Prop :=
  ∀ L, ((cjRC11 obs).raceVal RC11.rs20 poisonRead).SafeLogs (tprogG (H := GMem pick) {} cjMod)
      (gThreadsInit pick (entrySetup cjMod 0 []) cjMod.spawns) L →
    ((cjRC11 obs).raceVal RC11.rs20 poisonRead).WCons L →
    (cjRC11 obs).RuleFrag (.init llvmInit) RC11.rs20 poisonRead (fun _ => false)
      (fun _ _ => False) L

/-- **`create_join` is safe for RC11 under the race rule** (`llvmRC11Poison`), the race step through
DRF-SC under the rule (`Binding.safe_of_chain_rule`, `drf_sc_ruleAOf`): no realizability and no
plain DRF-SC link; the race freedom of the SC executions under the rule (`CjScRuleFree`), the
fragment's conditions (`CjRuleFrag`), the simulations, no cross-thread violation (`CjNoXViol`) and
no localized run GlobalOpt's localization can tell (`CjNoLocUnsup`) stay named, each at every
redrawable pick (`Pick.Redraw`, the ones the claim ranges over). -/
theorem cj_safe_rule (hp : SeqProof p k₀')
    (hrule : ∀ pick, Pick.Redraw pick → CjScRuleFree obs pick)
    (hfrag : ∀ pick, Pick.Redraw pick → CjRuleFrag obs pick)
    (hsim : ∀ pick, Pick.Redraw pick → CjSim ((llvmModel (BIx.rc11 RC11.rs20)).raceVal RC11.rs20 poisonRead)
      (llvmRaceRule RC11.rs20) obs p k₀' (cjRuleRF obs) pick)
    (hsimU : ∀ pick, Pick.Redraw pick → CjSimUnsupported
      ((llvmModel (BIx.rc11 RC11.rs20)).raceVal RC11.rs20 poisonRead) (llvmRaceRule RC11.rs20) obs
      p k₀' (cjRuleRF obs) pick)
    (hx : ∀ pick, Pick.Redraw pick → CjNoXViol ((llvmModel (BIx.rc11 RC11.rs20)).raceVal RC11.rs20
      poisonRead) (llvmRaceRule RC11.rs20) obs pick)
    (hloc : ∀ pick, Pick.Redraw pick → CjNoLocUnsup ((llvmModel (BIx.rc11 RC11.rs20)).raceVal RC11.rs20
      poisonRead) (llvmRaceRule RC11.rs20) obs pick) :
    cjMod.SafeThreads cjMod.aa
      ((llvmModel (BIx.rc11 RC11.rs20)).raceVal RC11.rs20 poisonRead) (llvmRaceRule RC11.rs20) obs
      {} 0 [] :=
  let ⟨_, sp, _, hQE, h₀, _⟩ := hp
  ⟨rfl, cj_noForeignLimits, cj_noProgressDuties, fun pick hpk => LlvmSafe.of_safe
    (Binding.safe_of_chain_rule (b := cjRC11 obs) (keep' := fun _ => true) (drop' := fun _ => true)
      (Mdl' := fun _ => True) (.init llvmInit) (fun _ _ => False) rfl rs20_lock
      rs20_rule
      (fun po => let ⟨_, h⟩ := h₀ po; sp.not_reportsJ_ubAlways hQE h _ _ _)
      (sp.noFault hQE h₀ rfl _ _ _) (hrule pick hpk) (hfrag pick hpk) (hsim pick hpk)
      (hsimU pick hpk) fun _ _ h => h.elim)
    (hx pick hpk) (hloc pick hpk)⟩

end Rule

end LLVM2Lean.Tests.IR.Concurrency.EndToEnd
