import Equiv.Whole.ResumeMemLogReach

/-!
# Rule 6 for `GlueF4.RetConstGlobals`

`RetConstGlobals q F μ' y mem` is the third part of `StepF3G`'s `logK` at F4 (`GlueF4.HeapRetLog4`):
every state that `y`'s `ret` ends in has `ConstGlobals μ' q`
over its globals on LLVM2Lean's memory `mem` after the pop. `RelF4.atTerm_ret4` provides it and
`RelF4.call_step4_def`'s resume consumes it.

At the real reached `ret i32 0` of `data/decltype/uncalled.ll` (`ResumeMemLogReach`; the module has no
globals), with LLVM2Lean's memory `HeapLoggedRetExamples.memH` (the `.const` null block 0 and a
`malloc`'d block 1):

* **Instance** `retConstGlobals_u`: with `HeapLoggedRetExamples.μH` (aid 0 on the heap block),
  no mapped block is `.const`, and `RetConstGlobals` holds.
* **Mutation** `not_retConstGlobals_u_const`: a callee that returns with a new aid `9` mapped onto
  the `.const` block 0 (`μC`), which no `constant` global of the module owns, breaks it. A write
  through that aid would be excused as a write to a `.const` block on LLVM2Lean's side, but no
  global would excuse it on Vellvm's side. So the resume premise is not vacuous.
* `heapRetLog4_u_const`: the same mutation breaks F4's whole `logK` (`HeapRetLog4`), while
  `ResumeMemLogReach.heapRetLog4_u` gives the instance.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.RetConstGlobalsReach

open Equiv.Corr (lower)
open Equiv.Whole.ResumeMemLogReach
open Equiv.Whole.RunHypF3 (VPos RunsTo)
open Equiv.Bridge (MemMap)
open Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `μH` with a new aid `9` mapped onto the null block 0, which is `.const`. -/
def μC : MemMap where
  ι := ⟨fun a => if a = 0 then some (1, 16) else if a = 9 then some (0, 0) else none⟩
  size := fun _ => 4
  pad := fun _ _ => false
  vo := fun _ => false

theorem constGlobals_memH (q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp) genv :
    GlueF4.ConstGlobals HeapLoggedRetExamples.μH q genv HeapLoggedRetExamples.memH :=
  Equiv.Whole.ConstGlobalsExamples.constGlobals_noConst _ _ _ _ fun aid b r k hb hk => by
    by_cases ha : aid = 0
    · subst ha; simp only [HeapLoggedRetExamples.μH] at hb; cases hb
      rw [HeapLoggedRetExamples.meta_one] at hk; cases hk; decide
    · simp [HeapLoggedRetExamples.μH, ha] at hb

set_option maxRecDepth 100000 in
/-- **Instance**: at the reached `ret`, the `ret` runs and `RetConstGlobals` holds at `μH`. -/
theorem retConstGlobals_u : ∃ F y v st', GlueF4.Reach4 uP F y ∧
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
    GlueF4.RetConstGlobals (lower uP) F HeapLoggedRetExamples.μH y HeapLoggedRetExamples.memH := by
  obtain ⟨F, y, v, st', hR, hrun, -⟩ := retMemInLogG_u
  exact ⟨F, y, v, st', hR, hrun, fun _ _ _ => constGlobals_memH _ _⟩

set_option maxRecDepth 100000 in
/-- **Mutation**: at the same reached `ret`, a new aid on the `.const` block 0 breaks it. -/
theorem not_retConstGlobals_u_const : ∃ F y, GlueF4.Reach4 uP F y ∧
    ¬ GlueF4.RetConstGlobals (lower uP) F μC y HeapLoggedRetExamples.memH := by
  obtain ⟨F, y, v, st', hR, hrun, -⟩ := retMemInLogG_u
  refine ⟨F, y, hR, fun h => ?_⟩
  exact Equiv.Whole.ConstGlobalsExamples.not_constGlobals_noGlobal _ _ _ _
    (by rw [lower_u, uV_globals]) 9 0 0 LLVM2Lean.IR.BlockMeta.null (by simp [μC]; decide) rfl rfl
    (h v st' hrun)

set_option maxRecDepth 100000 in
/-- The mutation breaks F4's whole `logK` too. -/
theorem heapRetLog4_u_const : ∃ F y, GlueF4.Reach4 uP F y ∧
    ¬ GlueF4.HeapRetLog4 (lower uP) F μC y HeapLoggedRetExamples.memH := by
  obtain ⟨F, y, hR, hN⟩ := not_retConstGlobals_u_const
  exact ⟨F, y, hR, fun h => hN h.2.2.1⟩

end Equiv.Whole.RetConstGlobalsReach
