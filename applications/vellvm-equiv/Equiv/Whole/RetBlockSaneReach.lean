import Equiv.Whole.RetConstGlobalsReach

/-!
# Rule 6 for `HeapRetLog4`'s `BlockSane4` part

`BlockSane4 μ' mem` is the fourth part of `StepF3G`'s `logK` at F4 (`GlueF4.HeapRetLog4`): every
block the callee's final map `μ'` maps is sane (positive alignment, a heap block visible) in
LLVM2Lean's memory after the pop. `RelF4.atTerm_ret4` provides it from the callee's `InvF4`
`BlockSane4` (`GlueF4.blockSane4_popFrame`), and `RelF4.call_step4_def`'s resume consumes it to
rebuild the caller's `InvF4` 6th conjunct at `μ'`.

At the real reached `ret i32 0` of `data/decltype/uncalled.ll` (`ResumeMemLogReach`):

* **Instance** `ResumeMemLogReach.heapRetLog4_u`: with `HeapLoggedRetExamples.μH`/`memH` (aid 0 on a
  visible `malloc`'d block of alignment 16) all four parts hold, the fourth by
  `ResumeMemLogReach.blockSane4_μH`.
* **Mutation** `not_heapRetLog4_u_align0`: the callee returns with aid 0 mapped onto a stack block of
  alignment 0 (`memA`). Only the `BlockSane4` part fails: `HeapLogged` reads heap blocks only,
  `RetConstGlobals` `.const` blocks only (`heapLogged_memA`, `retConstGlobals_memA`), and
  `RetMemInLogG` is about `y` alone (`retMemInLogG_u`); all three are stated, so the new part is
  not implied by the other three. A load through that aid would reach
  `memIntr_sim4`'s alignment premise with no bound, which is why the resume needs it.
* **Mutation** `not_heapRetLog4_u_hidden`: the heap block hidden (`memHid`) breaks `BlockSane4`'s
  visibility clause (and `HeapLogged`'s).

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.RetBlockSaneReach

open LLVM2Lean.IR
open Equiv.Corr (lower)
open Equiv.Whole.ResumeMemLogReach
open Equiv.Whole.HeapLoggedRetExamples (μH hk)
open Equiv.Whole.RunHypF3 (VPos RunsTo)
open Equiv.Bridge (MemMap)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- LLVM2Lean's memory after the pop with block 1 a stack block of alignment 0. -/
def memA : Mem := { Mem.empty with blocks := #[BlockMeta.null, { hk with kind := .stack, align := 0 }] }

theorem not_blockSane4_memA : ¬ Equiv.Sim.BlockSane4.BlockSane4 μH memA := by
  intro h
  have := (h 0 1 16 { hk with kind := .stack, align := 0 } (by simp [μH]) rfl).1
  exact absurd this (by decide)

theorem heapLogged_memA (y : VPos) : GlueF4.HeapLogged μH y memA := by
  intro aid b base k fam hb hk' hkind
  by_cases ha : aid = 0
  · subst ha; simp only [μH] at hb; cases hb
    have e : memA.meta? 1 = some { hk with kind := .stack, align := 0 } := rfl
    rw [e] at hk'; cases hk'; cases hkind
  · simp [μH, ha] at hb

theorem retConstGlobals_memA (q) (F) (y : VPos) : GlueF4.RetConstGlobals q F μH y memA :=
  fun _ _ _ => Equiv.Whole.ConstGlobalsExamples.constGlobals_noConst _ _ _ _
    (fun aid b r k hb hk' => by
      by_cases ha : aid = 0
      · subst ha; simp only [μH] at hb; cases hb
        have e : memA.meta? 1 = some { hk with kind := .stack, align := 0 } := rfl
        rw [e] at hk'; cases hk'; decide
      · simp [μH, ha] at hb)

set_option maxRecDepth 100000 in
/-- **Mutation**: at the reached `ret`, a mapped block of alignment 0 breaks `HeapRetLog4`, and
only through its `BlockSane4` part: the other three parts all hold there. -/
theorem not_heapRetLog4_u_align0 : ∃ F y, GlueF4.Reach4 uP F y ∧
    GlueF4.HeapLogged μH y memA ∧ GlueF4.RetMemInLogG (lower uP) F y ∧
    GlueF4.RetConstGlobals (lower uP) F μH y memA ∧
    ¬ GlueF4.HeapRetLog4 (lower uP) F μH y memA := by
  obtain ⟨F, y, -, -, hR, -, hM⟩ := retMemInLogG_u
  exact ⟨F, y, hR, heapLogged_memA y, hM, retConstGlobals_memA _ F y,
    fun h => not_blockSane4_memA h.2.2.2⟩

set_option maxRecDepth 100000 in
/-- **Mutation**: at the reached `ret`, the mapped heap block hidden breaks `HeapRetLog4`'s
`BlockSane4` part. -/
theorem not_heapRetLog4_u_hidden : ∃ F y, GlueF4.Reach4 uP F y ∧
    ¬ Equiv.Sim.BlockSane4.BlockSane4 μH HeapLoggedRetExamples.memHid ∧
    ¬ GlueF4.HeapRetLog4 (lower uP) F μH y HeapLoggedRetExamples.memHid := by
  obtain ⟨F, y, -, -, hR, -, -⟩ := retMemInLogG_u
  exact ⟨F, y, hR, ResumeMemLogReach.not_blockSane4_μH_hidden,
    fun h => ResumeMemLogReach.not_blockSane4_μH_hidden h.2.2.2⟩

end Equiv.Whole.RetBlockSaneReach
