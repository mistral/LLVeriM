import Equiv.Whole.RelocNotGlobalAA
import Equiv.Whole.RelocFreshEntryAAExamples
import Equiv.Whole.F6Mutations

/-!
# Rule 6

No corpus program has both a global and a relocated `malloc` (heap_gap.ll has no globals;
unnamed_ptrtoint.ll has no `malloc`). So rule 6 uses two reached runs, one for each side of
`RNotGlobal`, and neither instance is a two-sided witness on its own: on heap_gap `globalLogE` is
`none` for every id, and on unnamed_ptrtoint `relocR` is empty. The combined non-vacuity is
`globalLogE_some_le` (a logged global id is ≤ s0) against `relocR_gt_s0` (relocated ids > s0 + 1):

* Instance `unnamed_notGlobal` (unnamed_ptrtoint.ll, one global `@g`): at `@main`'s reached entry
  position, the global's id is logged by `globalLogE`, so `RNotGlobal`'s conclusion is not vacuous
  there. Its id is at most `s0`'s counter (`globalLogE_some_le`), and `relocR_notGlobal` holds at that
  position.
* Instance `heap_gap_notGlobal` (heap_gap.ll): at the reached relocated `malloc` head, `relocR` is
  non-empty (it contains the head's id) and `relocR_notGlobal` holds there.
* Mutation `mut_notGlobal_global`: on unnamed_ptrtoint.ll, `R := (· = @g's id)` fails `RNotGlobal`
  at the same reached position. A set holding a global's id is rejected, so the property is not
  trivial.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Equiv Equiv.Corr Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6 Entry6)
open Equiv.Whole.F6Mutations (np8 unnG unnDf unnB0 unn_facts reach6_main0_entry modF4_unnamed)
open Equiv.Whole.F6Corpus (heap_gapP inF6_heap_gap unnamed_ptrtointP unnamed_ptrtointM unnamed_ptrtointV
  inF6_unnamed_ptrtoint lower_unnamed_ptrtoint)
open Equiv.Whole.OtherIntrMallocAA (heap_gap_both_branches)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocTestAA.NotGlobalExamples

set_option maxRecDepth 100000 in
/-- unnamed_ptrtoint.ll's `@main` entry position is reached, and its global `@g` is logged there by
`globalLogE` at its id. -/
theorem unnamed_global_logged : ∃ F x aid, Reach6 unnamed_ptrtointP F x ∧
    Equiv.Whole.GlueF4.globalLogE (lower unnamed_ptrtointP) x aid ≠ none := by
  obtain ⟨hgl, hdf, -, -, hfind, -⟩ := unn_facts
  obtain ⟨F, x, hR, -, hG, -⟩ := reach6_main0_entry unnamed_ptrtointP unnamed_ptrtointM unnDf unnB0
    modF4_unnamed (by rw [lower_unnamed_ptrtoint]; decide +kernel) (by rw [lower_unnamed_ptrtoint]; decide +kernel)
    (by rw [lower_unnamed_ptrtoint]; decide +kernel) (by rw [lower_unnamed_ptrtoint]; decide +kernel)
    (by rw [lower_unnamed_ptrtoint, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold unnDf unnamed_ptrtointV; rfl) (by unfold unnDf unnamed_ptrtointV; rfl) hfind
  have hg : unnG ∈ (lower unnamed_ptrtointP).m_globals := by
    rw [lower_unnamed_ptrtoint, hgl]; exact List.mem_singleton_self _
  obtain ⟨a, aid, hl, -, -⟩ := hG unnG hg
  refine ⟨F, x, aid, hR, ?_⟩
  unfold Equiv.Whole.GlueF4.globalLogE
  rw [lower_unnamed_ptrtoint, hgl]
  have hl' : Maps.lookup unnG.g_ident (Equiv.Sim.VInstr.globals x.st) =
      some (Equiv.Ops.vptr (a, some [aid])) := hl
  simp [List.findSome?, hl', Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?]

/-- **Instance (rule 6), the global side.** On unnamed_ptrtoint.ll, at a reached position of an
entry's table, `@g`'s id is logged by `globalLogE`, it is at most `s0`'s counter, and
`relocR_notGlobal` holds there. -/
theorem unnamed_notGlobal : ∃ e x aid, Entry6 unnamed_ptrtointP e ∧ Reach6 unnamed_ptrtointP e.1 x ∧
    Equiv.Whole.GlueF4.globalLogE (lower unnamed_ptrtointP) x aid ≠ none ∧
    aid.toNat ≤ e.2.2.2.1.1.state_provenance.toNat ∧
    (∀ a, relocR unnamed_ptrtointP e.1 a →
      Equiv.Whole.GlueF4.globalLogE (lower unnamed_ptrtointP) x a = none) := by
  obtain ⟨F, x, aid, hR, hne⟩ := unnamed_global_logged
  obtain ⟨e, he, rfl⟩ := FreshExamples.entry_of_reach6' hR
  exact ⟨e, x, aid, he, hR, hne, globalLogE_some_le inF6_unnamed_ptrtoint he hR hne,
    relocR_notGlobal inF6_unnamed_ptrtoint he hR⟩

/-- **Instance (rule 6), the relocated side.** On heap_gap.ll, at the reached relocated `malloc`
head `y`, `relocR` contains `y`'s id and `relocR_notGlobal` holds at `y`. -/
theorem heap_gap_notGlobal : ∃ e y, Entry6 heap_gapP e ∧ Reach6 heap_gapP e.1 y ∧
    relocR heap_gapP e.1 (np8 y.st) ∧
    (∀ a, relocR heap_gapP e.1 a → Equiv.Whole.GlueF4.globalLogE (lower heap_gapP) y a = none) := by
  obtain ⟨F, y, -, hy, -, -⟩ := heap_gap_both_branches
  obtain ⟨i, mi, ci, hyc⟩ := hy.2.1
  have ey : Equiv.Whole.RunHypF3.nextAddr y.st.1 8 = (Equiv.Whole.F6Mutations.nk8 y.st).toInt := rfl
  have hr : relocR heap_gapP F (np8 y.st) :=
    ⟨y, hy.1, Examples.headMalloc_mallocI8 hyc, rfl, by rw [ey]; exact hy.2.2.1⟩
  obtain ⟨e, he, rfl⟩ := FreshExamples.entry_of_reach6' hy.1
  exact ⟨e, y, he, hy.1, hr, relocR_notGlobal inF6_heap_gap he hy.1⟩

/-- **Mutation: `RNotGlobal` fails at `R := (· = @g's id)`** on unnamed_ptrtoint.ll, at the same
reached position. -/
theorem mut_notGlobal_global : ∃ F x aid, Reach6 unnamed_ptrtointP F x ∧
    ¬ (∀ a, (a = aid) → Equiv.Whole.GlueF4.globalLogE (lower unnamed_ptrtointP) x a = none) := by
  obtain ⟨F, x, aid, hR, hne⟩ := unnamed_global_logged
  exact ⟨F, x, aid, hR, fun h => hne (h aid rfl)⟩

end Equiv.Whole.RelocTestAA.NotGlobalExamples
