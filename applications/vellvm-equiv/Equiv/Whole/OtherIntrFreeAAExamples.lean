import Equiv.Whole.F6FullAAExamples

/-!
# Rule 6 for the free arm's link `hRL`

`AdAA R relocK`'s relocated set `R` is fixed along the run, while `F6FullAA.RelocAid x aid` asks
for a log entry of `aid` at `x`. A link from `R` to `RelocAid` at *every* reached position (the
pointwise form, `ReadersAALift.freeZeroOk_AA_pt`'s `hRL`) therefore fails before any of `R`'s blocks
is allocated: at `@main`'s entry the log is empty.

* `heap_gap_entry_noRelocAid` (mutation of the pointwise link): on `heap_gap.ll` the entry
  position is reached and no allocation is a `RelocAid` there (`F6Mutations.reach6_main0_entry`'s
  empty log).
* `heap_gap_pointwise_link_empty`: so on `heap_gap.ll` the pointwise link holds only at `R = ∅`,
  although one of its `malloc(8)` blocks is relocated on Vellvm's run
  (`F6FullAAExamples.heap_gap_reach_relocObs`). This is why the free arm takes the head-local link
  (the `ReadersAALift.FreeLinkHead` link, at the `free` operand only).

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.OtherIntrFreeAAExamples
open Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.AASink Equiv.Whole.AASinkExamples Equiv.Whole.F6FullAA Equiv.Whole.F6FullAAExamples
set_option autoImplicit false

set_option maxRecDepth 100000 in
/-- **Mutation** (the pointwise link): on `heap_gap.ll`, `@main`'s entry is reached with an empty
log, so no allocation is a `RelocAid` there. -/
theorem heap_gap_entry_noRelocAid : ∃ F x, Reach6 heap_gapP F x ∧ ∀ aid, ¬ RelocAid x aid := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  obtain ⟨F, x, hR, -, -, hlog, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  exact ⟨F, x, hR, fun aid ⟨le, hl, _⟩ => by rw [hlog aid] at hl; cases hl⟩

/-- **The pointwise link forces `R = ∅`** on `heap_gap.ll` (for the `F` of the reached entry), while
the same program relocates a block on Vellvm's run (`heap_gap_reach_relocObs`). -/
theorem heap_gap_pointwise_link_empty : ∃ F, (∀ R : N → Prop,
    (∀ x, Reach6 heap_gapP F x → ∀ aid, R aid → RelocAid x aid) → ∀ aid, ¬ R aid) ∧
    ∃ F' x, Reach6 heap_gapP F' x ∧ BadAddrObsAA (RelocAid x) F' x := by
  obtain ⟨F, x, hR, hn⟩ := heap_gap_entry_noRelocAid
  exact ⟨F, fun _ hRL aid hr => hn aid (hRL x hR aid hr), heap_gap_reach_relocObs⟩

end Equiv.Whole.OtherIntrFreeAAExamples
