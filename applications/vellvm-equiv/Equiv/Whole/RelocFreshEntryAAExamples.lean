import Equiv.Whole.RelocFreshEntryAA
import Equiv.Whole.RelocTestAAExamples

/-!
# Rule 6 on heap_gap.ll

`F0 p` is a `Classical.choose` among entries, so a concrete program's reached table need not be
`F0 p` by construction. The `F0` lemmas are `relocR_fresh_entry`/`relocR_gt_s0` at the chosen entry
(`F0_spec`), so rule 6 is stated for these per-table lemmas at heap_gap.ll's reached entry `e`
(`OtherIntrMallocAA.heap_gap_both_branches`), where `relocR heap_gapP e.1` is non-empty.

* Instance `heap_gap_fresh_entry`: at heap_gap's reached entry `e`, the relocated head's id `aid`
  is in `relocR heap_gapP e.1`, it is above `s0`'s counter plus one, and `hfresh` holds at `s0`'s
  counter (the argc form) and at `s0`'s counter plus one (the main0 form, `va_prov`).
  So the freshness is not vacuous.
* Mutation `mut_fresh_bound`: `hfresh` fails when the bound is raised to the relocated id. The
  bound is the point of the statement, not a triviality.
* Mutation `mut_fresh_argv_bound`: without `relocR`, `argv`'s id `1` is at or below `s0`'s counter,
  so the argv lemma needs `relocR`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6 Entry6)
open Equiv.Whole.F6Mutations (np8)
open Equiv.Whole.F6Corpus (heap_gapP inF6_heap_gap)
open Equiv.Whole.OtherIntrMallocAA (heap_gap_both_branches)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocTestAA.FreshExamples

/-- An entry of the run that reaches `y`, at `y`'s table. -/
theorem entry_of_reach6' {p : Equiv.Fragment.Prog} {F : FTab} {y : VPos} (hy : Reach6 p F y) :
    ∃ e, Entry6 p e ∧ e.1 = F := by
  obtain ⟨fv, a, s0, x0, ht, hm, -, he, hg, ha, hpin⟩ := hy
  exact ⟨(F, fv, a, s0, x0), ⟨ht, hm, he, hg, ha, hpin⟩, rfl⟩

/-- **Instance (rule 6).** At heap_gap.ll's reached entry `e`, the relocated head's id is in
`relocR heap_gapP e.1` and above `s0`'s counter plus one, and `hfresh` holds at both entry forms'
counters. -/
theorem heap_gap_fresh_entry : ∃ e aid, Entry6 heap_gapP e ∧ relocR heap_gapP e.1 aid ∧
    e.2.2.2.1.1.state_provenance.toNat + 1 < aid.toNat ∧
    (∀ a : N, a.toNat ≤ e.2.2.2.1.1.state_provenance.toNat → ¬ relocR heap_gapP e.1 a) ∧
    (∀ a : N, a.toNat ≤ e.2.2.2.1.1.state_provenance.toNat + 1 → ¬ relocR heap_gapP e.1 a) := by
  obtain ⟨F, y, -, hy, -, -⟩ := heap_gap_both_branches
  obtain ⟨i, mi, ci, hyc⟩ := hy.2.1
  have ey : Equiv.Whole.RunHypF3.nextAddr y.st.1 8 = (Equiv.Whole.F6Mutations.nk8 y.st).toInt := rfl
  have hr : relocR heap_gapP F (np8 y.st) :=
    ⟨y, hy.1, Examples.headMalloc_mallocI8 hyc, rfl, by rw [ey]; exact hy.2.2.1⟩
  obtain ⟨e, he, rfl⟩ := entry_of_reach6' hy.1
  exact ⟨e, np8 y.st, he, hr, relocR_gt_s0 inF6_heap_gap he hr,
    relocR_fresh_entry inF6_heap_gap he (Nat.le_succ _),
    relocR_fresh_entry inF6_heap_gap he (Nat.le_refl _)⟩

/-- **Mutation: `hfresh` fails when the bound is raised to the relocated id** on heap_gap.ll. -/
theorem mut_fresh_bound :
    ∃ (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos) (aid : N), Entry6 heap_gapP e ∧
    ¬ (∀ a : N, a.toNat ≤ aid.toNat → ¬ relocR heap_gapP e.1 a) := by
  obtain ⟨e, aid, he, hr, -⟩ := heap_gap_fresh_entry
  exact ⟨e, aid, he, fun h => h aid (Nat.le_refl _) hr⟩

/-- **Mutation: `argv`'s id `1` is below the entry counter** on heap_gap.ll (`two_le_entry`), so
`relocR_not_argv_F0` needs `relocR`, not a bare counter bound. -/
theorem mut_fresh_argv_bound : ∃ e, Entry6 heap_gapP e ∧
    (N.ofNat 1).toNat ≤ e.2.2.2.1.1.state_provenance.toNat := by
  obtain ⟨e, -, he, -⟩ := heap_gap_fresh_entry
  have h2 := Equiv.Whole.ProvGe2F6.two_le_entry he.2.2.1
  unfold Equiv.Whole.ProvGe2F6.pv at h2
  exact ⟨e, he, by rw [Equiv.Bridge.Num.N_toNat_ofNat]; omega⟩

end Equiv.Whole.RelocTestAA.FreshExamples
