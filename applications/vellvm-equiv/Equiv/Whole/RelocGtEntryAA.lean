import Equiv.Whole.RelocFreshEntryAAExamples

/-!
# relocated ids are above the entry counter

Every id in the relocated set `relocR p e.1` of an entry `e` is above Vellvm's
provenance counter at `e`'s entry position (`relocR_gt_entry`) and at its entry state
(`relocR_gt_entry_s0`). So a relocated id is never one of `argv`'s two Vellvm-only ids
(`relocR_not_argv`, which the AA address invariant's `ArgvAid ∨ R` exemption uses).

Route: `relocR_gt_s0` gives
`prov(s0) + 1 < aid`, and `mainEntry_prov` gives `prov(x0) = prov(s0) + 1` (both in
`RelocFreshEntryAA`).
`relocR_gt_entry` is their combination and `relocR_gt_entry_s0` a weakening of `relocR_gt_s0`.
`relocR_not_argv` is per entry table `e.1`; at `F0 p` it is `relocR_not_argv_F0`.

`N` has no order instance here, so the bounds compare `N.toNat` values, as `ProvGe2F6.pv` and
`Ops.ProvBound` do.

`GtEntryExamples`: on heap_gap.ll, the relocated `malloc` head's id is in `relocR` at an
entry's table, and is above that entry's counter (`heap_gap_relocR_gt_entry`). Mutation: without the
`relocR` premise, the bound fails at `argv`'s id `1` (`mut_gt_entry_argv`).

Axioms: every declaration here uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Entry6)

open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocTestAA

/-- **A relocated id is above the counter at the entry position**: for an entry `e` of `p`'s run
(`Entry6`) and `aid ∈ relocR p e.1`, Vellvm's provenance counter at `e`'s entry position `x0` is
below `aid` (`relocR_gt_s0` at `mainEntry_prov`). -/
theorem relocR_gt_entry {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {aid : N}
    (h : relocR p e.1 aid) : e.2.2.2.2.st.1.state_provenance.toNat < aid.toNat := by
  have h1 := relocR_gt_s0 hp he h
  have h2 := mainEntry_prov he.2.1
  omega

/-- **A relocated id is above the counter of the entry state** `s0` (a weakening of
`relocR_gt_s0`). -/
theorem relocR_gt_entry_s0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {aid : N}
    (h : relocR p e.1 aid) : e.2.2.2.1.1.state_provenance.toNat < aid.toNat := by
  have h1 := relocR_gt_s0 hp he h
  omega

/-- **The entry position's counter is at least `2`** (`ProvGe2F6.two_le_entry`, `mainEntry_mono`):
`argv`'s two Vellvm-only ids `1` and `2` are below it. -/
theorem two_le_entry_pos {p : Equiv.Fragment.Prog}
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) :
    2 ≤ e.2.2.2.2.st.1.state_provenance.toNat :=
  Nat.le_trans (Equiv.Whole.ProvGe2F6.two_le_entry he.2.2.1)
    (Equiv.Whole.ProvGe2F6.mainEntry_mono he.2.1)

/-- **A relocated id is not one of `argv`'s ids** (`RelF6.ArgvAid`: `1` or `2`): both are at most the
entry counter, and a relocated id is above it. -/
theorem relocR_not_argv {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {aid : N}
    (h : relocR p e.1 aid) : ¬ Equiv.Whole.RelF6.ArgvAid aid := by
  have h1 := relocR_gt_entry hp he h
  have h2 := two_le_entry_pos he
  rintro (rfl | rfl)
  · have e1 : (N.ofNat 1).toNat = 1 := rfl
    omega
  · have e2 : (N.ofNat 2).toNat = 2 := rfl
    omega

/-! ## Rule 6 on heap_gap.ll -/

namespace GtEntryExamples

open Equiv.Whole.F6Mutations (mallocI8 nk8 np8)
open Equiv.Whole.F6Corpus (heap_gapP inF6_heap_gap)
open Equiv.Whole.OtherIntrMallocAA (RelocHead heap_gap_both_branches)
open Equiv.Whole.RelocTestAA.FreshExamples (entry_of_reach6')

/-- At a `RelocHead` (a reached `malloc(8)` head with Vellvm address `8 mod 16`), the next id is
in `relocR`. -/
theorem relocR_of_relocHead {p : Equiv.Fragment.Prog} {F : FTab} {y : VPos} (hy : RelocHead p F y) :
    relocR p F (np8 y.st) := by
  obtain ⟨hR, ⟨i, mi, ci, hyc⟩, h8, -⟩ := hy
  refine ⟨y, hR, Examples.headMalloc_mallocI8 hyc, rfl, ?_⟩
  have e : Equiv.Whole.RunHypF3.nextAddr y.st.1 8 = (nk8 y.st).toInt := rfl
  rw [e]; exact h8

/-- **Instance (rule 6): `relocR_gt_entry` on heap_gap.ll.** Its relocated `malloc(8)` head's id is in
`relocR` at an entry's table, and is above that entry's counter. -/
theorem heap_gap_relocR_gt_entry : ∃ e aid, Entry6 heap_gapP e ∧ relocR heap_gapP e.1 aid ∧
    e.2.2.2.2.st.1.state_provenance.toNat < aid.toNat := by
  obtain ⟨F, y, -, hy, -, -⟩ := heap_gap_both_branches
  obtain ⟨e, he, rfl⟩ := entry_of_reach6' hy.1
  have hr := relocR_of_relocHead hy
  exact ⟨e, _, he, hr, relocR_gt_entry inF6_heap_gap he hr⟩

/-- **Mutation: the bound needs the `relocR` premise.** On heap_gap.ll, `argv`'s id `1` is not above
the entry counter (which is at least `2`). So `relocR_gt_entry` does not hold for every id. -/
theorem mut_gt_entry_argv : ∃ e, Entry6 heap_gapP e ∧
    ¬ e.2.2.2.2.st.1.state_provenance.toNat < (N.ofNat 1).toNat := by
  obtain ⟨F, y, -, hy, -, -⟩ := heap_gap_both_branches
  obtain ⟨e, he, -⟩ := entry_of_reach6' hy.1
  have h2 := two_le_entry_pos he
  have e1 : (N.ofNat 1).toNat = 1 := rfl
  exact ⟨e, he, by omega⟩

end GtEntryExamples

end Equiv.Whole.RelocTestAA
