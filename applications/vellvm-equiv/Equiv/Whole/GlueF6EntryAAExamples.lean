import Equiv.Whole.GlueF6EntryAA
import Equiv.Whole.RelocFreshEntryAAExamples
import Equiv.Whole.F6FullAAExamples
import Equiv.Whole.GlueF6FullExamples

/-!
# Rule 6 for `GlueF6EntryAA`

* The `Ad`-generalised statements are `rfl` at the default (`example`s).
* **Instance, end to end** (`entryMain0F6_AA_ret1`): `entryMain0F6_AA` on `ret1.ll` under
  `RunHypF6AA`, so `hE0` at `Ad0AA (relocR p (F0 p))` is inhabited at a real program.
* **Instance, non-empty `R`** (`ext6Main0_Ad0AA_heap_gap`): on `heap_gap.ll`, whose reached
  relocated `malloc` head puts an id in `relocR heap_gapP e.1`, that `R` is fresh at the entry
  (`FreshMain0`, `FreshArgc`), so (A) holds at `Ad0AA R` with `R` non-empty.
* **Mutation** (`not_freshArgc_argv`, `not_freshArgc_argv_heap_gap`): an `R` that contains `argv`'s id `1`
  is not fresh at any entry (the counter is at least `2`, `ProvGe2F6.two_le_entry`), so conjunct (i)
  of `Ad0AA` cannot be supplied that way. `GlueF6RqKeyExamples.not_ad0AA_reloc` is the same failure
  at the agreement itself.
-/

namespace Equiv.Whole.GlueF6EntryAAExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6 Entry6)
open Equiv.Whole.F6Corpus (heap_gapP heap_gapM inF6_heap_gap corrP_heap_gap)
open Equiv.Whole.GlueF6EntryAA (FreshMain0 FreshArgc)
open Equiv.Whole.GlueF6RqKeyExamples (Ad0AA)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! The `Ad`-generalised entry statements are the earlier ones at their default. -/
example (p m) : Equiv.Whole.EntryF6.MemF6InitMain0 p m =
    Equiv.Whole.EntryF6.MemF6InitMain0 p m (Ad := Equiv.Whole.RelF6.AddrAgreeNoArgv) := rfl
example (p m) : Equiv.Whole.EntryF6.MemF6InitArgc p m =
    Equiv.Whole.EntryF6.MemF6InitArgc p m (Ad := Equiv.Whole.RelF6.AddrAgreeNoArgv) := rfl
example (p m) : Equiv.Whole.MemPtrsEntry6Init.Ext6Main0 p m =
    Equiv.Whole.MemPtrsEntry6Init.Ext6Main0 p m (Ad := Equiv.Whole.RelF6.AddrAgreeNoArgv) := rfl
example (p m) : Equiv.Whole.MemPtrsEntry6Init.Ext6Argc p m =
    Equiv.Whole.MemPtrsEntry6Init.Ext6Argc p m (Ad := Equiv.Whole.RelF6.AddrAgreeNoArgv) := rfl

/-- **Instance (end to end)**: `hE0` at `Ad0AA (relocR p (F0 p))` on `ret1.ll`. -/
theorem entryMain0F6_AA_ret1 :
    Equiv.Whole.GlueF6.EntryMain0F6 Equiv.Whole.ExamplesRunF1.ret1P Equiv.Whole.ExamplesRunF1.ret1M
      (Ad := Ad0AA (RelocTestAA.relocR Equiv.Whole.ExamplesRunF1.ret1P
        (RelocTestAA.F0 Equiv.Whole.ExamplesRunF1.ret1P))) :=
  GlueF6EntryAA.entryMain0F6_AA _ _ Equiv.Whole.GlueF6FullExamples.inF6_ret1
    Equiv.Whole.ExamplesRunF1.corrP_ret1 Equiv.Whole.F6FullAAExamples.runHypF6AA_ret1

/-- On `heap_gap.ll`, a reached entry's `relocR` is non-empty and fresh at both entry forms. -/
theorem heap_gap_fresh : ∃ e aid, Entry6 heap_gapP e ∧ RelocTestAA.relocR heap_gapP e.1 aid ∧
    FreshMain0 heap_gapP (RelocTestAA.relocR heap_gapP e.1) ∧
    FreshArgc heap_gapP (RelocTestAA.relocR heap_gapP e.1) := by
  obtain ⟨e, aid, he, hr, -⟩ := RelocTestAA.FreshExamples.heap_gap_fresh_entry
  refine ⟨e, aid, he, hr, ?_, ?_⟩
  · intro e' he' σ1 σ2 va hal hst a ha hra
    have h1 := RelocTestAA.relocR_gt_s0 inF6_heap_gap he hra
    have h2 := RelocTestAA.va_prov rfl hal hst
    rw [Equiv.Whole.F6.entry6_s0 he he'] at h1
    omega
  · intro e' he' a ha hra
    have h1 := RelocTestAA.relocR_gt_s0 inF6_heap_gap he hra
    rw [Equiv.Whole.F6.entry6_s0 he he'] at h1
    omega

/-- **Instance (non-empty `R`)**: (A) at `Ad0AA R` on `heap_gap.ll`, with `R` the reached entry's
`relocR`, which contains the relocated head's id. -/
theorem ext6Main0_Ad0AA_heap_gap : ∃ e aid, Entry6 heap_gapP e ∧
    RelocTestAA.relocR heap_gapP e.1 aid ∧
    Equiv.Whole.MemPtrsEntry6Init.Ext6Main0 heap_gapP heap_gapM
      (Ad := Ad0AA (RelocTestAA.relocR heap_gapP e.1)) ∧
    Equiv.Whole.MemPtrsEntry6Init.Ext6Argc heap_gapP heap_gapM
      (Ad := Ad0AA (RelocTestAA.relocR heap_gapP e.1)) :=
  let ⟨e, aid, he, hr, h0, hA⟩ := heap_gap_fresh
  ⟨e, aid, he, hr, GlueF6EntryAA.ext6Main0_Ad0AA _ _ inF6_heap_gap corrP_heap_gap h0,
    GlueF6EntryAA.ext6Argc_Ad0AA _ _ inF6_heap_gap corrP_heap_gap hA⟩

/-- **Mutation, argc form**: an `R` containing `argv`'s id `1` is not fresh at any program with an
entry. -/
theorem not_freshArgc_argv {p : Equiv.Fragment.Prog} (h : ∃ e, Entry6 p e) {R : N → Prop}
    (hR : R (N.ofNat 1)) : ¬ FreshArgc p R := fun hF => by
  obtain ⟨e, he⟩ := h
  have h2 := Equiv.Whole.ProvGe2F6.two_le_entry he.2.2.1
  unfold Equiv.Whole.ProvGe2F6.pv at h2
  exact hF e he (N.ofNat 1) (by rw [Equiv.Bridge.Num.N_toNat_ofNat]; omega) hR

/-- **Mutation, on `heap_gap.ll`**: `R := (· = 1)` (`argv`'s id) is not fresh, so it gives no
`Ad0AA` at the entry. -/
theorem not_freshArgc_argv_heap_gap : ¬ FreshArgc heap_gapP (fun a => a = N.ofNat 1) :=
  let ⟨e, _, he, _⟩ := heap_gap_fresh
  not_freshArgc_argv ⟨e, he⟩ rfl

end Equiv.Whole.GlueF6EntryAAExamples
