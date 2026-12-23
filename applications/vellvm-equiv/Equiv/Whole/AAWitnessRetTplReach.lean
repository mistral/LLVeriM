import Equiv.Whole.AAWitnessRetTplLib
import Equiv.Whole.AAWitnessRetHeadOk

/-!
# `witness_ret.ll`'s table, reached

`reach_wrJ`: the table `AAWitnessRetTplFacts.WRJ` holds at every reached position of `witness_ret.ll`
(`reach6_tplN` from `wrJ_entry`, `wrJ_instr`, `wrJ_lib`, `wrJ_jump`).

Exports:
* `wrJ_slot`: the `Slot4` clauses of `AAWitnessRetHeadOk.WRHeadFacts` (`k = 2, 4` for `%p`,
  `k = 3, 5` for `%q`), for assembly of `hJ` with the KB/LiveFree half.
* `wrFacts_of`: the `WRFacts` premise `hW` of `AAWitnessRetNoObs.noAddrObs_witness_ret_of`.
* `noAddrObs_witness_ret : AAWitnessRetRunHyp.NoAddrObsWitnessRetStmt`,
  unconditionally.

No `sorry`. Standard axioms only.
-/

namespace Equiv.Whole.AAWitnessRetTplReach
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetNoObs Equiv.Whole.AAWitnessRetTplSteps
open Equiv.Whole.RunHypTplF6 Equiv.Whole.AAWitnessRetTplFacts Equiv.Whole.AAWitnessRetTplLib

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The table is reached**: `WRJ` holds at every reached position of `witness_ret.ll`. -/
theorem reach_wrJ : ∀ F x, Reach6 witness_retP F x → TInv wrL WRJ x :=
  reach6_tplN wrL WRJ wrJ_entry wrJ_instr wrJ_lib wrJ_jump

/-- The table's index is the code suffix's index (below the block's end). -/
theorem wrJ_at {F : FTab} {x : VPos} (hR : Reach6 witness_retP F x) {k : Nat} (hk : k ≤ 8)
    (hc : x.top.code = witness_retB0.blk_code.drop k) : WRJ witness_retB0 k x := by
  obtain ⟨-, -, b, hb, k', -, hc', hI⟩ := reach_wrJ F x hR
  have hb : b = witness_retB0 := List.mem_singleton.1 hb
  subst hb
  have hl := congrArg List.length (hc.symm.trans hc')
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hcode⟩ := wr_code
  rw [hcode, List.length_drop, List.length_drop] at hl
  simp only [List.length_cons, List.length_nil] at hl
  have : k' = k := by omega
  subst this
  exact hI

theorem slot4_of_blk {y : raw_id} {x : VPos} {a : Z} {aid : N} (h : Blk y x a aid) :
    AAWitnessRetHeadOk.Slot4 y x := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := h
  obtain ⟨mb, h0⟩ := h6 0 (by omega)
  refine ⟨a, aid, _, h1, by omega, by omega, ⟨_, mb, h0⟩, h5, rfl, ?_, ?_⟩
  · show 4 ≤ size8N.toNat
    rw [size8N_toNat]; omega
  · show 4 ∣ GlueF4.mallocAlign.toNat
    decide

/-- **`Slot4` from the table**: the `Slot4` clauses of `WRHeadFacts` at `k = 2..5`. -/
theorem wrJ_slot {b : block dtyp} {k : Nat} {x : VPos} (h : WRJ b k x) :
    (k = 2 ∨ k = 4 → AAWitnessRetHeadOk.Slot4 pId x) ∧ (k = 3 ∨ k = 5 → AAWitnessRetHeadOk.Slot4 qId x) := by
  obtain ⟨-, -, h2, -⟩ := h
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨_, _, _, _, hP, -, -⟩ := h2 (by omega) (by omega)
    exact slot4_of_blk hP
  · obtain ⟨_, _, _, _, -, hQ, -⟩ := h2 (by omega) (by omega)
    exact slot4_of_blk hQ

/-- `Slot4` at a reached position, by index (the `Slot4` part of `hJ`). -/
theorem wr_slot {F : FTab} {x : VPos} (hR : Reach6 witness_retP F x) {k : Nat}
    (hc : x.top.code = witness_retB0.blk_code.drop k) :
    (k = 2 ∨ k = 4 → AAWitnessRetHeadOk.Slot4 pId x) ∧ (k = 3 ∨ k = 5 → AAWitnessRetHeadOk.Slot4 qId x) := by
  by_cases hk : k ≤ 8
  · exact wrJ_slot (wrJ_at hR hk hc)
  · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

theorem loadFacts_of {y : raw_id} {x : VPos} {a : Z} {aid : N}
    (hy : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (h : NoPtr4 y x) : LoadFacts y x :=
  ⟨a, aid, hy, h a aid hy⟩

theorem freeFacts_of {y : raw_id} {x : VPos} (h : Lg y x) : FreeFacts y x := by
  obtain ⟨a, aid, hy, hl⟩ := h
  exact ⟨a, aid, _, hy, hl, rfl⟩

/-- **`WRFacts` from the table**: `hW` of `noAddrObs_witness_ret_of`. -/
theorem wrFacts_of : ∀ F x, Reach6 witness_retP F x → ∀ k, x.top.code = witness_retB0.blk_code.drop k →
    WRFacts k x := by
  intro F x hR k hc
  by_cases hk : k ≤ 8
  · obtain ⟨-, -, h2, h3, h4, h7⟩ := wrJ_at hR hk hc
    refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
    · obtain ⟨_, _, _, _, hP, -, -⟩ := h2 (by omega) (by omega)
      exact loadFacts_of hP.1 (h3 (by omega) (by omega))
    · obtain ⟨_, _, _, _, -, hQ, -⟩ := h2 (by omega) (by omega)
      exact loadFacts_of hQ.1 (h4 (by omega) (by omega))
    · exact freeFacts_of (h7 (by omega) (by omega)).2
    · exact freeFacts_of (h7 (by omega) (by omega)).1
  · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩

/-- **Unconditionally on `witness_ret.ll`**: no reached position reads an
address, at any `S`. -/
theorem noAddrObs_witness_ret : AAWitnessRetRunHyp.NoAddrObsWitnessRetStmt :=
  noAddrObs_witness_ret_of wrFacts_of

end Equiv.Whole.AAWitnessRetTplReach

