import Equiv.Whole.MemF6InitF6Ext6ArgcPl
import Equiv.Ops.MemInvInitF6LExamples

/-!
# Rule 6 for `MemF6InitF6Ext6ArgcPl`

* **Instance** (`argvPl_meta6_PB`): `entry_f4_ptrinit.ll` (`@g = global i32 7`,
  `@p = global ptr @g`), the pointer-global probe where `ModF4` (so `heval`) fails. `mainSetupL`'s
  actual run at the zero oracle returns (`mainSetupL_PB_o0`, kernel evaluation), `hfix` is
  `MemInvInitF6LExamples.hfix_PB` (`initFixes_of_globals` from `CorrWith.globals`), and
  `argvPl_meta6` applies.
* **Mutation** (`next_blk_unmapped_PB`): the conclusion is about `argv`'s block, not any block: on
  the same run the block after `pl.blk` has no metadata, so `isSome` fails there.
-/

namespace Equiv.Whole.MemF6InitF6Ext6ArgcPlExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.MemF6InitF6Ext6ArgcPl
open Equiv.Ops.MemInvInitF6LExamples (o0 hfix_PB)
open Equiv.Ops.MemInvInitF4ModExamples (mB)

/-- The zero-oracle `mainSetupL` run of `entry_f4_ptrinit.ll`, read off by kernel evaluation. -/
def runPB :=
  (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mB 0 "todo" : M CallTarget)).run o0 St.init

/-- An actual `mainSetupL` run of the pointer-global probe returns `argc = 1` and `argv`'s
pointer. -/
theorem mainSetupL_PB_o0 : ∃ pl sL, runPB =
    .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) := by
  have h : (match runPB with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val _)], [], fa⟩, _) =>
          decide (v = 1) && decide (fa = {})
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v pl fa sL heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨pl, sL, heq⟩
  · cases h

/-- **Instance**: `argvPl_meta6` on the pointer-global probe's real run. -/
theorem argvPl_meta6_PB : ∃ pl sL, runPB =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] := by
  obtain ⟨pl, sL, h⟩ := mainSetupL_PB_o0
  exact ⟨pl, sL, h, argvPl_meta6 hfix_PB h⟩

/-- **Mutation**: on the same run, the block after `argv`'s has no metadata, so the lemma's
`isSome` conjunct is specific to `pl.blk`. -/
theorem next_blk_unmapped_PB : ∃ pl sL, runPB =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    (sL.mem.meta? (pl.blk + 1)).isSome = false := by
  have h : (match runPB with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val pl)], [], fa⟩, sL) =>
          decide (v = 1) && decide (fa = {}) && !(sL.mem.meta? (pl.blk + 1)).isSome
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v pl fa sL heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := h
    exact ⟨pl, sL, heq, h2⟩
  · cases h

end Equiv.Whole.MemF6InitF6Ext6ArgcPlExamples
