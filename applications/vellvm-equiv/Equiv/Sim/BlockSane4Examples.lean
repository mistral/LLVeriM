import Equiv.Sim.BlockSane4
import Equiv.Sim.LocalsLive4Examples

/-!
# Rule 6 for `BlockSane4`

* **Instance** (`blockSane4_malloc16`): the real `malloc(16)` of `MemHeapExamples` (LLVM2Lean's
  `Mem.malloc .malloc 16 16`, block 1, related to Vellvm's allocation 1 by `free16μ`) is sane: block 1
  has alignment 16, is not hidden and is a `.heap .malloc` block.
* **Mutation, hidden heap block** (`not_blockSane4_hidden`): the same memory with block 1 hidden
  (`Mem.modifyMeta`, what `setFrameHidden` does) is not sane. This is the `BlockExcused` disjunct
  `memIntr_sim4_rest` could not discharge (LLVM2Lean UB, Vellvm defined).
* **Mutation, family `libRO`** (`not_blockSane4_libRO`): block 1 as
  a `.heap .libRO` block (the read-only C-library family) is not sane.
* **Mutation, alignment 0** (`not_blockSane4_align0`): block 1 with `align := 0` is not sane.
* **Instance on a real run** (`argc_blockSane4`): `argc_f4.ll`'s `main` entry
  state after the real zero-oracle `mainSetupL` (`@g`, `argv`'s blocks) is sane under every map
  (`allSane`, checked by `decide +kernel` on the run; `blockSane4_of_allSane`).
* **Mutation on that state** (`argc_not_blockSane4_align0`): `argv`'s block 5 with `align := 0` is not
  sane under `μ5`, which maps `argv`'s allocation to block 5.
-/

namespace Equiv.Sim.BlockSane4Examples

open Equiv.Sim.BlockSane4 Equiv.Ops.HeapExamples Equiv.Sim.LocalsLive4Examples
open LLVM2Lean.IR (Mem BlockMeta)

/-- **Instance**: `malloc(16)`'s memory under `free16μ`. -/
theorem blockSane4_malloc16 : BlockSane4 free16μ malloc16L := by
  have h : ∀ (aid : N) (b : Nat) (base : Z), free16μ.ι.blockOf aid = some (b, base) → b = 1 := by
    intro aid b base hb
    have : (free16Tab.find? (·.1 == aid)).map Prod.snd = some (b, base) := hb
    simp only [free16Tab, List.find?_cons, List.find?_nil] at this
    split at this <;> simp_all
  have hk : (match malloc16L.meta? 1 with
      | some k => decide (0 < k.align) && !k.hidden && decide (k.kind = .heap .malloc)
      | none => false) = true := by decide +kernel
  intro aid b base k hb hkb
  obtain rfl := h aid b base hb
  rw [hkb] at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
  refine ⟨hk.1.1, fun _ _ => hk.1.2, fun fam hf => ?_⟩
  rw [hk.2] at hf; injection hf with hf; exact hf.symm

/-- `malloc16L` with block 1's record changed by `f`. -/
def malloc16With (f : BlockMeta → BlockMeta) : Mem := malloc16L.modifyMeta 1 f

/-- **Mutation**: the heap block hidden. -/
theorem not_blockSane4_hidden : ¬ BlockSane4 free16μ (malloc16With fun k => { k with hidden := true }) := by
  intro h
  have hk : ((malloc16With fun k => { k with hidden := true }).meta? 1).map
      (fun k => (decide (k.kind = .heap .malloc), k.hidden)) = some (true, true) := by decide +kernel
  cases e : (malloc16With fun k => { k with hidden := true }).meta? 1 with
  | none => rw [e] at hk; cases hk
  | some k =>
    rw [e] at hk
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hk
    have := h.heap_visible free16μ_blockOf e hk.1
    rw [hk.2] at this; cases this

/-- **Mutation, family `libRO`** (clause (c)): the heap block
relabelled as the C library's read-only family (`Fam.libRO`, strerror's buffer,
`Sem/Libc/LibState.lean:277`), which `BlockMeta.readOnly` makes read-only (`IR/Memory/Mem.lean:218-226`),
is not sane. -/
theorem not_blockSane4_libRO :
    ¬ BlockSane4 free16μ (malloc16With fun k => { k with kind := .heap .libRO }) := by
  intro h
  have hk : ((malloc16With fun k => { k with kind := .heap .libRO }).meta? 1).map
      (fun k => decide (k.kind = .heap .libRO)) = some true := by decide +kernel
  cases e : (malloc16With fun k => { k with kind := .heap .libRO }).meta? 1 with
  | none => rw [e] at hk; cases hk
  | some k =>
    rw [e] at hk
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at hk
    exact h.not_libRO free16μ_blockOf e hk

/-- **Mutation**: the heap block with alignment 0. -/
theorem not_blockSane4_align0 : ¬ BlockSane4 free16μ (malloc16With fun k => { k with align := 0 }) := by
  intro h
  have hk : ((malloc16With fun k => { k with align := 0 }).meta? 1).map (fun k => decide (k.align = 0))
      = some true := by
    decide +kernel
  cases e : (malloc16With fun k => { k with align := 0 }).meta? 1 with
  | none => rw [e] at hk; cases hk
  | some k =>
    rw [e] at hk
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at hk
    have := h.align_pos free16μ_blockOf e
    omega

section ArgcRun
open LLVM2Lean FVM LLVM2Lean.IR

/-- Every block of `m` is sane: positive alignment, and a heap block is not hidden and is a
`malloc` block. -/
def allSane (m : Mem) : Bool :=
  m.blocks.all fun k => decide (0 < k.align) &&
    (match k.kind with | .heap f => !k.hidden && decide (f = .malloc) | _ => true)

/-- A memory whose blocks are all sane is `BlockSane4` under every map. -/
theorem blockSane4_of_allSane {m : Mem} (h : allSane m = true) (μ : Equiv.Bridge.MemMap) :
    BlockSane4 μ m := by
  intro aid b base k _ hk
  unfold allSane at h
  have hb : b < m.blocks.size := by
    unfold Mem.meta? at hk
    exact (Array.getElem?_eq_some_iff.mp hk).1
  have hkb : m.blocks[b] = k := by
    unfold Mem.meta? at hk
    exact (Array.getElem?_eq_some_iff.mp hk).2
  have := Array.all_eq_true.mp h b hb
  rw [hkb] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨this.1, fun fam hf => ?_, fun fam hf => ?_⟩
  · have h2 := this.2
    rw [hf] at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    exact h2.1
  · have h2 := this.2
    rw [hf] at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    exact h2.2

/-- The argc run's entry memory: every block is sane. -/
theorem argcRunSane : ∃ pl sL,
    (letI : Who := Who.main;
      (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    allSane sL.mem = true ∧
    (match sL.mem.meta? 5 with | some k => decide (0 < k.align) | none => false) = true := by
  have h : (match (letI : Who := Who.main;
      (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val _)], [], fa⟩, s) =>
        decide (v = 1) && decide (fa = {}) && allSane s.mem &&
          (match s.mem.meta? 5 with | some k => decide (0 < k.align) | none => false)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v p fa s heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩ := h
    exact ⟨p, s, heq, ha, hb⟩
  · cases h

/-- **Instance on a real run**: `argc_f4.ll`'s `main` entry state after the
real zero-oracle `mainSetupL` (globals, `argv`'s blocks) is `BlockSane4` under every map, in
particular under `μ5`, which relates `argv`'s allocation to block 5. -/
theorem argc_blockSane4 : ∃ pl sL,
    (letI : Who := Who.main;
      (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    ∀ μ, BlockSane4 μ sL.mem := by
  obtain ⟨pl, sL, hrun, ha, -⟩ := argcRunSane
  exact ⟨pl, sL, hrun, blockSane4_of_allSane ha⟩

/-- **Mutation on the same real state**: `argv`'s block 5 with alignment 0 is not sane under `μ5`. -/
theorem argc_not_blockSane4_align0 : ∃ pl sL,
    (letI : Who := Who.main;
      (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    ¬ BlockSane4 μ5 (sL.mem.modifyMeta 5 fun k => { k with align := 0 }) := by
  obtain ⟨pl, sL, hrun, -, h5⟩ := argcRunSane
  refine ⟨pl, sL, hrun, fun h => ?_⟩
  cases e : sL.mem.meta? 5 with
  | none => rw [e] at h5; cases h5
  | some k =>
    have hm : (sL.mem.modifyMeta 5 fun k => { k with align := 0 }).meta? 5 =
        some { k with align := 0 } := by
      simp only [Mem.meta?_modifyMeta_self, e, Option.map_some]
    have := h.align_pos (aid := N.ofNat 1) (base := 0) (by decide +kernel) hm
    simp at this

end ArgcRun

end Equiv.Sim.BlockSane4Examples
