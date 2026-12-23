import Equiv.Ops.MemInvLate

/-!
# LLVM2Lean-only code blocks at entry

`initModule` allocates a zero-size `.func` block (`allocFunc`) for every function definition,
declaration and label. The definitions' and declarations' blocks are paired late with Vellvm's
pointer slots (`MemInv.pair_late_func`); a block with no Vellvm counterpart (a label, or a
function Vellvm does not allocate) is left unmapped: `MemInv.alloc_func_unmapped`. A zero-size
block has no bytes, so `MemRel.alive` does not ask for a mapped id, and the map is unchanged.

Equations only; the axioms are propext, Classical.choice and Quot.sound.
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem Live BlockId BlockMeta Ptr Kind Byte)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **An unmapped code block keeps `MemRel`** (module docstring). -/
theorem _root_.Equiv.Bridge.MemRel.alloc_func_unmapped {μ : MemMap} {s : VState} {m m1 : Mem}
    (hmem : MemRel μ s m) {c : Nat} {u l : Bool} {q : Ptr}
    (hL : m.allocFunc c u l = .ok (q, m1)) : MemRel μ s m1 := by
  obtain ⟨x, -, hq, hm'⟩ := LLVM2Lean.IR.Mem.alloc_eq_ok hL
  have hqb : q.blk = m.blocks.size := by rw [hq]
  have hmo : ∀ b, b ≠ q.blk → m1.meta? b = m.meta? b := fun b hb => by
    have : ¬ b = m.blocks.size := by rw [← hqb]; exact hb
    rw [hm', LLVM2Lean.IR.Mem.meta?_push]; simp [this]
  obtain ⟨kq, hkq, hkqs, hkqk⟩ : ∃ kq : BlockMeta, m1.meta? q.blk = some kq ∧ kq.size = 0 ∧
      kq.kind = .func := by
    rw [hm', LLVM2Lean.IR.Mem.meta?_push, ite_eq_left_of_eq_true _ _ (eq_true hqb)]
    exact ⟨_, rfl, rfl, rfl⟩
  have hfq : m.meta? q.blk = none := by
    rw [hqb]; simp [LLVM2Lean.IR.Mem.meta?]
  have hne : ∀ b k, m.meta? b = some k → b ≠ q.blk := fun b k hk he => by
    rw [he, hfq] at hk; cases hk
  have hby : ∀ b o, m1.byteAt b o = m.byteAt b o := fun b o => by rw [hm']; rfl
  have hfrm : m1.frames = m.frames := by rw [hm']
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs, g', h6a, h6b, h6c⟩, h7⟩ := hmem
  have hsz : ∀ b, memSized m1 b → memSized m b := by
    rintro b ⟨k, hk, hs⟩
    by_cases hb : b = q.blk
    · subst hb; rw [hkq] at hk; cases hk; rw [hkqs] at hs; exact absurd hs (Nat.lt_irrefl 0)
    · exact ⟨k, (hmo b hb) ▸ hk, hs⟩
  refine ⟨h1, fun x b base hx => ?_, fun a mb aid' ha => ?_, fun x b base k o hx hk hl ho => ?_,
    fun b k hb0 hk hl hsz hcp => ?_, ⟨fs, g', h6a, ?_, h6c⟩, ?_⟩
  · obtain ⟨k, hk⟩ := h2 x b base hx
    exact ⟨k, (hmo b (hne b k hk)).trans hk⟩
  · rcases h3 a mb aid' ha with h | ⟨x, b, b', k, e1, e2, e3, e4, e5, e6, e7, e8⟩
    · exact .inl h
    · refine .inr ⟨x, b, b', k, e1, e2, (hmo b (hne b k e3)).trans e3, e4, e5, ?_, e7, e8⟩
      rw [hby]; exact e6
  · obtain ⟨k0, hk0⟩ := h2 x b base hx
    rw [hmo b (hne b k0 hk0)] at hk
    exact h4 x b base k o hx hk hl ho
  · by_cases hb : b = q.blk
    · subst hb; rw [hkq] at hk; cases hk; rw [hkqs] at hsz; exact absurd hsz (Nat.lt_irrefl 0)
    · rw [hmo b hb] at hk; exact h5 b k hb0 hk hl hsz hcp
  · rw [hfrm]; exact ListRel_frames_congr2 hsz h6b rfl
  · obtain ⟨t1, t2⟩ := h7
    refine ⟨fun r' ps hr' p hp => ?_, fun b k fam hk hkind' hl hsz => ?_⟩
    · obtain ⟨x, b, k, fam, a1, a2, a3, a4, a5⟩ := t1 r' ps hr' p hp
      exact ⟨x, b, k, fam, a1, a2, (hmo b (hne b k a3)).trans a3, a4, a5⟩
    · by_cases hb : b = q.blk
      · subst hb; rw [hkq] at hk; cases hk; rw [hkqk] at hkind'; cases hkind'
      · rw [hmo b hb] at hk; exact t2 b k fam hk hkind' hl hsz

/-- **An unmapped code block keeps `MemInv`** (module docstring): the map is unchanged. -/
theorem MemInv.alloc_func_unmapped {μ : MemMap} {s : VState} {m m1 : Mem} (h : MemInv μ s m)
    {c : Nat} {u l : Bool} {q : Ptr} (hL : m.allocFunc c u l = .ok (q, m1)) : MemInv μ s m1 :=
  ⟨h.rel.alloc_func_unmapped hL, h.prov, h.vframes, h.vheap, h.wf.alloc hL,
    h.heapNotDead.alloc_notHeap hL (fun fam he => by cases he), h.globs, h.copyStack.alloc hL⟩

end Equiv.Ops
