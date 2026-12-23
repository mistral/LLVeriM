import LLVM2Lean.IR.Memory.Model.Stack

/-!
# Footprint shapes and agreeing effects

What the laws of `Model.Laws` and the per-operation files (`Model.LawsBulk`, `Model.LawsMeta`,
`Model.LawsStack`, `Model.LawsAlloc`, `Model.LawsRealloc`, `Model.LawsInit`) share:

* the footprints of `free` and `memcpy` (also `memmove`'s) at a pointer with provenance;
* **agreeing effects** (`EffectAgree`, the substance of `readDet`): two runs of an observer
  (`agree_withMem`), of a write of the same bytes at the same place (`effect_write`), of an
  allocation appending the same block (`effect_push`) and of the same `setLive`
  (`effect_setLive`), from memories with equal `glob`;
* a store leaves `glob` equal (`glob_run_store`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## Footprint shapes -/

theorem fp_free_val {fam : Fam} {q : Ptr} {m : Mem} (hq : q ≠ Ptr.null) :
    MemInst.fp (Op.free fam (.val q)) m = ⟨fun _ => False, fun _ => False,
      fun b => b = q.blk ∧ (globOf m).hasBlock b, fun b => b = q.blk ∧ (globOf m).hasBlock b⟩ := by
  simp [MemInst.fp, fpG, viaPtr, hq]

theorem fp_free_wcells (fam : Fam) (p : PPtr) (m : Mem) (l : BlockId × Nat) :
    ¬ (MemInst.fp (Op.free fam p) m).wcells l := by
  cases p with
  | val q =>
    by_cases hq : q = Ptr.null
    · simp [MemInst.fp, fpG, viaPtr, hq, Footprint.empty]
    · rw [fp_free_val hq]; exact id
  | noprov _ => exact id
  | poison => exact id

theorem fp_free_wrecs {fam : Fam} {p : PPtr} {m : Mem} {b : BlockId}
    (h : (MemInst.fp (Op.free fam p) m).wrecs b) : (MemInst.fp (Op.free fam p) m).rrecs b := by
  cases p with
  | val q =>
    by_cases hq : q = Ptr.null
    · simp [MemInst.fp, fpG, viaPtr, hq, Footprint.empty] at h
    · rw [fp_free_val hq] at h ⊢; exact h
  | noprov _ => exact h.elim
  | poison => exact h.elim

theorem fp_memcpy_val {d s : Ptr} {len : Nat} {m : Mem} (hl : len ≠ 0) :
    MemInst.fp (Op.memcpy (.val d) (.val s) len) m =
      ⟨fun l => cellsIn s.blk s.off.toNat len l ∧ (globOf m).inBlock l,
        fun l => cellsIn d.blk d.off.toNat len l ∧ (globOf m).inBlock l,
        fun b => (b = s.blk ∨ b = d.blk) ∧ (globOf m).hasBlock b, fun _ => False⟩ := by
  simp [MemInst.fp, fpG, memcpyFp, hl]

/-- Without a copy (an operand without provenance, or poison), the footprint has no cell, and its
records are the operands' with provenance, at a nonzero length. -/
theorem fp_memcpy_of_not {dst src : PPtr} {len : Nat} {m : Mem}
    (h : ¬ ∃ d s, dst = .val d ∧ src = .val s ∧ len ≠ 0) :
    (∀ l, ¬ (MemInst.fp (Op.memcpy dst src len) m).reads l) ∧
    (∀ l, ¬ (MemInst.fp (Op.memcpy dst src len) m).wcells l) ∧
    (∀ b, ¬ (MemInst.fp (Op.memcpy dst src len) m).wrecs b) ∧
    (∀ q, len ≠ 0 → (dst = .val q ∨ src = .val q) → (globOf m).hasBlock q.blk →
      (MemInst.fp (Op.memcpy dst src len) m).rrecs q.blk) := by
  cases dst <;> cases src <;> by_cases hl : len = 0 <;>
    simp_all [MemInst.fp, fpG, memcpyFp, Footprint.empty]

/-! ## Agreeing effects -/

/-- An observer step agrees with itself across two memories with equal `glob`. -/
theorem agree_withMem {α : Type} {f : Footprint BlockId (BlockId × Nat)} {m₁ m₂ : Mem}
    (hg : globOf m₁ = globOf m₂) (hwc : ∀ l, ¬ f.wcells l) (hwr : ∀ b, ¬ f.wrecs b)
    (r : Except Outcome α) : OutcomeAgree (μ := Mem) f m₁ m₂ (withMem m₁ r) (withMem m₂ r) := by
  cases r with
  | error e => exact rfl
  | ok v => exact ⟨rfl, EffectAgree.of_id hg (fun l h => (hwc l h).elim) (fun b h => (hwr b h).elim)⟩

/-- Effects of two writes of the same bytes at the same place, from memories with equal `glob`:
the written cells exist alike and hold the same bytes (a record need not agree: `cellOf` reads
only the static size). -/
theorem effect_write {f : Footprint BlockId (BlockId × Nat)} {m₁ m₂ : Mem}
    (hg : globOf m₁ = globOf m₂) (b : BlockId) (o : Nat) (bs : List Byte)
    (hwc : ∀ l, f.wcells l → cellsIn b o bs.length l) (hwr : ∀ b, ¬ f.wrecs b) :
    EffectAgree (μ := Mem) f m₁ (m₁.writeBytes b o bs) m₂ (m₂.writeBytes b o bs) where
  glob := hg
  wcells l hl := by
    have hin := hwc l hl
    have hs : (m₁.meta? l.1).map (·.size) = (m₂.meta? l.1).map (·.size) := by
      rw [map_meta?_glob m₁ l.1 _ (fun _ => rfl), map_meta?_glob m₂ l.1 _ (fun _ => rfl), hg]
    show cellOf (m₁.writeBytes b o bs) l = cellOf (m₂.writeBytes b o bs) l
    rw [cellOf_writeBytes, cellOf_writeBytes]
    cases h₁ : m₁.meta? l.1 with
    | none =>
      cases h₂ : m₂.meta? l.1 with
      | none => rfl
      | some k₂ => rw [h₁, h₂] at hs; simp at hs
    | some k₁ =>
      cases h₂ : m₂.meta? l.1 with
      | none => rw [h₁, h₂] at hs; simp at hs
      | some k₂ =>
        have hk : k₁.size = k₂.size := by rw [h₁, h₂] at hs; simpa using hs
        dsimp only
        rw [hk, ite_eq_left hin, ite_eq_left hin]
  wrecs b' hb := (hwr b' hb).elim
  created l h₁ h₂ := by
    exfalso
    have h : (cellOf (m₁.writeBytes b o bs) l).isSome := h₂
    rw [cellOf_writeBytes_isSome, show cellOf m₁ l = none from h₁] at h
    simp at h
  createdRec b' h₁ h₂ := by
    exfalso
    have h : (infoOf m₁ b').isSome := h₂
    rw [show infoOf m₁ b' = none from h₁] at h
    simp at h

/-- Effects of two allocations appending the same block (`created_push`, `cellOf_push_new`). -/
theorem effect_push {f : Footprint BlockId (BlockId × Nat)} {m₁ m₂ m₁' m₂' : Mem} {K : BlockMeta}
    (hw₁ : m₁.HWf) (hw₂ : m₂.HWf) (hg : globOf m₁ = globOf m₂)
    (hb₁ : m₁'.blocks = m₁.blocks.push K) (hb₂ : m₂'.blocks = m₂.blocks.push K)
    (hc₁ : m₁'.contents = m₁.contents) (hc₂ : m₂'.contents = m₂.contents)
    (hrest : m₁'.frames = m₂'.frames ∧ m₁'.used = m₂'.used ∧ m₁'.peak = m₂'.peak ∧
      m₁'.copies = m₂'.copies)
    (hwc : ∀ l, ¬ f.wcells l) (hwr : ∀ b, ¬ f.wrecs b) :
    EffectAgree (μ := Mem) f m₁ m₁' m₂ m₂' where
  glob := by
    show globOf m₁' = globOf m₂'
    simp only [globOf, hb₁, hb₂, Array.map_push, blocks_eq_of_glob hg, hrest.1, hrest.2.1,
      hrest.2.2.1, hrest.2.2.2]
  wcells l hl := (hwc l hl).elim
  wrecs b hb := (hwr b hb).elim
  created l h₁ h₂ := by
    have hs := size_eq_of_glob hg
    obtain ⟨hl, -⟩ := created_push hb₁ hc₁ h₁ h₂
    refine ⟨?_, ?_⟩
    · show cellOf m₂ l = none
      unfold cellOf
      rw [hl, hs, meta?_size_none]
    · show cellOf m₂' l = cellOf m₁' l
      rw [cellOf_push_new hw₂ hb₂ hc₂ (hl.trans hs), cellOf_push_new hw₁ hb₁ hc₁ hl]
  createdRec b h₁ h₂ := by
    have hs := size_eq_of_glob hg
    have hb := createdRec_push hb₁ h₁ h₂
    refine ⟨?_, ?_⟩
    · show infoOf m₂ b = none
      simp only [infoOf, hb, hs, meta?_size_none, Option.map_none]
    · show infoOf m₂' b = infoOf m₁' b
      simp only [infoOf, meta?_of_push hb₁, meta?_of_push hb₂, hb, hs, ite_true]

/-- Effects of two `setLive`s of the same block. -/
theorem effect_setLive {f : Footprint BlockId (BlockId × Nat)} {m₁ m₂ : Mem}
    (hg : globOf m₁ = globOf m₂) {b : BlockId} (hk : m₁.meta? b = m₂.meta? b) (lv : Live)
    (hwc : ∀ l, ¬ f.wcells l) (hwr : ∀ b', f.wrecs b' → b' = b) :
    EffectAgree (μ := Mem) f m₁ (m₁.setLive b lv) m₂ (m₂.setLive b lv) where
  glob := globOf_setLive hg hk lv
  wcells l hl := (hwc l hl).elim
  wrecs b' hb' := by
    obtain rfl := hwr b' hb'
    show infoOf (m₁.setLive b' lv) b' = infoOf (m₂.setLive b' lv) b'
    simp only [infoOf, Mem.setLive, Mem.meta?_modifyMeta_self, hk]
  created l h₁ h₂ := by
    exfalso
    have h : (cellOf (m₁.setLive b lv) l).isSome := h₂
    rw [cellOf_setLive, show cellOf m₁ l = none from h₁] at h
    simp at h
  createdRec b' h₁ h₂ := by
    exfalso
    have h : (infoOf (m₁.setLive b lv) b').isSome := h₂
    rw [infoOf_setLive_isSome, show infoOf m₁ b' = none from h₁] at h
    simp at h

/-! ## A store's global part -/

/-- **A store leaves `glob` equal**, so a predicate on `glob` (a `hidden` flag, the alive set, the
frames) survives it although `GRel` leaves those free. -/
theorem glob_run_store {sp : AccSpace} {t : Ty} {p : PPtr} {v : Val} {a : Nat} {m m' : Mem}
    {u : Unit} (h : MemInst.run (Op.store sp t p v a) m = .ok (u, m')) : globOf m' = globOf m := by
  obtain ⟨q, k, rfl, -, -, -, rfl⟩ := Mem.store_eq_ok (Mem.storeVia_ok (unitAns_eq_ok h))
  rfl

end LLVM2Lean.IR.MemInst
