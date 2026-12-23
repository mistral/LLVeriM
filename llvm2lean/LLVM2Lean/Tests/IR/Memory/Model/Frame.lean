import LLVM2Lean.IR.Memory.Model.Sep

/-!
# A store keeps the loads outside it, from the generic layer

A demonstration of the generic frame theorems on LLVM's memory (docs: what LLVM2Lean takes from FVM, "The laws of LLVM's memory"): a load from cells a `store` does not write has the
same outcome after the store, derived from the generic layer instead of LLVM2Lean's byte-level laws
(compare `Mem.load_store_disjoint`, `IR/Memory/Laws.lean`, proved by unfolding `load`, `check` and
`readBytes`):

1. **Ownership split** (`inPart`/`outPart`, `split_join`): the view of `m` is the store's owned
   part (the stored cells in full, the block's record at half) composed with the rest (every other
   cell in full, the record at the other half, every other record in full).
2. **`LocalG` of `store`** (`store_localG`): the store succeeds, the same rest composes with the
   new owned part (the frame), and `glob` is unchanged (its `G'`).
3. **Transport** (`transport`, the one use of read determinism): the rest covers the footprint of
   any load outside the stored cells, at `m`, and composes into `m'` with the same global part, so
   the load's outcome is the same (`load_kept_by_store`): for every type, defined or not, errors
   included.

`LLVM2Lean/Tests/IR/Logic/MemModel/Frame.lean` uses it for LLVM2Lean's integer arrays.
-/

namespace LLVM2Lean.Tests.IR.Memory.Model.Frame
open FVM

open LLVM2Lean.IR LLVM2Lean.IR.MemInst Std FVM.Memory MemModel MProp

/-! ## Splitting the view of an LLVM memory -/

/-- The part of the view of `m` holding the cells `S` in full and the record of `k` at half. -/
def inPart (m : Mem) (S : BlockId × Nat → Prop) [DecidablePred S] (k : BlockId) : LRes :=
  ⟨fun l => if S l then (cellOf m l).map (Perm.full, ·) else none,
    fun k' => if k' = k then (infoOf m k').map (Perm.half, ·) else none⟩

/-- The rest of the view: the other cells in full, the record of `k` at half, the other records
in full. -/
def outPart (m : Mem) (S : BlockId × Nat → Prop) [DecidablePred S] (k : BlockId) : LRes :=
  ⟨fun l => if S l then none else (cellOf m l).map (Perm.full, ·),
    fun k' => if k' = k then (infoOf m k').map (Perm.half, ·) else (infoOf m k').map (Perm.full, ·)⟩

theorem half_add_half : Perm.full.val = Perm.half.val + Perm.half.val := by
  show (1 : Rat) = 1 / 2 + 1 / 2
  grind

theorem split_join (m : Mem) (S : BlockId × Nat → Prop) [DecidablePred S] (k : BlockId) :
    Res.Join (outPart m S k) (inPart m S k) (FVM.Memory.view m) := by
  refine ⟨fun l => ?_, fun k' => ?_⟩
  · show EJoin (if S l then none else _) (if S l then _ else none) ((cellOf m l).map (Perm.full, ·))
    by_cases hS : S l
    · rw [ite_eq_left hS, ite_eq_left hS]; rfl
    · rw [ite_eq_right hS, ite_eq_right hS]; exact EJoin.none_right.mpr rfl
  · show EJoin (if k' = k then _ else _) (if k' = k then _ else none)
      ((infoOf m k').map (Perm.full, ·))
    by_cases hk : k' = k
    · rw [ite_eq_left hk, ite_eq_left hk]
      cases infoOf m k' with
      | none => rfl
      | some i => exact ⟨rfl, Perm.full, half_add_half, rfl⟩
    · rw [ite_eq_right hk, ite_eq_right hk]; exact EJoin.none_right.mpr rfl

/-! ## A load outside a store keeps its outcome -/

/-- **A store does not change a load from cells it does not write**, through `store_localG`
(frame and `G'`) and `transport`: any type, any outcome, the load's refusal included (`Mem.loadU`,
what `Op.load` runs). Compare `Mem.load_store_disjoint` (`IR/Memory/Laws.lean`), proved by
unfolding `load`, `check` and `readBytes`. -/
theorem load_kept_by_store {m m' : Mem} (hwf : m.Wf) {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    (hst : m.store t (.val q) v a = .ok m') {t' : Ty} {r : Ptr} {a' : Nat}
    (hd : ∀ l, cellsIn q.blk q.off.toNat t.storeSize l →
      ¬ cellsIn r.blk r.off.toNat t'.storeSize l) :
    m'.loadU t' (.val r) a' = m.loadU t' (.val r) a' := by
  obtain ⟨q', k, hq', ht, hv, hck, hm'⟩ := Mem.store_eq_ok hst
  cases hq'
  obtain ⟨h0, hk, -, hhid, hw, hsz, hal, hoff, -⟩ := Mem.check_eq_ok_iff.mp hck
  obtain ⟨hlive, hro⟩ := hw rfl
  -- the store's precondition and guard, read off the view and the global part
  have hpre : blockPt (cellsIn q.blk q.off.toNat t.storeSize) Perm.full
      (fun l => (cellOf m l).getD none) q.blk Perm.half .alive
      (inPart m (cellsIn q.blk q.off.toNat t.storeSize) q.blk) := by
    refine ⟨fun l hl => ?_, fun l hl => ?_, ?_, fun k' hk' => ?_⟩
    · have hs : (cellOf m l).isSome := cellOf_isSome.mpr ⟨k, hl.1 ▸ hk, by omega⟩
      show (if _ then _ else _) = _
      rw [ite_eq_left hl]
      cases hc : cellOf m l with
      | none => rw [hc] at hs; cases hs
      | some x => simp [hc]
    · show (if _ then _ else _) = _
      rw [ite_eq_right hl]
    · show (if q.blk = q.blk then _ else _) = _
      rw [ite_eq_left rfl]
      simp [infoOf, hk, hlive]
    · show (if _ then _ else _) = _
      rw [ite_eq_right hk']
  have hG : AccessOK (globOf m) q t.storeSize a .write :=
    ⟨h0, normLive k, by
      show (m.blocks.map normLive)[q.blk]? = some (normLive k)
      rw [Array.getElem?_map, show m.blocks[q.blk]? = some k from hk]; rfl,
      hhid, fun _ => hro, hsz, hal, hoff⟩
  have hloc := store_localG t q v a ht hv Perm.half (fun l => (cellOf m l).getD none) m _ _ hwf
    hG (split_join m _ q.blk) hpre
  have hrun : MemModel.run (μ := Mem) (Op.store {} t (.val q) v a) m = .ok ((), m') := by
    show unitAns (m.store t (.val q) v a) = _
    rw [hst]; rfl
  rw [hrun] at hloc
  obtain ⟨hg, b', -, hj'⟩ := hloc
  -- the rest covers the load's footprint at `m`
  have hcov : Covers (outPart m (cellsIn q.blk q.off.toNat t.storeSize) q.blk)
      (MemModel.fp (μ := Mem) (Op.load {} t' (.val r) a') m) := by
    refine ⟨fun l hl => ?_, fun _ h => h.elim, fun k' hk' => ?_, fun _ h => h.elim⟩
    · obtain ⟨hl₁, hl₂⟩ := hl
      have hnS : ¬ cellsIn q.blk q.off.toNat t.storeSize l := fun hS => hd l hS hl₁
      have he : (outPart m (cellsIn q.blk q.off.toNat t.storeSize) q.blk).cells l =
          (cellOf m l).map (Perm.full, ·) := by
        simp only [outPart]; rw [ite_eq_right hnS]
      rw [he]
      have := (inBlock_glob m l).mp hl₂
      cases hc : cellOf m l with
      | none => rw [hc] at this; cases this
      | some x => rfl
    · obtain ⟨-, hk'₂⟩ := hk'
      have hs : (infoOf m k').isSome := by
        simpa [infoOf] using (hasBlock_glob m k').mp hk'₂
      have he : ((outPart m (cellsIn q.blk q.off.toNat t.storeSize) q.blk).recs k').isSome =
          (infoOf m k').isSome := by
        simp only [outPart]; split <;> cases infoOf m k' <;> rfl
      rw [he]; exact hs
  have hout := (transport (Op.load {} t' (.val r) a') hwf (Mem.Wf.store hwf hst) hg.symm
    (split_join m _ q.blk).comm hj'.comm hcov).2
  have key : ∀ (r₁ r₂ : Except Outcome Val),
      OwnedOutcome (μ := Mem) (outPart m (cellsIn q.blk q.off.toNat t.storeSize) q.blk) m m'
        (withMem m r₁) (withMem m' r₂) → r₂ = r₁ := by
    intro r₁ r₂ h
    cases r₁ with
    | error e₁ =>
      cases r₂ with
      | error e₂ => exact congrArg Except.error (show e₁ = e₂ from h).symm
      | ok v₂ => exact (show False from h).elim
    | ok v₁ =>
      cases r₂ with
      | error e₂ => exact (show False from h).elim
      | ok v₂ =>
        have hv : v₁ = v₂ := h.1
        exact congrArg Except.ok hv.symm
  exact key _ _ hout

end LLVM2Lean.Tests.IR.Memory.Model.Frame
