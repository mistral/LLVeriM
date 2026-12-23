import LLVM2Lean.IR.Memory.Model.Sep

/-!
# Guarded locality of `memset` and `memmove`

The `LocalG` of the two bulk intrinsics after `memcpy` (`Model.LawsBulk`; docs: what LLVM2Lean takes
from FVM, "Local specifications of memory operations"), through `LocalG.of_spec_w` (write coverage
at existing items; the frame laws only), as `store_localG` and `load_localG` of `Model.Sep`:

| operation | owns (pre) | guard `G` on `Γ` | `G'` | failures |
|---|---|---|---|---|
| `memset` | the written cells in full, the record (alive) at any permission | `AccessOK _ .write` at alignment 1 | `glob` unchanged | none |
| `memmove` | both ranges' cells and both records, in full, alive (`areaPt`) | `AccessOK _ .read` of the source, `.write` of the destination | `glob` unchanged | none |

`memmove`'s ranges may overlap (one owned area holds both): the destination receives the bytes the
source held before the write (`readOwned`, the copy reads before it writes). The precondition asks
more than the operation needs: full permission on the source and both records alive (a read needs
any permission, a dead source reads poison); a finer spec would split the area into a read part and
a written part, as `load_localG` and `store_localG` do.
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel MProp

/-! ## `memset` -/

/-- **`memset`** through a pointer with provenance, `len ≠ 0`: the written cells in full (any
values `f`) and the block's record (alive) at any permission; after, every written cell holds the
byte `setByte v`; `glob` is unchanged; no failure. -/
theorem memset_localG (r : Ptr) (v : PVal 8) (len : Nat) (hl : len ≠ 0) (q : Perm)
    (f : BlockId × Nat → Option Byte) :
    LocalG Mem (Op.memset (.val r) v len) (fun g => AccessOK g r len 1 .write)
      (blockPt (cellsIn r.blk r.off.toNat len) Perm.full f r.blk q .alive)
      (fun _ => blockPt (cellsIn r.blk r.off.toNat len) Perm.full (fun _ => some (setByte v)) r.blk
        q .alive)
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec_w
  intro m b c _ hG hj hb
  have hi : infoOf m r.blk = some .alive := Res.info_of_join hj hb.2.2.1
  have hc : ∀ l, cellsIn r.blk r.off.toNat len l → cellOf m l = some (f l) :=
    fun l hl => Res.cell_of_join hj (hb.1 l hl)
  obtain ⟨k, -, -, hck⟩ := check_of_guard hG hi (by decide) (fun _ => rfl)
  have hrun : MemModel.run (μ := Mem) (Op.memset (.val r) v len) m =
      .ok ((), m.writeBytes r.blk r.off.toNat (setBytes v len)) := by
    show unitAns (m.memset (.val r) v len) = _
    rw [memset_val _ _ _ hl, hck]; rfl
  have hfp : MemModel.fp (μ := Mem) (Op.memset (.val r) v len) m = _ := fp_memset_val hl
  refine ⟨fun l hl' _ => ?_, fun k' hk' _ => ?_, ?_⟩
  · rw [hfp] at hl'; exact ⟨f l, hb.1 l hl'.1⟩
  · rw [hfp] at hk'; exact hk'.elim
  · rw [hrun]
    refine ⟨rfl, blockPt_after hb (fun l => cellOf_writeBytes_isSome _ _ _ _ l) (fun _ => rfl)
      (fun l hl' => ?_) hi⟩
    rw [cellOf_writeBytes_in (by rw [List.length_replicate]; exact hl') (by rw [hc l hl']; rfl)]
    obtain ⟨-, h1, h2⟩ := hl'
    simp only [setBytes, List.getElem?_replicate]
    rw [ite_eq_left (by omega)]

/-! ## `memmove` -/

/-- **An owned area in full**: exactly the cells `S` (values `f`) and the records of the blocks
`B`, each alive, all at full permission. -/
def areaPt (S : BlockId × Nat → Prop) (f : BlockId × Nat → Option Byte) (B : BlockId → Prop) :
    LProp := fun r =>
  (∀ l, S l → r.cells l = some (Perm.full, f l)) ∧ (∀ l, ¬ S l → r.cells l = none) ∧
    (∀ k, B k → r.recs k = some (Perm.full, .alive)) ∧ ∀ k, ¬ B k → r.recs k = none

/-- The cells `memmove`'s source and destination ranges cover. -/
abbrev moveCells (d s : Ptr) (len : Nat) (l : BlockId × Nat) : Prop :=
  cellsIn s.blk s.off.toNat len l ∨ cellsIn d.blk d.off.toNat len l

/-- The values after `memmove`: the destination holds the source's bytes as read before the
write; the rest of the area is unchanged. -/
def moveVals (d s : Ptr) (len : Nat) (f : BlockId × Nat → Option Byte) (l : BlockId × Nat) :
    Option Byte :=
  if cellsIn d.blk d.off.toNat len l then (readOwned s len f .alive)[l.2 - d.off.toNat]? else f l

open Classical in
/-- **`memmove`** between pointers with provenance, `len ≠ 0`: both ranges' cells and both
records (alive), all in full, as one area; after, the destination holds the source's old bytes;
`glob` is unchanged; no failure. -/
theorem memmove_localG (d s : Ptr) (len : Nat) (hl : len ≠ 0) (f : BlockId × Nat → Option Byte) :
    LocalG Mem (Op.memmove (.val d) (.val s) len)
      (fun g => AccessOK g s len 1 .read ∧ AccessOK g d len 1 .write)
      (areaPt (moveCells d s len) f (fun k => k = s.blk ∨ k = d.blk))
      (fun _ => areaPt (moveCells d s len) (moveVals d s len f) (fun k => k = s.blk ∨ k = d.blk))
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec_w
  intro m b c _ hG hj hb
  have his : infoOf m s.blk = some .alive := Res.info_of_join hj (hb.2.2.1 s.blk (Or.inl rfl))
  have hid : infoOf m d.blk = some .alive := Res.info_of_join hj (hb.2.2.1 d.blk (Or.inr rfl))
  have hc : ∀ l, moveCells d s len l → cellOf m l = some (f l) :=
    fun l hl' => Res.cell_of_join hj (hb.1 l hl')
  obtain ⟨ks, -, hks, hcks⟩ := check_of_guard hG.1 his (by decide) (fun h => nomatch h)
  obtain ⟨kd, -, -, hckd⟩ := check_of_guard hG.2 hid (by decide) (fun _ => rfl)
  have hbytes : m.bytesOf ks s len = readOwned s len f .alive := by
    simp only [Mem.bytesOf, readOwned, hks]
    simp only [Mem.readBytes, ite_false, reduceCtorEq]
    apply List.map_congr_left
    intro i hi'
    have hin : moveCells d s len (s.blk, s.off.toNat + i) :=
      Or.inl ⟨rfl, Nat.le_add_right _ _, by have := List.mem_range.mp hi'; show _ < _; omega⟩
    simp only [Mem.byteAt, ExtTreeMap.getD_eq_getD_getElem?, contents_of_cellOf (hc _ hin)]
  have hrun : MemModel.run (μ := Mem) (Op.memmove (.val d) (.val s) len) m =
      .ok ((), m.writeBytes d.blk d.off.toNat (readOwned s len f .alive)) := by
    show unitAns (m.memmove (.val d) (.val s) len) = _
    rcases memmove_congr (m₁ := m) (m₂ := m) (d := d) (s := s) rfl rfl hl rfl with ⟨e, h₁, -⟩ | ⟨ks', hks', h₁, -⟩
    · exfalso
      unfold Mem.memmove at h₁
      simp [hl, hcks, hckd, bind, Except.bind, pure, Except.pure] at h₁
    · rw [hks', Except.ok.injEq] at hcks
      subst hcks
      rw [h₁, hbytes]; rfl
  have hfp : MemModel.fp (μ := Mem) (Op.memmove (.val d) (.val s) len) m = _ :=
    (fp_memmove _ _ _ m).trans (fp_memcpy_val hl)
  have hlen : (readOwned s len f .alive).length = len := by simp [readOwned]
  refine ⟨fun l hl' _ => ?_, fun k' hk' _ => ?_, ?_⟩
  · rw [hfp] at hl'; exact ⟨f l, hb.1 l (Or.inr hl'.1)⟩
  · rw [hfp] at hk'; exact hk'.elim
  · rw [hrun]
    refine ⟨rfl, fun l hl' => ?_, fun l hl' => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [Res.after_cell_some (μ := Mem) (hb.1 l hl')]
      show (cellOf (m.writeBytes d.blk d.off.toNat _) l).map _ = _
      unfold moveVals
      by_cases hd : cellsIn d.blk d.off.toNat len l
      · rw [cellOf_writeBytes_in (by rw [hlen]; exact hd) (by rw [hc l hl']; rfl), ite_eq_left hd]
        rfl
      · rw [cellOf_writeBytes_of_not _ _ _ _ _ (by rw [hlen]; exact hd), hc l hl', ite_eq_right hd]
        rfl
    · exact Res.after_cell_none (μ := Mem) (hb.2.1 l hl')
        (isSome_imp (cellOf_writeBytes_isSome _ _ _ _ l))
    · rw [Res.after_rec_some (μ := Mem) (hb.2.2.1 k hk)]
      show (infoOf m k).map _ = _
      rcases hk with rfl | rfl
      · rw [his]; rfl
      · rw [hid]; rfl
    · exact Res.after_rec_none (μ := Mem) (hb.2.2.2 k hk) id

end LLVM2Lean.IR.MemInst
