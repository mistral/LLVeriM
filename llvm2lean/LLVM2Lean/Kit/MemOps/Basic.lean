import LLVM2Lean.IR.Memory.Wf

/-!
# Reading back a raw byte write (`Mem.writeBytes`)

The memory intrinsics' steps (`Mem.memset`, `Mem.memcpy`, `Mem.memmove`) each end in one
`Mem.writeBytes` of their destination range. This module gives what a prover needs to read such a
write back, on the semantics' functions as they are (`LLVM2Lean/IR/Memory/Mem.lean`), beyond the
laws of `LLVM2Lean.IR.Memory.Laws` (`byteAt_writeBytes`, `readBytes_writeBytes_same`,
`readBytes_writeBytes_disjoint`, `check_writeBytes`):

* `readBytes_writeBytes_inside`: a read inside the written range sees a slice of the written list;
* `load_writeBytes_inside`, `load_writeBytes_disjoint`: a typed load inside the range decodes the
  written bytes, a load outside it is unchanged;
* the initialised cells (the byte store's keys; an absent key reads as poison) change only in the
  range: `Mem.getElem?_writeList`, after unfolding `Mem.writeBytes`;
* `check_sub`: an access check of a range proves the check of each subrange at alignment 1, the
  alignment the intrinsics check;
* `liveOf_of_check`, `bytesOf_of_check`: what `Mem.bytesOf` reads, stated without the block record.
-/

namespace LLVMKit.MemOps
open LLVM2Lean.IR

/-! ## Access checks -/

/-- A successful check names the block's lifecycle state (`Mem.liveOf`). -/
theorem liveOf_of_check {m : Mem} {p : Ptr} {n a : Nat} {acc : Mem.Access} {k : BlockMeta}
    (h : m.check p n a acc = .ok k) : m.liveOf p.blk = k.live := by
  have hk := (Mem.check_eq_ok_iff.mp h).2.1
  simp [Mem.liveOf, hk]

/-- **The bytes an access reads**, from the memory alone: poison if the block is dead, its contents
otherwise (`Mem.bytesOf`, with the record `k` the check returned). -/
theorem bytesOf_of_check {m : Mem} {p : Ptr} {n' a : Nat} {acc : Mem.Access} {k : BlockMeta}
    (h : m.check p n' a acc = .ok k) (n : Nat) :
    m.bytesOf k p n =
      if m.liveOf p.blk = .dead then Byte.poisons n else m.readBytes p.blk p.off.toNat n := by
  rw [liveOf_of_check h]; rfl

/-- The `i`-th byte `Mem.bytesOf` reads. -/
theorem getElem_bytesOf (m : Mem) (k : BlockMeta) (p : Ptr) (n i : Nat) (hi : i < n) :
    (m.bytesOf k p n)[i]'(by rw [Mem.Wf.length_bytesOf]; exact hi) =
      if k.live = .dead then Byte.poison else m.byteAt p.blk (p.off.toNat + i) := by
  unfold Mem.bytesOf
  split <;> simp [Mem.readBytes]

/-- **A check of a range proves the check of every range of the block that ends no later** (a
subrange, in particular) at alignment 1, what `memcpy`, `memmove` and `memset` check, with the
same block record. -/
theorem check_sub {m : Mem} {p p' : Ptr} {n n' a : Nat} {acc : Mem.Access} {k : BlockMeta}
    (h : m.check p n a acc = .ok k) (hb : p'.blk = p.blk)
    (h2 : p'.off.toNat + n' ≤ p.off.toNat + n) : m.check p' n' 1 acc = .ok k := by
  rw [Mem.check_eq_ok_iff] at h ⊢
  obtain ⟨h0, hk, hf, hh, hw, hs, ⟨ha, -⟩, -, hr⟩ := h
  rw [hb]
  exact ⟨h0, hk, hf, hh, hw, by omega, ⟨ha, .inl (Nat.mod_one _)⟩, .inl (Nat.mod_one _), hr⟩

/-! ## Contents after a write -/

/-- **A read inside the written range** sees the slice of the written list from that offset. -/
theorem readBytes_writeBytes_inside (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte)
    {o' n : Nat} (h1 : o ≤ o') (h2 : o' + n ≤ o + bs.length) :
    (m.writeBytes b o bs).readBytes b o' n = (bs.drop (o' - o)).take n := by
  apply List.ext_getElem
  · simp only [Mem.length_readBytes, List.length_take, List.length_drop]; omega
  · intro i hi _
    simp only [Mem.length_readBytes] at hi
    simp only [Mem.readBytes, List.getElem_map, List.getElem_range]
    rw [Mem.byteAt_writeBytes, dite_eq_left ⟨rfl, by omega, by omega⟩]
    simp only [List.getElem_take, List.getElem_drop]
    congr 1; omega

/-! ## Loads after a write -/

/-- A load of no bytes reads none. -/
@[simp] theorem loadBytes_nil (m : Mem) (t : Ty) : m.loadBytes t [] = [] :=
  loadBytesBy_fixed t (fun _ hb => nomatch hb) (fun _ hb => nomatch hb)

/-- **A load outside the written range is unchanged** (another block, or a disjoint range). -/
theorem load_writeBytes_disjoint (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) {t : Ty}
    {q : Ptr} {a : Nat}
    (hd : q.blk ≠ b ∨ q.off.toNat + t.storeSize ≤ o ∨ o + bs.length ≤ q.off.toNat) :
    (m.writeBytes b o bs).load t (.val q) a = m.load t (.val q) a := by
  have hr : (m.writeBytes b o bs).readBytes q.blk q.off.toNat t.storeSize =
      m.readBytes q.blk q.off.toNat t.storeSize :=
    Mem.readBytes_writeBytes_disjoint _ _ (by
      rcases hd with hd | hd | hd
      · exact Or.inl (Ne.symm hd)
      · exact Or.inr (Or.inl hd)
      · exact Or.inr (Or.inr hd))
  simp only [Mem.load, Mem.deref_val, bind, Except.bind, Mem.check_writeBytes, Mem.bytesOf, hr,
    Mem.loadBytes_writeBytes]

/-- **A load inside the written range decodes the written bytes** (as its type reads them,
`Mem.loadBytes`), given the access check and a block that is not dead. -/
theorem load_writeBytes_inside {m : Mem} {b : BlockId} {o : Nat} {bs : List Byte} {t : Ty}
    {q : Ptr} {a : Nat} {k : BlockMeta} (ht : t.storable = true)
    (hq : m.check q t.storeSize a .read = .ok k) (hl : k.live ≠ .dead) (hb : q.blk = b)
    (h1 : o ≤ q.off.toNat) (h2 : q.off.toNat + t.storeSize ≤ o + bs.length) :
    (m.writeBytes b o bs).load t (.val q) a =
      .ok (decode t (m.loadBytes t ((bs.drop (q.off.toNat - o)).take t.storeSize))) := by
  rw [Mem.load_eq ht (by rw [Mem.check_writeBytes]; exact hq), Mem.bytesOf, ite_eq_right hl, hb,
    readBytes_writeBytes_inside m b o bs h1 h2, Mem.loadBytes_writeBytes]

end LLVMKit.MemOps
