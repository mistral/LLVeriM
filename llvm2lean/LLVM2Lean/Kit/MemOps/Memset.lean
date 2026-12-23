import LLVM2Lean.Kit.MemOps.Basic
import LLVM2Lean.IR.Memory.Model.LawsBulk

/-!
# Memory contents after `llvm.memset` (`Mem.memset`)

`llvm.memset(d, v, n)` reaches the memory as `Mem.memset (.val d) v n` (`Spec.access_memset`,
`LLVM2Lean/IR/Spec/Inst.lean`). What a prover gets here, in read-after-write form, from the
hypothesis `h : m.memset (.val d) v n = .ok m'`:

* `byteAt_memset`: each byte of `m'`: the fill byte (`MemInst.setByte v`) in `[d, d + n)` of `d`'s
  block,
  the old byte elsewhere;
* `readBytes_memset_inside`, `readBytes_memset_disjoint`: a byte range inside the written range
  reads `k` fill bytes, a range outside it is unchanged;
* `load_memset_inside`, `load_memset_disjoint`: a typed load (an `n`-byte value) inside reads
  `decode t` of fill bytes, outside it is unchanged;
* the frame: `memset_frame` (blocks, frames, stack accounting and mark unchanged), so every access
  check (`check_memset`), block record and liveness is unchanged; `getElem?_contents_memset`: the
  initialised cells change only in the range, where they become initialised;
* `memset_eq_ok` (inversion), `memset_ok` (success on a writable range); the empty `memset` is
  `MemInst.memset_zero`.
-/

namespace LLVMKit.MemOps
open LLVM2Lean.IR

/-- A load reads fill bytes as they are: they hold no pointer fragment. -/
@[simp] theorem loadBytes_replicate_setByte (m : Mem) (t : Ty) (v : PVal 8) (k : Nat) :
    m.loadBytes t (List.replicate k (MemInst.setByte v)) =
      List.replicate k (MemInst.setByte v) :=
  loadBytesBy_fixed t
    (fun b hb => by
      rw [(List.mem_replicate.mp hb).2]
      cases v <;> rfl)
    (fun b hb => by
      rw [(List.mem_replicate.mp hb).2]
      cases v <;> rfl)

/-! ## The step -/

/-- **`memset` on a writable range succeeds** and writes `n` fill bytes there. -/
theorem memset_ok {m : Mem} {d : Ptr} {v : PVal 8} {n : Nat} {kd : BlockMeta}
    (hd : m.check d n 1 .write = .ok kd) :
    m.memset (.val d) v n =
      .ok (m.writeBytes d.blk d.off.toNat (List.replicate n (MemInst.setByte v))) := by
  by_cases hn : n = 0
  · subst hn; rfl
  · cases v <;> simp [Mem.memset, hn, hd, bind, Except.bind, pure, Except.pure, MemInst.setByte]

/-- **A successful nonempty `memset` had a pointer with provenance.** -/
theorem memset_dst_val {m m' : Mem} {dst : PPtr} {v : PVal 8} {n : Nat}
    (h : m.memset dst v n = .ok m') (hn : n ≠ 0) : ∃ d, dst = .val d := by
  cases dst with
  | poison => simp [Mem.memset, hn, Mem.deref, Mem.ub, bind, Except.bind] at h
  | noprov _ => simp [Mem.memset, hn, Mem.deref, bind, Except.bind] at h
  | val d => exact ⟨d, rfl⟩

/-- **What a successful nonempty `memset` did**: its destination is writable for `n` bytes, and the
new memory is the old one with `n` fill bytes written there. -/
theorem memset_eq_ok {m m' : Mem} {d : Ptr} {v : PVal 8} {n : Nat}
    (h : m.memset (.val d) v n = .ok m') (hn : n ≠ 0) :
    ∃ kd, m.check d n 1 .write = .ok kd ∧
      m' = m.writeBytes d.blk d.off.toNat (List.replicate n (MemInst.setByte v)) := by
  cases hd : m.check d n 1 .write with
  | error e => simp [Mem.memset, hn, hd, bind, Except.bind] at h
  | ok kd =>
    rw [memset_ok hd] at h
    cases h
    exact ⟨kd, rfl, rfl⟩

/-! ## Contents -/

/-- **Each byte after a `memset`**: the fill byte in the written range, the old byte elsewhere. -/
theorem byteAt_memset {m m' : Mem} {d : Ptr} {v : PVal 8} {n : Nat}
    (h : m.memset (.val d) v n = .ok m') (b : BlockId) (o : Nat) :
    m'.byteAt b o =
      if b = d.blk ∧ d.off.toNat ≤ o ∧ o < d.off.toNat + n then MemInst.setByte v
      else m.byteAt b o := by
  by_cases hn : n = 0
  · subst hn
    rw [MemInst.memset_zero] at h; cases h
    rw [ite_eq_right (by omega)]
  · obtain ⟨kd, -, rfl⟩ := memset_eq_ok h hn
    rw [Mem.byteAt_writeBytes]
    by_cases hc : b = d.blk ∧ d.off.toNat ≤ o ∧ o < d.off.toNat + n
    · rw [dite_eq_left ⟨hc.1.symm, hc.2.1, by simpa using hc.2.2⟩, ite_eq_left hc,
        List.getElem_replicate]
    · rw [dite_eq_right (fun h' => hc ⟨h'.1.symm, h'.2.1, by simpa using h'.2.2⟩), ite_eq_right hc]

/-- **A byte range inside the written range reads fill bytes.** -/
theorem readBytes_memset_inside {m m' : Mem} {d : Ptr} {v : PVal 8} {n : Nat}
    (h : m.memset (.val d) v n = .ok m') {b : BlockId} {o k : Nat} (hb : b = d.blk)
    (h1 : d.off.toNat ≤ o) (h2 : o + k ≤ d.off.toNat + n) :
    m'.readBytes b o k = List.replicate k (MemInst.setByte v) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [Mem.readBytes, List.getElem_map, List.getElem_range, byteAt_memset h,
    List.getElem_replicate]
  simp only [Mem.length_readBytes] at hi
  rw [ite_eq_left ⟨hb, by omega, by omega⟩]

/-- **The whole written range reads `n` fill bytes.** -/
theorem readBytes_memset_self {m m' : Mem} {d : Ptr} {v : PVal 8} {n : Nat}
    (h : m.memset (.val d) v n = .ok m') :
    m'.readBytes d.blk d.off.toNat n = List.replicate n (MemInst.setByte v) :=
  readBytes_memset_inside h rfl (Nat.le_refl _) (Nat.le_refl _)

/-- **A byte range outside the written range is unchanged.** -/
theorem readBytes_memset_disjoint {m m' : Mem} {d : Ptr} {v : PVal 8} {n : Nat}
    (h : m.memset (.val d) v n = .ok m') {b : BlockId} {o k : Nat}
    (hd : b ≠ d.blk ∨ o + k ≤ d.off.toNat ∨ d.off.toNat + n ≤ o) :
    m'.readBytes b o k = m.readBytes b o k := by
  apply Mem.readBytes_congr
  intro i hi
  rw [byteAt_memset h, ite_eq_right]
  rintro ⟨rfl, h1, h2⟩
  rcases hd with hd | hd | hd
  · exact hd rfl
  · omega
  · omega

/-! ## Frame -/

/-- **A `memset` changes only the byte store**: blocks, frames, stack accounting and the layout's
mark are unchanged. -/
theorem memset_frame {m m' : Mem} {dst : PPtr} {v : PVal 8} {n : Nat}
    (h : m.memset dst v n = .ok m') :
    m'.blocks = m.blocks ∧ m'.frames = m.frames ∧ m'.used = m.used ∧ m'.peak = m.peak ∧
      m'.mark = m.mark := by
  by_cases hn : n = 0
  · subst hn; rw [MemInst.memset_zero] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨d, rfl⟩ := memset_dst_val h hn
    obtain ⟨kd, -, rfl⟩ := memset_eq_ok h hn
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every block record is unchanged by a `memset`. -/
theorem meta?_memset {m m' : Mem} {dst : PPtr} {v : PVal 8} {n : Nat}
    (h : m.memset dst v n = .ok m') (b : BlockId) : m'.meta? b = m.meta? b := by
  simp only [Mem.meta?, (memset_frame h).1]

/-- Every lifecycle state is unchanged by a `memset`. -/
theorem liveOf_memset {m m' : Mem} {dst : PPtr} {v : PVal 8} {n : Nat}
    (h : m.memset dst v n = .ok m') (b : BlockId) : m'.liveOf b = m.liveOf b := by
  simp only [Mem.liveOf, meta?_memset h]

/-- **Every access check is unchanged by a `memset`** (the permissions frame). -/
theorem check_memset {m m' : Mem} {dst : PPtr} {v : PVal 8} {n : Nat}
    (h : m.memset dst v n = .ok m') (p : Ptr) (k a : Nat) (acc : Mem.Access) :
    m'.check p k a acc = m.check p k a acc :=
  Mem.check_congr k a acc (meta?_memset h p.blk) (Mem.occupied_congr (meta?_memset h))

/-- **The initialised cells after a `memset`**: a cell of the written range holds the fill byte,
every other cell is as before, present (initialised) or absent (poison). -/
theorem getElem?_contents_memset {m m' : Mem} {d : Ptr} {v : PVal 8} {n : Nat}
    (h : m.memset (.val d) v n = .ok m') (b : BlockId) (o : Nat) :
    m'.contents[(b, o)]? =
      if b = d.blk ∧ d.off.toNat ≤ o ∧ o < d.off.toNat + n then some (MemInst.setByte v)
      else m.contents[(b, o)]? := by
  by_cases hn : n = 0
  · subst hn; rw [MemInst.memset_zero] at h; cases h; rw [ite_eq_right (by omega)]
  · obtain ⟨kd, -, rfl⟩ := memset_eq_ok h hn
    simp only [Mem.writeBytes, Mem.getElem?_writeList]
    by_cases hc : b = d.blk ∧ d.off.toNat ≤ o ∧ o < d.off.toNat + n
    · rw [ite_eq_left (by simpa using hc), ite_eq_left hc, List.getElem?_replicate,
        ite_eq_left (by omega)]
    · rw [ite_eq_right (by simpa using hc), ite_eq_right hc]

/-! ## Loads -/

/-- **A load inside the written range reads fill bytes**: `decode t` of `t.storeSize` fill bytes,
given the load's access check. -/
theorem load_memset_inside {m m' : Mem} {d : Ptr} {v : PVal 8} {n : Nat}
    (h : m.memset (.val d) v n = .ok m') {t : Ty} {q : Ptr} {a : Nat} {k : BlockMeta}
    (ht : t.storable = true) (hq : m.check q t.storeSize a .read = .ok k) (hb : q.blk = d.blk)
    (h1 : d.off.toNat ≤ q.off.toNat) (h2 : q.off.toNat + t.storeSize ≤ d.off.toNat + n) :
    m'.load t (.val q) a = .ok (decode t (List.replicate t.storeSize (MemInst.setByte v))) := by
  rw [Mem.load_eq ht (by rw [check_memset h]; exact hq)]
  by_cases hz : t.storeSize = 0
  · rw [hz]; unfold Mem.bytesOf; split <;> simp [Mem.readBytes]
  · obtain ⟨kd, hd, -⟩ := memset_eq_ok h (by omega)
    have hl : k.live ≠ .dead := by
      have hk := (Mem.check_eq_ok_iff.mp hq).2.1
      have hkd := (Mem.check_eq_ok_iff.mp hd).2.1
      rw [hb, hkd] at hk; cases hk
      rw [(Mem.check_read_of_write hd).2]; simp
    rw [Mem.bytesOf, ite_eq_right hl, readBytes_memset_inside h hb h1 h2]
    simp only [loadBytes_replicate_setByte]

/-- **A load outside the written range is unchanged.** -/
theorem load_memset_disjoint {m m' : Mem} {d : Ptr} {v : PVal 8} {n : Nat}
    (h : m.memset (.val d) v n = .ok m') {t : Ty} {q : Ptr} {a : Nat}
    (hd : q.blk ≠ d.blk ∨ q.off.toNat + t.storeSize ≤ d.off.toNat ∨ d.off.toNat + n ≤ q.off.toNat) :
    m'.load t (.val q) a = m.load t (.val q) a := by
  by_cases hn : n = 0
  · subst hn; rw [MemInst.memset_zero] at h; cases h; rfl
  · obtain ⟨kd, -, rfl⟩ := memset_eq_ok h hn
    exact load_writeBytes_disjoint m _ _ _ (by simpa using hd)

end LLVMKit.MemOps
