import LLVM2Lean.Kit.MemOps.Basic
import LLVM2Lean.IR.Memory.Model.LawsBulk

/-!
# Memory contents after `llvm.memmove` and `llvm.memcpy` (`Mem.memmove`, `Mem.memcpy`)

`llvm.memmove(d, s, n)` and `llvm.memcpy(d, s, n)` reach the memory as `Mem.memmove` and
`Mem.memcpy` (`Spec.access_copy`, `LLVM2Lean/IR/Spec/Inst.lean`). Both read the `n` source bytes
before writing any (`Mem.bytesOf`, then one `Mem.writeBytes`), so the contents after the step are
stated against the memory *before* it, which covers every overlap at once: with the destination
above the source (`d.off > s.off` in one block, the case of a shift right) or below it. `memcpy`
does the same step when it succeeds, and fails on overlapping ranges (`Mem.memcpy_overlap_ub`), so
its lemmas follow from `memmove_of_memcpy`.

What a prover gets from `h : m.memmove (.val d) (.val s) n = .ok m'`:

* `srcByte m s i`: the byte the copy moves to offset `i` of the destination (byte `s + i` of `m`,
  poison when `s`'s block is dead);
* `byteAt_memmove`: each byte of `m'`: `srcByte m s (o - d.off)` in `[d, d + n)` of `d`'s block, the
  old byte elsewhere; `byteAt_memmove_dst`: offset `d + i` holds the old byte `s + i` (alive
  source);
* `readBytes_memmove_inside`, `readBytes_memmove_self`, `readBytes_memmove_disjoint`: byte ranges;
* `load_memmove_inside`: a typed load in the destination decodes the moved bytes;
  `load_memmove_eq_load_src`: it equals the load at the matching source offset in `m`;
  `load_memmove_disjoint`: a load outside the destination is unchanged;
* the frame: `memmove_frame`, `meta?_memmove`, `liveOf_memmove`, `check_memmove`,
  `getElem?_contents_memmove`;
* the step: `memmove_ok`, `memmove_eq_ok`, `memmove_ptrs_val`, and for `memcpy`
  `memmove_of_memcpy`, `memcpy_ok` and the `…_memcpy` forms of the main lemmas; the empty copies
  are `MemInst.memmove_zero` and `MemInst.memcpy_zero`.
-/

namespace LLVMKit.MemOps
open LLVM2Lean.IR

/-- **The byte a copy from `s` moves to offset `i` of its destination**, read in the memory before
the copy: byte `s + i`, or poison if `s`'s block is dead (a dead stack object reads as poison,
`Mem.bytesOf`). -/
def srcByte (m : Mem) (s : Ptr) (i : Nat) : Byte :=
  if m.liveOf s.blk = .dead then Byte.poison else m.byteAt s.blk (s.off.toNat + i)

/-- **The `k` bytes a copy from `s` moves from offset `i` of its destination on** (`srcByte`). -/
def srcBytes (m : Mem) (s : Ptr) (i k : Nat) : List Byte :=
  (List.range k).map fun j => srcByte m s (i + j)

@[simp] theorem srcBytes_length (m : Mem) (s : Ptr) (i k : Nat) :
    (srcBytes m s i k).length = k := by simp [srcBytes]

/-- From a source whose block is not dead, the moved bytes are the source's bytes. -/
theorem srcBytes_of_live {m : Mem} {s : Ptr} (hl : m.liveOf s.blk ≠ .dead) (i k : Nat) :
    srcBytes m s i k = m.readBytes s.blk (s.off.toNat + i) k := by
  simp [srcBytes, srcByte, hl, Mem.readBytes, Nat.add_assoc]

/-- The bytes the copy reads (`Mem.bytesOf`, given the source's check) are `srcBytes … 0 n`. -/
theorem bytesOf_eq_srcBytes {m : Mem} {s : Ptr} {n' a : Nat} {acc : Mem.Access} {ks : BlockMeta}
    (hs : m.check s n' a acc = .ok ks) (n : Nat) : m.bytesOf ks s n = srcBytes m s 0 n := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [getElem_bytesOf _ _ _ _ _ (by rwa [Mem.Wf.length_bytesOf] at hi)]
  simp [srcBytes, srcByte, liveOf_of_check hs]

/-! ## The step -/

/-- **`memmove` from a readable to a writable range succeeds**, whatever their overlap, and writes
the source's bytes (read first) to the destination. -/
theorem memmove_ok {m : Mem} {d s : Ptr} {n : Nat} {ks kd : BlockMeta}
    (hs : m.check s n 1 .read = .ok ks) (hd : m.check d n 1 .write = .ok kd) :
    m.memmove (.val d) (.val s) n = .ok (m.writeBytes d.blk d.off.toNat (srcBytes m s 0 n)) := by
  rw [← bytesOf_eq_srcBytes hs]
  by_cases hn : n = 0
  · subst hn; unfold Mem.bytesOf; split <;> rfl
  · simp [Mem.memmove, hn, hs, hd, bind, Except.bind, pure, Except.pure]

/-- **A successful nonempty `memmove` had pointers with provenance.** -/
theorem memmove_ptrs_val {m m' : Mem} {dst src : PPtr} {n : Nat}
    (h : m.memmove dst src n = .ok m') (hn : n ≠ 0) : ∃ d s, dst = .val d ∧ src = .val s :=
  Mem.memmove_ok_val h hn

/-- **What a successful nonempty `memmove` did**: the source is readable and the destination
writable for `n` bytes, and the new memory is the old one with the source's bytes written to the
destination. -/
theorem memmove_eq_ok {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memmove (.val d) (.val s) n = .ok m') (hn : n ≠ 0) :
    ∃ ks kd, m.check s n 1 .read = .ok ks ∧ m.check d n 1 .write = .ok kd ∧
      m' = m.writeBytes d.blk d.off.toNat (srcBytes m s 0 n) := by
  obtain ⟨ks, kd, hs, hd, rfl⟩ := Mem.memmove_eq_ok h hn
  exact ⟨ks, kd, hs, hd, by rw [bytesOf_eq_srcBytes hs]⟩

/-- **A successful `memcpy` is a successful `memmove` to the same memory**: every lemma about
`memmove` applies to it. -/
theorem memmove_of_memcpy {m m' : Mem} {dst src : PPtr} {n : Nat}
    (h : m.memcpy dst src n = .ok m') : m.memmove dst src n = .ok m' := by
  by_cases hn : n = 0
  · subst hn; rw [MemInst.memcpy_zero] at h; cases h; rfl
  · obtain ⟨d, s, rfl, rfl⟩ := Mem.memcpy_ok_val h hn
    obtain ⟨ks, kd, hs, hd, -, -, rfl⟩ := Mem.memcpy_eq_ok h hn
    rw [memmove_ok hs hd, bytesOf_eq_srcBytes hs]

/-- **`memcpy` between readable and writable ranges that are equal or disjoint, in their blocks
and in the address space, succeeds** and writes the source's bytes to the destination. -/
theorem memcpy_ok {m : Mem} {d s : Ptr} {n : Nat} {ks kd : BlockMeta}
    (hs : m.check s n 1 .read = .ok ks) (hd : m.check d n 1 .write = .ok kd)
    (ho : ¬ (d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + n ∧
      s.off.toNat < d.off.toNat + n))
    (ha : ¬ Mem.addrOverlap ks kd d s n) :
    m.memcpy (.val d) (.val s) n = .ok (m.writeBytes d.blk d.off.toNat (srcBytes m s 0 n)) := by
  rw [← bytesOf_eq_srcBytes hs]
  by_cases hn : n = 0
  · subst hn; unfold Mem.bytesOf; split <;> rfl
  · simp only [Mem.memcpy, hn, ↓reduceIte, Mem.deref_val, bind, Except.bind, Mem.copySrc_of_ok hs,
      hd, pure, Except.pure]
    rw [ite_eq_right ho, ite_eq_right ha]

/-! ## Contents -/

/-- **Each byte after a `memmove`**: in the destination range, the byte the copy moved there
(`srcByte`, read before the write, whatever the overlap); elsewhere the old byte. -/
theorem byteAt_memmove {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memmove (.val d) (.val s) n = .ok m') (b : BlockId) (o : Nat) :
    m'.byteAt b o =
      if b = d.blk ∧ d.off.toNat ≤ o ∧ o < d.off.toNat + n then srcByte m s (o - d.off.toNat)
      else m.byteAt b o := by
  by_cases hn : n = 0
  · subst hn
    rw [MemInst.memmove_zero] at h; cases h
    rw [ite_eq_right (by omega)]
  · obtain ⟨ks, kd, -, -, rfl⟩ := memmove_eq_ok h hn
    rw [Mem.byteAt_writeBytes]
    by_cases hc : b = d.blk ∧ d.off.toNat ≤ o ∧ o < d.off.toNat + n
    · rw [dite_eq_left ⟨hc.1.symm, hc.2.1, by simpa using hc.2.2⟩, ite_eq_left hc]
      simp [srcBytes]
    · rw [dite_eq_right (fun h' => hc ⟨h'.1.symm, h'.2.1, by simpa using h'.2.2⟩),
        ite_eq_right hc]

/-- **The destination's byte `d + i` holds the source's old byte `s + i`** (a source block that is
not dead), whatever the overlap: shifting a buffer right or left reads the bytes before the move. -/
theorem byteAt_memmove_dst {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memmove (.val d) (.val s) n = .ok m') (hl : m.liveOf s.blk ≠ .dead) {i : Nat}
    (hi : i < n) : m'.byteAt d.blk (d.off.toNat + i) = m.byteAt s.blk (s.off.toNat + i) := by
  rw [byteAt_memmove h, ite_eq_left ⟨rfl, by omega, by omega⟩]
  simp [srcByte, hl]

/-- **A byte range inside the destination reads the moved bytes.** -/
theorem readBytes_memmove_inside {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memmove (.val d) (.val s) n = .ok m') {b : BlockId} {o k : Nat} (hb : b = d.blk)
    (h1 : d.off.toNat ≤ o) (h2 : o + k ≤ d.off.toNat + n) :
    m'.readBytes b o k = srcBytes m s (o - d.off.toNat) k := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [Mem.length_readBytes] at hi
  simp only [Mem.readBytes, List.getElem_map, List.getElem_range, byteAt_memmove h, srcBytes]
  rw [ite_eq_left ⟨hb, by omega, by omega⟩]
  congr 1; omega

/-- **The whole destination reads the moved bytes.** -/
theorem readBytes_memmove_self {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memmove (.val d) (.val s) n = .ok m') :
    m'.readBytes d.blk d.off.toNat n = srcBytes m s 0 n := by
  rw [readBytes_memmove_inside h rfl (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self]

/-- **A byte range outside the destination is unchanged** (the source's bytes outside the
destination included). -/
theorem readBytes_memmove_disjoint {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memmove (.val d) (.val s) n = .ok m') {b : BlockId} {o k : Nat}
    (hd : b ≠ d.blk ∨ o + k ≤ d.off.toNat ∨ d.off.toNat + n ≤ o) :
    m'.readBytes b o k = m.readBytes b o k := by
  apply Mem.readBytes_congr
  intro i hi
  rw [byteAt_memmove h, ite_eq_right]
  rintro ⟨rfl, h1, h2⟩
  rcases hd with hd | hd | hd
  · exact hd rfl
  · omega
  · omega

/-! ## Frame -/

/-- **A `memmove` changes only the byte store**: blocks, frames, stack accounting and the layout's
mark are unchanged. -/
theorem memmove_frame {m m' : Mem} {dst src : PPtr} {n : Nat}
    (h : m.memmove dst src n = .ok m') :
    m'.blocks = m.blocks ∧ m'.frames = m.frames ∧ m'.used = m.used ∧ m'.peak = m.peak ∧
      m'.mark = m.mark := by
  by_cases hn : n = 0
  · subst hn; rw [MemInst.memmove_zero] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨d, s, rfl, rfl⟩ := memmove_ptrs_val h hn
    obtain ⟨ks, kd, -, -, rfl⟩ := memmove_eq_ok h hn
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every block record is unchanged by a `memmove`. -/
theorem meta?_memmove {m m' : Mem} {dst src : PPtr} {n : Nat}
    (h : m.memmove dst src n = .ok m') (b : BlockId) : m'.meta? b = m.meta? b := by
  simp only [Mem.meta?, (memmove_frame h).1]

/-- Every lifecycle state is unchanged by a `memmove`. -/
theorem liveOf_memmove {m m' : Mem} {dst src : PPtr} {n : Nat}
    (h : m.memmove dst src n = .ok m') (b : BlockId) : m'.liveOf b = m.liveOf b := by
  simp only [Mem.liveOf, meta?_memmove h]

/-- **Every access check is unchanged by a `memmove`** (the permissions frame). -/
theorem check_memmove {m m' : Mem} {dst src : PPtr} {n : Nat}
    (h : m.memmove dst src n = .ok m') (p : Ptr) (k a : Nat) (acc : Mem.Access) :
    m'.check p k a acc = m.check p k a acc :=
  Mem.check_congr k a acc (meta?_memmove h p.blk) (Mem.occupied_congr (meta?_memmove h))

/-- **The initialised cells after a `memmove`**: a cell of the destination holds the moved byte,
every other cell is as before, present (initialised) or absent (poison). -/
theorem getElem?_contents_memmove {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memmove (.val d) (.val s) n = .ok m') (b : BlockId) (o : Nat) :
    m'.contents[(b, o)]? =
      if b = d.blk ∧ d.off.toNat ≤ o ∧ o < d.off.toNat + n then some (srcByte m s (o - d.off.toNat))
      else m.contents[(b, o)]? := by
  by_cases hn : n = 0
  · subst hn; rw [MemInst.memmove_zero] at h; cases h; rw [ite_eq_right (by omega)]
  · obtain ⟨ks, kd, -, -, rfl⟩ := memmove_eq_ok h hn
    simp only [Mem.writeBytes, Mem.getElem?_writeList]
    by_cases hc : b = d.blk ∧ d.off.toNat ≤ o ∧ o < d.off.toNat + n
    · rw [ite_eq_left (by simpa using hc), ite_eq_left hc]
      simp [srcBytes, show o - d.off.toNat < n by omega]
    · rw [ite_eq_right (by simpa using hc), ite_eq_right hc]

/-! ## Loads -/

/-- **A load inside the destination decodes the moved bytes** (as its type reads them, through the
memory's records, which the copy does not change), given the load's access check. -/
theorem load_memmove_inside {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memmove (.val d) (.val s) n = .ok m') {t : Ty} {q : Ptr} {a : Nat} {k : BlockMeta}
    (ht : t.storable = true) (hq : m.check q t.storeSize a .read = .ok k) (hb : q.blk = d.blk)
    (h1 : d.off.toNat ≤ q.off.toNat) (h2 : q.off.toNat + t.storeSize ≤ d.off.toNat + n) :
    m'.load t (.val q) a =
      .ok (decode t (m.loadBytes t (srcBytes m s (q.off.toNat - d.off.toNat) t.storeSize))) := by
  rw [Mem.load_eq ht (by rw [check_memmove h]; exact hq)]
  by_cases hz : t.storeSize = 0
  · rw [hz]; unfold Mem.bytesOf; split <;> simp [Mem.readBytes, srcBytes]
  · obtain ⟨ks, kd, -, hd, rfl⟩ := memmove_eq_ok h (by omega)
    have hl : k.live ≠ .dead := by
      have hk := (Mem.check_eq_ok_iff.mp hq).2.1
      have hkd := (Mem.check_eq_ok_iff.mp hd).2.1
      rw [hb, hkd] at hk; cases hk
      rw [(Mem.check_read_of_write hd).2]; simp
    rw [Mem.bytesOf, ite_eq_right hl, Mem.loadBytes_writeBytes,
      readBytes_memmove_inside h hb h1 h2]

/-- **A load in the destination equals the load at the matching source offset before the copy**
(a source block that is not dead, the source load's own check given): what a copied value reads
back as, whatever the overlap. -/
theorem load_memmove_eq_load_src {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memmove (.val d) (.val s) n = .ok m') {t : Ty} {q q' : Ptr} {a a' : Nat}
    {k k' : BlockMeta} (ht : t.storable = true) (hl : m.liveOf s.blk ≠ .dead)
    (hq : m.check q t.storeSize a .read = .ok k) (hb : q.blk = d.blk)
    (h1 : d.off.toNat ≤ q.off.toNat) (h2 : q.off.toNat + t.storeSize ≤ d.off.toNat + n)
    (hq' : m.check q' t.storeSize a' .read = .ok k') (hb' : q'.blk = s.blk)
    (ho' : q'.off.toNat = s.off.toNat + (q.off.toNat - d.off.toNat)) :
    m'.load t (.val q) a = m.load t (.val q') a' := by
  rw [load_memmove_inside h ht hq hb h1 h2, Mem.load_eq ht hq', bytesOf_of_check hq',
    srcBytes_of_live hl, hb', ite_eq_right hl, ho']

/-- **A load outside the destination is unchanged.** -/
theorem load_memmove_disjoint {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memmove (.val d) (.val s) n = .ok m') {t : Ty} {q : Ptr} {a : Nat}
    (hd : q.blk ≠ d.blk ∨ q.off.toNat + t.storeSize ≤ d.off.toNat ∨ d.off.toNat + n ≤ q.off.toNat) :
    m'.load t (.val q) a = m.load t (.val q) a := by
  by_cases hn : n = 0
  · subst hn; rw [MemInst.memmove_zero] at h; cases h; rfl
  · obtain ⟨ks, kd, -, -, rfl⟩ := memmove_eq_ok h hn
    exact load_writeBytes_disjoint m _ _ _ (by simpa using hd)

/-! ## `memcpy` -/

/-- **Each byte after a `memcpy`** (`byteAt_memmove`). -/
theorem byteAt_memcpy {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memcpy (.val d) (.val s) n = .ok m') (b : BlockId) (o : Nat) :
    m'.byteAt b o =
      if b = d.blk ∧ d.off.toNat ≤ o ∧ o < d.off.toNat + n then srcByte m s (o - d.off.toNat)
      else m.byteAt b o :=
  byteAt_memmove (memmove_of_memcpy h) b o

/-- **The destination of a `memcpy` reads the source's bytes** (`readBytes_memmove_self`). -/
theorem readBytes_memcpy_self {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memcpy (.val d) (.val s) n = .ok m') :
    m'.readBytes d.blk d.off.toNat n = srcBytes m s 0 n :=
  readBytes_memmove_self (memmove_of_memcpy h)

/-- **A byte range outside a `memcpy`'s destination is unchanged.** -/
theorem readBytes_memcpy_disjoint {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memcpy (.val d) (.val s) n = .ok m') {b : BlockId} {o k : Nat}
    (hd : b ≠ d.blk ∨ o + k ≤ d.off.toNat ∨ d.off.toNat + n ≤ o) :
    m'.readBytes b o k = m.readBytes b o k :=
  readBytes_memmove_disjoint (memmove_of_memcpy h) hd

/-- **A load in a `memcpy`'s destination equals the load at the matching source offset**
(`load_memmove_eq_load_src`). -/
theorem load_memcpy_eq_load_src {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memcpy (.val d) (.val s) n = .ok m') {t : Ty} {q q' : Ptr} {a a' : Nat}
    {k k' : BlockMeta} (ht : t.storable = true) (hl : m.liveOf s.blk ≠ .dead)
    (hq : m.check q t.storeSize a .read = .ok k) (hb : q.blk = d.blk)
    (h1 : d.off.toNat ≤ q.off.toNat) (h2 : q.off.toNat + t.storeSize ≤ d.off.toNat + n)
    (hq' : m.check q' t.storeSize a' .read = .ok k') (hb' : q'.blk = s.blk)
    (ho' : q'.off.toNat = s.off.toNat + (q.off.toNat - d.off.toNat)) :
    m'.load t (.val q) a = m.load t (.val q') a' :=
  load_memmove_eq_load_src (memmove_of_memcpy h) ht hl hq hb h1 h2 hq' hb' ho'

/-- **A load outside a `memcpy`'s destination is unchanged.** -/
theorem load_memcpy_disjoint {m m' : Mem} {d s : Ptr} {n : Nat}
    (h : m.memcpy (.val d) (.val s) n = .ok m') {t : Ty} {q : Ptr} {a : Nat}
    (hd : q.blk ≠ d.blk ∨ q.off.toNat + t.storeSize ≤ d.off.toNat ∨ d.off.toNat + n ≤ q.off.toNat) :
    m'.load t (.val q) a = m.load t (.val q) a :=
  load_memmove_disjoint (memmove_of_memcpy h) hd

/-- **A `memcpy` changes only the byte store** (`memmove_frame`). -/
theorem memcpy_frame {m m' : Mem} {dst src : PPtr} {n : Nat}
    (h : m.memcpy dst src n = .ok m') :
    m'.blocks = m.blocks ∧ m'.frames = m.frames ∧ m'.used = m.used ∧ m'.peak = m.peak ∧
      m'.mark = m.mark :=
  memmove_frame (memmove_of_memcpy h)

/-- **Every access check is unchanged by a `memcpy`.** -/
theorem check_memcpy {m m' : Mem} {dst src : PPtr} {n : Nat}
    (h : m.memcpy dst src n = .ok m') (p : Ptr) (k a : Nat) (acc : Mem.Access) :
    m'.check p k a acc = m.check p k a acc :=
  check_memmove (memmove_of_memcpy h) p k a acc

end LLVMKit.MemOps
