import LLVM2Lean.Kit.MemOps.Copy
import LLVM2Lean.Tests.Kit.MemOps.Memset

/-!
# Tests of `LLVM2Lean.Kit.MemOps.Copy`

* **In proofs.** A shift right by one byte and a shift left by one byte inside a block (the two
  overlap directions), read back against the memory before the move; a copied `i32` read back as
  the source's; a `memcpy`'s frame.
* **On runs.** On an 8-byte heap block holding 1, …, 8 (`buf8`): `memmove(p + 1, p, 6)` gives
  1 1 2 3 4 5 6 8 (the case study's shift), `memmove(p, p + 1, 6)` gives 2 3 4 5 6 7 7 8,
  `memcpy(p + 4, p, 4)` gives 1 2 3 4 1 2 3 4, and `memcpy(p + 1, p, 6)` is UB. In each successful
  run `byteAt_memmove`'s right-hand side agrees with the run at offsets 0 to 9.
-/

namespace LLVMKitTests.MemOps.Copy
open LLVM2Lean.IR LLVMKit.MemOps LLVMKitTests.MemOps.Memset

/-! ## In proofs -/

/-- **Shift right by one** (`d = s + 1`, destination above the source): byte `s + 1 + i` is the old
byte `s + i`, and byte `s` keeps its value. -/
example {m m' : Mem} {d s : Ptr} {n : Nat} (h : m.memmove (.val d) (.val s) n = .ok m')
    (hb : d.blk = s.blk) (ho : d.off.toNat = s.off.toNat + 1) (hl : m.liveOf s.blk ≠ .dead)
    {i : Nat} (hi : i < n) :
    m'.byteAt s.blk (s.off.toNat + 1 + i) = m.byteAt s.blk (s.off.toNat + i) ∧
      m'.byteAt s.blk s.off.toNat = m.byteAt s.blk s.off.toNat := by
  constructor
  · simpa [hb, ho] using byteAt_memmove_dst h hl hi
  · rw [byteAt_memmove h, ite_eq_right (by omega)]

/-- **Shift left by one** (`s = d + 1`, destination below the source): byte `d + i` is the old byte
`d + 1 + i`, and the last source byte keeps its value. -/
example {m m' : Mem} {d s : Ptr} {n : Nat} (h : m.memmove (.val d) (.val s) n = .ok m')
    (hb : d.blk = s.blk) (ho : s.off.toNat = d.off.toNat + 1) (hl : m.liveOf s.blk ≠ .dead)
    {i : Nat} (hi : i < n) :
    m'.byteAt d.blk (d.off.toNat + i) = m.byteAt d.blk (d.off.toNat + 1 + i) ∧
      m'.byteAt d.blk (d.off.toNat + n) = m.byteAt d.blk (d.off.toNat + n) := by
  constructor
  · rw [byteAt_memmove_dst h hl hi, ← hb, ho]
  · rw [byteAt_memmove h, ite_eq_right (by omega)]

/-- A copied `i32` reads back as the source's `i32`, whatever the overlap (the loads' checks
given). -/
example {m m' : Mem} {d s : Ptr} {k k' : BlockMeta} (h : m.memmove (.val d) (.val s) 4 = .ok m')
    (hl : m.liveOf s.blk ≠ .dead) (hq : m.check d 4 4 .read = .ok k)
    (hs : m.check s 4 4 .read = .ok k') :
    m'.load (.int 32) (.val d) 4 = m.load (.int 32) (.val s) 4 :=
  load_memmove_eq_load_src h rfl hl hq rfl (Nat.le_refl _) (Nat.le_refl _) hs rfl (by simp)

/-- A `memcpy`'s destination reads the source's bytes (an alive source), its permissions frame
holds, and a load from another block is unchanged. -/
example {m m' : Mem} {d s q : Ptr} {n : Nat} {t : Ty} {a : Nat}
    (h : m.memcpy (.val d) (.val s) n = .ok m') (hl : m.liveOf s.blk ≠ .dead) (hq : q.blk ≠ d.blk) :
    m'.readBytes d.blk d.off.toNat n = m.readBytes s.blk s.off.toNat n ∧
      m'.check q n a .read = m.check q n a .read ∧
      m'.load t (.val q) a = m.load t (.val q) a :=
  ⟨by rw [readBytes_memcpy_self h, srcBytes_of_live hl, Nat.add_zero], check_memcpy h q n a .read,
    load_memcpy_disjoint h (Or.inl hq)⟩

/-- A `memmove` whose source is a dead stack object writes poison. -/
example {m m' : Mem} {d s : Ptr} {n : Nat} (h : m.memmove (.val d) (.val s) n = .ok m')
    (hl : m.liveOf s.blk = .dead) {i : Nat} (hi : i < n) :
    m'.byteAt d.blk (d.off.toNat + i) = Byte.poison := by
  rw [byteAt_memmove h, ite_eq_left ⟨rfl, by omega, by omega⟩]
  simp [srcByte, hl]

/-! ## On runs -/

/-- The bytes of a list of naturals as data bytes. -/
def bytes (xs : List Nat) : List Byte := xs.map fun x => Byte.ofBits (BitVec.ofNat 8 x)

/-- After `memmove(d, s, n)` on `buf8`'s memory `m`, the block's 8 bytes are `want` and
`byteAt_memmove`'s right-hand side agrees with the run at offsets 0 to 9. -/
def moveAgrees (p d s : Ptr) (n : Nat) (m : Mem) (want : List Nat) : Bool :=
  match m.memmove (.val d) (.val s) n with
  | .ok m' =>
    m'.readBytes p.blk 0 8 == bytes want &&
      (List.range 10).all fun o =>
        m'.byteAt p.blk o ==
          if p.blk = d.blk ∧ d.off.toNat ≤ o ∧ o < d.off.toNat + n then
            srcByte m s (o - d.off.toNat)
          else m.byteAt p.blk o
  | .error _ => false

-- `memmove(p + 1, p, 6)`: destination above the source.
#guard match buf8 with
  | some (p, m) => moveAgrees p ⟨p.blk, 1, []⟩ p 6 m [1, 1, 2, 3, 4, 5, 6, 8]
  | none => false

-- `memmove(p, p + 1, 6)`: destination below the source.
#guard match buf8 with
  | some (p, m) => moveAgrees p p ⟨p.blk, 1, []⟩ 6 m [2, 3, 4, 5, 6, 7, 7, 8]
  | none => false

-- `memcpy(p + 4, p, 4)`: disjoint ranges of one block, the same memory as `memmove`.
#guard match buf8 with
  | some (p, m) =>
    let d : Ptr := ⟨p.blk, 4, []⟩
    match m.memcpy (.val d) (.val p) 4, m.memmove (.val d) (.val p) 4 with
    | .ok m₁, .ok m₂ => m₁.readBytes p.blk 0 8 == bytes [1, 2, 3, 4, 1, 2, 3, 4] &&
        m₁.readBytes p.blk 0 8 == m₂.readBytes p.blk 0 8
    | _, _ => false
  | none => false

-- `memcpy(p + 1, p, 6)` overlaps: UB, where `memmove` succeeds.
#guard match buf8 with
  | some (p, m) =>
    match m.memcpy (.val ⟨p.blk, 1, []⟩) (.val p) 6 with
    | .ok _ => false
    | .error _ => true
  | none => false

end LLVMKitTests.MemOps.Copy
