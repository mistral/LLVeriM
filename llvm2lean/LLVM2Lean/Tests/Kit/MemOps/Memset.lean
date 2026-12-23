import LLVM2Lean.Kit.MemOps.Memset

/-!
# Tests of `LLVM2Lean.Kit.MemOps.Memset`

* **In proofs.** A zero fill read back as an `i32 0`, a load in another block or past the range
  unchanged, the check frame after a fill.
* **On runs.** On an 8-byte heap block holding 1, …, 8, `memset(p + 2, 0xAB, 3)` gives
  1 2 AB AB AB 6 7 8, and `byteAt_memset`'s right-hand side agrees with the run at every offset of
  the block and past it.
-/

namespace LLVMKitTests.MemOps.Memset
open LLVM2Lean.IR LLVMKit.MemOps

/-! ## In proofs -/

/-- A zero fill of 16 bytes reads back as `i32 0` at offset 4 (the load's own check given). -/
example {m m' : Mem} {d q : Ptr} {k : BlockMeta} (h : m.memset (.val d) (.val 0) 16 = .ok m')
    (hq : m.check q 4 4 .read = .ok k) (hb : q.blk = d.blk) (ho : q.off.toNat = d.off.toNat + 4) :
    m'.load (.int 32) (.val q) 4 = .ok (.int 32 (.val 0)) := by
  rw [load_memset_inside h rfl hq hb (by omega) (by show q.off.toNat + 4 ≤ _; omega)]
  rfl

/-- A fill does not change a load from another block. -/
example {m m' : Mem} {d q : Ptr} {v : PVal 8} {n : Nat} {t : Ty} {a : Nat}
    (h : m.memset (.val d) v n = .ok m') (hb : q.blk ≠ d.blk) :
    m'.load t (.val q) a = m.load t (.val q) a :=
  load_memset_disjoint h (Or.inl hb)

/-- Nor a load just past the filled range. -/
example {m m' : Mem} {d q : Ptr} {v : PVal 8} {a : Nat}
    (h : m.memset (.val d) v 8 = .ok m') (ho : q.off.toNat = d.off.toNat + 8) :
    m'.load (.int 64) (.val q) a = m.load (.int 64) (.val q) a :=
  load_memset_disjoint h (Or.inr (Or.inr (by omega)))

/-- The whole range reads `n` fill bytes, and a store that was possible before still is. -/
example {m m' : Mem} {d : Ptr} {x : BitVec 8} {n : Nat} {p : Ptr} {k : BlockMeta}
    (h : m.memset (.val d) (.val x) n = .ok m') (hp : m.check p 4 4 .write = .ok k) :
    m'.readBytes d.blk d.off.toNat n = List.replicate n (Byte.ofBits x) ∧
      m'.check p 4 4 .write = .ok k :=
  ⟨readBytes_memset_self h, by rw [check_memset h]; exact hp⟩

/-- A poison fill makes the range's bytes poison, and its cells initialised. -/
example {m m' : Mem} {d : Ptr} {n : Nat} (h : m.memset (.val d) .poison n = .ok m') {i : Nat}
    (hi : i < n) :
    m'.byteAt d.blk (d.off.toNat + i) = Byte.poison ∧
      m'.contents[(d.blk, d.off.toNat + i)]? = some Byte.poison := by
  rw [byteAt_memset h, getElem?_contents_memset h, ite_eq_left ⟨rfl, by omega, by omega⟩,
    ite_eq_left ⟨rfl, by omega, by omega⟩]
  exact ⟨rfl, rfl⟩

/-! ## On runs -/

/-- The bytes `1, …, 8` as data bytes. -/
def oneToEight : List Byte := (List.range 8).map fun i => Byte.ofBits (BitVec.ofNat 8 (i + 1))

/-- A fresh 8-byte heap block holding `1, …, 8` (a store of `0x0807060504030201`). -/
def buf8 : Option (Ptr × Mem) :=
  match Mem.empty.malloc .malloc 8 8 true 0 with
  | .ok (p, m) =>
    match m.store (.int 64) (.val p) (.int 64 (.val 0x0807060504030201#64)) 8 with
    | .ok m' => some (p, m')
    | .error _ => none
  | .error _ => none

-- The block holds 1, …, 8.
#guard match buf8 with
  | some (p, m) => m.readBytes p.blk 0 8 == oneToEight
  | none => false

-- `memset(p + 2, 0xAB, 3)`: 1 2 AB AB AB 6 7 8, and `byteAt_memset`'s right-hand side agrees with
-- the run at offsets 0 to 9.
#guard match buf8 with
  | some (p, m) =>
    let d : Ptr := ⟨p.blk, 2, []⟩
    match m.memset (.val d) (.val 0xAB) 3 with
    | .ok m' =>
      m'.readBytes p.blk 0 8 ==
          [1, 2, 0xAB, 0xAB, 0xAB, 6, 7, 8].map (fun x => Byte.ofBits (BitVec.ofNat 8 x)) &&
        (List.range 10).all fun o =>
          m'.byteAt p.blk o ==
            if p.blk = d.blk ∧ d.off.toNat ≤ o ∧ o < d.off.toNat + 3 then MemInst.setByte (.val 0xAB)
            else m.byteAt p.blk o
    | .error _ => false
  | none => false

-- A fill past the block's end is UB, so no lemma applies there.
#guard match buf8 with
  | some (p, m) =>
    match m.memset (.val ⟨p.blk, 6, []⟩) (.val 0) 3 with
    | .ok _ => false
    | .error _ => true
  | none => false

end LLVMKitTests.MemOps.Memset
