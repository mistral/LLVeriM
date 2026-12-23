import LLVM2Lean.Kit.MemOps.Alloca
import LLVM2Lean.IR.Spec.Mem

/-!
# A fresh `alloca` as an array (`Room`, the writable half of `IntArrW`)

What a proof that passes a local array to a function needs from its `alloca` (`main`'s `int`
arrays handed to `reverse`, F2 `ReverseInplace`): `Room` over the block (the precondition of an
`inbounds` GEP into it) and the write check of every element, the second half of
`LLVM2Lean.IR.IntArrW`. Stores do not change checks (`Mem.check_writeBytes`), so the writable
half survives the stores that initialise the array; the values those stores leave, the first half
(`IntArr`), are the array lemmas' (`LLVM2Lean/Kit/Arrays/`).
-/

namespace LLVMKit.MemOps
open LLVM2Lean.IR LLVM2Lean.IR.Logic

/-- **A fresh `alloca` has room for its size from its start** (`Room`: not the null block, in
bounds, below `2^63`). -/
theorem room_alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) (hnull : 0 < m.blocks.size) {n : Nat}
    (hn : n ≤ size) : Room m' p n := by
  obtain ⟨hp, -, k, hk, hsz, -⟩ := alloca_new h
  obtain ⟨-, -, -, -, hmax, -⟩ := Mem.alloca_eq_ok h
  have hoff : p.off.toNat = 0 := by rw [hp]; rfl
  refine ⟨by rw [hp]; exact Nat.pos_iff_ne_zero.mp hnull, k, hk, by omega, ?_⟩
  have : Mem.maxAlloc = 2 ^ 63 := rfl
  omega

/-- **Every element of a fresh alive `alloca` of `n` elements of `sz` bytes is writable** at
`iN` (the writable half of `IntArrW`): `n * sz` bytes fit the block, each element's store size fits
its slot, and the access alignment `al` divides the block's alignment and the slot size. -/
theorem alloca_elems_writable {m m' : Mem} {size align c : Nat} {p : Ptr}
    (h : m.alloca size align false c = .ok (p, m')) (hnull : 0 < m.blocks.size) {w n sz al : Nat}
    (hn : n * sz ≤ size) (hw : (Ty.int w).storeSize ≤ sz) (ha : 0 < align ∧ align % al = 0)
    (hsa : sz % al = 0) :
    ∀ i < n, ∃ k, m'.check (p.add (i * sz)) (Ty.int w).storeSize al .write = .ok k := by
  intro i hi
  obtain ⟨hp, -⟩ := alloca_new h
  obtain ⟨-, -, -, -, hmax, -⟩ := Mem.alloca_eq_ok h
  have hmx : Mem.maxAlloc = 2 ^ 63 := rfl
  have hle : (i + 1) * sz ≤ n * sz := Nat.mul_le_mul_right sz hi
  rw [Nat.succ_mul] at hle
  have hoff : (p.add (i * sz)).off.toNat = i * sz := by
    rw [Ptr.add_off_toNat p (by rw [hp]; simp; omega), hp]; simp
  obtain ⟨k, hk, -⟩ := check_alloca_self h hnull (q := p.add (i * sz)) (n := (Ty.int w).storeSize)
    (a := al) rfl
    (by rw [hoff]; omega) ha (by rw [hoff, Nat.mul_mod, hsa, Nat.mul_zero, Nat.zero_mod]) .write
  exact ⟨k, hk⟩

end LLVMKit.MemOps
