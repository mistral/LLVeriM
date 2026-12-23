import LLVM2Lean.Tests.IR.Memory.Model.Frame
import LLVM2Lean.IR.Spec.Modifies

/-!
# An integer-array frame lemma from the generic layer

LLVM2Lean's `IntArr.writesOnly` (`IR/Spec/Modifies.lean`) keeps an integer array across any change
that writes only outside it (`Mem.WritesOnly`). Its proof goes through LLVM-specific machinery:
`Room.writesOnly`, then `Mem.WritesOnly.load_int`, which re-runs `check` (`check_ok`,
`check_eq_ok_iff`), the byte read (`bytesOf_eq`, `readBytes_eq`) and the fragment resolution of
an integer load (`bits_of_decode_int`, `resolveByte_congr`), and needs the loaded value to be a
defined integer.

Here the same fact for the change made by a `store` (`IntArr_store_frame`) is derived from the
generic layer (docs: what LLVM2Lean takes from FVM, "The laws of LLVM's memory"): each element's
load is kept by `load_kept_by_store` (`LLVM2Lean/Tests/IR/Memory/Model/Frame.lean`: frame, `G'` and
`transport`), and `Room` reads only the block's existence and size, which are global
(`Room_of_glob`), so it survives by the store's `G'` alone.

LLVM2Lean's program logic states these facts on `Mem` (`IntArr`, `Mem.WritesOnly`), so no lens is
needed here.
-/

namespace LLVM2Lean.Tests.IR.Logic.MemModel.Frame
open FVM

open LLVM2Lean.IR LLVM2Lean.IR.MemInst Std FVM.Memory MemModel MProp
open LLVM2Lean.Tests.IR.Memory.Model.Frame

/-! ## `Room` and `IntArr` -/

/-- `Room` reads only a block's existence and size, which are global. -/
theorem Room_of_glob {m m' : Mem} (hg : globOf m' = globOf m) {p : Ptr} {d : Nat}
    (h : Room m p d) : Room m' p d := by
  obtain ⟨h0, k, hk, h1, h2⟩ := h
  have hs := map_meta?_glob m p.blk (·.size) (fun _ => rfl)
  have hs' := map_meta?_glob m' p.blk (·.size) (fun _ => rfl)
  rw [hg, ← hs, hk] at hs'
  cases hk' : m'.meta? p.blk with
  | none => rw [hk'] at hs'; cases hs'
  | some k' =>
    rw [hk'] at hs'
    have : k'.size = k.size := Option.some.inj hs'
    exact ⟨h0, k', hk', by omega, h2⟩

/-- **`IntArr.writesOnly` for a store, from the generic layer** (`IR/Spec/Modifies.lean`,
with `Mem.writesOnly_store`): an integer array outside the stored bytes survives the store.

What the generic layer gave for free:
* the **frame** (every cell and record outside the store's footprint is unchanged,
  `frame_preservation`), so no
  lemma about `writeBytes`, `byteAt` or `readBytes` was needed;
* the **load equality** for each element, for every outcome (`transport`/`readDet`), so neither
  `check` nor `bytesOf` nor the fragment resolution of integer loads was unfolded
  (`load_int`'s `bits_of_decode_int`/`resolveByte_congr` and its "defined integer" hypothesis are
  not needed: the pointee fields are global and `glob` is unchanged);
* `Room` from `G'` alone (`Room_of_glob`).

What was still LLVM's:
* building the store's precondition from its success (`store_eq_ok`, `check_eq_ok_iff`: the guard
  on `glob` and the `alive` token) and the ownership split of the view (`split_join`);
* the arithmetic from the write set to cell disjointness (`WSet.covers_single_eq_false`,
  `IntArrW.off_add`, `Ptr.add_blk`), the same as in the original proof.

What it costs: `m.Wf` (the laws hold under the invariant; the original needs none), and it covers
the store only, while `IntArr.writesOnly` takes any `Mem.WritesOnly` change, such as a call with a
modifies clause. -/
theorem IntArr_store_frame {m m' : Mem} (hwf : m.Wf) {w sz al : Nat} {p : Ptr}
    {xs : List (BitVec w)} (h : IntArr m w sz al p xs) {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    (hst : m.store t (.val q) v a = .ok m') (hsz : (Ty.int w).storeSize ≤ sz)
    (hd : WSet.Avoids [(q.blk, q.off.toNat, t.storeSize)] p.blk p.off.toNat (xs.length * sz)) :
    IntArr m' w sz al p xs := by
  have hrun : MemInst.run (Op.store {} t (.val q) v a) m = .ok ((), m') := by
    show unitAns (m.store t (.val q) v a) = _
    rw [hst]; rfl
  have hg : globOf m' = globOf m := glob_run_store hrun
  refine ⟨Room_of_glob hg h.1, fun i hi => ?_⟩
  apply Mem.load_of_loadU
  rw [load_kept_by_store hwf hst ?_]
  · exact Mem.loadU_of_load_int (h.2 i hi)
  · intro l hS hL
    obtain ⟨hS₁, hS₂, hS₃⟩ := hS
    obtain ⟨hL₁, hL₂, hL₃⟩ := hL
    rw [Ptr.add_blk] at hL₁
    rw [IntArrW.off_add h (Nat.le_of_lt hi)] at hL₂ hL₃
    have hmul : (i + 1) * sz ≤ xs.length * sz := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at hmul
    have hc := hd l.2 (by omega) (by omega)
    rw [← hL₁, WSet.covers_single_eq_false] at hc
    rcases hc with hc | hc | hc
    · exact hc hS₁.symm
    · omega
    · omega


end LLVM2Lean.Tests.IR.Logic.MemModel.Frame
