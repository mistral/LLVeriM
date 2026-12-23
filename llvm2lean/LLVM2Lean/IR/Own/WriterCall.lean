import LLVM2Lean.IR.Own.PolicyCall
import LLVM2Lean.IR.Own.Pop
import LLVM2Lean.IR.Own.Guarded
import LLVM2Lean.IR.Own.CallBody

/-!
# Writers called from a body: the caller's state inside its call, and one block shared by two arrays

A body that calls a writer and a reader in turn (B2's `add_then_sum`, `copy_then_sums`) states
its own state inside its call once, as a fact every callee keeps. A writer's contract leaves its
caller `KeptG` (the stack and the global part's records), a reader's `St.KeptR` (the stack, the
blocks and the bytes), which gives `KeptG` (`keptG_of_keptR`).

- **Inside the call, across a callee**: the state inside the call with the caller's records
  (`InCallG`) is kept by a callee that leaves `KeptG` (`InCallG.keptG`), and is the state inside the
  call before any write (`InCallKept`) when the blocks and the bytes are the caller's
  (`InCallKept.inCallG`, `InCallG.inCallKept`). A block that exists still exists
  (`KeptG.meta_isSome`).
- **Two arrays in one block**: a writer's array owned in full with its block's record
  (`ownArr`) and a second array of the same block owned by its cells alone (`ownPt`; with its read
  guards, `ownCellsG`) are the second array at half permission with half the record, for a reader's
  contract, beside the rest (`ownArr_sep_cells_split`). The view of a memory owns both
  (`own_sep_cells`, `IR/Own/WriterPair.lean`, beside `own_sep_blockPt`); a cells owner is precise
  (`ownPt_unique`, `IR/Own/Store.lean`, beside `blockPt_unique`). A call's pointer argument whose
  block exists passes its checks (`ptrArgsOK_of_meta`, `IR/Own/CallLocal.lean`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-! ## The state inside the call, across a callee -/

/-- A reader's relation (`St.KeptR`) gives a writer's (`KeptG`). -/
theorem keptG_of_keptR {s s' : St} (hk : St.KeptR s s') : KeptG s s' :=
  ⟨hk.toStackKept, globOf_blocks_congr hk.blocks⟩

/-- **A callee that leaves `KeptG` keeps its caller inside its own call** (`InCallG`). -/
theorem InCallG.keptG {f : FnId} {s₀ s s' : St} (h : InCallG f s₀ s) (hk : KeptG s s') :
    InCallG f s₀ s' :=
  ⟨h.inCall.kept hk.toStackKept, h.frame.of_frames hk.frames, hk.blocks.trans h.blocks⟩

/-- Inside the call before any write, the caller's records are kept. -/
theorem InCallKept.inCallG {f : FnId} {s₀ s : St} (h : InCallKept f s₀ s) : InCallG f s₀ s :=
  ⟨h.inCall, h.frame, globOf_blocks_congr h.blocks⟩

/-- Inside the call with the caller's blocks and bytes, nothing is written yet. -/
theorem InCallG.inCallKept {f : FnId} {s₀ s : St} (h : InCallG f s₀ s)
    (hb : s.mem.blocks = s₀.mem.blocks) (hc : s.mem.contents = s₀.mem.contents) :
    InCallKept f s₀ s :=
  ⟨h.inCall, h.frame, hb, hc⟩

/-- **A block that exists still exists** after a callee that leaves `KeptG`. -/
theorem KeptG.meta_isSome {s s' : St} (hk : KeptG s s') {b : BlockId}
    (h : (s.mem.meta? b).isSome = true) : (s'.mem.meta? b).isSome = true := by
  have e := congrArg Option.isSome (kind_of_globBlocks hk.blocks b)
  simp only [Option.isSome_map] at e
  rw [e]; exact h

end

/-! ## Two arrays in one block -/

section
variable [Who]

/-- **An array's cells alone**, in full, holding `bs`, with the read guards of `L` `int`s off the
snapshot `m₀`: the second array of a block whose record the first array owns. -/
def ownCellsG (m₀ : Mem) (q : Ptr) (L : Nat) (bs : List Byte) : LProp :=
  fun r => IntsOK m₀ 32 q 4 L .read ∧
    (ownPt (cellsIn q.blk q.off.toNat bs.length) (fun _ => Perm.full) (arrCells q bs) : OwnP) r

end

section
variable {w : Who}

/-- **A writer's array and a second array's cells in the same block**, the first owned in full with
the block's record (`ownArr q Perm.full cs`), the second by its cells alone in full (`ownPt`,
holding `bs`): the second array at half permission with half the record (`ownArr p Perm.half bs`,
what a reader's contract asks), beside the first's cells with the other half of the record and the
second's cells at the other half. -/
theorem ownArr_sep_cells_split {q p : Ptr} (hb : p.blk = q.blk) (cs bs : List Byte) :
    (ownArr q Perm.full cs ∗
      ownPt (cellsIn p.blk p.off.toNat bs.length) (fun _ => Perm.full) (arrCells p bs) : OwnP) =
      (ownArr p Perm.half bs ∗
        (blockPt (cellsIn q.blk q.off.toNat cs.length) Perm.full (arrCells q cs) q.blk Perm.half
          .alive ∗
          ownPt (cellsIn p.blk p.off.toNat bs.length) (fun _ => Perm.half) (arrCells p bs)) :
        OwnP) := by
  unfold ownArr
  rw [blockPt_eq_sep, blockPt_eq_sep, blockPt_eq_sep,
    ← ownPt_halves (cellsIn p.blk p.off.toNat bs.length) (arrCells p bs), ← recPt_halves, hb]
  ac_rfl

end

end LLVM2Lean.IR.Own
