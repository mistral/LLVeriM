import FVM.Core.Memory.Prog
import LLVM2Lean.IR.Memory.Model.Sep
import LLVM2Lean.IR.Spec.MemModel.Lens
import FVM.Core.Memory.Integration
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# An oracle-chosen `alloca`, then a guarded store into the new block, on LLVM2Lean's state

The LLVM instance of `alloc_then_use_guarded` (`FVM/Core/Memory/Integration.lean`): an
allocation answer read from the oracle (`decode`), an `alloca` with it, then a store into the new
block, with a frame `F` kept on return and on error (`kindQE`). Every LLVM access guards on
`AccessOK`, so the store's guard `Gu` is the new block's `AccessOK` (and its offset 0); it follows
from `alloca_localG`'s `G'`, which is `Mem.alloca`'s move of the global part exactly (`AllocaG`,
`AllocaG.accessOK_new`). The store's `LocalG` is `store_localG` with its precondition read off
`alloca`'s post (`newBlockPt.toBlockPt`, `localG_pre`).
-/

open Lean.Order Std.WP

namespace LLVM2Lean.Tests.IR.Logic.MemModel.Integration

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.SemM FVM.Memory MemModel MProp

abbrev t32 : Ty := .int 32

/-- The new block holding `x`'s bytes, at its start. -/
def holds (x : BitVec 32) (p : Ptr) : LProp :=
  blockPt (cellsIn p.blk p.off.toNat t32.storeSize) Perm.full
    (fun l => (encode t32 (.int 32 (.val x)))[l.2 - p.off.toNat]?) p.blk Perm.full .alive

/-- A `LocalG` with a stronger guard `G₂` and a precondition that, under it, implies the original
one. -/
theorem localG_pre {β : Type} {o : Op β} {G G₂ : Glob → Prop} {pre pre' : LProp}
    {post : β → LProp} {G' : β → Glob → Glob → Prop} {fails : Outcome → Prop}
    (h : LocalG Mem o G pre post G' fails) (hG : ∀ g, G₂ g → G g)
    (hp : ∀ g r, G₂ g → pre' r → pre r) : LocalG Mem o G₂ pre' post G' fails :=
  fun m b c hw hg hj hb => h m b c hw (hG _ hg) hj (hp _ b hg hb)

/-- **An oracle-chosen `alloca` of 4 bytes, then a store of `x` into it**, in a function (a frame
exists): on return the new block holds `x`, the frame `F` kept; the only failure is the
`alloca`'s `oom`, `exhausted` under `kindQE`. -/
theorem alloca_then_store (x : BitVec 32)
    (tp : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (F : LProp) :
    LTriple stL (decode .int id >>= fun c => memOp stL id (Op.alloca 4 4 false c) >>= fun p =>
        memOp stL id (Op.store {} t32 (.val p) (.int 32 (.val x)) 4) : M Unit)
      (fun _ s _ => F ∗ fun r => (globOf s.mem).frames ≠ [] ∧ MProp.emp r)
      (fun _ _ _ _ => F ∗ fun r => ∃ (_ : Nat) (p : Ptr), holds x p r)
      (fun e s hi => F ∗ kindQE MemInst.kind tp e s hi) D :=
  have ht : t32.storable = true := by decide
  have hv : t32.admits (.int 32 (.val x)) = true := by simp [Ty.admits]
  have hs : (4 : Nat) < Mem.maxAlloc := by decide
  alloc_then_use_guarded stL id MemInst.kind tp D stL_setTicks
    (fun c => Op.alloca 4 4 false c) (fun p => Op.store {} t32 (.val p) (.int 32 (.val x)) 4)
    (fun g => g.frames ≠ []) (fun _ p => newBlockPt p.blk 4 .alive) (fun _ p _ => holds x p)
    (fun _ => AllocaG 4 4 .alive)
    (fun _ p g => AccessOK g p t32.storeSize 4 .write ∧ p.off = 0)
    (fun _ _ g g' => g' = g) (fun e => e = .oom) (fun _ => False)
    (fun c => alloca_localG 4 4 c false hs) (fun e he => by subst he; rfl)
    (fun _ _ _ _ hg => ⟨hg.accessOK_new .write (by decide) (by decide) rfl, by rw [hg.1]⟩)
    (fun _ p => localG_pre (store_localG t32 p (.int 32 (.val x)) 4 ht hv Perm.full (fun _ => none))
      (fun _ hG => hG.1)
      (fun _ _ (hG : _ ∧ p.off = 0) hr => by
        have h := newBlockPt.toBlockPt hr
        rw [hG.2]; simpa using h))
    (fun _ _ _ he => he.elim) F

end LLVM2Lean.Tests.IR.Logic.MemModel.Integration
