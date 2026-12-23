import FVM.Core.Memory.Prog
import LLVM2Lean.IR.Memory.Model.SepBulk
import LLVM2Lean.IR.Spec.MemModel.Lens
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# The `LocalG`s of `memset` and `memmove` through the program logic

`memset_localG` and `memmove_localG` (`IR/Memory/Model/SepBulk.lean`) applied by
`LTriple.memOpF` to LLVM2Lean's state through the lens `stL`: the guards are read off the state's
global part, the activations pass as a non-memory frame (`memIndep_acts`), and the global part is
unchanged, so the guards hold after the operation too.
-/

namespace LLVM2Lean.Tests.IR.Memory.Model.SepBulk

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.SemM FVM.Memory MemModel MProp

/-- **`memset`**: the written cells in full become `setByte v`; the write guard and the activations
are kept. -/
example (r : Ptr) (v : PVal 8) (len : Nat) (hl : len ≠ 0) (q : Perm)
    (f : BlockId × Nat → Option Byte) (A : List Act)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (memOp stL id (Op.memset (.val r) v len) : M Unit)
      (fun _ s _ res => (AccessOK (globOf s.mem) r len 1 .write ∧ s.acts = A) ∧
        blockPt (cellsIn r.blk r.off.toNat len) Perm.full f r.blk q .alive res)
      (fun _ _ s _ res => (AccessOK (globOf s.mem) r len 1 .write ∧ s.acts = A) ∧
        blockPt (cellsIn r.blk r.off.toNat len) Perm.full (fun _ => some (setByte v)) r.blk q
          .alive res) QE D :=
  LTriple.memOpF (L := stL) (ι := id) (memset_localG r v len hl q f)
    (φ := fun g => AccessOK g r len 1 .write) (ψ := fun _ g => AccessOK g r len 1 .write)
    (memIndep_acts A) (fun _ h => h)
    (fun _ _ _ h hg' => by rw [hg']; exact h) (fun _ h => h.elim)

/-- **`memmove`**: the destination receives the source's old bytes (`moveVals`); both guards and
the activations are kept. -/
example (d s : Ptr) (len : Nat) (hl : len ≠ 0) (f : BlockId × Nat → Option Byte) (A : List Act)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (memOp stL id (Op.memmove (.val d) (.val s) len) : M Unit)
      (fun _ st _ res => ((AccessOK (globOf st.mem) s len 1 .read ∧
        AccessOK (globOf st.mem) d len 1 .write) ∧ st.acts = A) ∧
        areaPt (moveCells d s len) f (fun k => k = s.blk ∨ k = d.blk) res)
      (fun _ _ st _ res => ((AccessOK (globOf st.mem) s len 1 .read ∧
        AccessOK (globOf st.mem) d len 1 .write) ∧ st.acts = A) ∧
        areaPt (moveCells d s len) (moveVals d s len f) (fun k => k = s.blk ∨ k = d.blk) res)
      QE D :=
  LTriple.memOpF (L := stL) (ι := id) (memmove_localG d s len hl f)
    (φ := fun g => AccessOK g s len 1 .read ∧ AccessOK g d len 1 .write)
    (ψ := fun _ g => AccessOK g s len 1 .read ∧ AccessOK g d len 1 .write)
    (memIndep_acts A) (fun _ h => h)
    (fun _ _ _ h hg' => by rw [hg']; exact h) (fun _ h => h.elim)

end LLVM2Lean.Tests.IR.Memory.Model.SepBulk
