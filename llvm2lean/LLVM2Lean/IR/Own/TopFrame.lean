import LLVM2Lean.IR.Own.Pop
import LLVM2Lean.IR.Own.StoredBytes

/-!
# The innermost frame's blocks, owned from a well-formed memory

`lspec_popFrame` (`IR/Own/VCGen.lean`) pops a frame that owns no block (`TopFrameEmpty`);
`lspec_popFrame_own` (`IR/Own/Pop.lean`) pops a frame whose blocks' records are owned (`recsPt`).
A body proved with the second holds from any frame, and reads back as a whole-state triple from a
non-empty frame stack and `Mem.Wf` alone:

* `TopIs bs m`: the innermost frame owns exactly the blocks `bs` (`TopFrameEmpty m` is
  `TopIs [] m`);
* `ltripleL_popFrame_top`: the pop of that frame, its blocks' records owned in full, then `freed`;
* `own_recsPt_top`, `topIs_of_frames`: a well-formed memory owns its innermost frame's block
  records at their liveness (`Mem.liveOf`; `Mem.Wf.owned`: every frame's block exists).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-- **The innermost frame owns exactly the blocks `bs`.** -/
def TopIs (bs : List BlockId) (m : Mem) : Prop := ∃ fr frs, m.frames = fr :: frs ∧ fr.blks = bs

section
variable {w : Who}

/-- **The pop of the innermost frame, which owns the blocks `bs`**: their records in full at
`lv`, then `dead`; the frame `F` passes; no failure (`lspec_popFrame_own`). -/
theorem ltripleL_popFrame_top (bs : List BlockId) (lv : BlockId → Live) (F : OwnP) (QE : OwnQE)
    (D : DivPost Event) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ res => TopIs bs s.mem ∧ (recsPt bs lv ∗ F) res)
      (fun _ _ _ _ res => (recsPt bs (fun _ => .dead) ∗ F) res) QE D :=
  (lspec_popFrame_own bs lv (fun s => TopIs bs s.mem) (fun _ => True) (fun _ h => h)
    (fun _ _ _ _ _ => trivial) F QE D).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ h => h)

/-- **A well-formed memory owns its innermost frame's block records**, in full at their liveness,
and no cell. -/
theorem own_recsPt_top {m : Mem} (hw : m.Wf) {fr : Frame} {frs : List Frame}
    (hf : m.frames = fr :: frs) : own (recsPt fr.blks m.liveOf) m := by
  classical
  refine own_part (fun _ => False) (· ∈ fr.blks) ⟨fun l => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · simp
  · obtain ⟨k, hk, -⟩ := hw.owned fr (by simp [hf]) b hb
    simp [hb, Frag.view, infoOf, hk, Mem.liveOf]
  · simp [hb]

/-- **A non-empty frame stack names its innermost frame's blocks**, whose records a well-formed
memory owns. -/
theorem topIs_of_frames {m : Mem} (hw : m.Wf) (hf : m.frames ≠ []) :
    ∃ bs, TopIs bs m ∧ own (recsPt bs m.liveOf) m := by
  obtain ⟨fr, frs, h⟩ := List.exists_cons_of_ne_nil hf
  exact ⟨fr.blks, ⟨fr, frs, h, rfl⟩, own_recsPt_top hw h⟩

end

end LLVM2Lean.IR.Own
