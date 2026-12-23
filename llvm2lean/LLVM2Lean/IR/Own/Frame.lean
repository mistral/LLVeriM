import LLVM2Lean.IR.Own.Lift
import LLVM2Lean.IR.Spec.Mem
import LLVM2Lean.IR.Spec.MemModel.Lens
import LLVM2Lean.IR.Memory.Model.Laws

/-!
# The frame pop at a function's return, over owned memory

A function body that runs no memory instruction still touches the memory once: its `ret` pops
its frame (`leaveU`, `IR/Spec/Block.lean`; `popFrame`, `IR/Sem/Step.lean`), which ends the
frame's blocks (dead, not freed) and replaces the frame stack. When the innermost frame owns no block
(`TopFrameEmpty`, a function without `alloca`), the pop changes the global part only (the frames
and the bytes in use): the view, every cell and record, is the same, so every owned resource
survives it (`keepsOwn_popRel`).

`PopRel m₀ m`, the memory as it was or its frame popped, is what such a body does to the memory on
every finished run: a run that fails before the pop leaves the memory alone, and the pop itself
fails only on an empty frame stack, leaving it alone too. With `ltripleL_of_rel`
(`IR/Own/Lift.lean`) a whole-state body proof becomes a local triple through `stL` whose
owned memory passes the body.
-/

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory MemModel MemInst

/-- **The memory effect of a body that touches no memory but its frame's pop**: the memory as it
was, or its innermost frame popped. -/
def PopRel (m₀ m : Mem) : Prop := m = m₀ ∨ m₀.popFrame = .ok m

section
variable {w : Who}

/-- **The pop of a frame that owns no block keeps every owned resource**: the view is unchanged,
and the invariant holds after the pop (`wf_run`). -/
theorem keepsOwn_popRel :
    KeepsOwn Mem BlockId (BlockId × Nat) (Option Byte) Live TopFrameEmpty PopRel := by
  rintro m m' X hwf ⟨fr, frs, hf, hb⟩ (rfl | hp) hown
  · exact ⟨hwf, hown⟩
  · have hrun : MemModel.run (μ := Mem) Op.popFrame m = .ok ((), m') := by
      show unitAns m.popFrame = _
      rw [hp]; rfl
    refine ⟨LawfulMemModel.wf_run (μ := Mem) Op.popFrame m m' () hwf hrun, ?_⟩
    unfold Mem.popFrame at hp
    rw [hf] at hp
    cases hp
    obtain ⟨b, c, hj, hX⟩ := hown
    refine ⟨b, c, ?_, hX⟩
    simp only [hb, Mem.endAll, List.foldl_nil]
    exact hj

end

end LLVM2Lean.IR.Own
