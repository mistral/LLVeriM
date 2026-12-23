import LLVM2Lean.IR.Own.TopFrame
import LLVM2Lean.IR.Own.Bridge

/-!
# A block entered from any frame, read back from its run over owned memory

A block lemma (`⦃P⦄ fnBody … (l, ρ) ⦃Q; (I, E)⦄`) of a block that pops the frame it runs in
(`ret`) holds from any non-empty frame stack, whatever blocks the innermost frame owns. Its native
proof is a local triple of the block's run, a program of `M`, from the innermost frame's block
records owned (`TopIs bs ∧ recsPt bs lv`), which the `ret`'s pop frees
(`ltripleL_popFrame_top`, `IR/Own/TopFrame.lean`), for every `bs` and `lv`.

`triple_block_top` reads it back as the whole-state block triple from `frames ≠ []` and `Mem.Wf`:
a well-formed memory owns its innermost frame's block records (`topIs_of_frames`), the run's
postcondition (`B`, on its result alone) gives the block's (`pushExcept Q I`: the return's `Q` at
`.ok`, the jumps' `I` at `.error`), and no error is reached.
-/

open Std.WP Std.Do Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-- **A block triple from any non-empty frame stack and `Mem.Wf`**, from a local triple of the
block's run over the innermost frame's block records, for every such frame (`bs`, `lv`), whose
postcondition `B` reads the run's result alone and gives the block's (`hB`). -/
theorem triple_block_top {R : Type} {x : BM Label Env M R}
    {B : Except (Label × Env) R → Prop} {Q : R → SemM.Assn St Event}
    {I : Label × Env → SemM.Assn St Event} {EΦ : Outcome → St → List Event → Prop}
    {D : DivPost Event}
    (h : ∀ bs lv, LTriple stL x.run (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun v _ _ _ _ => B v) (fun _ _ _ _ => False) D)
    (hB : ∀ v o s hi, B v → pushExcept Q I v o s hi) :
    Triple x (fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf) Q (I, (EΦ, D)) := by
  have h' : Triple x.run (fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf) (pushExcept Q I) (EΦ, D) :=
    ⟨fun o s hi ⟨hf, hw⟩ => by
      obtain ⟨bs, ht, ho⟩ := topIs_of_frames hw hf
      exact (triple_of_ltripleL (h bs s.mem.liveOf)
        (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = hi) (EΦ := EΦ)
        (fun _ _ _ ⟨ho', hs', hh'⟩ => by
          subst ho' hs' hh'; exact ⟨hw, own_mono (fun _ h => ⟨ht, h⟩) ho⟩)
        (fun _ _ _ _ v o' s' hi' _ hown => own_elim hown fun _ h => hB v o' s' hi' h)
        (fun _ _ _ _ _ _ _ _ hown => own_elim hown fun _ h => h.elim)).le_wp o s hi
        ⟨rfl, rfl, rfl⟩⟩
  exact ⟨by rw [ExceptT.wp_apply_eq]; exact h'.le_wp⟩

end

end LLVM2Lean.IR.Own
