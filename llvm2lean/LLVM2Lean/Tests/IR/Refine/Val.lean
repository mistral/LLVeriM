import LLVM2Lean.IR.Refine.Val

/-!
# Tests for `LLVM2Lean.IR.Refine.Val`

An injection that elides block 2 (the source's extra block) and shifts the blocks above it; values
refined through it: poison by anything, pointers by their images; a pointer into the elided block
by nothing but poison. At the identity injection, injected refinement is the value layer's.
-/

namespace LLVM2Lean.Tests.IR.Refine.Val
open FVM

open LLVM2Lean.IR

/-- Block 2 of the source has no counterpart; the blocks above it move down by one. -/
def skip2 : Inj := fun b => if b < 2 then some b else if b = 2 then none else some (b - 1)

#guard skip2 0 == some 0
#guard skip2 2 == none
#guard skip2 3 == some 2

example : Val.InjRefines skip2 (.agg [.int 8 .poison, .ptr (.val ⟨3, 4, []⟩)])
    (.agg [.int 8 (.val 7), .ptr (.val ⟨2, 4, []⟩)]) :=
  .agg (.cons (.int (Or.inl rfl)) (.cons (.ptr (.val rfl rfl rfl)) .nil))

/-- A pointer into the elided block is refined by no pointer. -/
example (q : Ptr) : ¬ PPtr.InjRefines skip2 (.val ⟨2, 0, []⟩) (.val q) := by
  intro h; cases h with | val hb _ _ => simp [skip2] at hb

/-- … but poison in its place is refined by anything. -/
example (q : PPtr) : PPtr.InjRefines skip2 .poison q := .poison q

/-- Offsets are kept: a pointer is not refined by its image at another offset. -/
example : ¬ PPtr.InjRefines skip2 (.val ⟨3, 4, []⟩) (.val ⟨2, 5, []⟩) := by
  intro h; cases h with | val _ ho _ => simp at ho

/-- "Based on" roots are kept: a pointer carrying a root is not refined by its root-free image. -/
example : ¬ PPtr.InjRefines Inj.id (.val ⟨3, 4, [.arg 0 0]⟩) (.val ⟨3, 4, []⟩) := by
  intro h; cases h with | val _ _ ht => simp at ht

example (a b : Val) : Val.InjRefines Inj.id a b ↔ a ⊑ b := Val.injRefines_id_iff

/-- Refinements compose along the composed injection. -/
example {a b c : Val} (h₁ : Val.InjRefines skip2 a b) (h₂ : Val.InjRefines Inj.id b c) :
    Val.InjRefines skip2 a c := by
  have := h₁.comp h₂
  rwa [Inj.comp_id] at this

end LLVM2Lean.Tests.IR.Refine.Val
