import LLVM2Lean.IR.Refine.State

/-!
# Tests for `LLVM2Lean.IR.Refine.Mem` and `Refine.State`

A source memory whose byte is poison and a target memory whose byte is defined are related at
the identity injection (`MemRel.writeBytes`); a load of the byte refines (`MemRel.load`): poison
in the source, `7` in the target. Allocation follows the target's address (`MemRel.alloc`,
`allocAns`).
-/

namespace LLVM2Lean.Tests.IR.Refine.Mem

open LLVM2Lean FVM LLVM2Lean.IR

/-- One alive block of 4 bytes at address 16. -/
def m0 : Mem :=
  { Mem.empty with
    blocks := #[BlockMeta.null, { size := 4, align := 4, addr := 16, kind := .global, live := .alive }] }

def ms : Mem := m0.writeBytes 1 0 [Byte.poison]
def mt : Mem := m0.writeBytes 1 0 [Byte.ofBits 7]

theorem rel : MemRel Inj.id ms mt :=
  (MemRel.refl_id m0).writeBytes rfl 0 (.cons (Byte.InjRefines.poison_left _) .nil)

#guard (ms.load (.int 8) (.val ⟨1, 0, []⟩) 1).toOption == some (.int 8 .poison)
#guard (mt.load (.int 8) (.val ⟨1, 0, []⟩) 1).toOption == some (.int 8 (.val 7))

/-- The load law at this instance. -/
example : ExRefines (Val.InjRefines Inj.id) (ms.load (.int 8) (.val ⟨1, 0, []⟩) 1)
    (mt.load (.int 8) (.val ⟨1, 0, []⟩) 1) :=
  rel.load rfl (.val rfl rfl rfl) 1

/-- A store of refined values keeps the relation. -/
example : ExRefines (MemRel Inj.id) (ms.store (.int 8) (.val ⟨1, 1, []⟩) (.int 8 .poison) 1)
    (mt.store (.int 8) (.val ⟨1, 1, []⟩) (.int 8 (.val 3)) 1) :=
  rel.store rfl (.val rfl rfl rfl) (.int (Or.inl rfl)) 1

/-- Only the newest block reaches above the mark of `m0` (`Mem.Marked`). -/
theorem marked_of_m0 {m : Mem} (hb : m.blocks = m0.blocks) : m.Marked :=
  fun b k h hlt => by
    have hb0 : b = 0 := by
      have : m.blocks.size = 2 := by rw [hb]; rfl
      omega
    subst hb0
    have : k = BlockMeta.null := by simpa [Mem.meta?, hb, m0] using h.symm
    subst this
    simp [BlockMeta.null]

/-- The source allocates where the target does (the layout-choice law). -/
example (c : Nat) :
    ExRefines (fun r r' => PtrInj Inj.id r.1 r'.1 ∧ MemRel Inj.id r.2 r'.2)
      (ms.alloc 8 8 .global .alive (MemRel.allocAns mt 8 8 .alive c))
      (mt.alloc 8 8 .global .alive c) :=
  rel.alloc rfl (marked_of_m0 rfl) (marked_of_m0 rfl) 8 8 .global .alive c

#guard (mt.alloc 8 8 .global .alive 0).toOption.map (·.1) == some ⟨2, 0, []⟩

/-- `free` of a non-heap block is UB on both sides. -/
example : ExRefines (MemRel Inj.id) (ms.free .malloc (.val ⟨1, 0, []⟩)) (mt.free .malloc (.val ⟨1, 0, []⟩)) :=
  rel.free .malloc (.val rfl rfl rfl)

/-- States equal up to the internal counter are related. -/
example (s : St) (n : Nat) : StRel Inj.id (SemM.atInt s n) s :=
  StRel.of_intEqv (SemM.intEqv_atInt_left s n)

end LLVM2Lean.Tests.IR.Refine.Mem
