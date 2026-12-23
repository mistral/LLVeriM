import LLVM2Lean.IR.Spec.MemModel.Split
import LLVM2Lean.IR.Memory.Model.HeapThread

/-!
# The heap and the stack of the semantic state

The split of `IR/Memory/Split.lean` and the lenses of `IR/Spec/MemModel/Split.lean` on concrete
memories: a memory is its heap put back on its stack, a write through the heap lens keeps the
thread's frames, a write through the stack lens keeps the blocks, and the frame clauses of `Wf`
are what a stack adds to the heap invariant.
-/

namespace LLVM2Lean.Tests.IR.Logic.MemModel.Split

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.Memory

/-- A memory with one frame owning one `alloca`. -/
def m₁ : Mem :=
  match Mem.empty.pushFrame.alloca 4 4 false 0 with
  | .ok (_, m) => m
  | .error _ => Mem.empty

#guard m₁.frames.length == 1
#guard m₁.blocks.size == 2
#guard (m₁.heap.toMem m₁.stack).frames.length == 1
#guard m₁.stack.owned == [1]
-- The heap on the empty stack keeps the blocks and loses the frame.
#guard (m₁.heap.toMem {}).blocks.size == 2 && (m₁.heap.toMem {}).frames.isEmpty

/-- The semantic state holding `m₁`. -/
def s₁ : St := { mem := m₁ }

-- Writing the empty heap through the heap lens keeps the thread's frame.
#guard (heapL.set Mem.empty.heap s₁).mem.frames.length == 1
#guard (heapL.set Mem.empty.heap s₁).mem.blocks.size == 1
-- Writing the empty stack through the stack lens keeps the blocks.
#guard (stackL.set {} s₁).mem.blocks.size == 2
#guard (stackL.set {} s₁).mem.frames.isEmpty

example : LensDisjoint heapL stackL := heapL_stackL_disjoint

/-- Each lens sees through the other's writes. -/
example (h : Heap) (k : Stack) (s : St) :
    heapL.get (stackL.set k (heapL.set h s)) = h ∧ stackL.get (heapL.set h (stackL.set k s)) = k :=
  ⟨rfl, rfl⟩

/-- `m₁` is well formed: an `alloca` in a frame pushed on the empty memory (`Mem.Wf.alloca`). -/
theorem m₁_wf : m₁.Wf := by
  unfold m₁
  cases h : Mem.empty.pushFrame.alloca 4 4 false 0 with
  | error _ => exact Mem.Wf.empty
  | ok r =>
    obtain ⟨p, m⟩ := r
    exact Mem.Wf.empty.pushFrame.alloca h

/-- `m₁`'s heap satisfies the heap invariant, its stack the joint invariant (`wf_iff_split`), and
on the empty stack the heap invariant is the whole invariant. -/
example : m₁.heap.Wf ∧ HJ m₁.heap m₁.stack ∧ (m₁.heap.toMem {}).Wf :=
  ⟨Mem.hwf_iff_heap.mp m₁_wf.toHWf, (wf_iff_split.mp m₁_wf).2,
    Mem.wf_iff.mpr ⟨hwf_toMem_iff.mpr (Mem.hwf_iff_heap.mp m₁_wf.toHWf), Mem.FWf.nil rfl⟩⟩

end LLVM2Lean.Tests.IR.Logic.MemModel.Split
