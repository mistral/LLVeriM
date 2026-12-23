import Equiv.Ops.HeapInv
import Equiv.Ops.HeapNotDeadInit
import Equiv.Bridge.MemExamples

/-!
# `VHeapBytes` across a frame on real states (rule 6)

`gep2.ll`'s state on entry to `main`'s body (`MemExamples.gep2V`: a frame holding the varargs
struct and `%1`, made by `alloca`), then `malloc(16)` and the frame's `pop`. The kernel checks
`VHeapBytes` (through `vHeapBytes?_sound`) after each step: the chain `VHeapBytes.alloca`,
`malloc_vheap` and `VHeapBytes.pop` follows, with the heap block live across the pop.

Mutation: deleting the heap block's first byte while the heap holds it breaks the invariant.
-/

namespace Equiv.Ops.HeapInvExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM handle_malloc MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPop)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

private def i64v (n : Int) : Vellvm.Semantics.DynamicValues.dvalue_base :=
  .DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt n))

def mallocV : memM Vellvm.Semantics.Interfaces.Pointer.ptr := do
  let _ ← gep2V
  handle_malloc [i64v 16] 8

def popV : memM Vellvm.Semantics.Interfaces.Pointer.ptr := do
  let q ← mallocV
  handle_memoryM MemPop
  pure q

example : (runMem popV initial_state).isSome = true := by decide +kernel

theorem gep2_vheap : VHeapBytes (final gep2V) := vHeapBytes?_sound (by decide +kernel)
theorem malloc_vheap : VHeapBytes (final mallocV) := vHeapBytes?_sound (by decide +kernel)
theorem pop_vheap : VHeapBytes (final popV) := vHeapBytes?_sound (by decide +kernel)

/-- The heap is not empty after the pop: the `malloc` block outlives the frame. -/
example : (Vellvm.Utils.IntMaps.IM.elements (heapV (final popV))).isEmpty = false := by
  decide +kernel

/-- The heap block's address after the pop. -/
def heapAddr : Int := ((Vellvm.Utils.IntMaps.IM.elements (heapV (final popV))).headD (0, [])).1.toInt

example : heapAddr ≠ 0 := by decide +kernel

/-- Mutation: the heap block's first byte deleted while the heap holds it. -/
example : vHeapBytes? (VState.setMem (final popV)
    (Vellvm.Utils.IntMaps.delete (Z.ofInt heapAddr) (memV (final popV)))) = false := by
  decide +kernel

/-! ## LLVM2Lean: `HeapNotDead` from the initial memory -/

/-- The empty memory has no heap block, so `HeapNotDead` holds before any `malloc`. -/
example : HeapNotDead LLVM2Lean.IR.Mem.empty := HeapNotDead.of_noHeap NoHeap.empty

end Equiv.Ops.HeapInvExamples
