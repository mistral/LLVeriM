import Equiv.Ops.MemFrames
import Equiv.Bridge.MemExamples

/-!
# `VFrameBytes` on real states

`gep2.ll`'s state on entry to `main`'s body (`MemExamples.gep2V`: a frame holding the varargs
struct and `%1`), followed by `store i64 7, ptr %1`, `malloc(16)` and its `free`. The kernel checks
`VFrameBytes` (through `vFrameBytes?_sound`) after each step, and the call's `pop`. That is the
chain `VFrameBytes.setMem_setRange`, `.allocHeap`, `.freeHeap` and `.pop` follow.

Mutation: deleting the byte at `%1`'s address while its frame holds it (a `free` of a stack
allocation, which `VFrameBytes.freeHeap`'s `haid` excludes) breaks the invariant.
-/

namespace Equiv.Ops.FramesExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM handle_malloc handle_free MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPop Store)
open Vellvm.Semantics.DynamicValues (dvalue)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

private def i64v (n : Int) : Vellvm.Semantics.DynamicValues.dvalue_base :=
  .DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt n))

def storeV : memM dvalue := do
  let p ← gep2V
  handle_memoryM (Store (.DTYPE_Base (.DTYPE_I 64)) p (.DVALUE_Base (i64v 7)))
  pure p

def mallocV : memM Vellvm.Semantics.Interfaces.Pointer.ptr := do
  let _ ← storeV
  handle_malloc [i64v 16] 8

def freeV : memM Unit := do
  let q ← mallocV
  handle_free [.DVALUE_Pointer q]

def popV : memM Unit := do
  freeV
  handle_memoryM MemPop

example : (runMem popV initial_state).isSome = true := by decide +kernel

theorem gep2_frames : VFrameBytes (final gep2V) := vFrameBytes?_sound (by decide +kernel)
theorem store_frames : VFrameBytes (final storeV) := vFrameBytes?_sound (by decide +kernel)
theorem malloc_frames : VFrameBytes (final mallocV) := vFrameBytes?_sound (by decide +kernel)
theorem free_frames : VFrameBytes (final freeV) := vFrameBytes?_sound (by decide +kernel)
theorem pop_frames : VFrameBytes (final popV) := vFrameBytes?_sound (by decide +kernel)

/-- The frame is not empty: `%1` (allocation 5, address 56) is in it. -/
example : (framesV (Vellvm.Semantics.Implementations.Memory.Memory_stack_frame_stack
    (Vellvm.Semantics.Implementations.Memory.state_memory_stack (final freeV)))).any
    (·.any fun p => VPtr.aid? p == some (N.ofNat 5)) = true := by decide +kernel

/-- Mutation: `%1`'s byte deleted while the frame holds it. -/
example : vFrameBytes? (VState.setMem (final freeV)
    (Vellvm.Utils.IntMaps.delete (Z.ofInt 56) (memV (final freeV)))) = false := by decide +kernel

end Equiv.Ops.FramesExamples
