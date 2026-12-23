import Equiv.Whole.RelF6FrameCover
import Equiv.Ops.HeapInvExamples

/-!
# `VFrameCover`: instances and a mutation (rule 6)

On real Vellvm states (`HeapInvExamples`): `gep2.ll`'s state on entry to `main`'s body (a frame
holding the varargs struct and `%1`, made by `alloca`), then `malloc(16)`, then the frame's `pop`.
The kernel checks `VFrameCover` (through `vFrameCover?_sound`) after each step, the chain that
`VFrameCover.alloc`, `.allocHeap` and `.pop` prove in general.

Mutation: one more byte of a frame allocation, written at an address that no frame lists (the
shape a frame allocation would have if `Mempop` could leave it a byte), breaks the cover. This is
the state `TermStepF6.liveAgree_pop` must exclude, which is why `VFrameCover` is a `MemF6` field.
-/

namespace Equiv.Ops.RelF6FrameCoverExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples Equiv.Ops.HeapInvExamples
open Equiv.Whole.RelF6 (VFrameCover vFrameCover?_sound)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem gep2_vcover : VFrameCover (final gep2V) := vFrameCover?_sound (by decide +kernel)
theorem malloc_vcover : VFrameCover (final mallocV) := vFrameCover?_sound (by decide +kernel)
theorem pop_vcover : VFrameCover (final popV) := vFrameCover?_sound (by decide +kernel)

/-- The innermost frame of `gep2V`'s state, and its first pointer. -/
def frame0 : List VPtr := (framesV (Memory_stack_frame_stack (state_memory_stack (final gep2V)))).headD []
def ptr0 : VPtr := frame0.headD (Z.ofInt 0, none)

/-- `ptr0`'s allocation: a real frame allocation (the frame is not empty). -/
def frameAid : N := (VPtr.aid? ptr0).getD 0

theorem frame0_mem : frame0 ∈ framesV (Memory_stack_frame_stack (state_memory_stack (final gep2V))) := by
  decide +kernel
theorem ptr0_mem : ptr0 ∈ frame0 := by decide +kernel
theorem ptr0_aid : VPtr.aid? ptr0 = some frameAid := by decide +kernel

/-- **Mutation**: a byte of `frameAid` at address 1, which no frame lists. -/
def strayV : VState :=
  VState.setMem (final gep2V)
    (set_byte_raw_mem (memV (final gep2V)) (Z.ofInt 1)
      (Vellvm.Semantics.MemoryBytes.poison_memory_byte, some frameAid))

theorem not_vcover_stray : ¬ VFrameCover strayV := by
  intro h
  have := h frame0 frame0_mem ptr0 ptr0_mem frameAid ptr0_aid (Z.ofInt 1)
    Vellvm.Semantics.MemoryBytes.poison_memory_byte
    (by simp [strayV, VState.setMem, read_byte_raw_mem, set_byte_raw_mem, IM_find_add'])
  revert this
  decide +kernel

end Equiv.Ops.RelF6FrameCoverExamples
