import Equiv.Ops.VHeap
import Equiv.Ops.MemInvExamples

/-!
# `VHeapBytes` preservation on a real state

Non-vacuity of `vheap_step_intrinsic` (`Equiv/Ops/VHeap.lean`): on `gep2.ll`'s state before
`%1 = alloca i64` (`MemAllocaExamples.sPre`), the intrinsic event `malloc(16)` returns, its side
conditions come from `MemInvExamples.pre_memInv` (`MemInv.vheapSide`), and the lemma gives
`VHeapBytes` on the state after the call. The kernel confirms that this state has a heap root and
that its checker holds.

Mutations (refuting `VHeapBytes` itself, through `vHeapBytes?_complete`):
- **Without `ProvBound`** (the side condition `VHeapSide.prov`): the same state with Vellvm's
  provenance counter put back to 1, below the allocation ids 2 and 3 already in memory. It still
  satisfies `VHeapBytes` (its heap is empty), and `malloc(16)` still returns, but the fresh
  allocation id is 2, which already owns `main`'s slot. The new root does not cover those bytes,
  so `VHeapBytes` fails after the step.
- **A state violating `VHeapBytes`**: after the `malloc(16)`, the root's last pointer dropped. Its
  allocation's last byte is then not covered.
-/

namespace Equiv.Ops.VHeapExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples Equiv.Ops.MemAllocaExamples
open Equiv.Ops.MemInvExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_intrinsicM MemoryModelPrimitivesV
  state_memory_stack Memory_stack_memory Memory_stack_frame_stack Memory_stack_heap)
open Vellvm.Semantics.Interfaces.Memory (memM)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `runMem` (the examples' runner, `nextKey`) agrees with `runMemE` on successful runs. -/
theorem runMemE_of_runMem {X : Type} (c : memM X) (s : VState) {p : VState × X}
    (h : runMem c s = some p) : runMemE c s = .raise_ret p := by
  induction c generalizing s with
  | Mret x => cases h; rfl
  | Moom e => cases h
  | Mub e => cases h
  | Merr e => cases h
  | Mget g ih => exact ih s s h
  | Mput s' g ih => exact ih () s' h
  | Mchoose c g ih =>
    cases c with
    | Cnext_key _ _ =>
      simp only [runMem, nextKey_eq] at h
      exact ih _ s h
    | Cexposed_prov => exact ih _ s h
    | Cfresh_prov => exact ih _ _ h

private def i64d (n : Int) : Vellvm.Semantics.DynamicValues.dvalue :=
  .DVALUE_Base (.DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt n)))

/-- The intrinsic event of `call ptr @malloc(i64 16)`. -/
def mallocE := Vellvm.Semantics.LLVMEvents.Intrinsic (.DTYPE_Base .DTYPE_Pointer)
  (string% "malloc") [(.DTYPE_Base (.DTYPE_I 64), i64d 16)] none

/-- The state after the event (the state itself if it fails; each use checks it does not). -/
def stepS (s : VState) : VState := ((runMem (handle_intrinsicM mallocE) s).map Prod.fst).getD s

theorem malloc_ok : (runMem (handle_intrinsicM mallocE) sPre).isSome = true := by decide +kernel

/-- The step adds a heap root. -/
example : (Vellvm.Utils.IntMaps.IM.elements (heapV (stepS sPre))).length = 1 := by decide +kernel

/-- **Non-vacuity**: `vheap_step_intrinsic` applies on the real state, with `MemInv`'s side
conditions, and gives `VHeapBytes` after `malloc(16)`. -/
theorem malloc_step_vheap : VHeapBytes (stepS sPre) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 malloc_ok
  have h := vheap_step_intrinsic pre_memInv.vheapSide pre_memInv.vheap mallocE
    (runMemE_of_runMem _ _ hp)
  simpa only [stepS, hp, Option.map_some, Option.getD_some] using h

/-- The checker agrees. -/
example : vHeapBytes? (stepS sPre) = true := by decide +kernel

/-! ### Mutation 1: `malloc` without `ProvBound` -/

/-- `sPre` with the provenance counter at 1. -/
def sLow : VState :=
  { state_memory_stack := sPre.state_memory_stack, state_provenance := N.ofNat 1 }

/-- `ProvBound μPre sLow` fails: `μPre`'s ids 2 and 3 are above the counter. -/
example : preTab.all (fun x => decide (x.1.toNat ≤ sLow.state_provenance.toNat)) = false := by
  decide +kernel

/-- The state itself satisfies `VHeapBytes`, and the `malloc` returns ... -/
example : vHeapBytes? sLow = true := by decide +kernel
example : (runMem (handle_intrinsicM mallocE) sLow).isSome = true := by decide +kernel

/-- ... but `VHeapBytes` fails after it: the fresh id 2 also owns `main`'s slot. -/
example : vHeapBytes? (stepS sLow) = false := by decide +kernel

theorem not_vheap_stepLow : ¬ VHeapBytes (stepS sLow) := fun h =>
  absurd (vHeapBytes?_complete h) (by decide +kernel)

/-! ### Mutation 2: a state violating `VHeapBytes` -/

/-- After the `malloc(16)`, every heap root loses its last pointer. -/
def sCut : VState :=
  let s := stepS sPre
  let ms := state_memory_stack s
  { state_memory_stack :=
      { Memory_stack_memory := Memory_stack_memory ms
        Memory_stack_frame_stack := Memory_stack_frame_stack ms
        Memory_stack_heap := (Vellvm.Utils.IntMaps.IM.elements (heapV s)).foldl
          (fun h (r, ps) => Vellvm.Utils.IntMaps.add r ps.dropLast h) (Memory_stack_heap ms) }
    state_provenance := s.state_provenance }

/-- The checker rejects it: the allocation's last byte is not covered. -/
example : vHeapBytes? sCut = false := by decide +kernel

theorem not_vheap_cut : ¬ VHeapBytes sCut := fun h =>
  absurd (vHeapBytes?_complete h) (by decide +kernel)

end Equiv.Ops.VHeapExamples
