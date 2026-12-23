import Equiv.Ops.MemInv
import Equiv.Ops.HeapNotDeadInit
import Equiv.Ops.MemAllocaExamples
import Equiv.Ops.HeapNotDeadF4Examples

/-!
# `MemInv` on a real state

Non-vacuity of `MemInv` (`Equiv/Ops/MemInv.lean`): it holds on `gep2.ll`'s state just before
`%1 = alloca i64` (`MemAllocaExamples.sPre`, `mPre`). Each field comes from its own checker or
preservation lemma: `MemRel` from `memRel?_sound`, `VFrameBytes`/`VHeapBytes` from
`vFrameBytes?_sound`/`vHeapBytes?_sound`, `Mem.Wf` and `HeapNotDead` from LLVM2Lean's
construction. `MemInv.alloca` then applies with the hypotheses of `gep2_alloca`, and
`MemInv.push` on the same state. `GlobalsNotHeap` holds on `sPre` because its heap is empty, and
non-vacuously after a Vellvm `malloc` (`malloc_globs`); a heap root holding a global's pointer
fails its checker.

Mutation: deleting the first byte of a frame allocation breaks `VFrameBytes`, so the bundle's
`vframes` field is not implied by the others.
-/

namespace Equiv.Ops.MemInvExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples Equiv.Ops.MemAllocaExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM handle_malloc MemoryModelPrimitivesV
  state_memory_stack Memory_stack_memory Memory_stack_frame_stack Memory_stack_heap)
open Vellvm.Semantics.LLVMEvents (Alloca)
open LLVM2Lean.IR (Mem Ty)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem mPre_noHeap : NoHeap mPre := by
  unfold mPre gep2L ok
  split
  · rename_i m h
    simp only [bind, Except.bind, ite_true, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i r hg
      split at h
      · cases h
      · rename_i r2 hf
        split at h
        · cases h
        · rename_i m3 hi
          cases h
          exact fun b k fam hk => (((NoHeap.empty.allocGlobal hg).allocFunc hf).initGlobal hi) b k
            fam (by simpa [Mem.meta?, Mem.pushFrame] using hk)
  · exact NoHeap.empty

/-- Vellvm's heap map is empty before the first `malloc`: `build_global_environment` and the
call's push and allocas only touch the stack. -/
theorem sPre_heap_empty : ∀ r, Vellvm.Utils.IntMaps.lookup r (heapV sPre) = none := by
  have h : Vellvm.Utils.IntMaps.IM.elements (heapV sPre) = [] := by decide +kernel
  intro r
  cases hl : Vellvm.Utils.IntMaps.lookup r (heapV sPre) with
  | none => rfl
  | some ps => have := IM_mem_elements hl; rw [h] at this; cases this

/-- **Non-vacuity**: `MemInv` holds on `gep2.ll`'s state before `%1 = alloca i64`. -/
theorem pre_memInv : MemInv μPre sPre mPre :=
  ⟨pre_memRel.1, pre_prov, vFrameBytes?_sound (by decide +kernel),
   vHeapBytes?_sound (by decide +kernel), mPre_wf, HeapNotDead.of_noHeap mPre_noHeap,
   GlobalsNotHeap.of_heap_empty sPre_heap_empty,
   HeapNotDeadF4Examples.copyStack?_sound (by decide +kernel)⟩

/-- `MemInv.alloca` on the real state: `%1 = alloca i64`. -/
theorem gep2_alloca_inv :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μPre.Le μ' ∧ MemInv μ' s' m' ∧
        ValRel μ'.ι ptrT v (.ptr (.val q)))
      (runMemE (handle_memoryM (Alloca i64 (N.ofNat 1) none)) sPre)
      (Mem.alloca mPre ((N.ofNat 1).toNat * (Ty.int 64).allocSize) 8 false 0) :=
  MemInv.alloca μPre gep2Gs sPre mPre pre_memInv pre_memRel.2 i64 (.int 64)
    (tyRel?_sound (by decide +kernel)) (by decide) (by unfold StoreSizeAgree; decide +kernel)
    (N.ofNat 1) none 8 0 (by decide +kernel) (by decide +kernel)
    (fun h => absurd (congrArg Except.isOk h) (by decide +kernel))

/-- `MemInv.push` on the real state (a call's frame). -/
example : MemInv μPre sPre.push mPre.pushFrame := pre_memInv.push

/-! ### `GlobalsNotHeap`

On `sPre` the heap is empty, so the field holds vacuously (`sPre_heap_empty`). After a Vellvm
`malloc(16)` from `sPre` the heap has a root, and the checker shows that its pointers share no id
with the globals' frame. -/

/-- Vellvm's `malloc(16)` run from `sPre`. -/
def sMalloc : VState :=
  ((runMem (handle_malloc
    [.DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt 16))] 8) sPre).map Prod.fst).getD sPre

/-- The run succeeds and adds a heap root. -/
example : (Vellvm.Utils.IntMaps.IM.elements (heapV sMalloc)).length = 1 := by decide +kernel

/-- **Non-vacuity**: `GlobalsNotHeap` with a heap root. -/
theorem malloc_globs : GlobalsNotHeap sMalloc := globalsNotHeap?_sound (by decide +kernel)

/-- Mutation: a heap root at address 0 holding the globals' frame's first pointer (a global's
allocation registered as a heap block). The checker rejects it. -/
def sGlobHeap : VState :=
  let ms := state_memory_stack sPre
  let g := ((framesV (Memory_stack_frame_stack ms)).getLast?.getD []).headD (Z.ofInt 0, none)
  { state_memory_stack :=
      { Memory_stack_memory := Memory_stack_memory ms
        Memory_stack_frame_stack := Memory_stack_frame_stack ms
        Memory_stack_heap := Vellvm.Utils.IntMaps.add (Z.ofInt 0) [g] (Memory_stack_heap ms) }
    state_provenance := sPre.state_provenance }

example : globalsNotHeap? sGlobHeap = false := by decide +kernel

/-- Mutation: the first byte of a frame allocation (`main`'s slot, allocation 2, at address 8)
deleted. `VFrameBytes` fails, while the heap side is unaffected. -/
example : vFrameBytes? (VState.setMem sPre
    (Vellvm.Utils.IntMaps.delete (Z.ofInt 8) (memV sPre))) = false := by decide +kernel

end Equiv.Ops.MemInvExamples
