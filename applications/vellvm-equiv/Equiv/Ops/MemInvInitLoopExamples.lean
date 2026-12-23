import Equiv.Ops.MemInvInitLoop
import Equiv.Ops.MemInvInitExamples

/-!
# The two global-allocation loops on gep2.ll (rule 6)

`memInv_loops` applied to gep2.ll's two global allocations, from the empty states:
* Vellvm (`build_global_environment`'s order): `alloca ptr` for `@main`'s slot (id 1, address 8),
  then `alloca [5 x i64]` for `@tmp` (id 2, address 16), both as real runs (`AllocaAux.alloca_run`);
* LLVM2Lean (`initModule`'s order): `allocGlobal 40 16` for `@tmp` (block 1), then `allocFunc 0`
  for `@main` (block 2), decided by the kernel.
The lists are a swap of each other, and `MemInv` holds at the end under the map
`{2 ↦ 1, 1 ↦ 2}`, which `memRel?` also checks on the states.
* Mutations: LLVM2Lean's loop stopped after `@tmp`, and a 32-byte block for `@tmp` (outside
  `GAllocs`' size condition); `memRel?` is false on the states in both.
* `xs.Perm ys` pairs allocations by `(aid, addr, n)` only; which global each pair is (Vellvm's
  `genv @x` against LLVM2Lean's global pointer) comes from the module's lists.
* Not here: `@tmp`'s initialiser store (`MemInvInitExamples.tmp_init` shows that step) and
  `@main`'s frame push, which lead to `MemAllocaExamples.sPre`/`mPre`.
-/

namespace Equiv.Ops.MemInvInitLoopExamples

open Equiv.Bridge Equiv.Ops Equiv.Ops.MemAllocaExamples Equiv.Ops.MemInvInitExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Vellvm.Semantics.LLVMEvents (Alloca)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

def arr5 : Vellvm.Syntax.DynamicTypes.dtyp := .DTYPE_Array false (N.ofNat 5) MemAllocaExamples.i64

/-! ### Vellvm's loop: `@main`'s slot, then `@tmp` (`build_global_environment`'s order) -/

/-- The state after Vellvm's `alloca ptr` for `@main` (`AllocaAux.alloca_run`). -/
def sV1 : VState := VState.allocStack
  { state_memory_stack := initial_state.state_memory_stack,
    state_provenance := Vellvm.Semantics.Interfaces.Provenance.next_provenance initial_state.state_provenance }
  (Vellvm.Semantics.Interfaces.Provenance.next_provenance initial_state.state_provenance)
  (MemExamples.nextKey initial_state.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment)
  (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN (N.ofNat 1)
    (Vellvm.Semantics.Implementations.Memory.generate_poison_bytes ptrT)))

/-- The state after Vellvm's `alloca [5 x i64]` for `@tmp`. -/
def sV2 : VState := VState.allocStack
  { state_memory_stack := sV1.state_memory_stack,
    state_provenance := Vellvm.Semantics.Interfaces.Provenance.next_provenance sV1.state_provenance }
  (Vellvm.Semantics.Interfaces.Provenance.next_provenance sV1.state_provenance)
  (MemExamples.nextKey sV1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment arr5).preferred_alignment)
  (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN (N.ofNat 1)
    (Vellvm.Semantics.Implementations.Memory.generate_poison_bytes arr5)))

/-- Vellvm's allocations: id 1 at address 8 (8 bytes), id 2 at 16 (40 bytes). -/
theorem ys_eq : [allocE initial_state ptrT (N.ofNat 1) none, allocE sV1 arr5 (N.ofNat 1) none] =
    [(N.ofNat 1, Z.ofInt 8, 8), (N.ofNat 2, Z.ofInt 16, 40)] := by
  simp only [allocE, ← MemExamples.nextKey_eq]; decide +kernel

theorem vloop : VAllocs initial_state
    [allocE initial_state ptrT (N.ofNat 1) none, allocE sV1 arr5 (N.ofNat 1) none] sV2 :=
  .cons ptrT (N.ofNat 1) none rfl
    (by have h := AllocaAux.alloca_run ptrT (N.ofNat 1) none initial_state rfl
        simp only [← MemExamples.nextKey_eq] at h; exact h)
    (.cons arr5 (N.ofNat 1) none rfl
      (by have h := AllocaAux.alloca_run arr5 (N.ofNat 1) none sV1 rfl
          simp only [← MemExamples.nextKey_eq] at h; exact h) (.nil _))

/-! ### LLVM2Lean's loop: `@tmp` (block 1), then `@main`'s code block (block 2) -/

def mL1 : LLVM2Lean.IR.Ptr × Mem := (Mem.empty.allocGlobal 40 16 false 0).toOption.get!
def mL2 : LLVM2Lean.IR.Ptr × Mem := (mL1.2.allocFunc 0).toOption.get!

theorem lloop : GAllocs Mem.empty [(N.ofNat 2, Z.ofInt 16, 40), (N.ofNat 1, Z.ofInt 8, 8)]
    [mL1.1.blk, mL2.1.blk] mL2.2 :=
  .cons _ (size := 40) (al := 16) (c := 0) (u := false) (l := false) (sp := 0) (r := .all)
    (m1 := mL1.2) (by decide +kernel) (Or.inl rfl) (Or.inl (by decide +kernel))
    (.cons _ (size := 0) (al := 1) (c := 0) (u := false) (l := false) (sp := 0) (r := .all)
      (by decide +kernel) (Or.inr (Or.inr rfl)) (Or.inr rfl) (.nil _))

example : mL1.1.blk = 1 ∧ mL2.1.blk = 2 := by decide +kernel

/-- The map: `@tmp`'s id 2 to block 1 at 16, `@main`'s id 1 to block 2 at 8. -/
def μG : MemMap := (MemMap.empty gep2Pad).extendAll
  [(N.ofNat 2, Z.ofInt 16, 40), (N.ofNat 1, Z.ofInt 8, 8)] [mL1.1.blk, mL2.1.blk]

/-- **`memInv_loops` on gep2's two allocations**, in the two semantics' different orders, from
the empty states (rule 6). -/
theorem gep2_loops : (MemMap.empty gep2Pad).Le μG ∧ MemInv μG sV2 mL2.2 := by
  have hV := vloop; rw [ys_eq] at hV
  exact memInv_loops (memInv_empty gep2Pad) rfl hV lloop (List.Perm.swap _ _ [])

/-- The relation is the one `memRel?` checks on these states: Vellvm's ids 1 and 2 to LLVM2Lean's
blocks 2 and 1. -/
example : memRel? [(N.ofNat 2, 1, Z.ofInt 16), (N.ofNat 1, 2, Z.ofInt 8)]
    [(N.ofNat 2, 40), (N.ofNat 1, 8)] [] [] sV2 mL2.2 = true := by decide +kernel

/-- Mutation: LLVM2Lean's loop stops after `@tmp` (one block for Vellvm's two allocations).
`@main`'s slot has no LLVM2Lean block, and `memRel?` is false, with or without id 1 mapped. -/
example : memRel? [(N.ofNat 2, 1, Z.ofInt 16)] [(N.ofNat 2, 40)] [] [] sV2 mL1.2 = false := by
  decide +kernel

/-- Mutation: LLVM2Lean's loop with a 32-byte block for `@tmp`
(`allocGlobal 32 16`), against Vellvm's 40-byte `alloca [5 x i64]`. `GAllocs`' size condition
fails (`40 ≤ 32`), and on the states `memRel?` is false under the same pairing:
Vellvm's bytes 32..39 of `@tmp` have no LLVM2Lean byte. -/
def mS1 : LLVM2Lean.IR.Ptr × Mem := (Mem.empty.allocGlobal 32 16 false 0).toOption.get!
def mS2 : LLVM2Lean.IR.Ptr × Mem := (mS1.2.allocFunc 0).toOption.get!

example : memRel? [(N.ofNat 2, 1, Z.ofInt 16), (N.ofNat 1, 2, Z.ofInt 8)]
    [(N.ofNat 2, 40), (N.ofNat 1, 8)] [] [] sV2 mS2.2 = false := by decide +kernel

example : ¬ ((N.ofNat 2, Z.ofInt 16, 40).2.2 ≤ 32 ∨
    (LLVM2Lean.IR.Kind.global : LLVM2Lean.IR.Kind) = .func) := by decide +kernel

end Equiv.Ops.MemInvInitLoopExamples
