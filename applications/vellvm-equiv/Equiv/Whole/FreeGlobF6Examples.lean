import Equiv.Whole.FreeGlobF6
import Equiv.Ops.GlobalsLive4EntryExamples
import Equiv.Sim.FreeRootExamples

/-!
# Rule-6 pair for `FreeGlobF6`

* **Instance** `noLiveHeapStart_argc`: `argc_f4.ll` (`@g = global i32 7`), on the real zero-oracle
  `mainSetupL` run (`GlobalsLive4EntryExamples.globalsLive4_A_o0`). The run gives `MemInv` and
  `GlobalsLive4`. `@g`'s `GlobalPtr` supplies `not_liveHeapStart_global`'s `hι`, `hk` and `hkind`.
  So `@g`'s allocation has no live heap start at any address, which is what makes `free(@g)`
  `BadFree` (`badFree_global`).
* **Mutation** `liveHeapStart_malloc16`: after `malloc(16)` (`HeapExamples.malloc16V`/`malloc16L`,
  `free16μ = {1 ↦ (1, 8)}`), allocation 1 is `LiveHeapStart` at address 8 and its block is
  `.heap .malloc`. With a heap block in place of a global one, the conclusion fails, so the
  `.global`/`.const` kind premise `hkind` is needed.

There is no Lean instance of `badFree_glob`/`bad6_freeGlob` here. A
`free_global` probe (`@g = global i32`, `call void @free(ptr @g)`), which is not in the tree, runs
as UB on both sides.
`FreeSiteF6.freeGlob_sim6` takes `¬ Bad6` together with the run context. It is the refutation arm
of the `free` site, so by design no reachable state meets all its premises. Its content is
`bad6_freeGlob`, whose key step `not_liveHeapStart_global` these examples instantiate.
-/

namespace Equiv.Whole.FreeGlobF6Examples

open Equiv.Bridge Equiv.Ops
open Equiv.Ops.GlobalsLive4EntryExamples (globalsLive4_A_o0)
open Equiv.Ops.MemInvInitF4Examples2 (qA mA)
open Equiv.Ops.HeapExamples (malloc16V malloc16L free16μ)
open Equiv.Bridge.MemExamples (final)
open Equiv.Sim.LocalsLive4 (GlobalsLive4)
open LLVM2Lean.IR
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Instance**: on `argc_f4.ll`'s real entry run, `@g`'s allocation (block `b`, a `.global` or
`.const` block that `μ0` maps) has no live heap start at any address. -/
theorem noLiveHeapStart_argc : ∃ (μ0 : MemMap) (σ : VState) (m : LLVM2Lean.IR.Mem) (aid : N)
    (b : BlockId) (base : Z) (k : BlockMeta), MemInv μ0 σ m ∧
    μ0.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
    (k.kind = .global ∨ k.kind = .const) ∧
    ∀ addr, ¬ GlueF4.LiveHeapStart σ addr aid := by
  obtain ⟨s0, pl, sL, μ0, -, -, hM, -, hGL⟩ := globalsLive4_A_o0
  have hg : mA.globals[0]? = some mA.globals[0]! := by
    have h : 0 < mA.globals.size := by decide +kernel
    simp [h]
  obtain ⟨pv, -, -, -, -, hGP⟩ := hGL 0 _ hg
  obtain ⟨addr, aid, b, base, k, -, hι, hk, hkind, -⟩ := hGP
  exact ⟨μ0, _, _, aid, b, base, k, hM, hι, hk, hkind,
    FreeGlobF6.not_liveHeapStart_global hM hι hk hkind⟩

/-- **Mutation**: after `malloc(16)`, allocation 1 is a live heap start at address 8, on a block of
kind `.heap .malloc`, not `.global`/`.const`. -/
theorem liveHeapStart_malloc16 :
    GlueF4.LiveHeapStart (final malloc16V) (Z.ofInt 8) (N.ofNat 1) ∧
    free16μ.ι.blockOf (N.ofNat 1) = some (1, Z.ofInt 8) ∧
    ∃ k, Equiv.Ops.HeapCallExecExamples.s1.mem.meta? 1 = some k ∧ k.kind = .heap .malloc := by
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel,
    Equiv.Sim.FreeRootExamples.meta1_s1.elim fun k h => ⟨k, h.1, h.2.1⟩⟩
  have h : (Vellvm.Semantics.Implementations.Memory.read_byte_raw_mem
      (Vellvm.Semantics.Implementations.Memory.Memory_stack_memory
        (Vellvm.Semantics.Implementations.Memory.state_memory_stack (final malloc16V)))
      (Z.ofInt 8)).map (fun r => r.2 == some (N.ofNat 1)) = some true := by decide +kernel
  revert h
  cases Vellvm.Semantics.Implementations.Memory.read_byte_raw_mem
      (Vellvm.Semantics.Implementations.Memory.Memory_stack_memory
        (Vellvm.Semantics.Implementations.Memory.state_memory_stack (final malloc16V)))
      (Z.ofInt 8) with
  | none => simp
  | some r =>
    obtain ⟨mb, o⟩ := r
    simp only [Option.map_some, Option.some.injEq, beq_iff_eq]
    rintro rfl
    exact ⟨mb, rfl⟩

/-- **The kind premise is needed**: a heap allocation's block (`free16μ`'s allocation 1) has a
live heap start, so `not_liveHeapStart_global`'s conclusion fails without `hkind`. -/
theorem not_noLiveHeapStart_malloc16 :
    ¬ ∀ addr, ¬ GlueF4.LiveHeapStart (final malloc16V) addr (N.ofNat 1) :=
  fun h => h _ liveHeapStart_malloc16.1

end Equiv.Whole.FreeGlobF6Examples
