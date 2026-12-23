import Equiv.Whole.RelF3Excused
import Equiv.Sim.InstrF3ExcusedExamples

/-!
# Rule 6 for `RelF3Excused`'s new definitions

* (Without `NullMisaligned`, an empty-provenance misaligned access is no longer `VAlignFails`;
  its rule-6 pair is `InstrF3.ExcusedExamples.nullprov_not_vAlignFails`/`nullprov_misaligned`.)
* `StackAlignPos`: an instance on the memory that LLVM2Lean's own `Mem.alloca` returns (a 4-byte,
  `align 4` alloca in a pushed frame), for every map; a mutation, a stack block of alignment 0.
* `LogAlignPos`: an instance, a log with one `align 4` entry; a mutation, alignment 0.

All proofs are by `decide +kernel` or `simp` on the definitions; no compiled code is trusted.
-/

namespace Equiv.Whole.RelF3ExcusedExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Whole.RelF3Excused (StackAlignPos LogAlignPos)
open Equiv.Bridge (MemMap)
open LLVM2Lean.IR (BlockMeta Mem)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory

/-! ## `StackAlignPos` -/

/-- LLVM2Lean's memory after `alloca i32, align 4` in a pushed frame (`Mem.alloca`). -/
def mA : Mem :=
  match Mem.alloca (Mem.pushFrame Mem.empty) 4 4 false 0 with
  | .ok (_, m) => m
  | .error _ => Mem.empty

/-- The alloca succeeds and adds block 1, a stack block of alignment 4. -/
theorem mA_block : mA.blocks.size = 2 ∧ (mA.meta? 1).map (fun k => (k.kind, k.align)) =
    some (.stack, 4) := by decide +kernel

/-- Every stack block of `mA` has positive alignment. -/
theorem mA_stack_align : ∀ k ∈ mA.blocks.toList, k.kind = .stack → 0 < k.align := by
  decide +kernel

/-- Instance: `StackAlignPos μ mA` for every map `μ`. -/
theorem stackAlignPos_mA (μ : MemMap) : StackAlignPos μ mA := by
  intro aid b base k _ hk hs
  have hk' : mA.blocks[b]? = some k := hk
  exact mA_stack_align k (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hk')) hs

/-- A stack block of alignment 0. -/
def k0 : BlockMeta := { size := 4, align := 0, addr := 4096, kind := .stack, live := .alive }
def m0 : Mem := { Mem.empty with blocks := #[BlockMeta.null, k0] }
def μ0 : MemMap := MemMap.ofList [(1, 1, 4096)] [(1, 4)] []

/-- Mutation: a mapped stack block of alignment 0 breaks `StackAlignPos`. -/
theorem not_stackAlignPos_m0 : ¬ StackAlignPos μ0 m0 := by
  intro h
  exact absurd (h 1 1 4096 k0 (by decide) rfl rfl) (by decide)

/-! ## `LogAlignPos` -/

def log4 : N → Option Equiv.Whole.RunHypF3.LogE :=
  fun aid => if aid = 1 then some ⟨4096, 4, 4⟩ else none
def log0 : N → Option Equiv.Whole.RunHypF3.LogE :=
  fun aid => if aid = 1 then some ⟨4096, 4, 0⟩ else none

/-- Instance: one entry at `align 4`. -/
theorem logAlignPos_log4 : LogAlignPos log4 := by
  intro aid le h
  unfold log4 at h
  split at h
  · cases h; decide
  · cases h

/-- Mutation: an entry at alignment 0. -/
theorem not_logAlignPos_log0 : ¬ LogAlignPos log0 := by
  intro h; exact absurd (h 1 _ rfl) (by decide)

end Equiv.Whole.RelF3ExcusedExamples
