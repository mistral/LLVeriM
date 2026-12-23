import Equiv.Whole.HeapF6Step
import Equiv.Whole.RelF6Examples

/-!
# Rule-6 examples for `HeapF6Step`

* `placeOk_initial`: at the program's start, a 24-byte `malloc` at address `16` satisfies
  `malloc_step6`'s `hplace` (`PlaceOk` at `F6.mallocAlignL`): not null, `16`-aligned, below `argvLow`,
  no live Vellvm byte.
* `not_placeOk_misaligned`: the same request at address `8` does not (LLVM2Lean's `malloc` aligns to
  `16`), so `malloc_step6` cannot place LLVM2Lean's block at a Vellvm address it would not take.
* `not_placeOk_one`: address `1` is excluded (`PlaceOk`'s `c ≠ 1`, `F6Oracle.not_ok_place_one`).
* `argvAid_one`: `hna` is not vacuous: allocation `1` is `argv`'s.
* `free_initial_ub`: `free_step6`'s Vellvm side needs a heap entry: at the program's start, `free`
  of a non-null address is UB, not a `.raise_ret`, so no `free_step6` instance exists there.
-/

namespace Equiv.Whole.HeapF6StepExamples

open Equiv.Whole.RelF6 (ArgvAid)
open Equiv.Bridge (VState)
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

theorem noLive_initial (c : Int) (n : Nat) :
    ∀ j : Nat, j < n → ¬ F6.VLiveAt (initial_state : VState) (Z.ofInt (c + j)) := by
  intro j _ h
  simp only [F6.VLiveAt, F6.vmem] at h
  rw [Equiv.Ops.initial_mem_find] at h
  cases h

/-- **Instance**: `malloc(24)` placed at `16` at the program's start. -/
theorem placeOk_initial : F6.PlaceOk (initial_state : VState) 24 F6.mallocAlignL 16 :=
  ⟨by decide, by decide +kernel, noLive_initial 16 24, by decide, by decide⟩

/-- **Mutation**: address `8` is not `16`-aligned. -/
theorem not_placeOk_misaligned : ¬ F6.PlaceOk (initial_state : VState) 24 F6.mallocAlignL 8 :=
  fun h => absurd h.2.1 (by decide +kernel)

/-- **Mutation**: address `1` is excluded. -/
theorem not_placeOk_one : ¬ F6.PlaceOk (initial_state : VState) 24 F6.mallocAlignL 1 :=
  fun h => h.2.2.2.2 rfl

/-- **`hna` is not vacuous**: allocation `1` is `argv`'s array. -/
theorem argvAid_one : ArgvAid (N.ofNat 1) := .inl rfl

/-- **Mutation for `free_step6`**: with no heap entry (the program's start), Vellvm's `free` of a
non-null address is UB. -/
theorem free_initial_ub (addr : Z) (pr) (h0 : addr.toInt ≠ 0) :
    ∃ e, Equiv.Ops.runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) (initial_state : VState) =
      .raise_ub e :=
  Equiv.Ops.runMemE_free_none _ addr pr h0 (Equiv.Ops.initial_heap_lookup addr)

end Equiv.Whole.HeapF6StepExamples
