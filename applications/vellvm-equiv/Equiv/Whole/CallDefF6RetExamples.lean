import Equiv.Whole.CallDefF6Ret
import Equiv.Whole.CallArgsF6Examples

/-!
# Rule 6 for `CallDefF6Ret` (CallDef6 part (c)'s returned-value premises)

The state is `CallArgsF6Examples`' one dead stack block (`memD`, block `1` at address 4096, the
`alloca` that `dangle_stack.ll`'s `@f` leaves behind), with `μAt 4096` mapping allocation `1` to it.
The returned value is that dangling pointer, `(4096, some [1])` on Vellvm's side and
`.ptr (.val ⟨1, 0, []⟩)` on LLVM2Lean's.

* **Instance** `liveValF6_dangling`: the dangling stack pointer satisfies `LiveValF6` at every
  Vellvm position whose log has allocation `1` at base 4096. This is the result of
  `dangle_stack.ll`'s `%p = call ptr @f()`, so (c)'s premise admits it.
* **Mutation** `not_liveValF6_unlogged_heap`: with a heap block and no log entry, `LiveValF6`
  fails, so it is not vacuous.
* **Mutation** `not_liveValF6_unlogged_stack`: the dead stack block with no log entry fails as
  well: the stack disjunct needs the log.
* `RetValOk6`: holds for LLVM2Lean's block pointer (`retValOk6_val`) and fails for a `noprov`
  pointer (`not_retValOk6_noprov`).
* `StackVisKept6`: holds from `memD` to itself (`stackVisKept6_refl`) and fails when the callee
  leaves block `1` hidden (`not_stackVisKept6_hidden`).
-/

namespace Equiv.Whole.CallDefF6RetExamples

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 (VPos LogE)
open Equiv.Whole.GlueF6Step (LiveValF6 RetValOk6)
open Equiv.Whole.RelF6 (StackVisKept6)
open Equiv.Whole.CallArgsF6Examples (kDead memD pV blockOf_1 dvAids_pV)
open Equiv.Ops.MemF3Examples (blk mem1 μAt)
open LLVM2Lean.IR (Mem BlockMeta Ptr)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Instance**: the dangling stack pointer returned by `dangle_stack.ll`'s `@f` satisfies
`LiveValF6`. -/
theorem liveValF6_dangling (q : mcfg dtyp) (x : VPos) (sz al : N)
    (hx : x.log 1 = some ⟨Z.ofInt 4096, sz, al⟩) :
    LiveValF6 q (μAt 4096) x memD (DVALUE_Pointer pV) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [RelF3.dvPtrs, List.mem_singleton] at hp; subst hp
    exact .inl ⟨1, rfl⟩
  · intro aid hai
    rw [dvAids_pV, List.mem_singleton] at hai; subst hai
    exact .inr (.inr ⟨_, 1, kDead, hx, blockOf_1, rfl, rfl, rfl, rfl, fun o => rfl⟩)
  · intro aid hai ⟨b, r, k, hb, hk, hkd⟩
    rw [dvAids_pV, List.mem_singleton] at hai; subst hai
    rw [blockOf_1] at hb; cases hb
    simp only [memD, mem1, Mem.meta?] at hk
    cases hk; rcases hkd with h | h <;> cases h
  · intro aid hai
    rw [dvAids_pV, List.mem_singleton] at hai; subst hai
    simp [GlueF4.logG, hx]

/-- **Mutation**: a heap block with no log entry: no disjunct of `LiveValF6`'s clause 2 holds. -/
theorem not_liveValF6_unlogged_heap (q : mcfg dtyp) (x : VPos) (hx : x.log 1 = none) :
    ¬ LiveValF6 q (μAt 4096) x (mem1 (blk (.heap .malloc))) (DVALUE_Pointer pV) := by
  intro h
  rcases h.2.1 1 (by rw [dvAids_pV]; exact List.mem_singleton_self _) with
    ⟨b, r, k, hb, hk, hkd⟩ | ⟨b, r, k, fam, hb, hk, -, -, hl⟩ | ⟨le, b, k, hl, -⟩
  · rw [blockOf_1] at hb; cases hb
    simp only [mem1, Mem.meta?] at hk; cases hk; rcases hkd with h | h <;> cases h
  · rw [hx] at hl; cases hl
  · rw [hx] at hl; cases hl

/-- **Mutation**: the dead stack block with no log entry: the stack disjunct needs `x.log 1`. -/
theorem not_liveValF6_unlogged_stack (q : mcfg dtyp) (x : VPos) (hx : x.log 1 = none) :
    ¬ LiveValF6 q (μAt 4096) x memD (DVALUE_Pointer pV) := by
  intro h
  rcases h.2.1 1 (by rw [dvAids_pV]; exact List.mem_singleton_self _) with
    ⟨b, r, k, hb, hk, hkd⟩ | ⟨b, r, k, fam, hb, hk, hkd, -, -⟩ | ⟨le, b, k, hl, -⟩
  · rw [blockOf_1] at hb; cases hb
    simp only [memD, mem1, Mem.meta?] at hk; cases hk; rcases hkd with h | h <;> cases h
  · rw [blockOf_1] at hb; cases hb
    simp only [memD, mem1, Mem.meta?] at hk; cases hk; cases hkd
  · rw [hx] at hl; cases hl

/-- `RetValOk6` holds for LLVM2Lean's block pointer. -/
theorem retValOk6_val : RetValOk6 (.ptr (.val ⟨1, 0, []⟩)) := rfl

/-- **Mutation**: `RetValOk6` rejects a `noprov` pointer. -/
theorem not_retValOk6_noprov : ¬ RetValOk6 (.ptr (.noprov 4096)) := by
  simp [RetValOk6, RelF3.valNoprov]

/-- `StackVisKept6` holds when the callee leaves the memory's records as they were. -/
theorem stackVisKept6_refl : StackVisKept6 memD memD :=
  fun _ k hk _ hh => ⟨k, hk, hh⟩

/-- **Mutation**: a callee return that leaves block `1` hidden breaks `StackVisKept6`. -/
theorem not_stackVisKept6_hidden : ¬ StackVisKept6 memD (mem1 { kDead with hidden := true }) := by
  intro h
  obtain ⟨k', hk', hh⟩ := h 1 kDead rfl rfl rfl
  simp only [mem1, Mem.meta?] at hk'; cases hk'; cases hh

end Equiv.Whole.CallDefF6RetExamples
