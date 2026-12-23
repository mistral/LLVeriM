import Equiv.Whole.RelF6Live
import Equiv.Ops.MemF3Examples

/-!
# `RelF6Live`: instances and mutations (rule 6)

* The instance of `StackOwned` at the program's start is `RelF6.Examples.stackOwned_empty`.
* `not_stackOwned_orphan`: an alive stack block in no frame breaks `StackOwned` (`mem1 (blk .stack)`
  has no frame), so the premise is not vacuous.
* `not_livePtrB_dead`: the pointer of a *dead* stack block is not `LivePtrB` (nor `LivePtr4` with
  provenance). F6's `LocalsLiveF6` lets a local hold it (`dangle_stack.ll`), which is why
  `livePtrB_of_vlive` needs `F6.VLiveAid` and `livePtr4_access` needs `¬ F6.BadDangling`; the
  program where the latter fails is `F6Dangle.dangle_stack` (`F6Dangle.not_noDanglingObs_dangle_stack`).
* `livePtrB_alive`: the same pointer with the block alive and owned by a frame is `LivePtrB`
  (the instance of which `not_livePtrB_dead` is the mutation).
-/

namespace Equiv.Whole.RelF6LiveExamples

open Equiv.Whole.RelF6 (StackOwned)
open Equiv.Sim.InstrF4Mem (LivePtrB)
open Equiv.Ops.MemF3Examples (blk mem1 μAt)
open LLVM2Lean.IR (Mem BlockMeta)

set_option autoImplicit false

/-- **Mutation**: an alive stack block in no frame. -/
theorem not_stackOwned_orphan : ¬ StackOwned (mem1 (blk .stack)) := fun h => by
  obtain ⟨fr, hfr, -⟩ := h 1 _ rfl rfl rfl
  simp [mem1, Mem.empty] at hfr

/-- Block 1 as a dead stack block. -/
def deadBlk : BlockMeta := { blk .stack with live := .dead }

/-- **Mutation**: a dead stack block's pointer is not `LivePtrB`. -/
theorem not_livePtrB_dead : ¬ LivePtrB (μAt 4096) (mem1 deadBlk) (4096, some [1]) := by
  rintro (⟨a, aid, b, base, k, heq, hι, hk, -, hal, -⟩ | ⟨a, aid, b, base, k, fam, heq, hι, hk, hh, -⟩ |
      ⟨a, aid, b, base, k, heq, hι, hk, hg, hal, -⟩) <;>
  · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hb : (μAt 4096).ι.blockOf 1 = some (1, Z.ofInt 4096) := by decide +kernel
    rw [hb] at hι
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hι)
    have hk1 : (mem1 deadBlk).meta? 1 = some deadBlk := rfl
    rw [hk1] at hk; cases hk
    first | cases hal | cases hh | (rcases hg with hg | hg <;> cases hg)

/-- `mem1 (blk .stack)` with block 1 in a frame. -/
def memOwned : Mem := { mem1 (blk .stack) with frames := [{ blks := [1], usedAt := 0 }] }

/-- **Instance**: the alive, framed version is `LivePtrB`. -/
theorem livePtrB_alive : LivePtrB (μAt 4096) memOwned (4096, some [1]) :=
  .inl ⟨4096, 1, 1, Z.ofInt 4096, blk .stack, rfl, by decide +kernel, rfl, rfl, rfl, rfl,
    ⟨_, List.mem_singleton_self _, List.mem_singleton_self _⟩, fun _ => rfl⟩

end Equiv.Whole.RelF6LiveExamples
