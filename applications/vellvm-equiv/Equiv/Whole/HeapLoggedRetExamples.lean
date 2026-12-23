import Equiv.Whole.GlueF4

/-!
# Rule 6 for `GlueF4.HeapLogged` as `StepF3G`'s `logK`

`HeapLogged` is the F4 instance of `StepF3G`'s `logK`: the callee's `ret` (alternative 1) gives it at
the returning position, and the caller's resume (alternative 4) receives it. On one `malloc`'d block
(block 1, `heap .malloc`, 4 bytes, alignment 16, mapped from aid 0):

* instance `heapLogged_logged`: a returning position whose log has aid 0's `malloc` entry
  (`logAfterLib` adds it, `LogExt` keeps it) satisfies `HeapLogged`;
* mutation `not_heapLogged_unlogged`: a callee returning with that heap block mapped but its aid not
  in the log (a callee whose `malloc` the run machine did not log) breaks `HeapLogged`, so the
  resume's `logK` premise is not vacuous;
* mutation `not_heapLogged_hidden`: the same block hidden breaks it too.

F3/F3fr take `logK`'s default `fun _ _ _ => True`, so their statements are unchanged (`GlueF3`'s
own uses are at the default; `equiv_F3`'s and `equiv_F3fr`'s statements do not mention `StepF3G`).
-/

namespace Equiv.Whole.HeapLoggedRetExamples

open LLVM2Lean.IR
open Equiv.Bridge (MemMap PtrMap)
open Equiv.Whole.RunHypF3 (VPos LogE)

/-- The `malloc`'d block: 4 bytes, alignment 16, at address 16. -/
def hk : BlockMeta := { size := 4, align := 16, addr := 16, kind := .heap .malloc, live := .alive }

/-- LLVM2Lean's memory after the callee's `ret`: the null block and the `malloc`'d block 1. -/
def memH : Mem := { Mem.empty with blocks := #[BlockMeta.null, hk] }

/-- The same memory with block 1 hidden. -/
def memHid : Mem := { Mem.empty with blocks := #[BlockMeta.null, { hk with hidden := true }] }

/-- The map: aid 0 is block 1 at base 16, of Vellvm size 4. -/
def μH : MemMap where
  ι := ⟨fun a => if a = 0 then some (1, 16) else none⟩
  size := fun _ => 4
  pad := fun _ _ => false
  vo := fun _ => false

theorem meta_one : memH.meta? 1 = some hk := rfl

/-- **Instance**: a returning position whose log has aid 0's `malloc` entry. -/
theorem heapLogged_logged (y : VPos) (le : LogE) (hy : y.log 0 = some le) :
    Equiv.Whole.GlueF4.HeapLogged μH y memH := by
  intro aid b base k fam hb hk' hkind
  by_cases ha : aid = 0
  · subst ha
    simp only [μH] at hb; cases hb
    rw [meta_one] at hk'; cases hk'
    exact ⟨by simp [hy], rfl, by decide, by decide⟩
  · simp [μH, ha] at hb

/-- **Mutation**: the heap block mapped from aid 0 with aid 0 not in the log. -/
theorem not_heapLogged_unlogged (y : VPos) (hy : y.log 0 = none) :
    ¬ Equiv.Whole.GlueF4.HeapLogged μH y memH := by
  intro h
  have := (h 0 1 16 hk .malloc (by simp [μH]) meta_one rfl).1
  rw [hy] at this; cases this

/-- **Mutation**: the heap block hidden, though logged. -/
theorem not_heapLogged_hidden (y : VPos) :
    ¬ Equiv.Whole.GlueF4.HeapLogged μH y memHid := by
  intro h
  have := (h 0 1 16 { hk with hidden := true } .malloc (by simp [μH]) rfl rfl).2.1
  cases this

end Equiv.Whole.HeapLoggedRetExamples
