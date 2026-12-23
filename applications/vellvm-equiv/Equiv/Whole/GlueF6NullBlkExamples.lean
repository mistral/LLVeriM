import Equiv.Whole.GlueF6NullBlk

/-!
# Rule-6 instances and mutations of `GlueF6NullBlk`

* Instances: `Mem.empty` has the null block and every label block is code (`nullBlk_empty`,
  `labelFunc_empty`); a memory with a label code block (`initModule`'s `allocFunc c false true`
  shape, `memLab`) is `LabelFunc`, and a map onto its null-free non-code block (`μG`, a global block)
  is `NoLabelMapped`, so `GlueInvF6 μG memLab`.
* Mutations:
  - block 0 labelled (`memNullLab`): not `NullBlk`;
  - block 0 at a nonzero address (`memNullAddr`): not `NullBlk`;
  - no blocks (`memNone`): not `NullBlk`;
  - a map onto the label block (`μL`): not `NoLabelMapped`, which is why the entry lemmas take
    `hmap` (mapped blocks have `k.kind ≠ .func`);
  - a labelled global block (`memGlobLab`): not `LabelFunc`.
-/

namespace Equiv.Whole.GlueF6NullBlkExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Bridge (MemMap)
open Equiv.Whole.GlueF6NullBlk

/-- A code block for a label address, as `initModule` allocates (`allocFunc c false true`). -/
def labBlk : BlockMeta := { size := 0, align := 1, addr := 16, kind := .func, label := true, live := .alive }

/-- A global's block. -/
def globBlk : BlockMeta := { size := 8, align := 8, addr := 32, kind := .global, live := .alive }

/-- Null, a global block (1) and a label block (2). -/
def memLab : Mem := { Mem.empty with blocks := #[BlockMeta.null, globBlk, labBlk] }

/-- A map of allocation 1 to block `b`. -/
def μAt (b : BlockId) : MemMap :=
  { ι := ⟨fun aid => if aid = N.ofNat 1 then some (b, 32) else none⟩, size := fun _ => 8,
    pad := fun _ _ => false, vo := fun _ => false }

def μG : MemMap := μAt 1
def μL : MemMap := μAt 2

theorem nullBlk_memLab : NullBlk memLab := ⟨BlockMeta.null, rfl, rfl, rfl, rfl⟩

theorem labelFunc_memLab : LabelFunc memLab := by
  intro b k hk hl
  match b, hk with
  | 0, hk => cases hk; cases hl
  | 1, hk => cases hk; cases hl
  | 2, hk => cases hk; rfl
  | b + 3, hk => simp [memLab, Mem.meta?, Mem.empty] at hk

/-- **Instance**: the map onto the global block. -/
theorem glueInv_μG : GlueInvF6 μG memLab := by
  refine ⟨nullBlk_memLab, noLabelMapped_of_labelFunc labelFunc_memLab ?_⟩
  intro aid b base hb
  simp only [μG, μAt] at hb
  split at hb
  · cases hb; exact ⟨globBlk, rfl, by simp [globBlk]⟩
  · cases hb

/-- **Mutation**: a map onto the label block is not `NoLabelMapped`. -/
theorem not_noLabelMapped_μL : ¬ NoLabelMapped μL memLab := by
  intro h
  have := h (N.ofNat 1) 2 32 (by simp [μL, μAt])
  simp [Mem.labelAt, memLab, Mem.meta?, labBlk] at this

/-- **Mutation**: a labelled null block. -/
def memNullLab : Mem := { Mem.empty with blocks := #[{ BlockMeta.null with label := true }] }

theorem not_nullBlk_memNullLab : ¬ NullBlk memNullLab := by
  rintro ⟨k, hk, -, -, hl⟩
  simp [memNullLab, Mem.meta?] at hk; subst hk; cases hl

/-- **Mutation**: a null block at a nonzero address. -/
def memNullAddr : Mem := { Mem.empty with blocks := #[{ BlockMeta.null with addr := 8 }] }

theorem not_nullBlk_memNullAddr : ¬ NullBlk memNullAddr := by
  rintro ⟨k, hk, ha, -, -⟩
  simp [memNullAddr, Mem.meta?] at hk; subst hk; cases ha

/-- **Mutation**: no block at all. -/
def memNone : Mem := { Mem.empty with blocks := #[] }

theorem not_nullBlk_memNone : ¬ NullBlk memNone := by
  rintro ⟨k, hk, -⟩
  simp [memNone, Mem.meta?] at hk

/-- **Mutation**: a labelled global block breaks `LabelFunc`. -/
def memGlobLab : Mem := { Mem.empty with blocks := #[BlockMeta.null, { globBlk with label := true }] }

theorem not_labelFunc_memGlobLab : ¬ LabelFunc memGlobLab := by
  intro h
  have := h 1 { globBlk with label := true } rfl rfl
  cases this

end Equiv.Whole.GlueF6NullBlkExamples
