import LLVM2Lean.IR.Concurrency.Bind.ByteLab
import FVM.Libraries.OS.Key

/-!
# The OS's ghost words

A kernel word that orders OS calls across threads (`FVM.OS.Word`: a lock, a counter, a pipe's
buffer) is touched by the OS requests at a location of its own, its ghost word: bytes of the null
block, from `osBase` on, eight bytes per word. No program access reaches them: content offsets are
below `2 ^ 64`, the liveness bytes sit at `recBase` and `recBase + 1`, and no allocation makes the
null block. The bytes from `osBase` on are the OS bytes (`OsByte`), the bytes the whole-run
condition on ghost updates reads.
-/

namespace LLVM2Lean.IR
open FVM.Memory.Binding

/-- **The offset of the first ghost word**: past every content byte (below `2 ^ 64`) and the
liveness bytes (`recBase`, `recBase + 1`). -/
def osBase : Nat := 2 ^ 66

/-- **An OS byte**: a byte of a ghost word, at an offset from `osBase` on. -/
def OsByte (c : ByteLoc) : Prop := osBase ≤ c.2

instance (c : ByteLoc) : Decidable (OsByte c) := by unfold OsByte; infer_instance

/-- **The ghost word of kernel word `w`**: `size` bytes of the null block from
`osBase + 8 * w.index`, one byte for a word without a value and eight for one with. -/
def osLoc (w : FVM.OS.Word) (size : Nat) : AccLoc :=
  { blk := 0, off := osBase + 8 * w.index, size }

/-- **The ghost words of two kernel words share no byte**, at sizes up to eight. -/
theorem osLoc_disjoint {w w' : FVM.OS.Word} {n n' : Nat} (h : w ≠ w') (hn : n ≤ 8)
    (hn' : n' ≤ 8) : (osLoc w n).overlaps (osLoc w' n') = false := by
  have hi : w.index ≠ w'.index := fun e => h (FVM.OS.Word.index_inj e)
  unfold AccLoc.overlaps osLoc
  rcases Nat.lt_or_gt_of_ne hi with hlt | hlt
  · have : ¬ osBase + 8 * w'.index < osBase + 8 * w.index + n := by omega
    simp [this]
  · have : ¬ osBase + 8 * w.index < osBase + 8 * w'.index + n' := by omega
    simp [this]

/-- Every byte of a ghost word is an OS byte. -/
theorem osByte_of_has {w : FVM.OS.Word} {n : Nat} {c : ByteLoc} (h : (osLoc w n).Has c) :
    OsByte c := by
  obtain ⟨-, h₁, -⟩ := h
  exact Nat.le_trans (Nat.le_add_right _ _) h₁

/-- No content byte is an OS byte. -/
theorem not_osByte_of_lt {c : ByteLoc} (h : c.2 < 2 ^ 64) : ¬ OsByte c := by
  unfold OsByte osBase; omega

/-- A block's lifetime byte is not an OS byte. -/
theorem not_osByte_recT (b : BlockId) : ¬ OsByte (recT b) := by
  unfold OsByte osBase recT recBase; simp only; omega

/-- A block's end byte is not an OS byte. -/
theorem not_osByte_recE (b : BlockId) : ¬ OsByte (recE b) := by
  unfold OsByte osBase recE recBase; simp only; omega

end LLVM2Lean.IR
