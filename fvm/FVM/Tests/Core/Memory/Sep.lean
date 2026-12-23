import FVM.Tests.Core.Memory.Toy
import FVM.Core.Memory.Sep

/-!
# Tests for `FVM.Core.Memory.Sep`

On resources of the toy's shape (blocks `Nat`, cells `Nat × Nat`, contents and records `Nat`):

* entries: two holders of one item agree on its value; two halves compose to the full entry only
  (`EJoin.unique`);
* `∗` rearranges a conjunction by its laws (`sep_assoc`, `sep_comm`);
* the set-indexed points-to: two cells are one `ownPt` over their union (`cellPt_eq_ownPt`,
  `ownPt_union`); two half owners of the same cell are one full owner (`ownPt_halves`);
* the view of a toy state: its two parts compose to it only (`Res.Join.unique`); a part of it
  reads the state's values (`Res.cell_of_join`, `Res.info_of_join`), and a step that changes
  nothing leaves it unchanged (`Res.after_self`);
* its parts: the context and the owned part compose to the view (`InView`, either way round);
  both parts of the whole view are parts of it (`ViewPart.split`); a fact every part of the view
  owning a cell gives is carried across `∗` (`sep_conv`).
-/

namespace FVM.Tests.Core.Memory.Sep

open FVM.Memory FVM.Tests.Core.Memory.Toy MemModel MProp

/-- The toy's assertions. -/
abbrev A := MProp Nat (Nat × Nat) Nat Nat

/-! ## Entries -/

/-- Two holders of one cell agree on its value. -/
example (r : Option (Perm × Nat)) : ¬ EJoin (some (Perm.half, 3)) (some (Perm.half, 4)) r := by
  rintro ⟨h, -⟩; cases h

/-- Two halves of one cell compose to its full entry only. -/
example (r : Option (Perm × Nat)) (h : EJoin (some (Perm.half, 3)) (some (Perm.half, 3)) r) :
    r = some (Perm.full, 3) :=
  EJoin.unique h EJoin.half_half

/-! ## The separating conjunction -/

example (P Q R : A) : ((P ∗ Q) ∗ R) = (Q ∗ (R ∗ P)) := by
  rw [sep_assoc, sep_comm P, sep_assoc]

/-! ## Set-indexed points-to -/

/-- Two cells of block `0` holding `0`, one `ownPt` over both. -/
example : (cellPt (0, 0) Perm.full 0 ∗ cellPt (0, 1) Perm.full 0 : A) =
    ownPt (fun l => l = (0, 0) ∨ l = (0, 1)) (fun _ => Perm.full) (fun _ => 0) := by
  rw [cellPt_eq_ownPt, cellPt_eq_ownPt, ownPt_union]
  intro l h₁ h₂; rw [h₁] at h₂; cases h₂

/-- Two half owners of one cell are its full owner. -/
example (l : Nat × Nat) (v : Nat) :
    (cellPt l Perm.half v ∗ cellPt l Perm.half v : A) = cellPt l Perm.full v := by
  rw [cellPt_eq_ownPt, ownPt_halves, cellPt_eq_ownPt]

/-! ## The view of a toy state -/

/-- One block `0` of length 1 holding `7`, capacity 1. -/
def ms : TM := ⟨fun b => if b = 0 then some 1 else none, fun _ _ => 7, 1, 1⟩

/-- The cells of `ms`'s view: the cell `(0, 0)` at full permission. -/
theorem view_ms_cells (l : Nat × Nat) :
    (view (μ := TM) ms).cells l = if l = (0, 0) then some (Perm.full, 7) else none := by
  obtain ⟨b, o⟩ := l
  show (TM.cell ms (b, o)).map _ = _
  by_cases hb : b = 0
  · subst hb
    by_cases ho : o = 0
    · subst ho; rfl
    · have : ¬ o < 1 := by omega
      simp [TM.cell, ms, ho, this]
  · simp [TM.cell, ms, hb]

/-- The records of `ms`'s view: block `0`'s, length 1, at full permission. -/
theorem view_ms_recs (k : Nat) :
    (view (μ := TM) ms).recs k = if k = 0 then some (Perm.full, 1) else none := by
  show (ms.len k).map _ = _
  by_cases hk : k = 0 <;> simp [ms, hk]

/-- The cell `(0, 0)` with value `7`, owned in full. -/
def cell00 : Res Nat (Nat × Nat) Nat Nat :=
  ⟨fun l => if l = (0, 0) then some (Perm.full, 7) else none, Frag.emp⟩

/-- Block `0`'s record (length 1), owned in full. -/
def rec0 : Res Nat (Nat × Nat) Nat Nat :=
  ⟨Frag.emp, fun k => if k = 0 then some (Perm.full, 1) else none⟩

/-- `ms`'s view is the record composed with the cell. -/
theorem join_ms : Res.Join rec0 cell00 (view (μ := TM) ms) :=
  ⟨fun l => by rw [view_ms_cells]; rfl, fun k => by rw [view_ms_recs]; exact EJoin.none_right.2 rfl⟩

/-- The record and the cell compose to `ms`'s view only. -/
example (r : Res Nat (Nat × Nat) Nat Nat) (h : Res.Join rec0 cell00 r) : r = view (μ := TM) ms :=
  Res.Join.unique h join_ms

/-- An owned part of the view reads the state's values. -/
example : cell? (μ := TM) ms (0, 0) = some 7 ∧ info? (μ := TM) ms 0 = some 1 :=
  ⟨Res.cell_of_join join_ms rfl, Res.info_of_join join_ms.comm rfl⟩

/-- A step that changes nothing (a load, for instance) leaves the owned part as it was. -/
example : cell00.after ms ms = cell00 := Res.after_self join_ms

/-! ## Parts of the view -/

/-- The record is the context of the owned cell in `ms`'s view. -/
theorem inView_ms : InView rec0 cell00 ms := join_ms

/-- Either part of the view is the context of the other. -/
example : InView cell00 rec0 ms := inView_ms.comm

/-- The whole view is a part of it, beside the empty context; so are both of its parts. -/
example : ViewPart cell00 ms ∧ ViewPart rec0 ms :=
  ViewPart.split join_ms.comm ⟨Res.emp, Res.Join.emp_left_iff.2 rfl⟩

/-- **What a part of the view owns, the state holds**, carried across `∗`: every part of the view
owning the cell `(0, 0)` with value `7` gives `cell? ms (0, 0) = some 7`. -/
example (Q : A) : ∀ a, ViewPart a ms → (cellPt (0, 0) Perm.full 7 ∗ Q) a →
    ((fun _ => cell? (μ := TM) ms (0, 0) = some 7) ∗ Q) a :=
  sep_conv (fun _ ⟨_, hc⟩ h => Res.cell_of_join hc h.1) (fun _ _ h => h)

end FVM.Tests.Core.Memory.Sep
