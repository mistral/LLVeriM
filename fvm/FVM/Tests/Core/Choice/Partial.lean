import FVM.Core.Choice.Partial

/-!
# Tests for `FVM.Core.Choice.Partial`

A partial decoder onto a set computed from a state: the free slots of a table of four, each slot
free or taken. The answer `n` picks the free slot of rank `n` modulo their number, and there is
none when every slot is taken. The decoder lands in the free slots, is onto them, and fails only
when none is free (`PartialDecoder`); so it decodes some answer exactly when a slot is free
(`PartialDecoder.isSome_iff`), and a property of every free slot holds of every decoded one
(`PartialDecoder.forall_of_allowed`).
-/

namespace FVM.Tests.Core.Choice.Partial

open FVM

/-- The free slots of a table, in order: the indices less than 4 that `taken` rejects. -/
def free (taken : Nat → Bool) : List Nat := (List.range 4).filter fun i => !taken i

/-- The free slot that answer `n` picks: the one of rank `n` modulo their number; `none` when no
slot is free. -/
def pick (taken : Nat → Bool) (n : Nat) : Option Nat :=
  match free taken with
  | [] => none
  | l => l[n % l.length]?

/-- A slot is allowed when it is free. -/
def Free (taken : Nat → Bool) (i : Nat) : Prop := i ∈ free taken

/-- Slots 1 and 2 taken. -/
def t12 (i : Nat) : Bool := i == 1 || i == 2

/-- Every slot taken. -/
def tAll (_ : Nat) : Bool := true

#guard (List.range 4).map (pick t12) == [some 0, some 3, some 0, some 3]
#guard (List.range 4).map (pick tAll) == [none, none, none, none]

theorem pick_spec {taken : Nat → Bool} {n i : Nat} (h : pick taken n = some i) : Free taken i := by
  unfold pick at h
  unfold Free
  split at h
  · cases h
  · exact List.mem_of_getElem? h

theorem pick_complete {taken : Nat → Bool} {i : Nat} (h : Free taken i) :
    ∃ n, pick taken n = some i := by
  unfold Free at h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  refine ⟨k, ?_⟩
  unfold pick
  split
  · rename_i he; rw [he] at hk; cases hk
  · rw [Nat.mod_eq_of_lt hk]; exact List.getElem?_eq_getElem hk

theorem pick_none {taken : Nat → Bool} {n : Nat} (h : pick taken n = none) :
    ∀ i, ¬ Free taken i := by
  intro i hi
  unfold Free at hi
  unfold pick at h
  generalize free taken = l at h hi
  cases l with
  | nil => exact List.not_mem_nil hi
  | cons a l =>
    have hl : n % (a :: l).length < (a :: l).length := Nat.mod_lt _ (by simp)
    change (a :: l)[n % (a :: l).length]? = none at h
    rw [List.getElem?_eq_getElem hl] at h
    cases h

/-- **`pick` is a partial decoder onto the free slots.** -/
theorem pick_partial (taken : Nat → Bool) : PartialDecoder (pick taken) (Free taken) :=
  ⟨pick_spec, pick_complete, pick_none⟩

/-- An answer decodes to a slot exactly when some slot is free. -/
example (n : Nat) : (pick t12 n).isSome ↔ ∃ i, Free t12 i := (pick_partial t12).isSome_iff n

/-- With every slot taken, no answer decodes, and no slot is free. -/
example (n : Nat) : pick tAll n = none := rfl

example (n : Nat) : ∀ i, ¬ Free tAll i := (pick_partial tAll).none_empty (n := n) rfl

/-- A property of every free slot, being less than 4, holds of every decoded slot. -/
example {n i : Nat} (h : pick t12 n = some i) : i < 4 :=
  (pick_partial t12).forall_of_allowed (P := (· < 4))
    (fun _ hi => by unfold Free free at hi; exact List.mem_range.1 (List.mem_filter.1 hi).1) h

/-- Onto: slot 3 is free, so some answer decodes to it. -/
example : ∃ n, pick t12 n = some 3 := (pick_partial t12).complete (by unfold Free; decide)

end FVM.Tests.Core.Choice.Partial
