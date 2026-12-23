import FVM.Core.Trace.StepQuietProgress

/-!
# Tests for `FVM.Core.Trace.StepQuietProgress`

A toy step without events, with one activation, at depth `0`, which owes progress: the counter
`0 → 1 → 2 → 0 → …` is a silent cycle. With no step that counts as progress it is a quiet
divergence, which the search, its check and the quiet check find. With the step from `2` counting
(a step that emits nothing but synchronises with another thread, say) it is not one, and the quiet
check says so. The two readings disagree, so the quiet divergence that only the smaller set gives
is one they do not agree on; those of the larger set, none here, are those both find.

**A requirement on a region.** With the requirement binding only while the counter is not `2`,
every run leaves that region within three steps, so no activation diverges quietly in it, though
the cycle is a quiet divergence when the requirement binds the whole activation.
-/

namespace FVM.Tests.Core.Trace.StepQuietProgress

open FVM FVM.TStep

/-- `L0: n = (n + 1) % 3; br L0`, silent. -/
def cycSt : TStep Nat Nat Empty := fun n => ([], .inl ((n + 1) % 3))

/-- One activation, at depth `0`. -/
abbrev dep0 : Nat → Nat := fun _ => 0

/-- The step from `2` counts as progress. -/
def progAt2 (n : Nat) : Bool := n == 2

-- The executable side: the cycle's states, and the quiet check under each set.
#guard silentStates cycSt 3 0 == [0, 1, 2]
#guard silentAbove? cycSt dep0 0 3 0 == some 0
#guard quietStates cycSt (fun _ => false) 3 0
#guard !quietStates cycSt progAt2 3 0
#guard cycleQuiet cycSt dep0 (fun _ => false) 0 0 3
#guard !cycleQuiet cycSt dep0 progAt2 0 0 3
-- The check holds under both sets; only the quiet check tells them apart.
#guard cycleOK cycSt dep0 (fun _ _ => true) 0 0 3
-- The search finds the cycle; the quiet check, on the cycle it found, decides under each set.
#guard match detect cycSt dep0 (fun _ _ => true) 0 10 with
  | some (lead, n) =>
    cycleQuiet cycSt dep0 (fun _ => false) 0 lead n && !cycleQuiet cycSt dep0 progAt2 0 lead n
  | none => false

/-- With no step that counts as progress, the cycle is a quiet divergence, found by the check and
the quiet check. -/
theorem quietDiv_none : ActQuietDiv cycSt dep0 ((fun _ => false : Nat → Bool) · = true)
    (fun _ _ => True) (fun _ _ => False) .direct 0 := by
  have := actQuietDiv_of_cycleOK (st := cycSt) (dep := dep0) (owes := fun _ _ => true)
    (exempt := fun _ _ => False) (rd := .direct) (prog := fun _ => false) (lead := 0) (n := 3)
    (.refl 0) (by decide) (by decide)
  simpa using this

/-- It is a silent divergence. -/
example : ActSilentDiv cycSt dep0 (fun _ _ => True) (fun _ _ => False) .direct 0 :=
  quietDiv_none.actSilentDiv

/-- From every state, the step from `2` comes within three steps. -/
theorem reaches2 (x : Nat) : ∃ t, Star cycSt x t 2 := by
  have h1 : cycSt x = ([], .inl ((x + 1) % 3)) := rfl
  have h2 : cycSt ((x + 1) % 3) = ([], .inl (((x + 1) % 3 + 1) % 3)) := rfl
  have h3 : cycSt (((x + 1) % 3 + 1) % 3) = ([], .inl ((((x + 1) % 3 + 1) % 3 + 1) % 3)) := rfl
  have : (x + 1) % 3 = 2 ∨ ((x + 1) % 3 + 1) % 3 = 2 ∨ (((x + 1) % 3 + 1) % 3 + 1) % 3 = 2 := by
    omega
  rcases this with h | h | h
  · exact ⟨[], h ▸ Star.single h1⟩
  · exact ⟨[], h ▸ (Star.single h1).trans (Star.single h2)⟩
  · exact ⟨[], h ▸ ((Star.single h1).trans (Star.single h2)).trans (Star.single h3)⟩

/-- **Control**: with the step from `2` counting as progress, no run is quiet, so no activation
diverges quietly, though every run is silent. -/
theorem not_quietDiv_prog2 (rd : Excuse) :
    ¬ ActQuietDiv cycSt dep0 (progAt2 · = true) (fun _ _ => True) (fun _ _ => False) rd 0 := by
  rintro ⟨_, _, x, -, -, -, hq, -⟩
  obtain ⟨t, ht⟩ := reaches2 x
  exact hq.2 t 2 ht rfl

/-- The two sets disagree: the smaller one gives a quiet divergence that the larger one does not
(`ActQuietDiv.anti` goes the other way only). -/
example : ActQuietDiv cycSt dep0 ((fun _ => false : Nat → Bool) · = true)
      (fun _ _ => True) (fun _ _ => False) .direct 0 ∧
    ¬ ActQuietDiv cycSt dep0 (progAt2 · = true) (fun _ _ => True) (fun _ _ => False) .direct 0 :=
  ⟨quietDiv_none, not_quietDiv_prog2 .direct⟩

/-- A quiet divergence of the larger set, under the transitive reading, is one of the smaller set
under the direct reading (here vacuously, by the control). -/
example (h : ActQuietDiv cycSt dep0 (progAt2 · = true) (fun _ _ => True) (fun _ _ => False)
    .transitive 0) :
    ActQuietDiv cycSt dep0 ((fun _ => false : Nat → Bool) · = true) (fun _ _ => True)
      (fun _ _ => False) .direct 0 :=
  (h.anti fun _ h => by simp at h).of_transitive

/-! ## A requirement on a region -/

/-- The region `{0, 1}`: the requirement owed at any state binds while the counter is not `2`. -/
abbrev notTwo (_ _ y : Nat) : Prop := y ≠ 2

/-- **The requirement on the region is met**: every run leaves it within three steps. -/
theorem not_quietDivIn_notTwo (rd : Excuse) :
    ¬ ActQuietDivIn cycSt dep0 (fun _ => False) (fun _ _ => True) notTwo (fun _ _ => False) rd
      0 := by
  rintro ⟨_, _, x, -, -, -, hq, -⟩
  obtain ⟨t, ht⟩ := reaches2 x
  exact hq.2 t 2 ht rfl

/-- With the whole activation as the region, the cycle is a quiet divergence in it. -/
example : ActQuietDivIn cycSt dep0 ((fun _ => false : Nat → Bool) · = true) (fun _ _ => True)
    (fun _ _ _ => True) (fun _ _ => False) .direct 0 :=
  actQuietDivIn_top_iff.mpr quietDiv_none

end FVM.Tests.Core.Trace.StepQuietProgress
