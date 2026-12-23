import FVM.Core.IterMorph

/-!
# Tests for `FVM.Core.IterMorph`

`IterMorph` on monads built from transformers over `Option`: fixing a reader value commutes with
`iter`, the lifts compose, `iter_closed` proves an invariant of every loop, a property false at the
bottom is not admissible, and `withReader` around a recursive call is accepted by
`partial_fixpoint`.
-/

open Lean.Order

namespace FVM.Tests.Core.IterMorph

open FVM

abbrev M := ReaderT Nat (StateT Nat Option)

/-- Count down from `n`, adding the reader value to the state at each step. -/
def step (n : Nat) : M (Nat ⊕ Nat) := do
  if n = 0 then return .inr 0
  let r ← read
  modify (· + r)
  return .inl (n - 1)

/-- Fixing the reader value commutes with `iter`. -/
example (r n : Nat) : (iter step n).run r = iter (fun s => (step s).run r) n :=
  _root_.ReaderT.run_iter step r n

#guard ((iter step 3).run 5 |>.run 0) == some (0, 15)

/-- The lifts compose: fixing an inner reader value, under a `StateT` transformer. -/
example (r : Nat) : IterMorph (m := StateT Nat (ReaderT Nat Option)) (n := StateT Nat Option)
    (fun _ x s => (x s).run r) :=
  (_root_.ReaderT.run_iterMorph (m := Option) r).stateT

/-- "The state never decreases" holds of `pure`, is closed under bind and is admissible, so it
holds of every loop whose step has it (`iter_closed`). -/
def Grows {α : Type} (x : StateT Nat Option α) : Prop := ∀ s a s', x s = some (a, s') → s ≤ s'

theorem grows_iter {S R : Type} (step : S → StateT Nat Option (S ⊕ R))
    (h : ∀ s, Grows (step s)) (s : S) : Grows (iter step s) := by
  refine iter_closed (m := StateT Nat Option) Grows ?_ ?_ ?_ step h s
  · intro _ a s _ _ hx; cases hx; exact Nat.le_refl _
  · intro _ _ x f hx hf s b s'' hxf
    simp only [bind, StateT.bind] at hxf
    cases hxs : x s with
    | none => rw [hxs] at hxf; cases hxf
    | some p =>
      obtain ⟨a, s'⟩ := p
      rw [hxs] at hxf
      exact Nat.le_trans (hx s a s' hxs) (hf a s' b s'' hxf)
  · intro _
    refine admissible_pi _ fun s => admissible_pi _ fun a => admissible_pi _ fun s' => ?_
    exact adm_at s (P := fun y : Option _ => y = some (a, s') → s ≤ s')
      (admissible_flatOrder _ fun h => nomatch h)

/-- The step's run at reader `r`: count down, adding `r` to the state. -/
theorem step_run (r n s : Nat) :
    (step n).run r s = if n = 0 then some (.inr 0, s) else some (.inl (n - 1), s + r) := by
  unfold step; split <;> rfl

example (r n : Nat) : Grows ((iter step n).run r) := by
  rw [_root_.ReaderT.run_iter]
  refine grows_iter _ (fun n s a s' h => ?_) n
  rw [step_run] at h
  split at h <;> (cases h; omega)

/-- A property false at the bottom is not admissible. -/
example : ¬ admissible (fun x : Option Nat => x ≠ none) :=
  not_admissible_of_not_bot fun h => h (PartialOrder.rel_antisymm (Lean.Order.bot_le _)
    FlatOrder.rel.bot)

/-- A recursive call under a shifted reader (`monotone_withReader`). -/
def shifted (n : Nat) : ReaderT Nat Option Nat :=
  if n = 0 then read else withReader (· + 1) (shifted (n - 1))
partial_fixpoint

#guard shifted 3 10 == some 13

end FVM.Tests.Core.IterMorph
