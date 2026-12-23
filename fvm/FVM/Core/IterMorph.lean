import FVM.Core.Iter

/-!
# Changing the monad under `iter`, and invariants of `iter` (docs: base layer, "FVM.Core.IterMorph")

Generic facts about the one loop operator that do not depend on the base monad:

* **`IterMorph φ`**: a monad morphism `φ : m → n` such that `φ x ⊑ y` is admissible in `x`. It
  commutes with every least fixpoint built by `iter` (`IterMorph.map_iter`), by fixpoint induction
  one way and the prefixed-point rule the other. The admissibility condition is what fixpoint
  induction needs; it is weaker than continuity. Morphisms lift through `ReaderT`, `ExceptT` and
  `StateT` (`IterMorph.readerT`, `.exceptT`, `.stateT`), so a change of base monad (such as one
  that forgets the stream of a run that never ends) or fixing a reader value
  (`ReaderT.run_iter`) commutes with the loops, the machine and the big-step call built from `iter`.
* **`iter_closed`**: a property true of `pure`, closed under `bind` and admissible holds of every
  `iter` whose step has it (for instance "the trace has no gap", on a base whose runs keep their
  events, which proves it there);
  **`not_admissible_of_not_bot`**: a property false at the bottom is not admissible.
* **`monotone_withReader`**: registered for `partial_fixpoint`, so a recursive call may run under a
  shifted reader (a callee reading another slice of the reader value).
-/

open Lean.Order

namespace FVM

section Morph

variable {m n : Type → Type} [Monad m] [Monad n] [∀ α, CCPO (m α)] [∀ α, CCPO (n α)]

/-- A monad morphism `φ` such that `φ x ⊑ y` is admissible in `x`: what it takes to commute with
`iter` (`map_iter`). -/
structure IterMorph (φ : ∀ α, m α → n α) : Prop where
  /-- `φ` maps `pure` to `pure`: a loop's exit is mapped to the image loop's exit. -/
  map_pure : ∀ {α} (a : α), φ α (pure a) = pure a
  /-- `φ` maps `bind` to `bind`: one unfolding of a loop is mapped to one unfolding of its image. -/
  map_bind : ∀ {α β} (x : m α) (f : α → m β), φ β (x >>= f) = (φ α x >>= fun a => φ β (f a))
  /-- `φ x ⊑ y` is admissible in `x`: the motive of the fixpoint induction that proves the `⊑` half
  of `map_iter`. Weaker than continuity. -/
  adm : ∀ {α} (y : n α), admissible (fun x : m α => φ α x ⊑ y)

namespace IterMorph

variable {φ : ∀ α, m α → n α}

theorem map_kont (h : IterMorph φ) {S R : Type} (X : S → m R) (x : S ⊕ R) :
    φ R (kont X x) = kont (fun s => φ R (X s)) x := by
  cases x
  · rfl
  · exact h.map_pure _

/-- **The image of a least fixpoint is the least fixpoint of the image of the step.** `⊑` by
fixpoint induction (the motive is admissible by `adm`), `⊒` by the prefixed-point rule. -/
theorem map_iter [MonoBind m] [MonoBind n] (h : IterMorph φ) {S R : Type}
    (step : S → m (S ⊕ R)) (s : S) : φ R (iter step s) = iter (fun s => φ _ (step s)) s := by
  have le₁ : ∀ s, φ R (iter step s) ⊑ iter (fun s => φ _ (step s)) s := by
    refine iter.fixpoint_induct step (fun X => ∀ s, φ R (X s) ⊑ iter (fun s => φ _ (step s)) s)
      (admissible_pi _ fun s => adm_at s (h.adm _)) ?_
    intro X ih s
    rw [iter_unfold (fun s => φ _ (step s)) s]
    show φ R (step s >>= kont X) ⊑ _
    rw [h.map_bind]
    refine MonoBind.bind_mono_right fun x => ?_
    cases x
    · exact ih _
    · exact PartialOrder.rel_of_eq (h.map_pure _)
  have le₂ : iter (fun s => φ _ (step s)) ⊑ fun s => φ R (iter step s) := by
    refine iter_le_of_prefixed fun s => PartialOrder.rel_of_eq ?_
    rw [iter_unfold step s, h.map_bind]
    congr 1; funext x; exact (h.map_kont _ x).symm
  exact PartialOrder.rel_antisymm (le₁ s) (le₂ s)

/-- Morphisms lift through `ReaderT`, pointwise in the reader value. -/
theorem readerT {ρ : Type} (h : IterMorph φ) :
    IterMorph (m := ReaderT ρ m) (n := ReaderT ρ n) (fun α x r => φ α (x r)) where
  map_pure a := funext fun _ => h.map_pure a
  map_bind x f := funext fun r => h.map_bind (x r) (fun a => f a r)
  adm y := admissible_pi_apply (β := fun _ : ρ => m _) (fun r z => φ _ z ⊑ y r) fun _ => h.adm _

/-- Morphisms lift through `ExceptT`: the exception is part of the value. -/
theorem exceptT {ε : Type} (h : IterMorph φ) :
    IterMorph (m := ExceptT ε m) (n := ExceptT ε n) (fun α x => φ (Except ε α) x) where
  map_pure _ := h.map_pure _
  map_bind x f := by
    show φ _ (x >>= ExceptT.bindCont f) = φ _ x >>= ExceptT.bindCont (fun a => φ _ (f a))
    rw [h.map_bind]
    congr 1; funext r
    cases r
    · exact h.map_pure _
    · rfl
  adm y := h.adm y

/-- Morphisms lift through `StateT`, pointwise in the state. -/
theorem stateT {σ : Type} (h : IterMorph φ) :
    IterMorph (m := StateT σ m) (n := StateT σ n) (fun α x s => φ (α × σ) (x s)) where
  map_pure _ := funext fun _ => h.map_pure _
  map_bind x f := funext fun s => h.map_bind (x s) (fun p => f p.1 p.2)
  adm y := admissible_pi_apply (β := fun _ : σ => m _) (fun s z => φ _ z ⊑ y s) fun _ => h.adm _

end IterMorph

/-- Running a `ReaderT` computation at a fixed reader value is an `IterMorph`. -/
theorem _root_.ReaderT.run_iterMorph {ρ : Type} (r : ρ) :
    IterMorph (m := ReaderT ρ m) (n := m) (fun _ x => x.run r) where
  map_pure _ := rfl
  map_bind _ _ := rfl
  adm _ := adm_at r (fun _ hc h => csup_le hc h)

/-- At a fixed reader value, the least fixpoint in `ReaderT ρ m` is the least fixpoint in `m` of
the specialised step: a theorem proved for a reader-free monad holds pointwise in the reader. -/
theorem _root_.ReaderT.run_iter [MonoBind m] {ρ : Type} {S R : Type} (step : S → ReaderT ρ m (S ⊕ R))
    (r : ρ) (s : S) : (iter step s).run r = iter (fun s => (step s).run r) s :=
  (_root_.ReaderT.run_iterMorph r).map_iter step s

end Morph

/-! ## Admissibility and invariants of `iter` -/

/-- A property false at the bottom is not admissible (the bottom is the supremum of the empty
chain), so fixpoint induction cannot prove it: it needs a measure. -/
theorem not_admissible_of_not_bot {α : Type} [CCPO α] {P : α → Prop} (h : ¬ P Lean.Order.bot) :
    ¬ admissible P :=
  fun hadm => h (hadm _ (chain_empty α) fun _ hx => hx.elim)

/-- A property of computations that holds of `pure`, is closed under `bind` and is admissible holds
of every least fixpoint built by `iter` from steps that have it. -/
theorem iter_closed {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m]
    (P : ∀ {α : Type}, m α → Prop) (hpure : ∀ {α : Type} (a : α), P (pure a))
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), P x → (∀ a, P (f a)) → P (x >>= f))
    (hadm : ∀ {α : Type}, admissible (P (α := α)))
    {S R : Type} (step : S → m (S ⊕ R)) (hstep : ∀ s, P (step s)) : ∀ s, P (iter step s) := by
  refine iter.fixpoint_induct step (fun X => ∀ s, P (X s))
    (admissible_pi _ fun s => adm_at s hadm) ?_
  intro X ih s
  refine hbind (step s) (kont X) (hstep s) fun x => ?_
  cases x
  · exact ih _
  · exact hpure _

/-! ## `withReader` around a recursive call -/

/-- `withReader` is monotone in the computation it runs: the order on `ReaderT` is pointwise in
the reader value. Registered so that `partial_fixpoint` accepts a recursive call under a shifted
reader. -/
@[partial_fixpoint_monotone]
theorem monotone_withReader {γ : Sort _} [PartialOrder γ] {ρ α : Type} {m : Type → Type}
    [Monad m] [∀ α, PartialOrder (m α)] (g : ρ → ρ) (f : γ → ReaderT ρ m α) (hf : monotone f) :
    monotone (fun x => withReader g (f x)) :=
  fun x y h r => hf x y h (g r)

end FVM
