/-!
# Systems of two equations, one unknown at a time (docs: iteration layer, "FVM.Core.Iteration.Bekic")

A least fixpoint of `Lean.Order.fix` over a product of two chain-complete orders is computed
component by component: solve the second unknown as a function of the first, then the first. This
is what justifies solving an inner loop first. Only `fix_eq`, `fix_induct` and monotonicity are
used: no continuity.

Also: the prefixed-point rule and monotonicity for `fix`, and the transport of `fix` along an
order isomorphism (sum of states ↔ product of unknowns).

**Credits.** The lemma is Bekić's (1969), and the prefixed-point rule Park's (1969); here both are
proved for `Lean.Order.fix`, with no continuity (docs: credits, "The base and iteration layers").
-/

open Lean.Order

namespace FVM

universe u v
variable {α : Sort u} {β : Sort v} [CCPO α] [CCPO β]

/-- `x ⊑ c`, for a fixed `c`, is admissible. -/
theorem admissible_le (c : α) : admissible (fun x : α => x ⊑ c) :=
  fun _ hc h => csup_le hc h

/-- The prefixed-point rule for `fix`: a prefixed point bounds the least fixpoint. The rule is
Park's (docs: credits, "The base and iteration layers"). -/
theorem fix_le_of_prefixed {f : α → α} (hf : monotone f) {c : α} (h : f c ⊑ c) : fix f hf ⊑ c :=
  fix_induct hf (· ⊑ c) (admissible_le c) fun _ hx => PartialOrder.rel_trans (hf _ _ hx) h

/-- `fix` is monotone in the body. -/
theorem fix_mono {f g : α → α} (hf : monotone f) (hg : monotone g) (h : ∀ x, f x ⊑ g x) :
    fix f hf ⊑ fix g hg :=
  fix_le_of_prefixed hf (PartialOrder.rel_trans (h _) (PartialOrder.rel_of_eq (fix_eq hg).symm))

namespace Bekic
variable (f : α ×' β → α) (g : α ×' β → β) (hf : monotone f) (hg : monotone g)

/-- The joint body `(x, y) ↦ (f (x, y), g (x, y))`. -/
def joint : α ×' β → α ×' β := fun p => ⟨f p, g p⟩

include hf hg in
theorem joint_mono : monotone (joint f g) := fun _ _ h => ⟨hf _ _ h, hg _ _ h⟩

include hg in
theorem inner_mono (x : α) : monotone (fun y => g ⟨x, y⟩) :=
  fun _ _ h => hg _ _ ⟨PartialOrder.rel_refl, h⟩

/-- The inner fixpoint as a function of the outer unknown: `ŷ x = μ y. g (x, y)`. -/
noncomputable def yhat (x : α) : β := fix (fun y => g ⟨x, y⟩) (inner_mono g hg x)

include hg in
theorem yhat_mono : monotone (yhat g hg) := fun _ _ hx =>
  fix_mono _ _ fun _ => hg _ _ ⟨hx, PartialOrder.rel_refl⟩

include hf hg in
theorem outer_mono : monotone (fun x => f ⟨x, yhat g hg x⟩) :=
  fun _ _ hx => hf _ _ ⟨hx, yhat_mono g hg _ _ hx⟩

/-- The outer fixpoint with the inner one substituted: `x* = μ x. f (x, ŷ x)`. -/
noncomputable def xstar : α := fix (fun x => f ⟨x, yhat g hg x⟩) (outer_mono f g hf hg)

end Bekic

open Bekic in
/-- A system of two equations, solved one unknown at a time: the joint least fixpoint is
`(x*, ŷ x*)`, so an inner loop may be solved first
(docs: iteration layer, "FVM.Core.Iteration.Bekic"). The lemma is Bekić's
(docs: credits, "The base and iteration layers"). -/
theorem bekic (f : α ×' β → α) (g : α ×' β → β) (hf : monotone f) (hg : monotone g) :
    fix (joint f g) (joint_mono f g hf hg) = ⟨xstar f g hf hg, yhat g hg (xstar f g hf hg)⟩ := by
  apply PartialOrder.rel_antisymm
  · -- `(x*, ŷ x*)` is a fixpoint of the joint body, hence the least one is below it.
    apply fix_le_of_prefixed
    refine ⟨?_, ?_⟩
    · exact PartialOrder.rel_of_eq (fix_eq (outer_mono f g hf hg)).symm
    · exact PartialOrder.rel_of_eq (fix_eq (inner_mono g hg _)).symm
  · -- with `(a, b)` the joint fixpoint: `ŷ a ⊑ b`, `x* ⊑ a`, so `ŷ x* ⊑ ŷ a ⊑ b`.
    have hfix := fix_eq (joint_mono f g hf hg)
    generalize hp : fix (joint f g) (joint_mono f g hf hg) = p at hfix
    obtain ⟨a, b⟩ := p
    have ha : f ⟨a, b⟩ = a := (congrArg PProd.fst hfix).symm
    have hb : g ⟨a, b⟩ = b := (congrArg PProd.snd hfix).symm
    have hyb : yhat g hg a ⊑ b := fix_le_of_prefixed _ (PartialOrder.rel_of_eq hb)
    have hxa : xstar f g hf hg ⊑ a := by
      apply fix_le_of_prefixed
      show f ⟨a, yhat g hg a⟩ ⊑ a
      exact PartialOrder.rel_trans (hf ⟨a, yhat g hg a⟩ ⟨a, b⟩ ⟨PartialOrder.rel_refl, hyb⟩)
        (PartialOrder.rel_of_eq ha)
    exact ⟨hxa, PartialOrder.rel_trans (yhat_mono g hg _ _ hxa) hyb⟩

open Bekic in
/-- The first component of the joint fixpoint is the outer fixpoint with the inner one
substituted: "inner loop solved first". -/
theorem bekic_fst (f : α ×' β → α) (g : α ×' β → β) (hf : monotone f) (hg : monotone g) :
    (fix (joint f g) (joint_mono f g hf hg)).1 = xstar f g hf hg := by
  rw [bekic]

open Bekic in
/-- An unknown whose equation does not mention itself (a block that is not a loop header) can be
substituted away (docs: iteration layer, "FVM.Core.Iteration.Bekic"). -/
theorem bekic_subst (f : α ×' β → α) (g : α → β) (hf : monotone f) (hg : monotone g) :
    fix (joint f (fun p => g p.1)) (joint_mono f _ hf (fun _ _ h => hg _ _ h.1))
      = ⟨fix (fun x => f ⟨x, g x⟩) (fun _ _ h => hf _ _ ⟨h, hg _ _ h⟩),
         g (fix (fun x => f ⟨x, g x⟩) (fun _ _ h => hf _ _ ⟨h, hg _ _ h⟩))⟩ := by
  have hg' : monotone (fun p : α ×' β => g p.1) := fun _ _ h => hg _ _ h.1
  rw [bekic f _ hf hg']
  -- `ŷ x = μ y. g x = g x` (a constant body)
  have hy : ∀ x, yhat (fun p : α ×' β => g p.1) hg' x = g x := fun x => by
    unfold yhat; exact fix_eq (inner_mono _ hg' x)
  simp only [xstar, hy]

/-- Transport of `fix` along an order isomorphism `e`/`d`: the least fixpoint of the conjugated
body is the image of the least fixpoint (sum of states ↔ product of unknowns). -/
theorem fix_transport (e : α → β) (d : β → α) (he : monotone e)
    (hde : ∀ b, e (d b) = b) (hed : ∀ a, d (e a) = a) (f : α → α) (hf : monotone f)
    (hG : monotone (fun b => e (f (d b)))) :
    fix (fun b => e (f (d b))) hG = e (fix f hf) := by
  apply PartialOrder.rel_antisymm
  · apply fix_le_of_prefixed
    rw [hed, ← fix_eq hf]; exact PartialOrder.rel_refl
  · -- `e (fix f) ⊑ fix G` follows from `fix f ⊑ d (fix G)`.
    have : fix f hf ⊑ d (fix _ hG) := by
      apply fix_le_of_prefixed
      conv => rhs; rw [fix_eq hG, hed]
      exact PartialOrder.rel_refl
    have := he _ _ this
    rwa [hde] at this

end FVM
