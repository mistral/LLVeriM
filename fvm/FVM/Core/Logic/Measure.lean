/-!
# Well-founded measures for the total rules (docs: program-logic layer, "FVM.Core.Logic.Measure")

The total rules with a well-founded measure (`iter_total_wf`, `runBM_total_wf`, `rec_total_wf`,
`callBig_rec_total_wf`) take a measure into any type with a well-founded relation, together with the
relation's well-foundedness as their first argument
(docs: program-logic layer, "Well-founded measures"). The order of `Nat` is Lean's `Nat.lt_wfRel`.
This module adds the relation that termination arguments need most often beyond it:

* `Measure.lexNat` — the lexicographic order on `Nat × Nat`, for a loop with two phases or with a
  counter that an inner step resets: the first component decreases, or it stays and the second
  decreases (`lexNat_left`, `lexNat_right`). `lexNat_rel_iff` states the order in arithmetic, for
  decreases that `omega` or `grind` close.

Its well-foundedness is `lexNat_wf`.

**Credits.** The lexicographic order is Lean's `Prod.Lex` (docs: credits, "Lean").
-/

namespace FVM.Measure

/-- **The lexicographic order on pairs of naturals**: `(a₁, b₁)` is smaller than `(a₂, b₂)` when
`a₁ < a₂`, or `a₁ = a₂` and `b₁ < b₂`. Lean's `Prod.Lex` of `Nat`'s `<` with itself, the relation
written with `<` itself rather than with `Nat.lt_wfRel`, so that `grind` and `omega` read the
decreases it unfolds to. -/
abbrev lexNat : WellFoundedRelation (Nat × Nat) :=
  ⟨Prod.Lex (· < ·) (· < ·), (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf⟩

/-- The lexicographic order on pairs of naturals is well-founded: the first argument of a total
rule with a well-founded measure. -/
theorem lexNat_wf : WellFounded lexNat.rel := lexNat.wf

/-- The first component decreases; the second is arbitrary. -/
theorem lexNat_left {a₁ a₂ b₁ b₂ : Nat} (h : a₁ < a₂) : lexNat.rel (a₁, b₁) (a₂, b₂) :=
  Prod.Lex.left _ _ h

/-- The first component stays and the second decreases. -/
theorem lexNat_right {a b₁ b₂ : Nat} (h : b₁ < b₂) : lexNat.rel (a, b₁) (a, b₂) :=
  Prod.Lex.right _ h

/-- **The order in arithmetic**: the first component decreases, or it stays and the second
decreases. -/
theorem lexNat_rel_iff {a₁ a₂ b₁ b₂ : Nat} :
    lexNat.rel (a₁, b₁) (a₂, b₂) ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) :=
  Prod.lex_def

end FVM.Measure
