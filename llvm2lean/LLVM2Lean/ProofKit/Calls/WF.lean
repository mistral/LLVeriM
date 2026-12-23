import FVM.Core.Logic.Calls
import FVM.Core.Machine.Contracts

/-!
# Recursive calls: total correctness by a well-founded measure with a ghost

The Core's total-correctness rules for recursion take a `Nat` measure (`rec_total`,
`callBig_rec_total`) or a well-founded one, with a ghost or not (`rec_total_wf`,
`rec_total_ghost_wf`, `callBig_rec_total_ghost_wf`; `Measure.lexNat` for a lexicographic pair), the
decrease part of the assumed contract's precondition. The rules here take the same: any
well-founded relation `r` on any type `α`, and contracts indexed by a ghost `g : G` besides the
call `c : C`; the measure `μ c g` may read the ghost. The induction hypothesis is the contract of
every call-and-ghost pair whose measure is below the current one, the decrease its premise.

* `triple_wf_ghost`: well-founded induction on a family of triples, for any `f : C → m R`.
* `rec_total_wf_ghost`: the same through an unfolding equation of `f` (as `rec_total`).
* `callBig_rec_total_wf`: at the big-step call of a frame semantics (as `callBig_rec_total`).
* `LexNat`, `LexNat.wf`, `lexNat_wf`: the lexicographic order of two `Nat` measures, in the
  disjunctive form a call-site VC states, and its well-foundedness.

`rec_total` is the instance `G := Unit`, `r := (· < ·)` on `Nat` (`LLVM2Lean/Tests/ProofKit/Calls/WF.lean`).
-/

open Lean.Order Std.WP

namespace ProofKit

open FVM

section
variable {m : Type → Type} [Monad m] {Pred EPred : Type} [Assertion Pred] [Assertion EPred]
  [WPMonad m Pred EPred] {C G α R : Type}

/-- **Well-founded induction on contracts with a ghost**: a family of triples on `f c`, indexed by
the call `c` and a ghost `g`, holds if each one holds when every pair `(c', g')` of smaller measure
`μ c' g'` (in the well-founded `r`) meets its own. The measure may read the ghost. -/
theorem triple_wf_ghost {f : C → m R} {r : α → α → Prop} (hwf : WellFounded r) (μ : C → G → α)
    (P : C → G → Pred) (Q : C → G → R → Pred) {E : EPred}
    (h : ∀ c g, (∀ c' g', r (μ c' g') (μ c g) → Triple (f c') (P c' g') (Q c' g') E) →
      Triple (f c) (P c g) (Q c g) E) :
    ∀ c g, Triple (f c) (P c g) (Q c g) E := fun c g =>
  (InvImage.wf (fun p : C × G => μ p.1 p.2) hwf).induction
    (C := fun p => Triple (f p.1) (P p.1 p.2) (Q p.1 p.2) E) (c, g)
    (fun p ih => h p.1 p.2 fun c' g' hr => ih (c', g') hr)

/-- **Total correctness of a recursive function by a well-founded measure with a ghost**, from its
unfolding equation `hunfold` (`f.eq_1` for a `partial_fixpoint` definition): the body `F f c`
meets the contract of `(c, g)` assuming it for every `(c', g')` of smaller measure. -/
theorem rec_total_wf_ghost {f : C → m R} {F : (C → m R) → C → m R} (hunfold : ∀ c, f c = F f c)
    {r : α → α → Prop} (hwf : WellFounded r) (μ : C → G → α) (P : C → G → Pred)
    (Q : C → G → R → Pred) {E : EPred}
    (hbody : ∀ c g, (∀ c' g', r (μ c' g') (μ c g) → Triple (f c') (P c' g') (Q c' g') E) →
      Triple (F f c) (P c g) (Q c g) E) :
    ∀ c g, Triple (f c) (P c g) (Q c g) E :=
  triple_wf_ghost hwf μ P Q fun c g ih => by rw [hunfold]; exact hbody c g ih

end

section
variable {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] {Pred EPred : Type}
  [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred] {C Fr R G α : Type}

/-- **Contracts of the big-step call by a well-founded measure with a ghost**: `callBig_rec_total`
with any well-founded relation on any measure type, and contracts indexed by a ghost that the
measure may read. -/
theorem callBig_rec_total_wf (F : FrameSem m C Fr R) {r : α → α → Prop} (hwf : WellFounded r)
    (μ : C → G → α) (P : C → G → Pred) (Q : C → G → R → Pred) {E : EPred}
    (hbody : ∀ c g, (∀ c' g', r (μ c' g') (μ c g) → Triple (callBig F c') (P c' g') (Q c' g') E) →
      Triple (F.init c >>= iter (bigStep F (callBig F))) (P c g) (Q c g) E) :
    ∀ c g, Triple (callBig F c) (P c g) (Q c g) E :=
  rec_total_wf_ghost (F := fun X c => F.init c >>= iter (bigStep F X))
    (fun c => callBig_unfold F c) hwf μ P Q hbody

end

/-! ## Lexicographic measures -/

/-- The lexicographic order on pairs of naturals is well-founded. -/
theorem lexNat_wf : WellFounded (Prod.Lex (α := Nat) (β := Nat) (· < ·) (· < ·)) :=
  (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- `Prod.Lex` on pairs of naturals, as the disjunction a VC states. -/
theorem lexNat_iff {a b c d : Nat} :
    Prod.Lex (· < ·) (· < ·) (a, b) (c, d) ↔ a < c ∨ (a = c ∧ b < d) := by
  constructor
  · intro h
    cases h with
    | left _ _ h => exact .inl h
    | right _ h => exact .inr ⟨rfl, h⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact .left _ _ h
    · exact .right _ h

/-- **The lexicographic order of two `Nat` measures** `f` then `g`, in the disjunctive form a
call-site VC states: `x` is below `y` when `f x < f y`, or `f x = f y` and `g x < g y`. -/
def LexNat {β : Type} (f g : β → Nat) (x y : β) : Prop := f x < f y ∨ (f x = f y ∧ g x < g y)

/-- `LexNat f g` is well-founded (the inverse image of `Prod.Lex` on `Nat × Nat`). -/
theorem LexNat.wf {β : Type} (f g : β → Nat) : WellFounded (LexNat f g) :=
  Subrelation.wf (fun h => lexNat_iff.mpr h) (InvImage.wf (fun x => (f x, g x)) lexNat_wf)

end ProofKit
