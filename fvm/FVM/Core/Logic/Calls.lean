import FVM.Core.Logic.Admissible

/-!
# Contracts of recursive functions (docs: program-logic layer, "FVM.Core.Logic.Calls")

A function, or a whole module of mutually recursive functions, is one least fixpoint `f : C → m R`
over call descriptions `C` (a function name and its arguments). Its contract is a triple for every
call, `∀ c, Triple (f c) (P c) (Q c) E`, proved once and registered as a `@[spec]` so that `vcgen`
uses it at every call site without unfolding `f`.

* `rec_partial` — **partial correctness: the contract is the induction hypothesis.** Given the
  fixpoint induction principle of `f` (what `partial_fixpoint` generates as `f.fixpoint_induct`), it
  suffices to prove the body correct assuming the contract of every recursive call. The motive is
  admissible by `PartialWP` (`FVM.Core.Logic.Admissible`), so the divergence postcondition must
  accept divergence. A strongly connected component of functions is one `C`, so this proves it
  jointly.
* `rec_total_wf` — **total correctness: the decrease is a call-site VC.** Given the unfolding
  equation of `f` (`f.eq_1`, which holds of any fixpoint), it suffices to prove the body correct
  assuming the contract of every call whose argument has a smaller measure, in a type with a
  well-founded relation `rel`. The assumed contract has the precondition
  `⌜rel (μ c') (μ c)⌝ ⊓ P c'`, so passed to `vcgen` as a local spec it leaves the decrease as a VC
  at the call site, next to the callee's precondition. Any divergence postcondition, and any monad
  with a `WPMonad` instance. `rec_total` is its case with a `Nat` measure.

**Credits.** Contracts as `@[spec]` theorems proved from the body, and recursion with the contract
as the induction hypothesis, follow Velvet's workflow; the rule for recursive procedures is Hoare's
(1971) (docs: credits, "The program-logic layer").
-/

open Lean.Order Std.WP

namespace FVM

section
variable {m : Type → Type} [Monad m] {Pred EPred : Type} [Assertion Pred] [Assertion EPred]
  [WPMonad m Pred EPred] {C R : Type}

/-- **Partial correctness of a recursive function**, from its fixpoint induction principle
`induct` (`f.fixpoint_induct` for a `partial_fixpoint` definition `f` with functional `F`): the
body `F g` meets the contract whenever every call through `g` does. -/
theorem rec_partial [∀ α, CCPO (m α)] {divOK : Pred → EPred → Prop}
    [PartialWP m Pred EPred divOK] {f : C → m R} {F : (C → m R) → C → m R}
    (induct : ∀ motive : (C → m R) → Prop, admissible motive →
      (∀ g, motive g → motive (F g)) → motive f)
    (P : C → Pred) (Q : C → R → Pred) {E : EPred} (hdiv : ∀ c, divOK (P c) E)
    (hbody : ∀ g, (∀ c, Triple (g c) (P c) (Q c) E) → ∀ c, Triple (F g c) (P c) (Q c) E) :
    ∀ c, Triple (f c) (P c) (Q c) E :=
  induct _ (admissible_triple_fun P Q E hdiv) hbody

-- `ofProp_meet_le_left` is deprecated from Lean v4.36 (for `CompleteLattice.ofProp_meet_le`,
-- absent from v4.35): no name serves both, so the proof keeps the old one. At the bump to v4.36,
-- switch to the new name and remove this option: it would also hide any later deprecation here.
set_option linter.deprecated false in
/-- **Total correctness of a recursive function, with a well-founded measure**, from its
unfolding equation `hunfold` (`f.eq_1` for a `partial_fixpoint` definition) and a measure `μ` on
calls into a type with a well-founded relation `rel`: the body meets the contract assuming it for
every call of smaller measure, the decrease being part of the assumed contract's precondition. -/
theorem rec_total_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel) {f : C → m R}
    {F : (C → m R) → C → m R} (hunfold : ∀ c, f c = F f c)
    (P : C → Pred) (Q : C → R → Pred) (μ : C → W) {E : EPred}
    (hbody : ∀ c, (∀ c', Triple (f c') (⌜rel (μ c') (μ c)⌝ ⊓ P c') (Q c') E) →
      Triple (F f c) (P c) (Q c) E) :
    ∀ c, Triple (f c) (P c) (Q c) E := by
  suffices key : ∀ w c, μ c = w → Triple (f c) (P c) (Q c) E from fun c => key _ c rfl
  intro w
  induction w using hwf.induction with
  | _ w ih =>
    intro c hc
    rw [hunfold]
    exact hbody c fun c' => ⟨ofProp_meet_le_left fun hlt => (ih _ (hc ▸ hlt) c' rfl).le_wp⟩

/-- **Total correctness of a recursive function**: `rec_total_wf` with a `Nat` measure `μ` on
calls. -/
theorem rec_total {f : C → m R} {F : (C → m R) → C → m R} (hunfold : ∀ c, f c = F f c)
    (P : C → Pred) (Q : C → R → Pred) (μ : C → Nat) {E : EPred}
    (hbody : ∀ c, (∀ c', Triple (f c') (⌜μ c' < μ c⌝ ⊓ P c') (Q c') E) →
      Triple (F f c) (P c) (Q c) E) :
    ∀ c, Triple (f c) (P c) (Q c) E :=
  rec_total_wf Nat.lt_wfRel.wf hunfold P Q μ hbody

end

end FVM
