import FVM.Core.Iter
import FVM.Core.Logic.Admissible

/-!
# Floyd rules for `iter` (docs: program-logic layer, "FVM.Core.Logic.Floyd")

The loop operator `iter step` (`FVM.Core.Iter`) is proved correct from a per-step triple, in two
ways that differ only in the divergence postcondition
(docs: program-logic layer, "Partial and total correctness"):

* `iter_partial` — **partial correctness, no measure.** An invariant `I` on loop states, preserved
  by `step` along `.inl` and implying `Q` along `.inr`, gives the triple of the loop. Proved by
  fixpoint induction, so it needs the triple to be admissible: the divergence postcondition must
  accept divergence (`PartialWP`, `FVM.Core.Logic.Admissible`).
* `iter_total_ghost_wf` — **total correctness, with a ghost measure.** The invariant `Inv s n` is
  indexed by a value of a type `W` with a well-founded relation `rel`, and every `.inl` edge reaches
  it at an index `n'` with `rel n' n`, `n` the current one (an `⨆` over indices). Proved by
  well-founded induction on the index and the unfolding equation `iter_unfold`, which holds of any
  fixpoint: no admissibility, so any exception postcondition, `False` on divergence included.
  `iter_total_ghost` is its case at `Nat`'s order.
* `iter_total_wf` — **total correctness, with a measure.** The step must also decrease a measure on
  the loop state along `.inl`, into a type with a well-founded relation:
  `iter_total_ghost_wf` with the measure as the index. `iter_total` is its case at `Nat`'s order;
  `Measure.lexNat` (`FVM.Core.Logic.Measure`) orders pairs lexicographically.
* `iter_total_variant` — **total correctness, with a measure that reads the assertions.** The
  measure is a `Std.WP.Variant` on loop states, whose value may depend on the monad's state:
  `iter_total_ghost_wf` with the index pinned by the measure, so a back edge asks a decrease and no
  index. Its assertion lattice must distribute meets over joins (`PreservesSup`).

All are stated as `Triple`s for any `WPMonad m Pred EPred`, so they hold for any monad built from
the transformers `ReaderT`/`ExceptT`/`StateT` over `Option` or any other base with a `WPMonad`
instance (such as `ReaderT ρ (ExceptT ε (StateT σ Option))`), and for the block monad `BM`. The
measure of `iter_total` is a `Nat` function of the loop state, and its decrease is the assertion
`⌜μ s' < μ s⌝` met in the step's postcondition; that of `iter_total_wf` is `⌜rel (μ s') (μ s)⌝`.
A loop whose decreasing quantity is held in the monad's state or read from the reader value still
fits when it is copied into the loop state, or when the contract fixes it as a ghost value at
entry and the invariant relates it to the state. A measure that must read state the loop itself
writes is the index of `iter_total_ghost`: the invariant at `n` says that the measure is `n`, as
the `Variant` of Std's `Spec.repeatM`, an assertion, does.

The per-step premise is a `Triple` of `step s`, so `vcgen` produces it: one VC per edge of the step.
Std's own loop rules are total only (they take a `Variant`); `iter_partial` is the measure-free rule
they lack.

**As `vcgen` specs.** `Spec.iter_partial` is registered (`@[spec low]`): `vcgen` on `iter step s`
leaves the invariant as a hole of type `LoopInv`, filled by `vcgen invariants | inv1 => …` as for a
Std `while` loop, then emits the entry VC, the divergence side condition, and the step's VCs.
`Spec.iter_total` is not registered (a loop has one spec at a time); pass it explicitly,
`vcgen [Spec.iter_total] invariants | inv1 => … | inv2 => μ`, to get the decrease `μ s' < μ s` as a
VC on each back edge, or `vcgen [Spec.iter_total_wf hwf]` with the relation's well-foundedness for
the decrease `rel (μ s') (μ s)`. For a measure held in the monad's state, `Spec.iter_total_variant`
takes a `Variant` as its second hole (`| inv2 => .ofMeasure fun (s : S) (o : O) (st : St) => …`, the
binders typed), and the `grind` lemmas `evalsTo_ofMeasure_eq_1` to `evalsTo_ofMeasure_eq_4` and
`evalsBelow_ofMeasure_eq_1` to `evalsBelow_ofMeasure_eq_4` let `grind` read its VCs, with no step
before it. `Spec.iter_total_ghost_wf` and `Spec.iter_total_ghost` take the indexed invariant as a
hole, and leave at the entry and on each back edge a join over indices, which neither `vcgen` (it
splits a join only in a precondition) nor `grind` opens: the proof unfolds the joins with
`simp only [iSup_apply, iSup_prop_eq_exists, meet_apply_2, CompleteLattice.ofProp_apply_2] at *` for
assertions over two state arguments (over another number, the lemmas of that number: `meet_apply_1`
to `meet_apply_4`, and Std's `CompleteLattice.ofProp_apply_1` to `CompleteLattice.ofProp_apply_5`)
and gives their witnesses, which `exists_eq_right` and its variants find when an equation of the
invariant pins the index. An index that the state pins is the value of a `Variant`, whose form
leaves no join. Their step postconditions are spelled as a `match` on the step's result, which
`vcgen` reduces at a literal `.inl`/`.inr`; the rules use the same spelling, so applying a rule
directly or through its spec gives the same VCs.

**Credits.** Invariants at cut points, one verification condition per edge, and termination measures
are Floyd's (1967). `iter_partial` follows Velvet's `forInLoop_partial`, and partial and total
correctness as a choice of divergence postcondition, with a total rule valid in any monad, follow
Loom (Gladshtein et al., 2026). `iter_total` and its holes follow `Std.WP`'s `Spec.repeatM`, with a
`Nat` measure on loop states, and `iter_total_variant` takes `Spec.repeatM`'s `Variant` itself; a
measure into a well-founded order is Floyd's
(docs: credits, "The program-logic layer"). `iter_total` and the lemmas on `Variant.ofMeasure`
adapt Lean 4's `src/Std/WP/Triple/SpecLemmas.lean` (v4.35.0), Copyright (c) 2025 Lean FRO LLC,
under the Apache License 2.0 (the repository's `LICENSE`).
-/

open Lean.Order Std.WP

namespace FVM

section
variable {m : Type → Type} [Monad m] {Pred EPred : Type} [Assertion Pred] [Assertion EPred]
  [WPMonad m Pred EPred]

/-- One unfolding of a loop: a step triple, with the continuation `X` correct from every
invariant state, gives the triple of `step s >>= kont X`. Used by `iter_partial`. -/
theorem triple_step_kont {S R : Type} {step : S → m (S ⊕ R)} {X : S → m R} {s : S}
    {P : Pred} {I : S → Pred} {Q : R → Pred} {E : EPred}
    (hstep : Triple (step s) P (fun r => match r with | .inl s' => I s' | .inr r => Q r) E)
    (hX : ∀ s', Triple (X s') (I s') Q E) :
    Triple (step s >>= kont X) P Q E :=
  Triple.bind _ _ _ hstep fun
    | .inl s' => hX s'
    | .inr r => Triple.pure r PartialOrder.rel_refl

variable [∀ α, CCPO (m α)] [MonoBind m]

/-- **Floyd rule, partial correctness.** An invariant preserved by every step gives the triple of
the loop, for any exception postcondition that accepts divergence from invariant states. Proved by
fixpoint induction on `iter` (`iter.fixpoint_induct`), with the triple admissible by `PartialWP`.
After Velvet's `forInLoop_partial` (docs: credits, "The program-logic layer"). -/
theorem iter_partial {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK] {S R : Type}
    {step : S → m (S ⊕ R)} (I : S → Pred) {Q : R → Pred} {E : EPred}
    (hdiv : ∀ s, divOK (I s) E)
    (hstep : ∀ s, Triple (step s) (I s) (fun r => match r with
      | .inl s' => I s'
      | .inr r => Q r) E) :
    ∀ s, Triple (iter step s) (I s) Q E := by
  refine iter.fixpoint_induct step (fun X => ∀ s, Triple (X s) (I s) Q E)
    (admissible_triple_fun I (fun _ => Q) E hdiv) fun X ih s => ?_
  exact triple_step_kont (hstep s) ih

-- `ofProp_meet_le_left` is deprecated from Lean v4.36 (for `CompleteLattice.ofProp_meet_le`,
-- absent from v4.35): no name serves both, so the proofs keep the old one. At the bump to v4.36,
-- switch to the new name and remove these options: they would also hide any later deprecation
-- here.
set_option linter.deprecated false in
/-- **Floyd rule, total correctness, with a ghost measure.** Provisional. An invariant `Inv s n`
indexed by a value of a type `W` with a well-founded relation `rel`; from `Inv s n` the step returns
in `Q` or reaches the invariant at some index `n'` with `rel n' n`, an `⨆` over the indices in the
assertion lattice. The index is a ghost: it may depend on anything the assertions read, which a
measure on the loop state cannot. Any exception postcondition, in particular `False` on
divergence: the triple is not admissible, so the proof is well-founded induction on the index and
`iter_unfold`. Every total loop rule derives from it. -/
theorem iter_total_ghost_wf {S R W : Type} {step : S → m (S ⊕ R)} {rel : W → W → Prop}
    (hwf : WellFounded rel) (Inv : S → W → Pred) {Q : R → Pred} {E : EPred}
    (hstep : ∀ s n, Triple (step s) (Inv s n) (fun r => match r with
      | .inl s' => ⨆ n', ⌜rel n' n⌝ ⊓ Inv s' n'
      | .inr r => Q r) E) :
    ∀ s n, Triple (iter step s) (Inv s n) Q E := by
  intro s n
  induction n using hwf.induction generalizing s with
  | _ n ih =>
    rw [iter_unfold]
    refine Triple.bind _ _ _ (hstep s n) fun
      | .inl s' => ⟨iSup_le _ _ fun n' => ofProp_meet_le_left fun hlt => (ih n' hlt s').le_wp⟩
      | .inr r => Triple.pure r PartialOrder.rel_refl

/-- **Floyd rule, total correctness, with a ghost `Nat` measure**: `iter_total_ghost_wf` at `Nat`'s
order, the index of the invariant at the next state smaller than `n`. Provisional. -/
theorem iter_total_ghost {S R : Type} {step : S → m (S ⊕ R)} (Inv : S → Nat → Pred)
    {Q : R → Pred} {E : EPred}
    (hstep : ∀ s n, Triple (step s) (Inv s n) (fun r => match r with
      | .inl s' => ⨆ n', ⌜n' < n⌝ ⊓ Inv s' n'
      | .inr r => Q r) E) :
    ∀ s n, Triple (iter step s) (Inv s n) Q E :=
  iter_total_ghost_wf Nat.lt_wfRel.wf Inv hstep

set_option linter.deprecated false in
/-- **Floyd rule, total correctness, with a well-founded measure.** As `iter_partial`, plus a
measure `μ` on loop states into a type `W` with a well-founded relation `rel` (a lexicographic
order, `Measure.lexNat`; `Nat`'s order, `iter_total`), that decreases along every `.inl` edge. Any
exception postcondition, in particular `False` on divergence: `iter_total_ghost_wf` with the index
the measure, `⌜μ s = n⌝ ⊓ I s`. -/
theorem iter_total_wf {S R W : Type} {step : S → m (S ⊕ R)} {rel : W → W → Prop}
    (hwf : WellFounded rel) (I : S → Pred) (μ : S → W) {Q : R → Pred} {E : EPred}
    (hstep : ∀ s, Triple (step s) (I s) (fun r => match r with
      | .inl s' => ⌜rel (μ s') (μ s)⌝ ⊓ I s'
      | .inr r => Q r) E) :
    ∀ s, Triple (iter step s) (I s) Q E := by
  refine fun s => ⟨Triple.entails_wp_of_pre
    (iter_total_ghost_wf hwf (fun s n => ⌜μ s = n⌝ ⊓ I s) (fun s n => ⟨ofProp_meet_le_left fun hn =>
      Triple.entails_wp_of_post (hstep s) fun r => ?_⟩) s (μ s))
    (le_meet _ _ _ (le_ofProp _ _ rfl) PartialOrder.rel_refl)⟩
  cases r with
  | inl s' =>
    refine ofProp_meet_le_left fun hlt => ?_
    show I s' ⊑ ⨆ n', ⌜rel n' n⌝ ⊓ (⌜μ s' = n'⌝ ⊓ I s')
    exact le_iSup_of_le (μ s') (le_meet _ _ _ (le_ofProp _ _ (hn ▸ hlt))
      (le_meet _ _ _ (le_ofProp _ _ rfl) PartialOrder.rel_refl))
  | inr r => exact PartialOrder.rel_refl

/-- **Floyd rule, total correctness.** As `iter_partial`, plus a `Nat` measure `μ` on loop
states that decreases along every `.inl` edge. Any exception postcondition, in particular `False`
on divergence: `iter_total_wf` at `Nat`'s order. After `Std.WP`'s `Spec.repeatM`
(docs: credits, "The program-logic layer"). -/
theorem iter_total {S R : Type} {step : S → m (S ⊕ R)} (I : S → Pred) (μ : S → Nat)
    {Q : R → Pred} {E : EPred}
    (hstep : ∀ s, Triple (step s) (I s) (fun r => match r with
      | .inl s' => ⌜μ s' < μ s⌝ ⊓ I s'
      | .inr r => Q r) E) :
    ∀ s, Triple (iter step s) (I s) Q E :=
  iter_total_wf Nat.lt_wfRel.wf I μ hstep

/-! ## As `vcgen` specs -/

/-! Fixed-arity `meet_apply` at a lattice tower ending in `Prop`, in the manner of Std's
`CompleteLattice.ofProp_apply_1` to `CompleteLattice.ofProp_apply_5`: the back-edge postcondition of
`Spec.iter_total`, `⌜μ s' < μ s⌝ ⊓ I s'`, reaches a VC already applied to the state arguments, where
`vcgen`'s lattice splitter no longer sees it. On Lean v4.35 `grind` does not split it with Std's
`meet_apply` beyond one argument. `meet_eq_and_1` to `meet_eq_and_4` are the unapplied form, a
`grind =` lemma on the pattern `P ⊓ Q`; `grind` beta-reduces its right side at the applied VC. The
applied forms `meet_apply_1` to `meet_apply_4` are `simp` lemmas only: from v4.36, Std's
`grind norm` set (`meet_apply`, `meet_prop_eq_and`) rewrites an applied meet before E-matching, so
an applied left side is no longer a `grind` pattern. -/

/-- The meet of one-argument assertions (one `StateT` or `ReaderT` transformer) is their
pointwise conjunction. A `grind` rewrite on the unapplied meet, so that `grind` splits the
back-edge postcondition `⌜μ s' < μ s⌝ ⊓ I s'` once `vcgen` has applied it to the state. -/
@[grind =] theorem meet_eq_and_1 {σ₁ : Type} (P Q : σ₁ → Prop) :
    P ⊓ Q = fun s₁ => P s₁ ∧ Q s₁ := by funext; simp
/-- `meet_eq_and_1` with two arguments: one per `StateT` or `ReaderT` transformer, as in the
monad `ReaderT ρ (ExceptT ε (StateT σ Option))`. -/
@[grind =] theorem meet_eq_and_2 {σ₁ σ₂ : Type} (P Q : σ₁ → σ₂ → Prop) :
    P ⊓ Q = fun s₁ s₂ => P s₁ s₂ ∧ Q s₁ s₂ := by funext; simp
/-- `meet_eq_and_1` with three arguments: three `StateT` or `ReaderT` transformers. -/
@[grind =] theorem meet_eq_and_3 {σ₁ σ₂ σ₃ : Type} (P Q : σ₁ → σ₂ → σ₃ → Prop) :
    P ⊓ Q = fun s₁ s₂ s₃ => P s₁ s₂ s₃ ∧ Q s₁ s₂ s₃ := by funext; simp
/-- `meet_eq_and_1` with four arguments: four `StateT` or `ReaderT` transformers, the largest
arity with a ground form. -/
@[grind =] theorem meet_eq_and_4 {σ₁ σ₂ σ₃ σ₄ : Type} (P Q : σ₁ → σ₂ → σ₃ → σ₄ → Prop) :
    P ⊓ Q = fun s₁ s₂ s₃ s₄ => P s₁ s₂ s₃ s₄ ∧ Q s₁ s₂ s₃ s₄ := by funext; simp

/-- The meet of one-argument assertions, applied, is the conjunction: `meet_eq_and_1` at a state,
as a `simp` lemma. -/
@[simp] theorem meet_apply_1 {σ₁ : Type} (P Q : σ₁ → Prop) (s₁ : σ₁) :
    (P ⊓ Q) s₁ = (P s₁ ∧ Q s₁) := by simp
/-- `meet_apply_1` with two arguments: one per `StateT` or `ReaderT` transformer, as in the
monad `ReaderT ρ (ExceptT ε (StateT σ Option))`. -/
@[simp] theorem meet_apply_2 {σ₁ σ₂ : Type} (P Q : σ₁ → σ₂ → Prop) (s₁ : σ₁) (s₂ : σ₂) :
    (P ⊓ Q) s₁ s₂ = (P s₁ s₂ ∧ Q s₁ s₂) := by simp
/-- `meet_apply_1` with three arguments: three `StateT` or `ReaderT` transformers. -/
@[simp] theorem meet_apply_3 {σ₁ σ₂ σ₃ : Type} (P Q : σ₁ → σ₂ → σ₃ → Prop) (s₁ : σ₁)
    (s₂ : σ₂) (s₃ : σ₃) : (P ⊓ Q) s₁ s₂ s₃ = (P s₁ s₂ s₃ ∧ Q s₁ s₂ s₃) := by simp
/-- `meet_apply_1` with four arguments: four `StateT` or `ReaderT` transformers, the largest arity
with a ground form. -/
@[simp] theorem meet_apply_4 {σ₁ σ₂ σ₃ σ₄ : Type} (P Q : σ₁ → σ₂ → σ₃ → σ₄ → Prop)
    (s₁ : σ₁) (s₂ : σ₂) (s₃ : σ₃) (s₄ : σ₄) :
    (P ⊓ Q) s₁ s₂ s₃ s₄ = (P s₁ s₂ s₃ s₄ ∧ Q s₁ s₂ s₃ s₄) := by simp

/-- A loop invariant, as the invariant type `vcgen invariants` fills. -/
@[spec_invariant_type] def LoopInv (S Pred : Type) := S → Pred

/-- A loop measure, as the invariant type `vcgen invariants` fills. -/
@[spec_invariant_type] def LoopMeasure (S : Type) := S → Nat

/-- A loop measure into a type with a well-founded relation, as the invariant type
`vcgen invariants` fills. -/
@[spec_invariant_type] def LoopMeasureWF (S W : Type) := S → W

/-- Provisional: `iter_partial` as a `vcgen` spec, with the invariant as a hole. -/
@[spec low] theorem Spec.iter_partial {divOK : Pred → EPred → Prop}
    [PartialWP m Pred EPred divOK] {S R : Type} (step : S → m (S ⊕ R)) (s : S) (Q : R → Pred)
    (E : EPred) (I : LoopInv S Pred) (hdiv : ∀ s, divOK (I s) E)
    (hstep : ∀ s, Triple (step s) (I s) (fun r => match r with
      | .inl s' => I s'
      | .inr r => Q r) E) :
    Triple (iter step s) (I s) Q E :=
  FVM.iter_partial I hdiv hstep s

/-- `iter_total` as a `vcgen` spec, with the invariant and the measure as holes; pass it
explicitly (`vcgen [Spec.iter_total]`). -/
theorem Spec.iter_total {S R : Type} (step : S → m (S ⊕ R)) (s : S) (Q : R → Pred) (E : EPred)
    (I : LoopInv S Pred) (μ : LoopMeasure S)
    (hstep : ∀ s, Triple (step s) (I s) (fun r => match r with
      | .inl s' => ⌜μ s' < μ s⌝ ⊓ I s'
      | .inr r => Q r) E) :
    Triple (iter step s) (I s) Q E :=
  FVM.iter_total I μ hstep s

/-- `iter_total_wf` as a `vcgen` spec, with the invariant and the measure as holes; pass it
explicitly with the relation's well-foundedness (`vcgen [Spec.iter_total_wf hwf]`). -/
theorem Spec.iter_total_wf {S R W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (step : S → m (S ⊕ R)) (s : S) (Q : R → Pred) (E : EPred) (I : LoopInv S Pred)
    (μ : LoopMeasureWF S W)
    (hstep : ∀ s, Triple (step s) (I s) (fun r => match r with
      | .inl s' => ⌜rel (μ s') (μ s)⌝ ⊓ I s'
      | .inr r => Q r) E) :
    Triple (iter step s) (I s) Q E :=
  FVM.iter_total_wf hwf I μ hstep s

/-- Provisional: a loop invariant indexed by a ghost: the invariant type that `vcgen invariants`
fills in the ghost forms, and the invariant of a `ghost` entry of `lvcgen`
(`FVM.Core.Memory.VCGen`). -/
@[spec_invariant_type] def GhostLoopInv (S W Pred : Type) := S → W → Pred

/-- Provisional: `iter_total_ghost_wf` as a `vcgen` spec, with the indexed invariant as a hole. Its
precondition is the invariant at some index, `⨆ n, Inv s n`, so `vcgen` leaves the entry VC
`P ⊑ ⨆ n, Inv s n`, and on each back edge the join `⨆ n', ⌜rel n' n⌝ ⊓ Inv s' n'`, which neither
`vcgen` nor `grind` opens.
`simp only [iSup_apply, iSup_prop_eq_exists, meet_apply_2, CompleteLattice.ofProp_apply_2] at *`
(for assertions over two state arguments; over another number, the lemmas of that number) unfolds
them to existentials over indices, whose witnesses the proof gives (`exists_eq_right` when the
invariant pins the index by an equation). Pass it explicitly
(`vcgen [Spec.iter_total_ghost_wf hwf]`). -/
theorem Spec.iter_total_ghost_wf {S R W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (step : S → m (S ⊕ R)) (s : S) (Q : R → Pred) (E : EPred) (Inv : GhostLoopInv S W Pred)
    (hstep : ∀ s n, Triple (step s) (Inv s n) (fun r => match r with
      | .inl s' => ⨆ n', ⌜rel n' n⌝ ⊓ Inv s' n'
      | .inr r => Q r) E) :
    Triple (iter step s) (⨆ n, Inv s n) Q E :=
  ⟨iSup_le _ _ fun n => (FVM.iter_total_ghost_wf hwf Inv hstep s n).le_wp⟩

/-- Provisional: `iter_total_ghost` as a `vcgen` spec: `Spec.iter_total_ghost_wf` at `Nat`'s
order. -/
theorem Spec.iter_total_ghost {S R : Type} (step : S → m (S ⊕ R)) (s : S) (Q : R → Pred)
    (E : EPred) (Inv : GhostLoopInv S Nat Pred)
    (hstep : ∀ s n, Triple (step s) (Inv s n) (fun r => match r with
      | .inl s' => ⨆ n', ⌜n' < n⌝ ⊓ Inv s' n'
      | .inr r => Q r) E) :
    Triple (iter step s) (⨆ n, Inv s n) Q E :=
  Spec.iter_total_ghost_wf Nat.lt_wfRel.wf step s Q E Inv hstep

/-! ## A measure that reads the assertions -/

/-! Fixed-arity forms of `Std.WP`'s lemmas on `Variant.ofMeasure`, unapplied, in the manner of
`meet_eq_and_1` to `meet_eq_and_4`: `vcgen` leaves `μ.EvalsTo s n ⊓ I s` applied to the states, and
when `I s` is a constant assertion `grind` drops it before Std's applied forms
`evalsTo_ofMeasure_apply_1` to `evalsTo_ofMeasure_apply_5` can match. As `grind =` rewrites on the
unapplied assertion, `grind` reads the measure's equation and its decrease whatever the invariant.
-/

/-- The measure at `a` is `n`, as a one-argument assertion: the equation, at every state. -/
@[grind =] theorem evalsTo_ofMeasure_eq_1 {α σ₁ γ : Type} [WellFoundedRelation γ]
    (f : α → σ₁ → γ) (a : α) (n : γ) :
    (Variant.ofMeasure (Pred := σ₁ → Prop) f).EvalsTo a n = fun s₁ => f a s₁ = n := by
  funext; simp
/-- `evalsTo_ofMeasure_eq_1` with two arguments. -/
@[grind =] theorem evalsTo_ofMeasure_eq_2 {α σ₁ σ₂ γ : Type} [WellFoundedRelation γ]
    (f : α → σ₁ → σ₂ → γ) (a : α) (n : γ) :
    (Variant.ofMeasure (Pred := σ₁ → σ₂ → Prop) f).EvalsTo a n = fun s₁ s₂ => f a s₁ s₂ = n := by
  funext; simp
/-- `evalsTo_ofMeasure_eq_1` with three arguments. -/
@[grind =] theorem evalsTo_ofMeasure_eq_3 {α σ₁ σ₂ σ₃ γ : Type} [WellFoundedRelation γ]
    (f : α → σ₁ → σ₂ → σ₃ → γ) (a : α) (n : γ) :
    (Variant.ofMeasure (Pred := σ₁ → σ₂ → σ₃ → Prop) f).EvalsTo a n =
      fun s₁ s₂ s₃ => f a s₁ s₂ s₃ = n := by
  funext; simp
/-- `evalsTo_ofMeasure_eq_1` with four arguments. -/
@[grind =] theorem evalsTo_ofMeasure_eq_4 {α σ₁ σ₂ σ₃ σ₄ γ : Type} [WellFoundedRelation γ]
    (f : α → σ₁ → σ₂ → σ₃ → σ₄ → γ) (a : α) (n : γ) :
    (Variant.ofMeasure (Pred := σ₁ → σ₂ → σ₃ → σ₄ → Prop) f).EvalsTo a n =
      fun s₁ s₂ s₃ s₄ => f a s₁ s₂ s₃ s₄ = n := by
  funext; simp

/-- The measure at `a` is below `n`, for a `Nat` measure, as a one-argument assertion: the
decrease, at every state. -/
@[grind =] theorem evalsBelow_ofMeasure_eq_1 {α σ₁ : Type} (f : α → σ₁ → Nat) (a : α) (n : Nat) :
    (Variant.ofMeasure (Pred := σ₁ → Prop) f).EvalsBelow a n = fun s₁ => f a s₁ < n := by
  funext; simp
/-- `evalsBelow_ofMeasure_eq_1` with two arguments. -/
@[grind =] theorem evalsBelow_ofMeasure_eq_2 {α σ₁ σ₂ : Type} (f : α → σ₁ → σ₂ → Nat) (a : α)
    (n : Nat) :
    (Variant.ofMeasure (Pred := σ₁ → σ₂ → Prop) f).EvalsBelow a n = fun s₁ s₂ => f a s₁ s₂ < n := by
  funext; simp
/-- `evalsBelow_ofMeasure_eq_1` with three arguments. -/
@[grind =] theorem evalsBelow_ofMeasure_eq_3 {α σ₁ σ₂ σ₃ : Type} (f : α → σ₁ → σ₂ → σ₃ → Nat)
    (a : α) (n : Nat) :
    (Variant.ofMeasure (Pred := σ₁ → σ₂ → σ₃ → Prop) f).EvalsBelow a n =
      fun s₁ s₂ s₃ => f a s₁ s₂ s₃ < n := by
  funext; simp
/-- `evalsBelow_ofMeasure_eq_1` with four arguments. -/
@[grind =] theorem evalsBelow_ofMeasure_eq_4 {α σ₁ σ₂ σ₃ σ₄ : Type}
    (f : α → σ₁ → σ₂ → σ₃ → σ₄ → Nat) (a : α) (n : Nat) :
    (Variant.ofMeasure (Pred := σ₁ → σ₂ → σ₃ → σ₄ → Prop) f).EvalsBelow a n =
      fun s₁ s₂ s₃ s₄ => f a s₁ s₂ s₃ s₄ < n := by
  funext; simp

/-- **Floyd rule, total correctness, with a measure that reads the assertions.** As
`iter_total_wf`, with the measure a `Std.WP.Variant` on loop states: `μ.EvalsTo s n` is the
assertion that the measure at `s` is `n`, so the measure may read the monad's state, as
`Variant.ofMeasure fun (s : S) (o : O) (st : St) => …` does, where a measure on loop states cannot.
The step entered at the value `n` reaches the invariant at a smaller value, `μ.EvalsBelow s' n`. The
ghost measure of `iter_total_ghost_wf` with the index pinned by the measure, so the back edge asks a
decrease and no witness; the assertion lattice must distribute meets over joins (`PreservesSup`), as
`Prop` and its function lattices do. The rule fixes the variant's universes: a lemma that applies it
writes the measure's type `Variant.{0, 0, 0} S Pred`. After `Std.WP`'s `Spec.repeatM`. -/
theorem iter_total_variant [∀ P : Pred, PreservesSup (meet P)] {S R : Type}
    {step : S → m (S ⊕ R)} (I : S → Pred) (μ : Variant.{0, 0, 0} S Pred) {Q : R → Pred}
    {E : EPred}
    (hstep : ∀ s (n : μ.γ), Triple (step s) (μ.EvalsTo s n ⊓ I s) (fun r => match r with
      | .inl s' => μ.EvalsBelow s' n ⊓ I s'
      | .inr r => Q r) E) :
    ∀ s, Triple (iter step s) (I s) Q E := by
  have key := iter_total_ghost_wf μ.wf (fun s n => μ.EvalsTo s n ⊓ I s) fun s n =>
    ⟨WP.wp_consequence_le _ _ _ _ (fun r => match r with
      | .inl s' => iSup_meet_le fun n' => by
          rw [meet_comm (P := μ.EvalsTo s' n'), meet_assoc]
          exact le_iSup_of_le n' PartialOrder.rel_refl
      | .inr _ => PartialOrder.rel_refl) (hstep s n).le_wp⟩
  exact fun s => ⟨μ.le_of_total_le s (iSup_le _ _ fun n => (key s n).le_wp)⟩

/-- `iter_total_variant` as a `vcgen` spec, with the invariant and the `Variant` as holes:
`vcgen [Spec.iter_total_variant] invariants | inv1 => I | inv2 => .ofMeasure fun s … => …`. The VCs
read `μ.EvalsTo` and `μ.EvalsBelow` of `Variant.ofMeasure` at the state, which `grind` reads through
the lemmas on `Variant.ofMeasure`, `Std.WP`'s and `evalsTo_ofMeasure_eq_1` to
`evalsTo_ofMeasure_eq_4` and `evalsBelow_ofMeasure_eq_1` to `evalsBelow_ofMeasure_eq_4`, as an
equation and a decrease. The binders of the measure's function need their types written out
(`fun (s : S) (o : O) (st : St) => …`). -/
theorem Spec.iter_total_variant [∀ P : Pred, PreservesSup (meet P)] {S R : Type}
    (step : S → m (S ⊕ R)) (s : S) (Q : R → Pred) (E : EPred) (I : LoopInv S Pred)
    (μ : Variant.{0, 0, 0} S Pred)
    (hstep : ∀ s (n : μ.γ), Triple (step s) (μ.EvalsTo s n ⊓ I s) (fun r => match r with
      | .inl s' => μ.EvalsBelow s' n ⊓ I s'
      | .inr r => Q r) E) :
    Triple (iter step s) (I s) Q E :=
  FVM.iter_total_variant I μ hstep s

end

end FVM
