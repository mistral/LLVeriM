import FVM.Core.Machine.Frame
import FVM.Core.Logic.Contracts

/-!
# Contracts of the big-step call (docs: machine layer, "FVM.Core.Machine.Contracts")

The recursion rules of `FVM.Core.Logic.Calls` and `FVM.Core.Logic.Contracts` instantiated at the
big-step call `callBig F` of any frame semantics `F`, through its fixpoint induction
(`callBig_induct`) and its unfolding (`callBig_unfold`) (docs: machine layer, "Contracts on the big
step"). A family of contracts on calls holds of `callBig F` when every callee's activation, its
frame set up by `F.init` and run by the big step, meets it with the calls inside assumed to:

* `callBig_rec_partial`: partial correctness, with the contract of every call inside as the
  induction hypothesis (the activation run at an approximation `X` of the meaning of calls);
* `callBig_rec_partial_ghost`: the same for contracts indexed by a ghost as well as by the call,
  such as the caller's state, so that a postcondition can relate the final state to it;
* `callBig_rec_total_wf`: total correctness, with a measure on calls into a type with a
  well-founded relation, whose decrease is a verification condition at each call;
  `callBig_rec_total`, its case with a `Nat` measure;
* `callBig_rec_total_ghost_wf`: total correctness for contracts indexed by a ghost, with a measure
  on the call and the ghost; `callBig_rec_total_ghost`, its case with a `Nat` measure. Passed to
  `vcgen`, the assumed contracts serve a call whose ghost differs from the caller's when an
  equation of the callee's precondition unifies with the state at the call; otherwise the proof
  passes the instance, `vcgen [ih c g']`;
* `callBig_rec_total_variant`: total correctness with a measure on calls that reads the
  assertions, a `Std.WP.Variant`, such as a counter in memory that bounds the recursion.
-/

open Lean.Order Std.WP

namespace FVM

section
variable {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m] {Pred EPred : Type}
  [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred] {C Fr R : Type}

/-- **Contracts of the big-step call, partial correctness**: a family of contracts on calls holds
of `callBig F` if every activation meets it when the calls inside are assumed to
(`rec_partial` at `callBig_induct`). -/
theorem callBig_rec_partial {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK]
    (F : FrameSem m C Fr R) (P : C → Pred) (Q : C → R → Pred) {E : EPred}
    (hdiv : ∀ c, divOK (P c) E)
    (hbody : ∀ X : C → m R, (∀ c, Triple (X c) (P c) (Q c) E) →
      ∀ c, Triple (F.init c >>= iter (bigStep F X)) (P c) (Q c) E) :
    ∀ c, Triple (callBig F c) (P c) (Q c) E :=
  rec_partial (callBig_induct F) P Q hdiv hbody

/-- **Contracts of the big-step call indexed by a ghost**, partial correctness: the induction
hypothesis holds for every ghost (`rec_partial_ghost` at `callBig_induct`). Provisional. -/
theorem callBig_rec_partial_ghost {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK]
    {G : Type} (F : FrameSem m C Fr R) (P : C → G → Pred) (Q : C → G → R → Pred) {E : EPred}
    (hdiv : ∀ c g, divOK (P c g) E)
    (hbody : ∀ X : C → m R, (∀ c g, Triple (X c) (P c g) (Q c g) E) →
      ∀ c g, Triple (F.init c >>= iter (bigStep F X)) (P c g) (Q c g) E) :
    ∀ c g, Triple (callBig F c) (P c g) (Q c g) E :=
  rec_partial_ghost (callBig_induct F) P Q hdiv hbody

/-- **Contracts of the big-step call, total correctness**: the same with a `Nat` measure on calls
that decreases at every call, as a call-site VC (`rec_total` at `callBig_unfold`); any divergence
postcondition. -/
theorem callBig_rec_total (F : FrameSem m C Fr R) (P : C → Pred) (Q : C → R → Pred)
    (μ : C → Nat) {E : EPred}
    (hbody : ∀ c, (∀ c', Triple (callBig F c') (⌜μ c' < μ c⌝ ⊓ P c') (Q c') E) →
      Triple (F.init c >>= iter (bigStep F (callBig F))) (P c) (Q c) E) :
    ∀ c, Triple (callBig F c) (P c) (Q c) E :=
  rec_total (F := fun X c => F.init c >>= iter (bigStep F X)) (fun c => callBig_unfold F c)
    P Q μ hbody

/-- **Contracts of the big-step call, total correctness, with a well-founded measure**:
`callBig_rec_total` with a measure on calls into a type with a well-founded relation
(`rec_total_wf` at `callBig_unfold`), such as a lexicographic order (`Measure.lexNat`). -/
theorem callBig_rec_total_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (F : FrameSem m C Fr R) (P : C → Pred) (Q : C → R → Pred) (μ : C → W) {E : EPred}
    (hbody : ∀ c, (∀ c', Triple (callBig F c') (⌜rel (μ c') (μ c)⌝ ⊓ P c') (Q c') E) →
      Triple (F.init c >>= iter (bigStep F (callBig F))) (P c) (Q c) E) :
    ∀ c, Triple (callBig F c) (P c) (Q c) E :=
  rec_total_wf (F := fun X c => F.init c >>= iter (bigStep F X)) hwf
    (fun c => callBig_unfold F c) P Q μ hbody

/-- **Contracts of the big-step call indexed by a ghost, total correctness, with a well-founded
measure**: a family of contracts on calls and ghosts, such as the caller's state, holds of
`callBig F` when every activation meets it assuming it at the calls and ghosts of smaller measure
(`rec_total_ghost_wf` at `callBig_unfold`). Provisional. Any divergence postcondition. -/
theorem callBig_rec_total_ghost_wf {G W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (F : FrameSem m C Fr R) (P : C → G → Pred) (Q : C → G → R → Pred) (μ : C → G → W) {E : EPred}
    (hbody : ∀ c g, (∀ c' g', Triple (callBig F c') (⌜rel (μ c' g') (μ c g)⌝ ⊓ P c' g') (Q c' g')
      E) → Triple (F.init c >>= iter (bigStep F (callBig F))) (P c g) (Q c g) E) :
    ∀ c g, Triple (callBig F c) (P c g) (Q c g) E :=
  rec_total_ghost_wf (F := fun X c => F.init c >>= iter (bigStep F X)) hwf
    (fun c => callBig_unfold F c) P Q μ hbody

/-- **Contracts of the big-step call indexed by a ghost, total correctness**:
`callBig_rec_total_ghost_wf` with a `Nat` measure on calls and ghosts. Provisional. -/
theorem callBig_rec_total_ghost {G : Type} (F : FrameSem m C Fr R) (P : C → G → Pred)
    (Q : C → G → R → Pred) (μ : C → G → Nat) {E : EPred}
    (hbody : ∀ c g, (∀ c' g', Triple (callBig F c') (⌜μ c' g' < μ c g⌝ ⊓ P c' g') (Q c' g') E) →
      Triple (F.init c >>= iter (bigStep F (callBig F))) (P c g) (Q c g) E) :
    ∀ c g, Triple (callBig F c) (P c g) (Q c g) E :=
  callBig_rec_total_ghost_wf Nat.lt_wfRel.wf F P Q μ hbody

/-- **Contracts of the big-step call, total correctness, with a measure that reads the
assertions**: `callBig_rec_total_wf` with the measure a `Std.WP.Variant` on calls, which may read
the monad's state, such as a counter in memory that bounds the recursion (`rec_total_variant` at
`callBig_unfold`). The activation entered at `c` with the measure at `n` assumes the contracts of
the calls whose measure, read at the call, is below `n`. Any divergence postcondition. -/
theorem callBig_rec_total_variant [∀ P : Pred, PreservesSup (meet P)] (F : FrameSem m C Fr R)
    (P : C → Pred) (Q : C → R → Pred) (μ : Variant.{0, 0, 0} C Pred) {E : EPred}
    (hbody : ∀ c (n : μ.γ), (∀ c', Triple (callBig F c') (μ.EvalsBelow c' n ⊓ P c') (Q c') E) →
      Triple (F.init c >>= iter (bigStep F (callBig F))) (μ.EvalsTo c n ⊓ P c) (Q c) E) :
    ∀ c, Triple (callBig F c) (P c) (Q c) E :=
  rec_total_variant (F := fun X c => F.init c >>= iter (bigStep F X))
    (fun c => callBig_unfold F c) P Q μ hbody

end

end FVM
