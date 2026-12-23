import FVM.Core.Logic.Jumps
import FVM.Core.Logic.Calls

/-!
# Modular contracts (docs: program-logic layer, "FVM.Core.Logic.Contracts")

Rules that let `vcgen` use a proved specification at a use site without unfolding the program,
generic in the `WP` instance, so every layer and every instance shares them:

* **Specifications read off an equation** (docs: program-logic layer, "Specifications read off an
  equation"). `triple_wp`: every program meets its own weakest precondition. `triple_of_eq`: a
  program equal to `y` has `y`'s `wp` as a precondition, the transformer form of a summary (prove
  `x = y` by unfolding, take the `wp` of `y`, a program built from `pure`, `throw`, `bind`, `if`
  and `match` that `vcgen` decomposes natively). `triple_of_eq_wp`: the same from an entailment
  into that `wp`. `triple_wp` is never a registered `vcgen` specification: registered, it makes
  `vcgen` loop.
* **Contracts indexed by a ghost** (docs: program-logic layer, "Contracts of recursive functions").
  `rec_partial_ghost` is `rec_partial` (`FVM.Core.Logic.Calls`) for a family of contracts indexed by
  a ghost `g : G` as well as by the call: typically the caller's state, so that a postcondition can
  relate the final state to it. The induction hypothesis holds for every ghost. `rec_total_ghost_wf`
  and `rec_total_ghost` are the total rules for such a family, with a measure on the call and the
  ghost. Their induction hypothesis is the callees' contract at every ghost. Passed to `vcgen`
  (`vcgen [ih]`), it serves a call whose ghost differs from the caller's when an equation of the
  callee's precondition unifies with the state at the call, as `s.mem 0 = g` does; otherwise
  `vcgen` leaves the ghost as a goal of its type, and the proof passes the instance instead,
  `vcgen [ih c g']`, the ghost `g'` written from the caller's.
  `rec_total_variant` measures a call by a `Std.WP.Variant`, read from the state at the call.
* **A control-flow graph from its entry** (docs: program-logic layer, "Jumps as exceptions").
  `runBM_partial_entry`, `runBM_total_entry` and `runBM_total_entry_wf` are the graph rules of
  `FVM.Core.Logic.Jumps` from a precondition `P` that implies the cut map at the entry jump `j`, the
  form a function body takes: the entry is a fixed jump, and the precondition is the caller's.
  `runBM_total_entry_ghost_wf` is the same for a cut map indexed by a ghost, at some index.
-/

open Lean.Order Std.WP

namespace FVM

/-! ## Specifications read off an equation -/

section Eq
variable {Prog Value Pred EPred : Type} [Assertion Pred] [Assertion EPred]
  [WP Prog Value Pred EPred]

/-- **The self-specification**: every program meets its own weakest precondition. Not a `vcgen`
spec: registered, it makes `vcgen` loop. -/
theorem triple_wp (x : Prog) (Q : Value → Pred) (E : EPred) : Triple x (wp x Q E) Q E :=
  ⟨PartialOrder.rel_refl⟩

/-- **A specification read off an equation**: a program equal to `y` has `y`'s `wp` as a
precondition. The shape of every transformer-style spec. -/
theorem triple_of_eq {x y : Prog} (h : x = y) (Q : Value → Pred) (E : EPred) :
    Triple x (wp y Q E) Q E :=
  h ▸ triple_wp y Q E

/-- A specification read off an equation and an entailment into the `wp` of the right-hand
side. -/
theorem triple_of_eq_wp {x y : Prog} (h : x = y) {P : Pred} {Q : Value → Pred} {E : EPred}
    (hy : P ⊑ wp y Q E) : Triple x P Q E :=
  h ▸ ⟨hy⟩

end Eq

/-! ## Contracts indexed by a ghost -/

section Ghost
variable {m : Type → Type} [Monad m] {Pred EPred : Type} [Assertion Pred] [Assertion EPred]
  [WPMonad m Pred EPred] {C R : Type}

/-- **Partial correctness of a recursive function, with a ghost**: `rec_partial` for contracts
indexed by a ghost `g` as well as by the call. Provisional. From the fixpoint induction principle
`induct` of `f` (`f.fixpoint_induct` for a `partial_fixpoint` definition with functional `F`), the
body `F X` meets every contract whenever every call through `X` meets every contract, for every
ghost. -/
theorem rec_partial_ghost [∀ α, CCPO (m α)] {divOK : Pred → EPred → Prop}
    [PartialWP m Pred EPred divOK] {G : Type} {f : C → m R} {F : (C → m R) → C → m R}
    (induct : ∀ motive : (C → m R) → Prop, admissible motive →
      (∀ X, motive X → motive (F X)) → motive f)
    (P : C → G → Pred) (Q : C → G → R → Pred) {E : EPred} (hdiv : ∀ c g, divOK (P c g) E)
    (hbody : ∀ X, (∀ c g, Triple (X c) (P c g) (Q c g) E) →
      ∀ c g, Triple (F X c) (P c g) (Q c g) E) :
    ∀ c g, Triple (f c) (P c g) (Q c g) E :=
  induct _ (admissible_pi_apply (β := fun _ => m R) (fun c x => ∀ g, Triple x (P c g) (Q c g) E)
    fun c => admissible_pi _ fun g => admissible_triple (P c g) (Q c g) E (hdiv c g)) hbody

-- `ofProp_meet_le_left` is deprecated from Lean v4.36 (for `CompleteLattice.ofProp_meet_le`,
-- absent from v4.35): no name serves both, so the proof keeps the old one. At the bump to v4.36,
-- switch to the new name and remove this option: it would also hide any later deprecation here.
set_option linter.deprecated false in
/-- **Total correctness of a recursive function, with a ghost and a well-founded measure**:
`rec_total_wf` for contracts indexed by a ghost `g` as well as by the call, from the unfolding
equation `hunfold` (`f.eq_1` for a `partial_fixpoint` definition). Provisional. The measure `μ c g`
reads the call and the ghost, into a type with a well-founded relation `rel`, so it may depend on
the state that the ghost names. The body meets the contract at `(c, g)` assuming it at every call
`c'` and ghost `g'` of smaller measure, the decrease part of the assumed contract's precondition. -/
theorem rec_total_ghost_wf {G W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    {f : C → m R} {F : (C → m R) → C → m R} (hunfold : ∀ c, f c = F f c)
    (P : C → G → Pred) (Q : C → G → R → Pred) (μ : C → G → W) {E : EPred}
    (hbody : ∀ c g, (∀ c' g', Triple (f c') (⌜rel (μ c' g') (μ c g)⌝ ⊓ P c' g') (Q c' g') E) →
      Triple (F f c) (P c g) (Q c g) E) :
    ∀ c g, Triple (f c) (P c g) (Q c g) E := by
  suffices key : ∀ w c g, μ c g = w → Triple (f c) (P c g) (Q c g) E from
    fun c g => key _ c g rfl
  intro w
  induction w using hwf.induction with
  | _ w ih =>
    intro c g hw
    rw [hunfold]
    exact hbody c g fun c' g' =>
      ⟨ofProp_meet_le_left fun hlt => (ih _ (hw ▸ hlt) c' g' rfl).le_wp⟩

/-- **Total correctness of a recursive function, with a ghost**: `rec_total_ghost_wf` with a `Nat`
measure on calls and ghosts. Provisional. -/
theorem rec_total_ghost {G : Type} {f : C → m R} {F : (C → m R) → C → m R}
    (hunfold : ∀ c, f c = F f c) (P : C → G → Pred) (Q : C → G → R → Pred) (μ : C → G → Nat)
    {E : EPred}
    (hbody : ∀ c g, (∀ c' g', Triple (f c') (⌜μ c' g' < μ c g⌝ ⊓ P c' g') (Q c' g') E) →
      Triple (F f c) (P c g) (Q c g) E) :
    ∀ c g, Triple (f c) (P c g) (Q c g) E :=
  rec_total_ghost_wf Nat.lt_wfRel.wf hunfold P Q μ hbody

/-- **Total correctness of a recursive function, with a measure that reads the assertions**: as
`rec_total_wf`, with the measure a `Std.WP.Variant` on calls, which may read the monad's state
(`Variant.ofMeasure fun (c : C) (o : O) (s : St) => …`). The body entered at `c` with the
measure at `n` assumes the contract of every call whose measure, read at the call, is below `n`:
the assumed contract's
precondition `μ.EvalsBelow c' n ⊓ P c'`, so passed to `vcgen` it leaves at each call the decrease
from the state there. `rec_total_ghost_wf` with the measure's value as the ghost. -/
theorem rec_total_variant [∀ P : Pred, PreservesSup (meet P)] {f : C → m R}
    {F : (C → m R) → C → m R} (hunfold : ∀ c, f c = F f c) (P : C → Pred) (Q : C → R → Pred)
    (μ : Variant.{0, 0, 0} C Pred) {E : EPred}
    (hbody : ∀ c (n : μ.γ), (∀ c', Triple (f c') (μ.EvalsBelow c' n ⊓ P c') (Q c') E) →
      Triple (F f c) (μ.EvalsTo c n ⊓ P c) (Q c) E) :
    ∀ c, Triple (f c) (P c) (Q c) E := by
  have key := rec_total_ghost_wf μ.wf hunfold (fun c n => μ.EvalsTo c n ⊓ P c)
    (fun c _ => Q c) (fun _ n => n) fun c n ih => hbody c n fun c' =>
      ⟨iSup_meet_le fun n' => by
        rw [meet_comm (P := μ.EvalsTo c' n'), meet_assoc]
        exact (ih c' n').le_wp⟩
  exact fun c => ⟨μ.le_of_total_le c (iSup_le _ _ fun n => (key c n).le_wp)⟩

end Ghost

/-! ## A CFG from its entry -/

section Entry
variable {Label Args : Type} {m : Type → Type} [Monad m] [∀ α, CCPO (m α)] [MonoBind m]
  {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]

/-- **Floyd's rule for a CFG from its entry, partial correctness**: a cut map `I` implied by the
precondition at the entry jump `j`, and preserved by every block (`I` as the jump postcondition),
gives the triple of the CFG from `j` (`runBM_partial`). -/
theorem runBM_partial_entry {divOK : Pred → EPred → Prop} [PartialWP m Pred EPred divOK]
    {R : Type} {body : Label × Args → BM Label Args m R} (I : Label × Args → Pred) {P : Pred}
    {Q : R → Pred} {E : EPred} (j : Label × Args) (hentry : P ⊑ I j)
    (hdiv : ∀ j, divOK (I j) E) (hbody : ∀ j, Triple (body j) (I j) Q (I, E)) :
    Triple (runBM body j) P Q E :=
  ⟨PartialOrder.rel_trans hentry (runBM_partial I hdiv hbody j).le_wp⟩

/-- **Floyd's rule for a CFG from its entry, total correctness**: as `runBM_partial_entry`, with a
`Nat` measure on jumps that decreases along every jump; any divergence postcondition
(`runBM_total`). -/
theorem runBM_total_entry {R : Type} {body : Label × Args → BM Label Args m R}
    (I : Label × Args → Pred) (μ : Label × Args → Nat) {P : Pred} {Q : R → Pred} {E : EPred}
    (j : Label × Args) (hentry : P ⊑ I j)
    (hbody : ∀ j, Triple (body j) (I j) Q (fun j' => ⌜μ j' < μ j⌝ ⊓ I j', E)) :
    Triple (runBM body j) P Q E :=
  ⟨PartialOrder.rel_trans hentry (runBM_total I μ hbody j).le_wp⟩

/-- **Floyd's rule for a CFG from its entry, total correctness, with a well-founded measure**: as
`runBM_total_entry`, with a measure on jumps into a type with a well-founded relation
(`runBM_total_wf`). -/
theorem runBM_total_entry_wf {R W : Type} {body : Label × Args → BM Label Args m R}
    {rel : W → W → Prop} (hwf : WellFounded rel) (I : Label × Args → Pred)
    (μ : Label × Args → W) {P : Pred} {Q : R → Pred} {E : EPred} (j : Label × Args)
    (hentry : P ⊑ I j)
    (hbody : ∀ j, Triple (body j) (I j) Q (fun j' => ⌜rel (μ j') (μ j)⌝ ⊓ I j', E)) :
    Triple (runBM body j) P Q E :=
  ⟨PartialOrder.rel_trans hentry (runBM_total_wf hwf I μ hbody j).le_wp⟩

/-- **Floyd's rule for a CFG from its entry, total correctness, with a ghost measure**: as
`runBM_total_entry_wf`, with the cut map indexed by a ghost in a type with a well-founded relation
(`runBM_total_ghost_wf`). Provisional. The precondition gives the cut map at the entry jump `j` at
some index, `⨆ n, I j n`. -/
theorem runBM_total_entry_ghost_wf {R W : Type} {body : Label × Args → BM Label Args m R}
    {rel : W → W → Prop} (hwf : WellFounded rel) (I : Label × Args → W → Pred) {P : Pred}
    {Q : R → Pred} {E : EPred} (j : Label × Args) (hentry : P ⊑ ⨆ n, I j n)
    (hbody : ∀ j n, Triple (body j) (I j n) Q (fun j' => ⨆ n', ⌜rel n' n⌝ ⊓ I j' n', E)) :
    Triple (runBM body j) P Q E :=
  ⟨PartialOrder.rel_trans hentry
    (iSup_le _ _ fun n => (runBM_total_ghost_wf hwf I hbody j n).le_wp)⟩

end Entry

end FVM
