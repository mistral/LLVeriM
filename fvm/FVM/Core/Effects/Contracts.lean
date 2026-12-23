import FVM.Core.Effects.Monad
import FVM.Core.Logic.Contracts
import FVM.Core.Trace.Partial

/-!
# Contracts on the semantic monad (docs: effects layer, "FVM.Core.Effects.Contracts")

The rules of `FVM.Core.Logic.Contracts` that read a run of `SemM ε σ E`: a function's contract
becomes a specification at a call site, and two contracts of the same program constrain each other
(docs: effects layer, "Contracts at a call site").

* **A contract as a call-site specification.** `SemM.spec_of_contract` turns a contract that pins
  the result to `R` and guarantees a state fact `Inv` into a transformer-style specification: the
  precondition is the contract's, met by the caller, together with the caller's continuation at `R`
  from every state satisfying `Inv` and every history. `vcgen` then splits the meet, emits the
  contract's precondition as the call's verification condition, and continues with the caller at
  the literal result `R`, without unfolding the callee. `SemM.spec_of_contract_rel` is the
  relational form: a contract stated for every pre-state `s₀` (the ghost) relates the post-state to
  it, and the caller continues from every state related to its own. Both take the callee's
  exception postcondition apart from the caller's: each outcome the callee allows must be one the
  caller allows, and so must its divergence, so a total contract serves a partial caller, and an
  outcome-free contract any caller.
* **Two contracts of one program.** From a state that meets their common precondition,
  `SemM.total_forces_at`: a total contract that pins the result forces, at that result, the
  postcondition of every other contract that reads only the result; `SemM.outcome_refutes_at`: a
  total contract whose every run ends in an outcome refutes every outcome-free contract.
* **A control-flow graph from its entry, partial correctness.** `SemM.runBM_partial_entry` is
  `runBM_partial_entry` with the divergence side condition discharged, since partial correctness
  meets it on the trace base (`divOK_partial`).
-/

open Lean.Order Std.WP

namespace FVM

namespace SemM

variable {ε σ E α : Type}

/-! ## A contract as a call-site spec -/

/-- **A contract as a call-site spec**: a contract with precondition `P` that pins the result to
`R` and guarantees `Inv` of the final state, with exception postcondition `(EUc, Dc)`, gives the
transformer-style spec whose precondition is `P` and the caller's continuation `Q R` from every
state satisfying `Inv`, under every exception postcondition `(EU, D)` that allows the callee's
outcomes and divergence. -/
theorem spec_of_contract {x : SemM ε σ E α} {P : Assn σ E} {R : α} {Inv : σ → Prop}
    {EUc : ε → σ → List E → Prop} {Dc : DivPost E}
    (h : Triple x P (fun r _ s _ => r = R ∧ Inv s) (EUc, Dc))
    (Q : α → Assn σ E) (EU : ε → σ → List E → Prop) (D : DivPost E)
    (hE : ∀ e s t, EUc e s t → EU e s t) (hD : ∀ t, Dc t → D t) :
    Triple x (P ⊓ fun o _ _ => ∀ s' h', Inv s' → Q R o s' h') Q (EU, D) := by
  refine ⟨fun o s hist hp => ?_⟩
  simp only [meet_apply_3] at hp
  have hw := h.le_wp o s hist hp.1
  rw [wp_eq] at hw ⊢
  revert hw
  cases x.run o s with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok a => intro ⟨hr, hi⟩; subst hr; exact hp.2 s' _ hi
    | error e => exact hE e s' _
  | div t => exact hD _

/-- **A relational contract as a call-site spec**: a contract stated for every pre-state `s₀`,
pinning the result to `R` and relating the final state to `s₀` by `Rel`, gives the
transformer-style spec whose precondition carries the relation from the caller's state: the caller
continues at `R` from every state related to its own. The exception postconditions are as in
`spec_of_contract`. -/
theorem spec_of_contract_rel {x : SemM ε σ E α} {P : Assn σ E} {R : α} {Rel : σ → σ → Prop}
    {EUc : ε → σ → List E → Prop} {Dc : DivPost E}
    (h : ∀ s₀, Triple x (fun o s h => s = s₀ ∧ P o s h) (fun r _ s _ => r = R ∧ Rel s₀ s) (EUc, Dc))
    (Q : α → Assn σ E) (EU : ε → σ → List E → Prop) (D : DivPost E)
    (hE : ∀ e s t, EUc e s t → EU e s t) (hD : ∀ t, Dc t → D t) :
    Triple x (P ⊓ fun o s _ => ∀ s' h', Rel s s' → Q R o s' h') Q (EU, D) := by
  refine ⟨fun o s hist hp => ?_⟩
  simp only [meet_apply_3] at hp
  have hw := (h s).le_wp o s hist ⟨rfl, hp.1⟩
  rw [wp_eq] at hw ⊢
  revert hw
  cases x.run o s with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok a => intro ⟨hr, hi⟩; subst hr; exact hp.2 s' _ hi
    | error e => exact hE e s' _
  | div t => exact hD _

/-! ## Two contracts of one program -/

/-- **A total-correctness result forces every other postcondition**: from a state `s₀` that meets
`P` at oracles `o` and history `h₀`, the run returns `r₁` (a total, outcome-free contract), so a
postcondition `Q` proved for the same program from `P`, under any exception postcondition, holds of
`r₁`. -/
theorem total_forces_at {x : SemM ε σ E α} {P : Assn σ E} {r₁ : α} {Q : α → Prop}
    {E₂ : EPost ε σ E} (o : Orc) (s₀ : σ) (h₀ : List E) (hs : P o s₀ h₀)
    (h₁ : Triple x P (fun r _ _ _ => r = r₁) ((fun _ _ _ => False), DivPost.total))
    (h₂ : Triple x P (fun r _ _ _ => Q r) E₂) : Q r₁ := by
  obtain ⟨EU₂, D₂⟩ := E₂
  have ht := h₁.le_wp o s₀ h₀ hs
  have hp := h₂.le_wp o s₀ h₀ hs
  rw [wp_eq] at ht hp
  revert ht hp
  cases x.run o s₀ with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok r => intro ht hp; exact ht ▸ hp
    | error e => intro ht; exact ht.elim
  | div t => intro ht; exact ht.elim

/-- **An outcome refutes every outcome-free postcondition**: from a state `s₀` that meets `P` at
oracles `o` and history `h₀`, the run ends in an outcome (a total contract with postcondition
`False`), so no outcome-free contract of the same program from `P` holds, whatever its divergence
postcondition. -/
theorem outcome_refutes_at {x : SemM ε σ E α} {P : Assn σ E} {EU₁ : ε → σ → List E → Prop}
    {Q : α → Prop} {D₂ : DivPost E} (o : Orc) (s₀ : σ) (h₀ : List E) (hs : P o s₀ h₀)
    (h₁ : Triple x P (fun _ _ _ _ => False) (EU₁, DivPost.total))
    (h₂ : Triple x P (fun r _ _ _ => Q r) ((fun _ _ _ => False), D₂)) : False := by
  have ht := h₁.le_wp o s₀ h₀ hs
  have hp := h₂.le_wp o s₀ h₀ hs
  rw [wp_eq] at ht hp
  revert ht hp
  cases x.run o s₀ with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok r => intro ht; exact ht.elim
    | error e => intro _ hp; exact hp
  | div t => intro ht; exact ht.elim

/-! ## A CFG from its entry -/

/-- **Floyd's rule for a CFG from its entry, partial correctness, on `SemM`**: a cut map `I`
implied by the precondition at the entry jump `j`, and preserved by every block (`I` as the jump
postcondition), gives the triple of the CFG from `j` (`runBM_partial_entry`, the divergence side
condition met by partial correctness). -/
theorem runBM_partial_entry {Label Args R : Type}
    {body : Label × Args → BM Label Args (SemM ε σ E) R} (I : Label × Args → Assn σ E)
    {P : Assn σ E} {Q : R → Assn σ E} {EU : ε → σ → List E → Prop} (j : Label × Args)
    (hentry : P ⊑ I j) (hbody : ∀ j, Triple (body j) (I j) Q (I, (EU, DivPost.partial))) :
    Triple (runBM body j) P Q (EU, DivPost.partial) :=
  FVM.runBM_partial_entry I j hentry (fun _ _ _ h _ => divOK_partial h) hbody

end SemM

end FVM
