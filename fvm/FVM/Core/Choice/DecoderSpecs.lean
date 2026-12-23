import FVM.Core.Effects.Monad
import FVM.Core.Choice.Decoders

/-!
# The specifications of the decoders over the allowed values, on `SemM`

The decoders and their commands (`FVM/Core/Choice/Decoders.lean`) are generic in the base monad,
and their exact specification `decode_spec_exact` holds over any base with a weakest
precondition. The specification over the allowed values quantifies over them inside the
precondition. It is stated on `SemM`, whose assertions are `Prop`-valued, so that this quantifier
is Lean's `∀` (docs: choice layer, "Soundness and completeness of a decoder"). It is kept apart so
that the decoders import `Effects.Oracle` and not `SemM`.

* `decode_spec`, **soundness**: a decoder that lands in `Allowed` turns "every allowed value
  satisfies the postcondition" into a precondition of the decoded choice;
* `chooseBool_spec`, `chooseFin_spec`, `chooseBV_spec`, `chooseLe_spec`, `chooseGe_spec`: the
  `@[spec]` lemmas `vcgen` uses for the commands of the decoders (`chooseGe_spec` also needs
  `lo ≤ hi`; docs: choice layer, "Specifications over the allowed values");
* `either_spec` (correct both ways) and `chooseDef_spec` (every definition meets the specification);
* `decode_complete_wp`: completeness as triples, for a postcondition that does not read the oracles;
* `empty_allowed_vacuous`: over an empty allowed set the specification would be vacuous, which
  `allowed_nonempty` (in `Decoders`) excludes.
-/

open Std.WP Lean.Order

namespace FVM

/-! ## The specifications over the allowed values, on `SemM` -/

section Spec

open HasTicks

variable {ε σ E α : Type} [HasTicks σ]

/-- **Soundness** of the specification over the allowed values: if every allowed value satisfies
the postcondition, the decoded choice does, at every oracle. Needs only that the decoder lands in
`Allowed`. -/
theorem decode_spec (k : ChoiceKind) (dec : Nat → α) (Allowed : α → Prop)
    (hin : ∀ n, Allowed (dec n)) (post : α → SemM.Assn σ E) (Q : SemM.EPost ε σ E) :
    Triple (decode k dec : SemM ε σ E α)
      (fun o s h => ∀ v, Allowed v → post v o (bump s k) h) post Q :=
  ⟨fun o s h hp => (decode_spec_exact k dec post Q).le_wp o s h (hp _ (hin _))⟩

/-- Provisional: `chooseBool` meets the postcondition when both values do. -/
@[spec] theorem chooseBool_spec (k : ChoiceKind) (post : Bool → SemM.Assn σ E)
    (Q : SemM.EPost ε σ E) :
    Triple (chooseBool k : SemM ε σ E Bool) (fun o s h => ∀ b, post b o (bump s k) h) post Q :=
  ⟨fun o s h hp => (decode_spec k decBool (fun _ => True) (fun _ => trivial) post Q).le_wp o s h
    (fun b _ => hp b)⟩

/-- Provisional: `chooseFin` meets the postcondition when every value below `n` does. -/
@[spec] theorem chooseFin_spec (k : ChoiceKind) (n : Nat) (hn : 0 < n)
    (post : Fin n → SemM.Assn σ E) (Q : SemM.EPost ε σ E) :
    Triple (chooseFin k n hn : SemM ε σ E (Fin n)) (fun o s h => ∀ i, post i o (bump s k) h)
      post Q :=
  ⟨fun o s h hp => (decode_spec k (decFin n hn) (fun _ => True) (fun _ => trivial) post Q).le_wp
    o s h (fun i _ => hp i)⟩

/-- Provisional: `chooseBV` meets the postcondition when every bit vector of width `w` does. -/
@[spec] theorem chooseBV_spec (k : ChoiceKind) (w : Nat) (post : BitVec w → SemM.Assn σ E)
    (Q : SemM.EPost ε σ E) :
    Triple (chooseBV k w : SemM ε σ E (BitVec w)) (fun o s h => ∀ v, post v o (bump s k) h)
      post Q :=
  ⟨fun o s h hp => (decode_spec k (decBV w) (fun _ => True) (fun _ => trivial) post Q).le_wp
    o s h (fun v _ => hp v)⟩

/-- **A value at most `hi`**: the command meets the postcondition when every value up to `hi` does.
Provisional. The `@[spec]` lemma `vcgen` uses for `chooseLe`; those of the other commands of the
decoders have the same shape; `chooseGe_spec` also needs `lo ≤ hi`. -/
@[spec] theorem chooseLe_spec (k : ChoiceKind) (hi : Nat) (post : Nat → SemM.Assn σ E)
    (Q : SemM.EPost ε σ E) :
    Triple (chooseLe k hi : SemM ε σ E Nat)
      (fun o s h => ∀ v, v ≤ hi → post v o (bump s k) h) post Q :=
  decode_spec k (decLe hi) (· ≤ hi) (decLe_le hi) post Q

/-- Provisional: `chooseGe` meets the postcondition when every value from `lo` to `hi` does. -/
@[spec] theorem chooseGe_spec (k : ChoiceKind) (lo hi : Nat) (hle : lo ≤ hi)
    (post : Nat → SemM.Assn σ E) (Q : SemM.EPost ε σ E) :
    Triple (chooseGe k lo hi : SemM ε σ E Nat)
      (fun o s h => ∀ v, lo ≤ v → v ≤ hi → post v o (bump s k) h) post Q :=
  ⟨fun o s h hp => (decode_spec k (decGe lo hi) (fun v => lo ≤ v ∧ v ≤ hi)
    (fun n => decGe_range lo hi n hle) post Q).le_wp o s h (fun v hv => hp v hv.1 hv.2)⟩

/-- **Either**: correct both ways (the conjunction of the branches' preconditions, after the
counter advances). Not registered for `vcgen`; a proof applies it. -/
theorem either_spec (k : ChoiceKind) (x y : SemM ε σ E α) (P1 P2 : SemM.Assn σ E)
    (post : α → SemM.Assn σ E) (Q : SemM.EPost ε σ E)
    (hx : Triple x P1 post Q) (hy : Triple y P2 post Q) :
    Triple (either k x y) (fun o s h => P1 o (bump s k) h ∧ P2 o (bump s k) h) post Q := by
  constructor; intro o s h ⟨h1, h2⟩
  refine WPMonad.bind_le_wp_bind (m := SemM ε σ E) (chooseBool k) _ post Q o s h ?_
  refine (chooseBool_spec k _ Q).le_wp o s h ?_
  intro b; cases b
  · exact hy.le_wp _ _ _ h2
  · exact hx.le_wp _ _ _ h1

/-- **A choice among definitions**: it meets the specification when every definition does. Not
registered for `vcgen`; a proof applies it. -/
theorem chooseDef_spec (k : ChoiceKind) (defs : List (SemM ε σ E α)) (hne : defs ≠ [])
    (P : SemM.Assn σ E) (post : α → SemM.Assn σ E) (Q : SemM.EPost ε σ E)
    (h : ∀ d ∈ defs, Triple d P post Q) :
    Triple (chooseDef k defs hne) (fun o s hist => P o (bump s k) hist) post Q := by
  constructor; intro o s hist hp
  refine WPMonad.bind_le_wp_bind (m := SemM ε σ E) (choose k) _ post Q o s hist ?_
  refine (choose_spec k _ Q).le_wp o s hist ?_
  exact (h _ (List.getElem_mem _)).le_wp _ _ _ hp

/-- **Completeness, as triples**: with a decoder onto `Allowed` and a postcondition that does not
read the oracles, correctness of the decoded choice at every oracle gives the precondition over the
allowed values. The oracle that answers `n` at every index reaches each decoded answer
(`decode_complete`). -/
theorem decode_complete_wp (k : ChoiceKind) (dec : Nat → α) (Allowed : α → Prop)
    (hsurj : ∀ v, Allowed v → ∃ n, dec n = v) (post : α → σ → List E → Prop)
    (Q : SemM.EPost ε σ E) (s : σ) (h : List E)
    (hw : ∀ o, wp (decode k dec : SemM ε σ E α) (fun a _ => post a) Q o s h) :
    ∀ v, Allowed v → post v (bump s k) h := by
  refine decode_complete dec Allowed hsurj (fun v => post v (bump s k) h) fun n => ?_
  have hrun : ∀ o, SemM.run (decode k dec : SemM ε σ E α) o s =
      .ret [] (.ok (dec (o.get k (tick s k))), bump s k) := fun _ => rfl
  obtain ⟨EU, D⟩ := Q
  cases k
  · have := hw ⟨fun _ => n, fun _ => 0⟩
    rw [SemM.wp_eq, hrun] at this
    simpa using this
  · have := hw ⟨fun _ => 0, fun _ => n⟩
    rw [SemM.wp_eq, hrun] at this
    simpa using this

/-- **The empty allowed set**: over it the precondition of the specification over the allowed
values holds for every postcondition, `False` included, so the specification would prove anything.
`allowed_nonempty` shows that no decoder lands in an empty set. -/
theorem empty_allowed_vacuous (k : ChoiceKind) (Allowed : α → Prop) (hempty : ∀ v, ¬ Allowed v)
    (post : α → SemM.Assn σ E) (o : Orc) (s : σ) (h : List E) :
    ∀ v, Allowed v → post v o (bump s k) h :=
  fun v hv => (hempty v hv).elim

end Spec

end FVM
