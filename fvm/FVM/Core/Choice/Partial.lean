/-!
# Partial decoders (docs: choice layer, "FVM.Core.Choice.Partial")

A decoder (`FVM.Core.Choice.Decoders`) maps the oracle's answer into an allowed set fixed by the
program: a finite set, a bounded range, a list of candidates. Some allowed sets are computed from
the state when the choice is made, and may be empty: the addresses a new memory block may take,
given the memory blocks already placed. A decoder cannot land in an empty set (`allowed_nonempty`),
so such a choice has a **partial decoder** `dec : Nat → Option α`, whose `none` is the empty case,
which the semantics turns into an outcome (an allocation that finds no address is out of memory;
docs: choice layer, "Partial decoders"). Its three obligations (`PartialDecoder`) are those of a
decoder, with the empty case made exact:

* **landing** (`spec`): every value it returns is allowed, so a property of every allowed value
  holds of every decoded value (`PartialDecoder.forall_of_allowed`);
* **onto** (`complete`): every allowed value is returned for some answer, so a property of every
  decoded value holds of every allowed value (`PartialDecoder.allowed_of_forall`), and the decoder
  does not silently shrink the set;
* **failure is exact** (`none_empty`): it returns `none` only when no value is allowed, so the
  outcome of the empty case is never reported while a value was allowed
  (`PartialDecoder.isSome_iff`).

This module imports nothing, so that a language's partial decoders need not import the effects.
-/

namespace FVM

/-- **A partial decoder** `dec` onto the computed set `Allowed`: it lands in the set, is onto it,
and fails only when the set is empty. -/
structure PartialDecoder {α : Type} (dec : Nat → Option α) (Allowed : α → Prop) : Prop where
  /-- Landing: every decoded value is allowed. -/
  spec : ∀ {n : Nat} {x : α}, dec n = some x → Allowed x
  /-- Onto: every allowed value is decoded from some answer. -/
  complete : ∀ {x : α}, Allowed x → ∃ n, dec n = some x
  /-- Failure is exact: no answer fails while some value is allowed. -/
  none_empty : ∀ {n : Nat}, dec n = none → ∀ x, ¬ Allowed x

namespace PartialDecoder

variable {α : Type} {dec : Nat → Option α} {Allowed : α → Prop}

/-- An answer decodes to a value exactly when some value is allowed. -/
theorem isSome_iff (h : PartialDecoder dec Allowed) (n : Nat) :
    (dec n).isSome ↔ ∃ x, Allowed x := by
  constructor
  · intro hs
    cases hd : dec n with
    | none => rw [hd] at hs; cases hs
    | some x => exact ⟨x, h.spec hd⟩
  · rintro ⟨x, hx⟩
    cases hd : dec n with
    | none => exact absurd hx (h.none_empty hd x)
    | some _ => rfl

/-- **Soundness over the allowed values**: a property of every allowed value holds of every decoded
one. -/
theorem forall_of_allowed (h : PartialDecoder dec Allowed) {P : α → Prop}
    (hP : ∀ x, Allowed x → P x) {n : Nat} {x : α} (hx : dec n = some x) : P x :=
  hP x (h.spec hx)

/-- **Completeness over the allowed values**: a property of every decoded value holds of every
allowed one. -/
theorem allowed_of_forall (h : PartialDecoder dec Allowed) {P : α → Prop}
    (hP : ∀ n x, dec n = some x → P x) {x : α} (hx : Allowed x) : P x := by
  obtain ⟨n, hn⟩ := h.complete hx
  exact hP n x hn

end PartialDecoder

end FVM
