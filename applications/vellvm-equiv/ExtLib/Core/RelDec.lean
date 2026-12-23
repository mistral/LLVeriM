/- SPDX-License-Identifier: BSD-2-Clause
This file is a Lean 4 translation of part of coq-ext-lib 0.13, copyright Gregory M. Malecha,
distributed under the BSD 2-Clause licence (LICENSES/coq-ext-lib-BSD-2-Clause.txt). The translation,
by Mistral AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and
the changes. -/
/-!
# Decidable relations (Rocq: `ExtLib.Core.RelDec`)

The definitions of this file that the closure needs, ported literally, at Lean's root (Rocq names
them unqualified): the class `RelDec` of boolean deciders of a relation, `rel_dec_p` and
`RelDec_from_dec`. `RelDec_Correct`, a class in `Prop`, and its instance `RelDec_Correct_eq_typ`
are ported too: `rel_dec_p` needs them to build its proofs. Rocq's notation `a ?[ r ] b` is
`rel_dec (equ := r) a b`.

The relation `equ` is an ordinary parameter of `RelDec`, as in Rocq, where a type may have
deciders of several relations (`RelDec_zeq`, `RelDec_zlt`, …): Lean cannot infer it from the
arguments of `rel_dec`, so a use names it, `rel_dec (equ := @Eq Z) x y`, or finds it from the
expected type.
-/

universe u

/-- A boolean decider of the relation `equ` (Rocq: `RelDec`). -/
class RelDec (T : Type u) (equ : T → T → Prop) : Type u where
  rel_dec : T → T → Bool

export RelDec (rel_dec)

/-- `rel_dec` decides `equ` (Rocq: `RelDec_Correct`, a class in `Prop`). -/
class RelDec_Correct {T : Type u} (equ : T → T → Prop) (ED : RelDec T equ) : Prop where
  rel_dec_correct : ∀ x y : T, ED.rel_dec x y = true ↔ equ x y

/-- `R x y` decided by `rel_dec` (Rocq: `rel_dec_p`, proved with `Qed`; its computational
content, which the extraction keeps, is `bool_dec (rel_dec x y) true`). -/
def rel_dec_p {T : Type u} {R : T → T → Prop} [RD : RelDec T R] [RDC : RelDec_Correct R RD]
    (x y : T) : Decidable (R x y) :=
  match decEq (RD.rel_dec x y) true with
  | isTrue H => isTrue ((RDC.rel_dec_correct x y).mp H)
  | isFalse H => isFalse (fun h => H ((RDC.rel_dec_correct x y).mpr h))

/-- The boolean decider of a decision procedure (Rocq: `RelDec_from_dec`). -/
@[instance_reducible]
def RelDec_from_dec {T : Type u} (R : T → T → Prop) (f : ∀ a b : T, Decidable (R a b)) :
    RelDec T R where
  rel_dec a b :=
    match f a b with
    | isTrue _ => true
    | isFalse _ => false

/-- Rocq: `RelDec_Correct_eq_typ` (`Qed`). -/
instance RelDec_Correct_eq_typ {T : Type u} {R : T → T → Prop} {f : ∀ a b : T, Decidable (R a b)} :
    RelDec_Correct R (RelDec_from_dec R f) where
  rel_dec_correct x y := by
    show (match f x y with | isTrue _ => true | isFalse _ => false) = true ↔ R x y
    cases f x y with
    | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
    | isFalse h => exact ⟨fun e => Bool.noConfusion e, fun r => absurd r h⟩
