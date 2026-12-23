/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
/-!
# Lists (Rocq: `Stdlib.Lists.List`)

Rocq's `list` is Lean's `List`, and most functions of this file are Lean's
(`rev_append l l'` is `List.reverseAux l l'`). This file ports the
three the closure needs whose Lean counterpart is missing or differs: `in_dec` and
`list_eq_dec`, whose Lean counterparts are instances that take the decider of the elements
implicitly (Rocq passes it explicitly, as Vellvm's `list_eq_dec dtyp_eq_dec` does), and `nodup`,
which keeps the last of equal elements where Lean's `List.eraseDups` keeps the first. They are
in the namespace `List`, as Rocq's `List.nodup`. Rocq's `In a l` is Lean's `a ∈ l`.
-/

universe u

namespace List

/-- Decide `a ∈ l` with a decider of equality on the elements (Rocq: `List.in_dec`, a `Defined`
theorem). -/
def in_dec {A : Type u} (H : ∀ x y : A, Decidable (x = y)) (a : A) (l : List A) :
    Decidable (a ∈ l) :=
  match l with
  | [] => isFalse List.not_mem_nil
  | a0 :: l =>
    match H a0 a with
    | isTrue h => isTrue (h ▸ List.mem_cons_self)
    | isFalse h =>
      match in_dec H a l with
      | isTrue h' => isTrue (List.mem_cons_of_mem a0 h')
      | isFalse h' => isFalse (fun hm => by
          cases List.mem_cons.mp hm with
          | inl e => exact h e.symm
          | inr e => exact h' e)

/-- Decide `l = l'` with a decider of equality on the elements (Rocq: `List.list_eq_dec`, by
`decide equality`). -/
def list_eq_dec {A : Type u} (eq_dec : ∀ x y : A, Decidable (x = y)) :
    ∀ l l' : List A, Decidable (l = l')
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => nomatch e)
  | _ :: _, [] => isFalse (fun e => nomatch e)
  | y :: l0, a :: l1 =>
    match eq_dec y a with
    | isTrue h =>
      match list_eq_dec eq_dec l0 l1 with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (fun e => h' (List.cons.inj e).2)
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)

/-- The list without duplicates, keeping the last occurrence of each element (Rocq:
`List.nodup`). -/
def nodup {A : Type u} (decA : ∀ x y : A, Decidable (x = y)) (l : List A) : List A :=
  match l with
  | [] => []
  | x :: xs =>
    match in_dec decA x xs with
    | isTrue _ => nodup decA xs
    | isFalse _ => x :: nodup decA xs

end List
