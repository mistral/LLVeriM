/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
/-!
# Basic datatypes (Rocq: `Corelib.Init.Datatypes`)

The definitions of Rocq's `Datatypes` that the closure needs and Lean's core library lacks, ported
literally: `reflect`, `comparison` and the comparison specifications. The rest is Lean's:
`bool`, `nat`, `option`, `sum`, `prod`, `list`,
`unit`, `Empty_set` are `Bool`, `Nat`, `Option`, `Sum`, `Prod`, `List`, `Unit`, `Empty`;
`negb` is `!`, `xorb` is `xor`, `fst`/`snd` are `Prod.fst`/`Prod.snd`, `length` is
`List.length`, `app` is `++` and `id` is `id`.

Rocq's `Datatypes` is part of the prelude, so its names are at Lean's root, as in Rocq.
-/

universe u

/-- A proposition reflected by a boolean (Rocq: `reflect`). -/
inductive reflect (P : Prop) : Bool → Type where
  | ReflectT : P → reflect P true
  | ReflectF : ¬P → reflect P false

/-- The result of a comparison (Rocq: `comparison`). The constructors are not exported: `Eq`
would hide Lean's equality. Write `.Eq`, `.Lt`, `.Gt` or `comparison.Eq`. -/
inductive comparison : Type where
  | Eq : comparison
  | Lt : comparison
  | Gt : comparison
  deriving DecidableEq, Inhabited, Repr

/-- The opposite comparison (Rocq: `CompOpp`). -/
def CompOpp (r : comparison) : comparison :=
  match r with
  | .Eq => .Eq
  | .Lt => .Gt
  | .Gt => .Lt

/-- Rocq: `CompOpp_involutive` (a lemma, not part of the port). -/
theorem CompOpp_involutive (c : comparison) : CompOpp (CompOpp c) = c := by
  cases c <;> rfl

theorem CompOpp_eq_Lt (c : comparison) : CompOpp c = .Lt ↔ c = .Gt := by cases c <;> decide
theorem CompOpp_eq_Gt (c : comparison) : CompOpp c = .Gt ↔ c = .Lt := by cases c <;> decide
theorem CompOpp_eq_Eq (c : comparison) : CompOpp c = .Eq ↔ c = .Eq := by cases c <;> decide

/-- A `comparison` specified by three propositions, one per case (Rocq: `CompareSpec`). -/
inductive CompareSpec (Peq Plt Pgt : Prop) : comparison → Prop where
  | CompEq : Peq → CompareSpec Peq Plt Pgt .Eq
  | CompLt : Plt → CompareSpec Peq Plt Pgt .Lt
  | CompGt : Pgt → CompareSpec Peq Plt Pgt .Gt

/-- `CompareSpec` in `Type` (Rocq: `CompareSpecT`). -/
inductive CompareSpecT (Peq Plt Pgt : Prop) : comparison → Type where
  | CompEqT : Peq → CompareSpecT Peq Plt Pgt .Eq
  | CompLtT : Plt → CompareSpecT Peq Plt Pgt .Lt
  | CompGtT : Pgt → CompareSpecT Peq Plt Pgt .Gt

/-- From `CompareSpec` to `CompareSpecT` (Rocq: `CompareSpec2Type`, a `Defined` lemma). -/
def CompareSpec2Type {Peq Plt Pgt : Prop} {c : comparison} :
    CompareSpec Peq Plt Pgt c → CompareSpecT Peq Plt Pgt c :=
  match c with
  | .Eq => fun H => .CompEqT (by cases H; assumption)
  | .Lt => fun H => .CompLtT (by cases H; assumption)
  | .Gt => fun H => .CompGtT (by cases H; assumption)

/-- `CompareSpec` with an equality and an order predicate (Rocq: `CompSpec`). -/
def CompSpec {A : Type u} (eq lt : A → A → Prop) (x y : A) : comparison → Prop :=
  CompareSpec (eq x y) (lt x y) (lt y x)

/-- `CompareSpecT` with an equality and an order predicate (Rocq: `CompSpecT`). -/
def CompSpecT {A : Type u} (eq lt : A → A → Prop) (x y : A) : comparison → Type :=
  CompareSpecT (eq x y) (lt x y) (lt y x)

/-- From `CompSpec` to `CompSpecT` (Rocq: `CompSpec2Type`, a `Defined` lemma). -/
def CompSpec2Type {A : Type u} {eq lt : A → A → Prop} {x y : A} {c : comparison} :
    CompSpec eq lt x y c → CompSpecT eq lt x y c :=
  fun H => CompareSpec2Type H
