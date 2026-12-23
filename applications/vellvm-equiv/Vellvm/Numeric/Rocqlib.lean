/- SPDX-License-Identifier: LGPL-2.1-or-later
This file is a Lean 4 translation of part of CompCert, as distributed with Vellvm (commit 7f0610c),
copyright INRIA, distributed under the GNU Lesser General Public License version 2.1 or later
(LICENSES/LGPL-2.1.txt) and also under the INRIA Non-Commercial License. The translation, by Mistral
AI (2026), is distributed under the GNU Lesser General Public License version 2.1 or later.
THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.PArith.BinPos
import Stdlib.ZArith.BinInt
import Stdlib.ZArith.ZArith_dec
import Stdlib.ZArith.Zpower

/-!
# CompCert's complements to the standard library (Rocq: `Vellvm.Numeric.Rocqlib`)

Only the definitions that the closure (extracted module `Rocqlib`) or the other `Numeric` files
need are ported, in the source order; the rest of the file is tactics, lemmas and list utilities
that the interpreter does not use. The imports stand for
Rocq's `Require Export ZArith` (with `Zpower`, whose `two_power_pos` the `Numeric` files use).

In this port, a `{A} + {~A}` is `Decidable A` (`peq`, `zeq`, `option_eq`) and any other
`{A} + {B}` is `PSum A B` (`zlt`, whose right side is `x >= y`, and `zle`). Rocq's
`if zlt x y then a else b` is `match zlt x y with | .inl _ => a | .inr _ => b`.

Rocq's coercion `proj_sumbool : sumbool >-> bool` is written out: `proj_sumbool d` for a `PSum`;
on a `Decidable` (an `eq_dec`), Rocq's `proj_sumbool d` computes Lean's `decide` (`@decide _ d`).
-/

universe u v

namespace Vellvm.Numeric.Rocqlib

/-! ## Definitions over the type `positive` -/

/-- Decidable equality on `positive` (Rocq: `peq := Pos.eq_dec`). -/
def peq (x y : positive) : Decidable (x = y) := Pos.eq_dec x y

/-! ## Definitions over the type `Z` -/

/-- Decidable equality on `Z` (Rocq: `zeq := Z.eq_dec`). -/
def zeq (x y : Z) : Decidable (x = y) := Z.eq_dec x y

/-- `x < y` or `x ≥ y` (Rocq: `zlt : forall x y, {x < y} + {x >= y} := Z_lt_dec`; `x >= y`
is by definition `~ x < y`, which is what `Z_lt_dec` answers). -/
def zlt (x y : Z) : PSum (Z.lt x y) (Z.ge x y) :=
  match Z_lt_dec x y with
  | isTrue h => .inl h
  | isFalse h => .inr h

/-- `x ≤ y` or `x > y` (Rocq: `zle : forall x y, {x <= y} + {x > y} := Z_le_gt_dec`). -/
def zle (x y : Z) : PSum (Z.le x y) (Z.gt x y) := Z_le_gt_dec x y

/-! ## Definitions on the data types `option`, `sum` and `list` -/

/-- Decidable equality on `option A` (Rocq: `option_eq`, by `decide equality`, `Defined`). -/
def option_eq {A : Type u} (eqA : ∀ x y : A, Decidable (x = y)) :
    ∀ x y : Option A, Decidable (x = y)
  | some a, some a0 =>
    match eqA a a0 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (Option.some.inj e))
  | some _, none => isFalse (fun e => nomatch e)
  | none, some _ => isFalse (fun e => nomatch e)
  | none, none => isTrue rfl

/-- Mapping a function over an option type (Rocq: `option_map`). -/
def option_map {A : Type u} {B : Type v} (f : A → B) (x : Option A) : Option B :=
  match x with
  | none => none
  | some y => some (f y)

/-! ## Definitions over boolean types -/

/-- The boolean of a `{P} + {Q}` (Rocq: `proj_sumbool`, a coercion `sumbool >-> bool`). -/
def proj_sumbool {P Q : Prop} (a : PSum P Q) : Bool :=
  match a with
  | .inl _ => true
  | .inr _ => false

end Vellvm.Numeric.Rocqlib
