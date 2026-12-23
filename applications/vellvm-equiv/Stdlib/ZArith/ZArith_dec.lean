/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.ZArith.BinInt

/-!
# Decidability of the order on binary integers (Rocq: `Stdlib.ZArith.ZArith_dec`)

The three decision procedures of the section `decidability` that the closure needs, ported as
computable definitions (they are `Defined`). In this port, `{A} + {~A}` is
`Decidable A` and `{A} + {B}` is `PSum A B`. The names are at Lean's root, as in Rocq, where
sections do not qualify names.

The instances at the end let Lean's `if x < y then … else …` decide `Z.lt` and `Z.le` with these
procedures (Rocq writes `if Z_lt_dec x y then … else …`); they are not part of the port.
-/

/-- Decide `x < y` (Rocq: `Z_lt_dec`, `case Z.compare`). -/
def Z_lt_dec (x y : Z) : Decidable (Z.lt x y) :=
  match h : Z.compare x y with
  | .Eq => isFalse (by unfold Z.lt; rw [h]; decide)
  | .Lt => isTrue h
  | .Gt => isFalse (by unfold Z.lt; rw [h]; decide)

/-- Decide `x ≤ y` (Rocq: `Z_le_dec`, `case Z.compare`). -/
def Z_le_dec (x y : Z) : Decidable (Z.le x y) :=
  match h : Z.compare x y with
  | .Eq => isTrue (by unfold Z.le; rw [h]; decide)
  | .Lt => isTrue (by unfold Z.le; rw [h]; decide)
  | .Gt => isFalse (by unfold Z.le; rw [h]; decide)

/-- `x ≤ y` or `x > y` (Rocq: `Z_le_gt_dec`, `elim Z_le_dec`). -/
def Z_le_gt_dec (x y : Z) : PSum (Z.le x y) (Z.gt x y) :=
  match Z_le_dec x y with
  | isTrue h => .inl h
  | isFalse h => .inr (Decidable.of_not_not (p := Z.compare x y = .Gt) h)

instance (x y : Z) : Decidable (x < y) := Z_lt_dec x y
instance (x y : Z) : Decidable (x ≤ y) := Z_le_dec x y
