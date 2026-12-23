/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.Structures.OrderedType
import Stdlib.ZArith.BinInt
import Stdlib.Strings.String

/-!
# Examples of ordered types (Rocq: `Stdlib.Structures.OrderedTypeEx`)

The parts of the modules `Z_as_OT` and `String_as_OT` that the closure needs, ported literally,
in namespaces of the same names. The axioms of the module types (`lt_trans`, `lt_not_eq`, …) are
lemmas and are not ported.
-/

namespace Z_as_OT

/-- Rocq: `Z_as_OT.t`. -/
abbrev t := Z

/-- Rocq: `Z_as_OT.eq`, Leibniz equality. -/
def eq : Z → Z → Prop := @Eq Z

/-- Rocq: `Z_as_OT.lt`. -/
def lt (x y : Z) : Prop := Z.lt x y

/-- Comparison with a proof (Rocq: `Z_as_OT.compare`, a `Defined` definition by `case_eq
(x ?= y)`). -/
def compare (x y : Z) : Compare lt eq x y :=
  match h : Z.compare x y with
  | .Eq => .EQ (Z.compare_eq x y h)
  | .Lt => .LT h
  | .Gt => .GT (Z.gt_lt x y h)

/-- Rocq: `Z_as_OT.eq_dec := Z.eq_dec`. -/
def eq_dec : (x y : Z) → Decidable (x = y) := Z.eq_dec

end Z_as_OT

namespace String_as_OT

/-- Rocq: `String_as_OT.t`. -/
abbrev t := string

/-- Rocq: `String_as_OT.cmp := String.compare`. -/
def cmp : string → string → comparison := string.compare

end String_as_OT
