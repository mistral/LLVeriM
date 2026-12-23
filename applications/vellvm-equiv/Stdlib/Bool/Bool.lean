/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.Init.Datatypes

/-!
# Booleans (Rocq: `Stdlib.Bool.Bool`)

The closure needs three definitions of this file. Two are Lean's: `bool_dec` (by `decide
equality`) is the derived `DecidableEq Bool`, and `Bool.eqb b1 b2` is `b1 == b2`. The third,
`iff_reflect`, is ported, in the namespace `Bool` of the file's module.
-/

namespace Bool

/-- A boolean equivalent to a proposition reflects it (Rocq: `Bool.iff_reflect`, a `Defined`
lemma). -/
def iff_reflect (P : Prop) (b : Bool) : (P ↔ b = true) → reflect P b :=
  match b with
  | true => fun H => .ReflectT (H.mpr rfl)
  | false => fun H => .ReflectF (fun p => Bool.false_ne_true (H.mp p))

end Bool
