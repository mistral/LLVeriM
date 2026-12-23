/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
/-!
# Ordered types (Rocq: `Stdlib.Structures.OrderedType`)

Of this file, the closure needs the type `Compare`, the result of the comparison of an
`OrderedType`, ported literally. The constructors are not exported: `LT` would hide Lean's class
`LT`; write `.LT`, `.EQ`, `.GT` or `Compare.LT`. The module types and the functors
(`OrderedTypeFacts`, `KeyOrderedType`) serve only `FMapAVL`, which the port replaces by
`Std.TreeMap`.
-/

universe u

/-- The result of comparing `x` and `y`, with a proof (Rocq: `OrderedType.Compare`). -/
inductive Compare {X : Type u} (lt eq : X → X → Prop) (x y : X) : Type u where
  | LT : lt x y → Compare lt eq x y
  | EQ : eq x y → Compare lt eq x y
  | GT : lt y x → Compare lt eq x y
