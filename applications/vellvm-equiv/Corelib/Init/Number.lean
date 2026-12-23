/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.Init.Hexadecimal

/-!
# Numbers in decimal or hexadecimal (Rocq: `Corelib.Init.Number`)

Ported literally.
-/

namespace Number

/-- An unsigned number in either base (Rocq: `Number.uint`). -/
inductive uint : Type where
  | UIntDecimal (u : Decimal.uint)
  | UIntHexadecimal (u : Hexadecimal.uint)
  deriving DecidableEq, Inhabited, Repr

export uint (UIntDecimal UIntHexadecimal)

/-- A signed number in either base (Rocq: `Number.signed_int`, notation `Number.int`). -/
inductive signed_int : Type where
  | IntDecimal (i : Decimal.int)
  | IntHexadecimal (i : Hexadecimal.int)
  deriving DecidableEq, Inhabited, Repr

export signed_int (IntDecimal IntHexadecimal)

@[inherit_doc signed_int] abbrev int := signed_int

/-- A number with a fractional part in either base (Rocq: `Number.number`). -/
inductive number : Type where
  | Decimal (d : Decimal.decimal)
  | Hexadecimal (h : Hexadecimal.hexadecimal)
  deriving DecidableEq, Inhabited, Repr

end Number
