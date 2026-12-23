/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.Strings.String

/-!
# Conversion between decimal numbers and strings (Rocq: `Stdlib.Numbers.DecimalString`)

The definitions the closure needs, ported literally. The file's module is the namespace
`DecimalString`, because `HexadecimalString` defines the same names: Rocq's
`DecimalString.NilEmpty.string_of_uint` is Lean's `DecimalString.NilEmpty.string_of_uint`.
-/

namespace DecimalString

/-! ## Decimal/String conversion where `Nil` is `""` -/

namespace NilEmpty

/-- The digits of `d` as a string, `""` for `Nil` (Rocq: `NilEmpty.string_of_uint`). -/
def string_of_uint (d : Decimal.uint) : string :=
  match d with
  | .Nil => EmptyString
  | .D0 d => string.String (ascii% '0') (string_of_uint d)
  | .D1 d => string.String (ascii% '1') (string_of_uint d)
  | .D2 d => string.String (ascii% '2') (string_of_uint d)
  | .D3 d => string.String (ascii% '3') (string_of_uint d)
  | .D4 d => string.String (ascii% '4') (string_of_uint d)
  | .D5 d => string.String (ascii% '5') (string_of_uint d)
  | .D6 d => string.String (ascii% '6') (string_of_uint d)
  | .D7 d => string.String (ascii% '7') (string_of_uint d)
  | .D8 d => string.String (ascii% '8') (string_of_uint d)
  | .D9 d => string.String (ascii% '9') (string_of_uint d)

/-- The sign and digits of `d` as a string (Rocq: `NilEmpty.string_of_int`). -/
def string_of_int (d : Decimal.int) : string :=
  match d with
  | .Pos d => string_of_uint d
  | .Neg d => string.String (ascii% '-') (string_of_uint d)

end NilEmpty

end DecimalString
