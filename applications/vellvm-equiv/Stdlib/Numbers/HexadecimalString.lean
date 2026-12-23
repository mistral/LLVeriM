/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.Strings.String

/-!
# Conversion between hexadecimal numbers and strings (Rocq: `Stdlib.Numbers.HexadecimalString`)

The definition the closure needs, ported literally. Hexadecimal digits are lower case. The
file's module is the namespace `HexadecimalString`, because `DecimalString` defines the same
names: Rocq's `HexadecimalString.NilEmpty.string_of_uint` is Lean's
`HexadecimalString.NilEmpty.string_of_uint`.
-/

namespace HexadecimalString

/-! ## Hexadecimal/String conversion where `Nil` is `""` -/

namespace NilEmpty

/-- The digits of `d` as a string, `""` for `Nil` (Rocq: `NilEmpty.string_of_uint`). -/
def string_of_uint (d : Hexadecimal.uint) : string :=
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
  | .Da d => string.String (ascii% 'a') (string_of_uint d)
  | .Db d => string.String (ascii% 'b') (string_of_uint d)
  | .Dc d => string.String (ascii% 'c') (string_of_uint d)
  | .Dd d => string.String (ascii% 'd') (string_of_uint d)
  | .De d => string.String (ascii% 'e') (string_of_uint d)
  | .Df d => string.String (ascii% 'f') (string_of_uint d)

end NilEmpty

end HexadecimalString
