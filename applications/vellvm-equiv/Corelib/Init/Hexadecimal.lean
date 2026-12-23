/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.Init.Decimal

/-!
# Hexadecimal numbers (Rocq: `Corelib.Init.Hexadecimal`)

Ported literally.
-/

namespace Hexadecimal

/-- Unsigned hexadecimal numbers, most significant digit first (Rocq: `Hexadecimal.uint`). -/
inductive uint : Type where
  | Nil
  | D0 (_ : uint)
  | D1 (_ : uint)
  | D2 (_ : uint)
  | D3 (_ : uint)
  | D4 (_ : uint)
  | D5 (_ : uint)
  | D6 (_ : uint)
  | D7 (_ : uint)
  | D8 (_ : uint)
  | D9 (_ : uint)
  | Da (_ : uint)
  | Db (_ : uint)
  | Dc (_ : uint)
  | Dd (_ : uint)
  | De (_ : uint)
  | Df (_ : uint)
  deriving DecidableEq, Inhabited, Repr

export uint (Nil D0 D1 D2 D3 D4 D5 D6 D7 D8 D9 Da Db Dc Dd De Df)

/-- Signed hexadecimal numbers (Rocq: `Hexadecimal.signed_int`, notation `Hexadecimal.int`). -/
inductive signed_int : Type where
  | Pos (d : uint)
  | Neg (d : uint)
  deriving DecidableEq, Inhabited, Repr

export signed_int (Pos Neg)

@[inherit_doc signed_int] abbrev int := signed_int

/-- Hexadecimal numbers with a fractional part and a decimal exponent (Rocq:
`Hexadecimal.hexadecimal`). -/
inductive hexadecimal : Type where
  | Hexadecimal (i : int) (f : uint)
  | HexadecimalExp (i : int) (f : uint) (e : Decimal.int)
  deriving DecidableEq, Inhabited, Repr

/-- The hexadecimal zero, `D0 Nil` (Rocq: the notation `Hexadecimal.zero`). -/
abbrev zero : uint := D0 Nil

/-- `revapp d d'` puts the digits of `d` in reverse order in front of `d'` (Rocq:
`Hexadecimal.revapp`). -/
def revapp : uint → uint → uint
  | Nil, d' => d'
  | D0 d, d' => revapp d (D0 d')
  | D1 d, d' => revapp d (D1 d')
  | D2 d, d' => revapp d (D2 d')
  | D3 d, d' => revapp d (D3 d')
  | D4 d, d' => revapp d (D4 d')
  | D5 d, d' => revapp d (D5 d')
  | D6 d, d' => revapp d (D6 d')
  | D7 d, d' => revapp d (D7 d')
  | D8 d, d' => revapp d (D8 d')
  | D9 d, d' => revapp d (D9 d')
  | Da d, d' => revapp d (Da d')
  | Db d, d' => revapp d (Db d')
  | Dc d, d' => revapp d (Dc d')
  | Dd d, d' => revapp d (Dd d')
  | De d, d' => revapp d (De d')
  | Df d, d' => revapp d (Df d')

/-- Reversal, between big- and little-endian (Rocq: `Hexadecimal.rev`). -/
def rev (d : uint) : uint := revapp d Nil

namespace Little

mutual
/-- Double of a little-endian number (Rocq: `Hexadecimal.Little.double`). -/
def double : uint → uint
  | Nil => Nil
  | D0 d => D0 (double d)
  | D1 d => D2 (double d)
  | D2 d => D4 (double d)
  | D3 d => D6 (double d)
  | D4 d => D8 (double d)
  | D5 d => Da (double d)
  | D6 d => Dc (double d)
  | D7 d => De (double d)
  | D8 d => D0 (succ_double d)
  | D9 d => D2 (succ_double d)
  | Da d => D4 (succ_double d)
  | Db d => D6 (succ_double d)
  | Dc d => D8 (succ_double d)
  | Dd d => Da (succ_double d)
  | De d => Dc (succ_double d)
  | Df d => De (succ_double d)

/-- Double plus one of a little-endian number (Rocq: `Hexadecimal.Little.succ_double`). -/
def succ_double : uint → uint
  | Nil => D1 Nil
  | D0 d => D1 (double d)
  | D1 d => D3 (double d)
  | D2 d => D5 (double d)
  | D3 d => D7 (double d)
  | D4 d => D9 (double d)
  | D5 d => Db (double d)
  | D6 d => Dd (double d)
  | D7 d => Df (double d)
  | D8 d => D1 (succ_double d)
  | D9 d => D3 (succ_double d)
  | Da d => D5 (succ_double d)
  | Db d => D7 (succ_double d)
  | Dc d => D9 (succ_double d)
  | Dd d => Db (succ_double d)
  | De d => Dd (succ_double d)
  | Df d => Df (succ_double d)
end

end Little

end Hexadecimal
