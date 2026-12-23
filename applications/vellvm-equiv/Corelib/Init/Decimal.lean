/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
/-!
# Decimal numbers (Rocq: `Corelib.Init.Decimal`)

Ported literally. Vellvm's parser writes the integer literals of a program in this
representation (`LLVMAst.EXP_Integer` carries a `Number.int`).
-/

namespace Decimal

/-- Unsigned decimal numbers, most significant digit first (Rocq: `Decimal.uint`). -/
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
  deriving DecidableEq, Inhabited, Repr

export uint (Nil D0 D1 D2 D3 D4 D5 D6 D7 D8 D9)

/-- Signed decimal numbers (Rocq: `Decimal.signed_int`, notation `Decimal.int`). -/
inductive signed_int : Type where
  | Pos (d : uint)
  | Neg (d : uint)
  deriving DecidableEq, Inhabited, Repr

export signed_int (Pos Neg)

@[inherit_doc signed_int] abbrev int := signed_int

/-- Decimal numbers with a fractional part and an exponent (Rocq: `Decimal.decimal`). -/
inductive decimal : Type where
  | Decimal (i : int) (f : uint)
  | DecimalExp (i : int) (f : uint) (e : int)
  deriving DecidableEq, Inhabited, Repr

/-- The decimal zero, `D0 Nil` (Rocq: the notation `Decimal.zero`). -/
abbrev zero : uint := D0 Nil

/-- The number of digits (Rocq: `Decimal.nb_digits`). -/
def nb_digits : uint → Nat
  | Nil => 0
  | D0 d | D1 d | D2 d | D3 d | D4 d | D5 d | D6 d | D7 d | D8 d | D9 d =>
    Nat.succ (nb_digits d)

/-- `revapp d d'` puts the digits of `d` in reverse order in front of `d'` (Rocq:
`Decimal.revapp`). -/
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

/-- Reversal, between big- and little-endian (Rocq: `Decimal.rev`). -/
def rev (d : uint) : uint := revapp d Nil

namespace Little

/-- Successor of a little-endian number (Rocq: `Decimal.Little.succ`). -/
def succ : uint → uint
  | Nil => D1 Nil
  | D0 d => D1 d
  | D1 d => D2 d
  | D2 d => D3 d
  | D3 d => D4 d
  | D4 d => D5 d
  | D5 d => D6 d
  | D6 d => D7 d
  | D7 d => D8 d
  | D8 d => D9 d
  | D9 d => D0 (succ d)

mutual
/-- Double of a little-endian number (Rocq: `Decimal.Little.double`). -/
def double : uint → uint
  | Nil => Nil
  | D0 d => D0 (double d)
  | D1 d => D2 (double d)
  | D2 d => D4 (double d)
  | D3 d => D6 (double d)
  | D4 d => D8 (double d)
  | D5 d => D0 (succ_double d)
  | D6 d => D2 (succ_double d)
  | D7 d => D4 (succ_double d)
  | D8 d => D6 (succ_double d)
  | D9 d => D8 (succ_double d)

/-- Double plus one of a little-endian number (Rocq: `Decimal.Little.succ_double`). -/
def succ_double : uint → uint
  | Nil => D1 Nil
  | D0 d => D1 (double d)
  | D1 d => D3 (double d)
  | D2 d => D5 (double d)
  | D3 d => D7 (double d)
  | D4 d => D9 (double d)
  | D5 d => D1 (succ_double d)
  | D6 d => D3 (succ_double d)
  | D7 d => D5 (succ_double d)
  | D8 d => D7 (succ_double d)
  | D9 d => D9 (succ_double d)
end

end Little

end Decimal
