/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.Init.Decimal

/-!
# Peano natural numbers, operations (Rocq: `Corelib.Init.Nat`)

Rocq's `nat` is Lean's `Nat`. Most operations of this file are Lean's: `Nat.add`, `Nat.sub`,
`Nat.mul`, `Nat.div`, `Nat.modulo`, `Nat.eqb`, `Nat.leb`, `Nat.ltb` are `+`, `-`, `*`, `/`,
`%`, `Nat.beq`, `Nat.ble`, `Nat.blt`. This file ports the ones the
closure needs that Lean lacks: the conversion to decimal numbers and `divmod`. As in Rocq, the
names are qualified by `Nat`.

The conversion to decimal is unary, as in Rocq: `to_uint n` takes `n` steps.
-/

namespace Nat

/-- `n + acc` in little-endian decimal, by `n` successors (Rocq: `Nat.to_little_uint`). -/
def to_little_uint : Nat → Decimal.uint → Decimal.uint
  | 0, acc => acc
  | n + 1, acc => to_little_uint n (Decimal.Little.succ acc)

/-- The decimal representation of `n` (Rocq: `Nat.to_uint`). -/
def to_uint (n : Nat) : Decimal.uint :=
  Decimal.rev (to_little_uint n Decimal.zero)

/-- The signed decimal representation of `n` (Rocq: `Nat.to_int`). -/
def to_int (n : Nat) : Decimal.int := Decimal.Pos (to_uint n)

/-- The loop of Euclidean division (Rocq: `Nat.divmod`): `y` is the predecessor of the divisor
and `u` is `y` minus the current remainder. -/
def divmod : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, q, u => (q, u)
  | x' + 1, y, q, u =>
    match u with
    | 0 => divmod x' y (q + 1) y
    | u' + 1 => divmod x' y q u'

end Nat
