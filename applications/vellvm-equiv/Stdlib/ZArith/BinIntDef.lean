/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.BinNums.IntDef
import Stdlib.NArith.BinNat

/-!
# Binary integers, operations (Rocq: `Stdlib.ZArith.BinIntDef`)

Rocq's `Module Z` here `Include`s `Corelib.BinNums.IntDef.Z` (`Corelib/BinNums/IntDef.lean`) and
adds the definitions below. Only those the closure needs (and `sqrt`) are ported, literally, in
the source order, in the namespace `Z`. Rocq's local numerals `0`, `1` are `Z0`, `Zpos xH`.
-/

universe u

namespace Z

/-- Rocq: `Definition t := Z`. -/
abbrev t := Z

/-! ## Successor and predecessor -/

/-- Successor, `x + 1` (Rocq: `Z.succ`). -/
def succ (x : Z) : Z := add x (Zpos xH)

/-- Predecessor, `x + -1` (Rocq: `Z.pred`). -/
def pred (x : Z) : Z := add x (Zneg xH)

/-! ## Boolean comparisons -/

/-- `x ≥ y` (Rocq: `Z.geb`). -/
def geb (x y : Z) : Bool :=
  match compare x y with
  | .Lt => false
  | _ => true

/-- `x > y` (Rocq: `Z.gtb`). -/
def gtb (x y : Z) : Bool :=
  match compare x y with
  | .Gt => true
  | _ => false

/-! ## Absolute value -/

/-- Absolute value (Rocq: `Z.abs`). -/
def abs (z : Z) : Z :=
  match z with
  | Z0 => Z0
  | Zpos p => Zpos p
  | Zneg p => Zpos p

/-! ## Conversions -/

/-- From `Z` to `N`, rounding negative numbers to `0` (Rocq: `Z.to_N`). -/
def to_N (z : Z) : N :=
  match z with
  | Zpos p => Npos p
  | _ => N0

/-- The value of a decimal number (Rocq: `Z.of_uint`). -/
def of_uint (d : Decimal.uint) : Z := of_N (Pos.of_uint d)

/-- The value of a hexadecimal number (Rocq: `Z.of_hex_uint`). -/
def of_hex_uint (d : Hexadecimal.uint) : Z := of_N (Pos.of_hex_uint d)

/-- The value of a signed decimal number (Rocq: `Z.of_int`). -/
def of_int (d : Decimal.int) : Z :=
  match d with
  | .Pos d => of_uint d
  | .Neg d => opp (of_uint d)

/-- The value of a signed hexadecimal number (Rocq: `Z.of_hex_int`). -/
def of_hex_int (d : Hexadecimal.int) : Z :=
  match d with
  | .Pos d => of_hex_uint d
  | .Neg d => opp (of_hex_uint d)

/-- The value of a signed number in either base (Rocq: `Z.of_num_int`). -/
def of_num_int (d : Number.int) : Z :=
  match d with
  | .IntDecimal d => of_int d
  | .IntHexadecimal d => of_hex_int d

/-- The signed decimal representation of `n` (Rocq: `Z.to_int`). -/
def to_int (n : Z) : Decimal.int :=
  match n with
  | Z0 => .Pos Decimal.zero
  | Zpos p => .Pos (Pos.to_uint p)
  | Zneg p => .Neg (Pos.to_uint p)

/-! ## Iteration of a function

By convention, iterating a negative number of times is the identity. -/

/-- `f` iterated `n` times on `x` (Rocq: `Z.iter`). -/
def iter (n : Z) {A : Type u} (f : A → A) (x : A) : A :=
  match n with
  | Zpos p => Pos.iter f x p
  | _ => x

/-- Rocq: `Infix "/" := div : Z_scope`. -/
instance : Div Z := ⟨div⟩
/-- Rocq: `Infix "mod" := modulo : Z_scope`. -/
instance : Mod Z := ⟨modulo⟩

/-! ## Parity functions -/

/-- Parity (Rocq: `Z.odd`). -/
def odd (z : Z) : Bool :=
  match z with
  | Z0 => false
  | Zpos (xO _) => false
  | Zneg (xO _) => false
  | _ => true

/-! ## Base-2 logarithm -/

/-- Base-2 logarithm, rounded down; `0` for `z ≤ 0` (Rocq: `Z.log2`). -/
def log2 (z : Z) : Z :=
  match z with
  | Zpos (xI p) => Zpos (Pos.size p)
  | Zpos (xO p) => Zpos (Pos.size p)
  | _ => Z0

/-! ## Square root -/

/-- Square root, rounded down; `0` for `n ≤ 0` (Rocq: `Z.sqrt`). -/
def sqrt (n : Z) : Z :=
  match n with
  | Zpos p => Zpos (Pos.sqrt p)
  | _ => Z0

/-! ## Bitwise functions, in two's complement -/

/-- Bit `n` of `a`; `false` for a negative `n` (Rocq: `Z.testbit`). -/
def testbit (a n : Z) : Bool :=
  match n with
  | Z0 => odd a
  | Zpos p =>
    match a with
    | Z0 => false
    | Zpos a => Pos.testbit a (Npos p)
    | Zneg a => !(N.testbit (Pos.pred_N a) (Npos p))
  | Zneg _ => false

/-- Logical difference, `a` and not `b` (Rocq: `Z.ldiff`). -/
def ldiff (a b : Z) : Z :=
  match a, b with
  | Z0, _ => Z0
  | _, Z0 => a
  | Zpos a, Zpos b => of_N (Pos.ldiff a b)
  | Zneg a, Zpos b => Zneg (N.succ_pos (N.lor (Pos.pred_N a) (Npos b)))
  | Zpos a, Zneg b => of_N (N.land (Npos a) (Pos.pred_N b))
  | Zneg a, Zneg b => of_N (N.ldiff (Pos.pred_N b) (Pos.pred_N a))

end Z
