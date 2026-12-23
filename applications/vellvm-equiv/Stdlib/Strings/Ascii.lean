/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Stdlib.NArith.BinNat

/-!
# ASCII characters (Rocq: `Stdlib.Strings.Ascii`)

Ported literally: a character is eight bits, least significant first. Rocq's module `Ascii` is
Lean's namespace `ascii`. The definitions the closure needs follow the type, in the source
order; `ascii_dec` (by `decide equality`) is the derived `DecidableEq ascii`.

The last section is not part of the port: `ascii% 'c'` writes Rocq's character literal
`"c"%char` as the constructor term it denotes (also in patterns), and the conversions to and from
Lean's numbers serve tests and printing.
-/

/-- An ASCII character: eight bits, least significant first (Rocq: `ascii`). -/
inductive ascii : Type where
  | Ascii (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
  deriving DecidableEq, Inhabited

export ascii (Ascii)

namespace ascii

/-- The character of code 0 (Rocq: `Ascii.zero`). -/
def zero : ascii := Ascii false false false false false false false false

/-- The character of code 1 (Rocq: `Ascii.one`). -/
def one : ascii := Ascii true false false false false false false false

/-- Shift the bits of `a` up by one, the lowest bit becoming `c` (Rocq: `Ascii.shift`). -/
def shift (c : Bool) (a : ascii) : ascii :=
  match a with
  | Ascii a1 a2 a3 a4 a5 a6 a7 _ => Ascii c a1 a2 a3 a4 a5 a6 a7

/-- Decidable equality (Rocq: `Ascii.ascii_dec`, by `decide equality`): the derived
`DecidableEq ascii`. -/
def ascii_dec (a b : ascii) : Decidable (a = b) := decEq a b

/-- Boolean equality (Rocq: `Ascii.eqb`; `Bool.eqb` is `==`, `&&&` is `&&`). -/
def eqb (a b : ascii) : Bool :=
  match a, b with
  | Ascii a0 a1 a2 a3 a4 a5 a6 a7, Ascii b0 b1 b2 b3 b4 b5 b6 b7 =>
    (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
      && (a4 == b4) && (a5 == b5) && (a6 == b6) && (a7 == b7)

/-! ## Conversion between natural numbers modulo 256 and ascii characters -/

/-- The character of the last 8 bits of `p`, i.e. `p mod 2^8` (Rocq: `Ascii.ascii_of_pos`,
whose inner `fix` is `loop`). -/
def ascii_of_pos : positive → ascii :=
  let rec loop (n : Nat) (p : positive) : ascii :=
    match n with
    | 0 => zero
    | n' + 1 =>
      match p with
      | xH => one
      | xI p' => shift true (loop n' p')
      | xO p' => shift false (loop n' p')
  loop 8

/-- The character of code `n mod 256` (Rocq: `Ascii.ascii_of_N`). -/
def ascii_of_N (n : N) : ascii :=
  match n with
  | N0 => zero
  | Npos p => ascii_of_pos p

/-- The character of code `a mod 256` (Rocq: `Ascii.ascii_of_nat`). -/
def ascii_of_nat (a : Nat) : ascii := ascii_of_N (N.of_nat a)

/-- The number of a list of bits, least significant first (Rocq: `Ascii.N_of_digits`). -/
def N_of_digits (l : List Bool) : N :=
  match l with
  | [] => N0
  | b :: l' => N.add (if b then Npos xH else N0) (N.mul (Npos (xO xH)) (N_of_digits l'))

/-- The code of a character (Rocq: `Ascii.N_of_ascii`). -/
def N_of_ascii (a : ascii) : N :=
  match a with
  | Ascii a0 a1 a2 a3 a4 a5 a6 a7 => N_of_digits [a0, a1, a2, a3, a4, a5, a6, a7]

/-- The code of a character (Rocq: `Ascii.nat_of_ascii`). -/
def nat_of_ascii (a : ascii) : Nat := N.to_nat (N_of_ascii a)

/-- Comparison of the codes (Rocq: `Ascii.compare`). -/
def compare (a b : ascii) : comparison := N.compare (N_of_ascii a) (N_of_ascii b)

end ascii

/-! ## Literals and bridges (not part of the port) -/

open Lean in
/-- `ascii% 'c'` is Rocq's `"c"%char`: the character of code `c` (below 256), as a constructor
term, usable in patterns. -/
macro "ascii% " c:char : term => do
  let n := c.getChar.toNat
  if n ≥ 256 then Macro.throwError s!"ascii%: the code of {repr c.getChar} is not below 256"
  let b (i : Nat) : MacroM (TSyntax `term) := if n.testBit i then `(true) else `(false)
  `(ascii.Ascii $(← b 0) $(← b 1) $(← b 2) $(← b 3)
      $(← b 4) $(← b 5) $(← b 6) $(← b 7))

/-- The character of code `n % 256`. -/
def ascii.ofNat (n : Nat) : ascii :=
  Ascii (n.testBit 0) (n.testBit 1) (n.testBit 2) (n.testBit 3) (n.testBit 4) (n.testBit 5)
    (n.testBit 6) (n.testBit 7)

/-- The code of a character. -/
def ascii.toNat : ascii → Nat
  | Ascii b0 b1 b2 b3 b4 b5 b6 b7 =>
    b0.toNat + 2 * (b1.toNat + 2 * (b2.toNat + 2 * (b3.toNat + 2 * (b4.toNat + 2 * (b5.toNat
      + 2 * (b6.toNat + 2 * b7.toNat))))))

instance : Repr ascii := ⟨fun a _ => s!"ascii.ofNat {a.toNat}"⟩
