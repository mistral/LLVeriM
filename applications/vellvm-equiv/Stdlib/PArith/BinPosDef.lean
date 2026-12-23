/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.BinNums.PosDef
import Corelib.Init.Number

/-!
# Binary positive numbers, operations (Rocq: `Stdlib.PArith.BinPosDef`)

Rocq's `Module Pos` here `Include`s `Corelib.BinNums.PosDef.Pos` (`Corelib/BinNums/PosDef.lean`)
and adds the definitions below, ported literally in the source order, in the same namespace
`Pos`. Rocq's infix notations are the instances that follow the definitions: `p + q` is
`Pos.add p q`.

Rocq's `nat_rect _ p (fun _ => f) n` (in `shiftl_nat`, `shiftr_nat`) is written as the structural
recursion it computes, `f` applied `n` times to `p`: Lean does not compile `Nat.rec`.
-/

namespace Pos

/-- Rocq: `Definition t := positive`. -/
abbrev t := positive

/-- Rocq: `Infix "+" := add : positive_scope`. -/
instance : Add positive := ⟨add⟩

/-! ## Predecessor -/

/-- Predecessor, `1` for `1` (Rocq: `Pos.pred`). -/
def pred (x : positive) : positive :=
  match x with
  | xI p => xO p
  | xO p => pred_double p
  | xH => xH

/-! ## Predecessor with mask -/

/-- Predecessor on masks (Rocq: `Pos.pred_mask`). -/
def pred_mask (p : mask) : mask :=
  match p with
  | IsPos xH => IsNul
  | IsPos q => IsPos (pred q)
  | IsNul => IsNeg
  | IsNeg => IsNeg

/-- Rocq: `Infix "-" := sub : positive_scope`. -/
instance : Sub positive := ⟨sub⟩

/-- Rocq: `Infix "*" := mul : positive_scope`. -/
instance : Mul positive := ⟨mul⟩

/-! ## Power -/

/-- `x ^ n` (Rocq: `Pos.pow`). -/
def pow (x : positive) : positive → positive := iter (mul x) xH

/-! ## Square -/

/-- `p * p` (Rocq: `Pos.square`). -/
def square (p : positive) : positive :=
  match p with
  | xI p => xI (xO (add (square p) p))
  | xO p => xO (xO (square p))
  | xH => xH

/-! ## Number of digits in a positive number -/

/-- The number of binary digits, as a `nat` (Rocq: `Pos.size_nat`). -/
def size_nat (p : positive) : Nat :=
  match p with
  | xH => Nat.succ Nat.zero
  | xI p => Nat.succ (size_nat p)
  | xO p => Nat.succ (size_nat p)

/-- The number of binary digits (Rocq: `Pos.size`). -/
def size (p : positive) : positive :=
  match p with
  | xH => xH
  | xI p => succ (size p)
  | xO p => succ (size p)

/-- Minimum (Rocq: `Pos.min`). -/
def min (p p' : positive) : positive :=
  match compare p p' with
  | .Lt | .Eq => p
  | .Gt => p'

/-- Maximum (Rocq: `Pos.max`). -/
def max (p p' : positive) : positive :=
  match compare p p' with
  | .Lt | .Eq => p'
  | .Gt => p

/-! ## Boolean equality and comparisons -/

/-- `x < y` (Rocq: `Pos.ltb`). -/
def ltb (x y : positive) : Bool :=
  match compare x y with
  | .Lt => true
  | _ => false

/-! ## Greatest common divisor

Stein's binary algorithm, with a counter `n` bounding the number of recursive calls. -/

/-- GCD with fuel `n` (Rocq: `Pos.gcdn`). -/
def gcdn (n : Nat) (a b : positive) : positive :=
  match n with
  | 0 => xH
  | n + 1 =>
    match a, b with
    | xH, _ => xH
    | _, xH => xH
    | xO a, xO b => xO (gcdn n a b)
    | _, xO b => gcdn n a b
    | xO a, _ => gcdn n a b
    | xI a', xI b' =>
      match compare a' b' with
      | .Eq => a
      | .Lt => gcdn n (sub b' a') a
      | .Gt => gcdn n (sub a' b') b

/-- GCD (Rocq: `Pos.gcd`). -/
def gcd (a b : positive) : positive := gcdn (size_nat a + size_nat b) a b

/-- Generalized GCD with fuel `n`: the GCD and the quotients of `a` and `b` by it (Rocq:
`Pos.ggcdn`). -/
def ggcdn (n : Nat) (a b : positive) : positive × (positive × positive) :=
  match n with
  | 0 => (xH, (a, b))
  | n + 1 =>
    match a, b with
    | xH, _ => (xH, (xH, b))
    | _, xH => (xH, (a, xH))
    | xO a, xO b =>
      let (g, p) := ggcdn n a b
      (xO g, p)
    | _, xO b =>
      let (g, (aa, bb)) := ggcdn n a b
      (g, (aa, xO bb))
    | xO a, _ =>
      let (g, (aa, bb)) := ggcdn n a b
      (g, (xO aa, bb))
    | xI a', xI b' =>
      match compare a' b' with
      | .Eq => (a, (xH, xH))
      | .Lt =>
        let (g, (ba, aa)) := ggcdn n (sub b' a') a
        (g, (aa, add aa (xO ba)))
      | .Gt =>
        let (g, (ab, bb)) := ggcdn n (sub a' b') b
        (g, (add bb (xO ab), bb))

/-- Generalized GCD (Rocq: `Pos.ggcd`). -/
def ggcd (a b : positive) : positive × (positive × positive) :=
  ggcdn (size_nat a + size_nat b) a b

/-! ## Shifts. NB: right shift of 1 stays at 1. -/

/-- `p` shifted left `n` times (Rocq: `Pos.shiftl_nat`, `nat_rect _ p (fun _ => xO)`). -/
def shiftl_nat (p : positive) : Nat → positive
  | 0 => p
  | n + 1 => xO (shiftl_nat p n)

/-- `p` shifted right `n` times (Rocq: `Pos.shiftr_nat`, `nat_rect _ p (fun _ => div2)`). -/
def shiftr_nat (p : positive) : Nat → positive
  | 0 => p
  | n + 1 => div2 (shiftr_nat p n)

/-- Shift to the left (Rocq: `Pos.shiftl`). -/
def shiftl (p : positive) (n : N) : positive :=
  match n with
  | N0 => p
  | Npos n => iter xO p n

/-- Shift to the right (Rocq: `Pos.shiftr`). -/
def shiftr (p : positive) (n : N) : positive :=
  match n with
  | N0 => p
  | Npos n => iter div2 p n

/-! ## Checking whether a particular bit is set or not -/

/-- Bit `n` of `p` (Rocq: `Pos.testbit_nat`). -/
def testbit_nat (p : positive) : Nat → Bool :=
  match p with
  | xH => fun n =>
    match n with
    | 0 => true
    | _ + 1 => false
  | xO p => fun n =>
    match n with
    | 0 => false
    | n' + 1 => testbit_nat p n'
  | xI p => fun n =>
    match n with
    | 0 => true
    | n' + 1 => testbit_nat p n'

/-- Bit `n` of `p`, with an index in `N` (Rocq: `Pos.testbit`). -/
def testbit (p : positive) (n : N) : Bool :=
  match p, n with
  | xO _, N0 => false
  | _, N0 => true
  | xH, _ => false
  | xO p, Npos n => testbit p (pred_N n)
  | xI p, Npos n => testbit p (pred_N n)

/-! ## From Peano natural numbers to binary positive numbers -/

/-- `n` as a positive number, `1` for `0` (Rocq: `Pos.of_nat`). -/
def of_nat (n : Nat) : positive :=
  match n with
  | 0 => xH
  | 1 => xH
  | x + 1 => succ (of_nat x)

/-! ## Conversion with a decimal representation for printing/parsing -/

/-- Rocq: `Local Notation ten := 1~0~1~0`. -/
local notation "ten" => xO (xI (xO xH))

/-- `acc` followed by the digits of `d` (Rocq: `Pos.of_uint_acc`). -/
def of_uint_acc (d : Decimal.uint) (acc : positive) : positive :=
  match d with
  | .Nil => acc
  | .D0 l => of_uint_acc l (mul ten acc)
  | .D1 l => of_uint_acc l (add xH (mul ten acc))
  | .D2 l => of_uint_acc l (add (xO xH) (mul ten acc))
  | .D3 l => of_uint_acc l (add (xI xH) (mul ten acc))
  | .D4 l => of_uint_acc l (add (xO (xO xH)) (mul ten acc))
  | .D5 l => of_uint_acc l (add (xI (xO xH)) (mul ten acc))
  | .D6 l => of_uint_acc l (add (xO (xI xH)) (mul ten acc))
  | .D7 l => of_uint_acc l (add (xI (xI xH)) (mul ten acc))
  | .D8 l => of_uint_acc l (add (xO (xO (xO xH))) (mul ten acc))
  | .D9 l => of_uint_acc l (add (xI (xO (xO xH))) (mul ten acc))

/-- The value of a decimal number (Rocq: `Pos.of_uint`). -/
def of_uint (d : Decimal.uint) : N :=
  match d with
  | .Nil => N0
  | .D0 l => of_uint l
  | .D1 l => Npos (of_uint_acc l xH)
  | .D2 l => Npos (of_uint_acc l (xO xH))
  | .D3 l => Npos (of_uint_acc l (xI xH))
  | .D4 l => Npos (of_uint_acc l (xO (xO xH)))
  | .D5 l => Npos (of_uint_acc l (xI (xO xH)))
  | .D6 l => Npos (of_uint_acc l (xO (xI xH)))
  | .D7 l => Npos (of_uint_acc l (xI (xI xH)))
  | .D8 l => Npos (of_uint_acc l (xO (xO (xO xH))))
  | .D9 l => Npos (of_uint_acc l (xI (xO (xO xH))))

/-- Rocq: `Local Notation sixteen := 1~0~0~0~0`. -/
local notation "sixteen" => xO (xO (xO (xO xH)))

/-- `acc` followed by the digits of `d` (Rocq: `Pos.of_hex_uint_acc`). -/
def of_hex_uint_acc (d : Hexadecimal.uint) (acc : positive) : positive :=
  match d with
  | .Nil => acc
  | .D0 l => of_hex_uint_acc l (mul sixteen acc)
  | .D1 l => of_hex_uint_acc l (add xH (mul sixteen acc))
  | .D2 l => of_hex_uint_acc l (add (xO xH) (mul sixteen acc))
  | .D3 l => of_hex_uint_acc l (add (xI xH) (mul sixteen acc))
  | .D4 l => of_hex_uint_acc l (add (xO (xO xH)) (mul sixteen acc))
  | .D5 l => of_hex_uint_acc l (add (xI (xO xH)) (mul sixteen acc))
  | .D6 l => of_hex_uint_acc l (add (xO (xI xH)) (mul sixteen acc))
  | .D7 l => of_hex_uint_acc l (add (xI (xI xH)) (mul sixteen acc))
  | .D8 l => of_hex_uint_acc l (add (xO (xO (xO xH))) (mul sixteen acc))
  | .D9 l => of_hex_uint_acc l (add (xI (xO (xO xH))) (mul sixteen acc))
  | .Da l => of_hex_uint_acc l (add (xO (xI (xO xH))) (mul sixteen acc))
  | .Db l => of_hex_uint_acc l (add (xI (xI (xO xH))) (mul sixteen acc))
  | .Dc l => of_hex_uint_acc l (add (xO (xO (xI xH))) (mul sixteen acc))
  | .Dd l => of_hex_uint_acc l (add (xI (xO (xI xH))) (mul sixteen acc))
  | .De l => of_hex_uint_acc l (add (xO (xI (xI xH))) (mul sixteen acc))
  | .Df l => of_hex_uint_acc l (add (xI (xI (xI xH))) (mul sixteen acc))

/-- The value of a hexadecimal number (Rocq: `Pos.of_hex_uint`). -/
def of_hex_uint (d : Hexadecimal.uint) : N :=
  match d with
  | .Nil => N0
  | .D0 l => of_hex_uint l
  | .D1 l => Npos (of_hex_uint_acc l xH)
  | .D2 l => Npos (of_hex_uint_acc l (xO xH))
  | .D3 l => Npos (of_hex_uint_acc l (xI xH))
  | .D4 l => Npos (of_hex_uint_acc l (xO (xO xH)))
  | .D5 l => Npos (of_hex_uint_acc l (xI (xO xH)))
  | .D6 l => Npos (of_hex_uint_acc l (xO (xI xH)))
  | .D7 l => Npos (of_hex_uint_acc l (xI (xI xH)))
  | .D8 l => Npos (of_hex_uint_acc l (xO (xO (xO xH))))
  | .D9 l => Npos (of_hex_uint_acc l (xI (xO (xO xH))))
  | .Da l => Npos (of_hex_uint_acc l (xO (xI (xO xH))))
  | .Db l => Npos (of_hex_uint_acc l (xI (xI (xO xH))))
  | .Dc l => Npos (of_hex_uint_acc l (xO (xO (xI xH))))
  | .Dd l => Npos (of_hex_uint_acc l (xI (xO (xI xH))))
  | .De l => Npos (of_hex_uint_acc l (xO (xI (xI xH))))
  | .Df l => Npos (of_hex_uint_acc l (xI (xI (xI xH))))

/-- The value of a number in either base (Rocq: `Pos.of_num_uint`). -/
def of_num_uint (d : Number.uint) : N :=
  match d with
  | .UIntDecimal d => of_uint d
  | .UIntHexadecimal d => of_hex_uint d

/-- The value of a signed decimal number, if positive (Rocq: `Pos.of_int`). -/
def of_int (d : Decimal.int) : Option positive :=
  match d with
  | .Pos d =>
    match of_uint d with
    | N0 => none
    | Npos p => some p
  | .Neg _ => none

/-- The value of a signed hexadecimal number, if positive (Rocq: `Pos.of_hex_int`). -/
def of_hex_int (d : Hexadecimal.int) : Option positive :=
  match d with
  | .Pos d =>
    match of_hex_uint d with
    | N0 => none
    | Npos p => some p
  | .Neg _ => none

/-- The value of a signed number in either base, if positive (Rocq: `Pos.of_num_int`). -/
def of_num_int (d : Number.int) : Option positive :=
  match d with
  | .IntDecimal d => of_int d
  | .IntHexadecimal d => of_hex_int d

/-- The little-endian decimal digits of `p` (Rocq: `Pos.to_little_uint`). -/
def to_little_uint (p : positive) : Decimal.uint :=
  match p with
  | xH => .D1 .Nil
  | xI p => Decimal.Little.succ_double (to_little_uint p)
  | xO p => Decimal.Little.double (to_little_uint p)

/-- The decimal digits of `p` (Rocq: `Pos.to_uint`). -/
def to_uint (p : positive) : Decimal.uint := Decimal.rev (to_little_uint p)

/-- The little-endian hexadecimal digits of `p` (Rocq: `Pos.to_little_hex_uint`). -/
def to_little_hex_uint (p : positive) : Hexadecimal.uint :=
  match p with
  | xH => .D1 .Nil
  | xI p => Hexadecimal.Little.succ_double (to_little_hex_uint p)
  | xO p => Hexadecimal.Little.double (to_little_hex_uint p)

/-- The hexadecimal digits of `p` (Rocq: `Pos.to_hex_uint`). -/
def to_hex_uint (p : positive) : Hexadecimal.uint := Hexadecimal.rev (to_little_hex_uint p)

/-- Rocq: `Pos.to_num_uint`. -/
def to_num_uint (p : positive) : Number.uint := .UIntDecimal (to_uint p)

/-- Rocq: `Pos.to_num_hex_uint`. -/
def to_num_hex_uint (n : positive) : Number.uint := .UIntHexadecimal (to_hex_uint n)

/-- Rocq: `Pos.to_int`. -/
def to_int (n : positive) : Decimal.int := .Pos (to_uint n)

/-- Rocq: `Pos.to_hex_int`. -/
def to_hex_int (p : positive) : Hexadecimal.int := .Pos (to_hex_uint p)

/-- Rocq: `Pos.to_num_int`. -/
def to_num_int (n : positive) : Number.int := .IntDecimal (to_int n)

/-- Rocq: `Pos.to_num_hex_int`. -/
def to_num_hex_int (n : positive) : Number.int := .IntHexadecimal (to_hex_int n)

end Pos
