/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.BinNums.NatDef
import Stdlib.PArith.BinPos

/-!
# Binary natural numbers, operations (Rocq: `Stdlib.NArith.BinNatDef`)

Rocq's `Module N` here `Include`s `Corelib.BinNums.NatDef.N` (`Corelib/BinNums/NatDef.lean`) and
adds the definitions below. Only those the closure needs are ported, literally, in the source
order, in the namespace `N`. Rocq's local numerals `0`, `1` are `N0`, `Npos xH`; its infix
notations are the instances that follow the definitions: `n + m` is `N.add n m`.
-/

namespace N

/-- Rocq: `Definition t := N`. -/
abbrev t := N

/-! ## Successor -/

/-- Successor (Rocq: `N.succ`). -/
def succ (n : N) : N :=
  match n with
  | N0 => Npos xH
  | Npos p => Npos (Pos.succ p)

/-! ## Predecessor -/

/-- Predecessor, `0` for `0` (Rocq: `N.pred`). -/
def pred (n : N) : N :=
  match n with
  | N0 => N0
  | Npos p => Pos.pred_N p

/-! ## Addition -/

/-- Addition (Rocq: `N.add`). -/
def add (n m : N) : N :=
  match n, m with
  | N0, _ => m
  | _, N0 => n
  | Npos p, Npos q => Npos (Pos.add p q)

/-- Rocq: `Infix "+" := add : N_scope`. -/
instance : Add N := ⟨add⟩

/-- Rocq: `Infix "-" := sub : N_scope`. -/
instance : Sub N := ⟨sub⟩

/-! ## Multiplication -/

/-- Multiplication (Rocq: `N.mul`). -/
def mul (n m : N) : N :=
  match n, m with
  | N0, _ => N0
  | _, N0 => N0
  | Npos p, Npos q => Npos (Pos.mul p q)

/-- Rocq: `Infix "*" := mul : N_scope`. -/
instance : Mul N := ⟨mul⟩

/-! ## Boolean equality and comparison -/

/-- Boolean equality (Rocq: `N.eqb`). -/
def eqb (n m : N) : Bool :=
  match n, m with
  | N0, N0 => true
  | Npos p, Npos q => Pos.eqb p q
  | _, _ => false

/-- `x < y` (Rocq: `N.ltb`). -/
def ltb (x y : N) : Bool :=
  match compare x y with
  | .Lt => true
  | _ => false

/-! ## Min and max -/

/-- Maximum (Rocq: `N.max`). -/
def max (n n' : N) : N :=
  match compare n n' with
  | .Lt | .Eq => n'
  | .Gt => n

/-! ## Power -/

/-- `n ^ p` (Rocq: `N.pow`). -/
def pow (n p : N) : N :=
  match p, n with
  | N0, _ => Npos xH
  | _, N0 => N0
  | Npos p, Npos q => Npos (Pos.pow q p)

/-! ## Base-2 logarithm -/

/-- Base-2 logarithm, rounded down; `0` for `0` (Rocq: `N.log2`). -/
def log2 (n : N) : N :=
  match n with
  | N0 => N0
  | Npos xH => N0
  | Npos (xO p) => Npos (Pos.size p)
  | Npos (xI p) => Npos (Pos.size p)

/-! ## Euclidean division -/

/-- Division with remainder; `(0, a)` for `b = 0` (Rocq: `N.div_eucl`). -/
def div_eucl (a b : N) : N × N :=
  match a, b with
  | N0, _ => (N0, N0)
  | _, N0 => (N0, a)
  | Npos na, _ => pos_div_eucl na b

/-- Division, `0` for `b = 0` (Rocq: `N.div`). -/
def div (a b : N) : N := Prod.fst (div_eucl a b)

/-- Remainder, `a` for `b = 0` (Rocq: `N.modulo`). -/
def modulo (a b : N) : N := Prod.snd (div_eucl a b)

/-- Rocq: `Infix "/" := div : N_scope`. -/
instance : Div N := ⟨div⟩
/-- Rocq: `Infix "mod" := modulo : N_scope`. -/
instance : Mod N := ⟨modulo⟩

/-! ## Checking whether a particular bit is set or not -/

/-- Bit `n` of `a` (Rocq: `N.testbit`). -/
def testbit (a n : N) : Bool :=
  match a with
  | N0 => false
  | Npos p => Pos.testbit p n

/-! ## Translation from `N` to `nat` and back -/

/-- The value of `a` as a `nat` (Rocq: `N.to_nat`). -/
def to_nat (a : N) : Nat :=
  match a with
  | N0 => 0
  | Npos p => Pos.to_nat p

/-- `n` as a binary natural number (Rocq: `N.of_nat`). -/
def of_nat (n : Nat) : N :=
  match n with
  | 0 => N0
  | n' + 1 => Npos (Pos.of_succ_nat n')

/-! ## Conversion with a decimal representation for printing/parsing -/

/-- The hexadecimal digits of `n` (Rocq: `N.to_hex_uint`). -/
def to_hex_uint (n : N) : Hexadecimal.uint :=
  match n with
  | N0 => Hexadecimal.zero
  | Npos p => Pos.to_hex_uint p

end N
