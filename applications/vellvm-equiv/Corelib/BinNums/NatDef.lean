/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.BinNums.PosDef

/-!
# Binary natural numbers, operations (Rocq: `Corelib.BinNums.NatDef`)

Ported literally, in the source order, in the namespace `N` of Rocq's `Module N`.
Rocq's `Stdlib.NArith.BinNatDef` and `BinNat` `Include` this module.
-/

namespace N

/-- `2*x+1` (Rocq: `N.succ_double`). -/
def succ_double (x : N) : N :=
  match x with
  | N0 => Npos xH
  | Npos p => Npos (xI p)

/-- `2*x` (Rocq: `N.double`). -/
def double (n : N) : N :=
  match n with
  | N0 => N0
  | Npos p => Npos (xO p)

/-- `n+1` as a positive number (Rocq: `N.succ_pos`). -/
def succ_pos (n : N) : positive :=
  match n with
  | N0 => xH
  | Npos p => Pos.succ p

/-- Subtraction, truncated at `0` (Rocq: `N.sub`). -/
def sub (n m : N) : N :=
  match n, m with
  | N0, _ => N0
  | n, N0 => n
  | Npos n', Npos m' =>
    match Pos.sub_mask n' m' with
    | Pos.IsPos p => Npos p
    | _ => N0

/-- Comparison (Rocq: `N.compare`). -/
def compare (n m : N) : comparison :=
  match n, m with
  | N0, N0 => .Eq
  | N0, Npos _ => .Lt
  | Npos _, N0 => .Gt
  | Npos n', Npos m' => Pos.compare n' m'

/-- `x ≤ y` (Rocq: `N.leb`). -/
def leb (x y : N) : Bool :=
  match compare x y with
  | .Gt => false
  | _ => true

/-- Euclidean division of a positive number by `b` (Rocq: `N.pos_div_eucl`). -/
def pos_div_eucl (a : positive) (b : N) : N × N :=
  match a with
  | xH =>
    match b with
    | Npos xH => (Npos xH, N0)
    | _ => (N0, Npos xH)
  | xO a' =>
    let (q, r) := pos_div_eucl a' b
    let r' := double r
    if leb b r' then (succ_double q, sub r' b)
    else (double q, r')
  | xI a' =>
    let (q, r) := pos_div_eucl a' b
    let r' := succ_double r
    if leb b r' then (succ_double q, sub r' b)
    else (double q, r')

/-! ## Operations over bits -/

/-- Logical or (Rocq: `N.lor`). -/
def lor (n m : N) : N :=
  match n, m with
  | N0, _ => m
  | _, N0 => n
  | Npos p, Npos q => Npos (Pos.lor p q)

/-- Logical and (Rocq: `N.land`). -/
def land (n m : N) : N :=
  match n, m with
  | N0, _ => N0
  | _, N0 => N0
  | Npos p, Npos q => Pos.land p q

/-- Logical difference (Rocq: `N.ldiff`). -/
def ldiff (n m : N) : N :=
  match n, m with
  | N0, _ => N0
  | _, N0 => n
  | Npos p, Npos q => Pos.ldiff p q

/-- Exclusive or (Rocq: `N.lxor`). -/
def lxor (n m : N) : N :=
  match n, m with
  | N0, _ => m
  | _, N0 => n
  | Npos p, Npos q => Pos.lxor p q

end N
