/- SPDX-License-Identifier: LGPL-2.1-or-later
This file is a Lean 4 translation of part of CompCert, as distributed with Vellvm (commit 7f0610c),
copyright INRIA, distributed under the GNU Lesser General Public License version 2.1 or later
(LICENSES/LGPL-2.1.txt) and also under the INRIA Non-Commercial License. The translation, by Mistral
AI (2026), is distributed under the GNU Lesser General Public License version 2.1 or later.
THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Numeric.Rocqlib

/-!
# Operations on binary integers (Rocq: `Vellvm.Numeric.Zbits`)

The definitions of CompCert's `Zbits`, ported literally in the source order; its lemmas are not
ported. None of them is in the closure: Vellvm's `Integers.v` does not import `Zbits` but has
its own copies of `P_mod_two_p`, `Zshiftin`, `Zzero_ext`, `Zsign_ext`, `Z_one_bits`,
`powerserie` and `Zsize` (`Vellvm/Numeric/Integers.lean`); Rocq's `Numeric` exports both, `Zbits`
last.

`Z_mod_two_p` and `powerserie` use `two_power_nat` and `two_p` of `Stdlib.ZArith.Zpower`, which
the Stdlib port does not have yet: they are defined privately below, literally.
-/

namespace Vellvm.Numeric.Zbits

open Vellvm.Numeric.Rocqlib

/-! ## Missing definitions of `Stdlib.ZArith.Zpower` (private, not part of this file's port) -/

/-- Rocq: `shift_nat n z := nat_rect _ z (fun _ => xO) n`, `2^n * z`. -/
private def shift_nat (n : Nat) (z : positive) : positive :=
  Nat.rec (motive := fun _ => positive) z (fun _ => xO) n

/-- Rocq: `two_power_nat n := Zpos (shift_nat n 1)`. -/
private def two_power_nat (n : Nat) : Z := Zpos (shift_nat n xH)

/-- Rocq: `two_p`, `2^x`, `0` for a negative `x`. -/
private def two_p (x : Z) : Z :=
  match x with
  | Z0 => 1
  | Zpos y => two_power_pos y
  | Zneg _ => 0

/-! ## Modulo arithmetic -/

section EQ_MODULO

variable (modul : Z)

/-- Equality modulo `modul` (a proposition; Rocq: `eqmod`). -/
def eqmod (x y : Z) : Prop := ∃ k, x = k * modul + y

end EQ_MODULO

/-! ## Fast normalization modulo `2^n` -/

/-- `p mod 2^n` (Rocq: `P_mod_two_p`). -/
def P_mod_two_p (p : positive) (n : Nat) : Z :=
  match n with
  | 0 => 0
  | m + 1 =>
    match p with
    | xH => 1
    | xO q => Z.double (P_mod_two_p q m)
    | xI q => Z.succ_double (P_mod_two_p q m)
termination_by structural n

/-- `x mod 2^n` (Rocq: `Z_mod_two_p`). -/
def Z_mod_two_p (x : Z) (n : Nat) : Z :=
  match x with
  | Z0 => 0
  | Zpos p => P_mod_two_p p n
  | Zneg p =>
    let r := P_mod_two_p p n
    match zeq r 0 with
    | isTrue _ => 0
    | isFalse _ => two_power_nat n - r

/-! ## Bit-level operations and properties -/

/-- Shift `x` left by one and insert `b` as the low bit of the result. -/
def Zshiftin (b : Bool) (x : Z) : Z :=
  if b then Z.succ_double x else Z.double x

/-! ## Zero and sign extensions

`Zzero_ext n x` keeps the `n` low bits of `x`; `Zsign_ext n x` also extends bit `n - 1` as a sign.
Their `nat`-like recursion is encoded with `Z.iter`, as in Rocq. -/

/-- Rocq: `Zzero_ext`. -/
def Zzero_ext (n : Z) (x : Z) : Z :=
  Z.iter n
    (fun (rec : Z → Z) (x : Z) => Zshiftin (Z.odd x) (rec (Z.div2 x)))
    (fun _ => 0)
    x

/-- Rocq: `Zsign_ext`. -/
def Zsign_ext (n : Z) (x : Z) : Z :=
  Z.iter (Z.pred n)
    (fun (rec : Z → Z) (x : Z) => Zshiftin (Z.odd x) (rec (Z.div2 x)))
    (fun x => if Z.odd x then -1 else 0)
    x

/-! ## Decomposition of a number as a sum of powers of two -/

/-- The positions `i, i+1, …` of the one bits among the `n` low bits of `x` (Rocq:
`Z_one_bits`). -/
def Z_one_bits (n : Nat) (x : Z) (i : Z) : List Z :=
  match n with
  | 0 => []
  | m + 1 =>
    if Z.odd x
    then i :: Z_one_bits m (Z.div2 x) (i + 1)
    else Z_one_bits m (Z.div2 x) (i + 1)
termination_by structural n

/-- `Σ 2^x` over `l` (Rocq: `powerserie`). -/
def powerserie (l : List Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => two_p x + powerserie xs

/-! ## Recognition of powers of two -/

/-- Rocq: `P_is_power2`. -/
def P_is_power2 (p : positive) : Bool :=
  match p with
  | xH => true
  | xO q => P_is_power2 q
  | xI _ => false

/-- `some i` if `x = 2^i` (Rocq: `Z_is_power2`). -/
def Z_is_power2 (x : Z) : Option Z :=
  match x with
  | Z0 => none
  | Zpos p => if P_is_power2 p then some (Z.log2 x) else none
  | Zneg _ => none

/-- `some i` if `x = 2^i - 1` (Rocq: `Z_is_power2m1`). -/
def Z_is_power2m1 (x : Z) : Option Z := Z_is_power2 (Z.succ x)

/-! ## Size of integers, in bits -/

/-- Rocq: `Zsize`. -/
def Zsize (x : Z) : Z :=
  match x with
  | Zpos p => Zpos (Pos.size p)
  | _ => 0

end Vellvm.Numeric.Zbits
