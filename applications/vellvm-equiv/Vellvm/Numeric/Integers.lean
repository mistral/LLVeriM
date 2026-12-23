/- SPDX-License-Identifier: LGPL-2.1-or-later
This file is a Lean 4 translation of part of CompCert, as distributed with Vellvm (commit 7f0610c),
copyright INRIA, distributed under the GNU Lesser General Public License version 2.1 or later
(LICENSES/LGPL-2.1.txt) and also under the INRIA Non-Commercial License. The translation, by Mistral
AI (2026), is distributed under the GNU Lesser General Public License version 2.1 or later.
THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Numeric.Rocqlib
import Vellvm.Numeric.Archi

/-!
# Machine integers modulo `2^N` (Rocq: `Vellvm.Numeric.Integers`)

Vellvm's version of CompCert's `Integers`: instead of a functor over a `WORDSIZE`, the width is
the section variable `wordsize : positive` of `Section MakeInt`, and the integers of width `w`
are `bit_int w`. Ported literally, in the source order: every definition of the file, the ones
of the closure (extracted module `Integers`) and the others;
lemmas are not ported.

Notes on the port:
* The section variable is an explicit argument of every definition that uses it, as in the
  extracted OCaml (`Integers.unsigned sz x`); Rocq makes it implicit (`@Integers.unsigned sz x`).
  Definitions that do not use it (`P_mod_two_p`, `Zshiftin`, `Z_one_bits`, …) do not take it.
* `bit_int` keeps its range proof `intrange`, proved by `Z_mod_modulus_range'` as in Rocq; that
  lemma and those it needs follow `Z_mod_modulus`, stated on Lean's `Int` through the bridge
  `Z.toInt` (they are not part of the port).
* `zeq` gives a `Decidable`, `zlt` and `zle` a `PSum` (`Vellvm/Numeric/Rocqlib.lean`): Rocq's
  `if zlt x y then a else b` is `match zlt x y with | .inl _ => a | .inr _ => b`, and its
  coercion of a `sumbool` to `bool` (`zle a b && …`) is written `proj_sumbool (zle a b) && …`.
* `and`, `or`, `xor`, `not` keep their names, which hide Lean's boolean `and`, `or`, `xor`, `not`
  in this namespace: booleans are combined with `&&`, `||`, `!` here.
* `powerserie` uses `two_p` of `Stdlib.ZArith.Zpower`, which the Stdlib port does not have yet:
  it is defined privately below, literally.
* Rocq's `comparison` here is Integers' own (`Ceq`, `Cne`, …), not `Datatypes.comparison`.
-/

namespace Vellvm.Numeric.Integers

open Vellvm.Numeric.Rocqlib

/-! ## Comparisons -/

inductive comparison : Type where
  /-- same -/
  | Ceq : comparison
  /-- different -/
  | Cne : comparison
  /-- less than -/
  | Clt : comparison
  /-- less than or equal -/
  | Cle : comparison
  /-- greater than -/
  | Cgt : comparison
  /-- greater than or equal -/
  | Cge : comparison
  deriving DecidableEq, Inhabited, Repr

export comparison (Ceq Cne Clt Cle Cgt Cge)

def negate_comparison (c : comparison) : comparison :=
  match c with
  | Ceq => Cne
  | Cne => Ceq
  | Clt => Cge
  | Cle => Cgt
  | Cgt => Cle
  | Cge => Clt

def swap_comparison (c : comparison) : comparison :=
  match c with
  | Ceq => Ceq
  | Cne => Cne
  | Clt => Cgt
  | Cle => Cge
  | Cgt => Clt
  | Cge => Cle

/-! ## Memoized per-width constants

The common widths return literals; the `_eq` lemmas below give the general definitions. -/

def pos_to_nat_memo (w : positive) : Nat :=
  if Pos.eqb w 64 then 64
  else if Pos.eqb w 32 then 32
  else if Pos.eqb w 8 then 8
  else if Pos.eqb w 1 then 1
  else if Pos.eqb w 16 then 16
  else if Pos.eqb w 128 then 128
  else Pos.to_nat w

def two_power_pos_memo (w : positive) : Z :=
  if Pos.eqb w 64 then 18446744073709551616
  else if Pos.eqb w 32 then 4294967296
  else if Pos.eqb w 8 then 256
  else if Pos.eqb w 1 then 2
  else if Pos.eqb w 16 then 65536
  else if Pos.eqb w 128 then 340282366920938463463374607431768211456
  else two_power_pos w

def half_two_power_pos_memo (w : positive) : Z :=
  if Pos.eqb w 64 then 9223372036854775808
  else if Pos.eqb w 32 then 2147483648
  else if Pos.eqb w 8 then 128
  else if Pos.eqb w 1 then 1
  else if Pos.eqb w 16 then 32768
  else if Pos.eqb w 128 then 170141183460469231731687303715884105728
  else two_power_pos w / 2

section MakeInt

variable (wordsize : positive)

def zwordsize : Z := Zpos wordsize
def natwordsize : Nat := pos_to_nat_memo wordsize
def modulus : Z := two_power_pos_memo wordsize
def half_modulus : Z := half_two_power_pos_memo wordsize

def max_unsigned : Z := modulus wordsize - 1
def max_signed : Z := half_modulus wordsize - 1
def min_signed : Z := - half_modulus wordsize

/-! ## Representation of machine integers

A machine integer is a Rocq arbitrary-precision integer (type `Z`) plus a proof that it is in the
range 0 (included) to `modulus` (excluded). -/

structure bit_int : Type where
  mkint ::
  intval : Z
  intrange : -1 < intval ∧ intval < modulus wordsize

export bit_int (mkint intval intrange)

/-! Fast normalization modulo `2^wordsize` -/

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

/-- `x mod modulus` (Rocq: `Z_mod_modulus`). -/
def Z_mod_modulus (x : Z) : Z :=
  match x with
  | Z0 => 0
  | Zpos p => P_mod_two_p p (natwordsize wordsize)
  | Zneg p =>
    let r := P_mod_two_p p (natwordsize wordsize)
    match zeq r 0 with
    | isTrue _ => 0
    | isFalse _ => modulus wordsize - r

/-! ### The range of `Z_mod_modulus` (lemmas, not part of the port)

Rocq's `pos_to_nat_memo_eq`, `two_power_pos_memo_eq` and `Z_mod_modulus_range'`, with the same
statements, and the facts on `Int` that prove them. -/

theorem iter_op_add_toNat (p : positive) (a : Nat) : Pos.iter_op Nat.add p a = p.toNat * a := by
  induction p generalizing a with
  | xH => simp [Pos.iter_op]
  | xO p ih =>
    simp only [Pos.iter_op, ih, Pos.toNat_xO, Nat.add_eq, Nat.mul_add, Nat.two_mul, Nat.add_mul]
  | xI p ih =>
    simp only [Pos.iter_op, ih, Pos.toNat_xI, Nat.add_eq, Nat.mul_add, Nat.two_mul, Nat.add_mul,
      Nat.one_mul]
    omega

theorem to_nat_toNat (p : positive) : Pos.to_nat p = p.toNat := by
  simp [Pos.to_nat, iter_op_add_toNat]

theorem iter_xO_toNat (n z : positive) : (Pos.iter xO z n).toNat = 2 ^ n.toNat * z.toNat := by
  induction n generalizing z with
  | xH => simp [Pos.iter]
  | xO n ih =>
    simp only [Pos.iter, ih, Pos.toNat_xO]
    rw [Nat.two_mul, Nat.pow_add, Nat.mul_assoc]
  | xI n ih =>
    simp only [Pos.iter, ih, Pos.toNat_xO, Pos.toNat_xI]
    rw [show 2 * n.toNat + 1 = n.toNat + n.toNat + 1 by omega, Nat.pow_succ, Nat.pow_add]
    ac_rfl

theorem two_power_pos_toInt (w : positive) : (two_power_pos w).toInt = 2 ^ Pos.to_nat w := by
  simp [two_power_pos, shift_pos, iter_xO_toNat, to_nat_toNat]

/-- Rocq: `pos_to_nat_memo_eq`. -/
theorem pos_to_nat_memo_eq (w : positive) : pos_to_nat_memo w = Pos.to_nat w := by
  unfold pos_to_nat_memo
  repeat' split
  all_goals first
    | rfl
    | (rename_i h; rw [(Pos.eqb_eq _ _).1 h]; decide +kernel)

/-- Rocq: `two_power_pos_memo_eq`. -/
theorem two_power_pos_memo_eq (w : positive) : two_power_pos_memo w = two_power_pos w := by
  unfold two_power_pos_memo
  repeat' split
  all_goals first
    | rfl
    | (rename_i h; rw [(Pos.eqb_eq _ _).1 h]; decide +kernel)

theorem modulus_toInt : (modulus wordsize).toInt = 2 ^ natwordsize wordsize := by
  rw [modulus, natwordsize, two_power_pos_memo_eq, pos_to_nat_memo_eq, two_power_pos_toInt]

theorem P_mod_two_p_range_toInt (n : Nat) (p : positive) :
    0 ≤ (P_mod_two_p p n).toInt ∧ (P_mod_two_p p n).toInt < 2 ^ n := by
  induction n generalizing p with
  | zero => simp [P_mod_two_p]
  | succ m ih =>
    have h2 : (2 : Int) ^ (m + 1) = 2 ^ m * 2 := Int.pow_succ 2 m
    have h1 : (0 : Int) < 2 ^ m := Int.pow_pos (by decide)
    cases p with
    | xH => simp [P_mod_two_p]; omega
    | xO q => have := ih q; simp only [P_mod_two_p, Z.toInt_double]; omega
    | xI q => have := ih q; simp only [P_mod_two_p, Z.toInt_succ_double]; omega

/-- Rocq: `Z_mod_modulus_range'`. -/
theorem Z_mod_modulus_range' (x : Z) :
    -1 < Z_mod_modulus wordsize x ∧ Z_mod_modulus wordsize x < modulus wordsize := by
  have hm := modulus_toInt wordsize
  have hpos : (0 : Int) < 2 ^ natwordsize wordsize := Int.pow_pos (by decide)
  simp only [Z.lt_iff_toInt', Z.toInt_neg, Z.toInt_ofNat]
  cases x with
  | Z0 => simp [Z_mod_modulus]; omega
  | Zpos p =>
    have := P_mod_two_p_range_toInt (natwordsize wordsize) p
    simp only [Z_mod_modulus]
    omega
  | Zneg p =>
    have := P_mod_two_p_range_toInt (natwordsize wordsize) p
    simp only [Z_mod_modulus]
    split
    · simp; omega
    · next hr _ =>
      have hne : (P_mod_two_p p (natwordsize wordsize)).toInt ≠ 0 :=
        fun e => hr (Z.toInt_inj (by simp [e]))
      simp only [Z.toInt_sub']
      omega

/-! The `unsigned` and `signed` functions return the Rocq integer corresponding to the given
machine integer, interpreted as unsigned or signed respectively. -/

def unsigned (n : bit_int wordsize) : Z := intval n

def signed (n : bit_int wordsize) : Z :=
  let x := unsigned wordsize n
  match zlt x (half_modulus wordsize) with
  | .inl _ => x
  | .inr _ => x - modulus wordsize

/-- Conversely, `repr` takes a Rocq integer and returns the corresponding machine integer. The
argument is treated modulo `modulus`. -/
def repr (x : Z) : bit_int wordsize :=
  mkint (Z_mod_modulus wordsize x) (Z_mod_modulus_range' wordsize x)

def zero : bit_int wordsize := repr wordsize 0
def one : bit_int wordsize := repr wordsize 1
def mone : bit_int wordsize := repr wordsize (-1)
def iwordsize : bit_int wordsize := repr wordsize (zwordsize wordsize)

/-- Decidable equality (Rocq: `eq_dec`, a `Defined` lemma: `destruct (zeq intval0 intval1)`). -/
def eq_dec (x y : bit_int wordsize) : Decidable (x = y) :=
  match x, y with
  | mkint intval0 _, mkint intval1 _ =>
    match zeq intval0 intval1 with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (fun e => h (congrArg bit_int.intval e))

/-! ## Arithmetic and logical operations over machine integers -/

def eq (x y : bit_int wordsize) : Bool :=
  match zeq (unsigned wordsize x) (unsigned wordsize y) with
  | isTrue _ => true
  | isFalse _ => false
def lt (x y : bit_int wordsize) : Bool :=
  match zlt (signed wordsize x) (signed wordsize y) with
  | .inl _ => true
  | .inr _ => false
def ltu (x y : bit_int wordsize) : Bool :=
  match zlt (unsigned wordsize x) (unsigned wordsize y) with
  | .inl _ => true
  | .inr _ => false

def neg (x : bit_int wordsize) : bit_int wordsize := repr wordsize (- unsigned wordsize x)

def add (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (unsigned wordsize x + unsigned wordsize y)
def sub (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (unsigned wordsize x - unsigned wordsize y)
def mul (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (unsigned wordsize x * unsigned wordsize y)

def divs (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (Z.quot (signed wordsize x) (signed wordsize y))
def mods (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (Z.rem (signed wordsize x) (signed wordsize y))

def divu (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (unsigned wordsize x / unsigned wordsize y)
def modu (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (unsigned wordsize x % unsigned wordsize y)

/-! Bitwise boolean operations. -/

def and (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (Z.land (unsigned wordsize x) (unsigned wordsize y))
def or (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (Z.lor (unsigned wordsize x) (unsigned wordsize y))
def xor (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (Z.lxor (unsigned wordsize x) (unsigned wordsize y))

def not (x : bit_int wordsize) : bit_int wordsize := xor wordsize x (mone wordsize)

/-! Shifts and rotates. -/

def shl (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (Z.shiftl (unsigned wordsize x) (unsigned wordsize y))
def shru (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (Z.shiftr (unsigned wordsize x) (unsigned wordsize y))
def shr (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (Z.shiftr (signed wordsize x) (unsigned wordsize y))

def rol (x y : bit_int wordsize) : bit_int wordsize :=
  let n := unsigned wordsize y % zwordsize wordsize
  repr wordsize (Z.lor (Z.shiftl (unsigned wordsize x) n)
    (Z.shiftr (unsigned wordsize x) (zwordsize wordsize - n)))
def ror (x y : bit_int wordsize) : bit_int wordsize :=
  let n := unsigned wordsize y % zwordsize wordsize
  repr wordsize (Z.lor (Z.shiftr (unsigned wordsize x) n)
    (Z.shiftl (unsigned wordsize x) (zwordsize wordsize - n)))

def rolm (x a m : bit_int wordsize) : bit_int wordsize := and wordsize (rol wordsize x a) m

/-- Viewed as signed divisions by powers of two, `shrx` rounds towards zero, while `shr` rounds
towards minus infinity. -/
def shrx (x y : bit_int wordsize) : bit_int wordsize :=
  divs wordsize x (shl wordsize (one wordsize) y)

/-! High half of full multiply. -/

def mulhu (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize ((unsigned wordsize x * unsigned wordsize y) / modulus wordsize)
def mulhs (x y : bit_int wordsize) : bit_int wordsize :=
  repr wordsize ((signed wordsize x * signed wordsize y) / modulus wordsize)

/-! Condition flags -/

def negative (x : bit_int wordsize) : bit_int wordsize :=
  if lt wordsize x (zero wordsize) then one wordsize else zero wordsize

def add_carry (x y cin : bit_int wordsize) : bit_int wordsize :=
  match zlt (unsigned wordsize x + unsigned wordsize y + unsigned wordsize cin)
      (modulus wordsize) with
  | .inl _ => zero wordsize
  | .inr _ => one wordsize

def add_overflow (x y cin : bit_int wordsize) : bit_int wordsize :=
  let s := signed wordsize x + signed wordsize y + signed wordsize cin
  if proj_sumbool (zle (min_signed wordsize) s) && proj_sumbool (zle s (max_signed wordsize))
  then zero wordsize else one wordsize

def sub_borrow (x y bin : bit_int wordsize) : bit_int wordsize :=
  match zlt (unsigned wordsize x - unsigned wordsize y - unsigned wordsize bin) 0 with
  | .inl _ => one wordsize
  | .inr _ => zero wordsize

def sub_overflow (x y bin : bit_int wordsize) : bit_int wordsize :=
  let s := signed wordsize x - signed wordsize y - signed wordsize bin
  if proj_sumbool (zle (min_signed wordsize) s) && proj_sumbool (zle s (max_signed wordsize))
  then zero wordsize else one wordsize

/-- `shr_carry x y` is 1 if `x` is negative and at least one 1 bit is shifted away. -/
def shr_carry (x y : bit_int wordsize) : bit_int wordsize :=
  if lt wordsize x (zero wordsize) &&
      !(eq wordsize (and wordsize x (sub wordsize (shl wordsize (one wordsize) y) (one wordsize)))
        (zero wordsize))
  then one wordsize else zero wordsize

/-! Zero and sign extensions -/

/-- Shift `x` left by one and insert `b` as the low bit of the result. -/
def Zshiftin (b : Bool) (x : Z) : Z :=
  if b then Z.succ_double x else Z.double x

/-- The `n` low bits of `x`; its `nat`-like recursion is encoded with `Z.iter`, as in Rocq. -/
def Zzero_ext (n : Z) (x : Z) : Z :=
  Z.iter n
    (fun (rec : Z → Z) (x : Z) => Zshiftin (Z.odd x) (rec (Z.div2 x)))
    (fun _ => 0)
    x

/-- The `n` low bits of `x`, bit `n - 1` extended as a sign. -/
def Zsign_ext (n : Z) (x : Z) : Z :=
  Z.iter (Z.pred n)
    (fun (rec : Z → Z) (x : Z) => Zshiftin (Z.odd x) (rec (Z.div2 x)))
    (fun x => if Z.odd x then -1 else 0)
    x

def zero_ext (n : Z) (x : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (Zzero_ext n (unsigned wordsize x))

def sign_ext (n : Z) (x : bit_int wordsize) : bit_int wordsize :=
  repr wordsize (Zsign_ext n (unsigned wordsize x))

/-! Decomposition of a number as a sum of powers of two. -/

def Z_one_bits (n : Nat) (x : Z) (i : Z) : List Z :=
  match n with
  | 0 => []
  | m + 1 =>
    if Z.odd x
    then i :: Z_one_bits m (Z.div2 x) (i + 1)
    else Z_one_bits m (Z.div2 x) (i + 1)
termination_by structural n

def one_bits (x : bit_int wordsize) : List (bit_int wordsize) :=
  List.map (repr wordsize) (Z_one_bits (natwordsize wordsize) (unsigned wordsize x) 0)

/-! Recognition of powers of two. -/

def is_power2 (x : bit_int wordsize) : Option (bit_int wordsize) :=
  match Z_one_bits (natwordsize wordsize) (unsigned wordsize x) 0 with
  | [i] => some (repr wordsize i)
  | _ => none

/-! Comparisons. -/

def cmp (c : comparison) (x y : bit_int wordsize) : Bool :=
  match c with
  | Ceq => eq wordsize x y
  | Cne => !(eq wordsize x y)
  | Clt => lt wordsize x y
  | Cle => !(lt wordsize y x)
  | Cgt => lt wordsize y x
  | Cge => !(lt wordsize x y)

def cmpu (c : comparison) (x y : bit_int wordsize) : Bool :=
  match c with
  | Ceq => eq wordsize x y
  | Cne => !(eq wordsize x y)
  | Clt => ltu wordsize x y
  | Cle => !(ltu wordsize y x)
  | Cgt => ltu wordsize y x
  | Cge => !(ltu wordsize x y)

def is_false (x : bit_int wordsize) : Prop := x = zero wordsize
def is_true (x : bit_int wordsize) : Prop := x ≠ zero wordsize
def notbool (x : bit_int wordsize) : bit_int wordsize :=
  if eq wordsize x (zero wordsize) then one wordsize else zero wordsize

/-! x86-style extended division and modulus -/

def divmodu2 (nhi nlo : bit_int wordsize) (d : bit_int wordsize) :
    Option (bit_int wordsize × bit_int wordsize) :=
  match eq_dec wordsize d (zero wordsize) with
  | isTrue _ => none
  | isFalse _ =>
    let (q, r) := Z.div_eucl (unsigned wordsize nhi * modulus wordsize + unsigned wordsize nlo)
      (unsigned wordsize d)
    match zle q (max_unsigned wordsize) with
    | .inl _ => some (repr wordsize q, repr wordsize r)
    | .inr _ => none

def divmods2 (nhi nlo : bit_int wordsize) (d : bit_int wordsize) :
    Option (bit_int wordsize × bit_int wordsize) :=
  match eq_dec wordsize d (zero wordsize) with
  | isTrue _ => none
  | isFalse _ =>
    let (q, r) := Z.quotrem (signed wordsize nhi * modulus wordsize + unsigned wordsize nlo)
      (signed wordsize d)
    if proj_sumbool (zle (min_signed wordsize) q) && proj_sumbool (zle q (max_signed wordsize))
    then some (repr wordsize q, repr wordsize r) else none

/-! ## Modulo arithmetic -/

section EQ_MODULO

variable (modul : Z)

/-- Equality modulo `modul` (a proposition). -/
def eqmod (x y : Z) : Prop := ∃ k, x = k * modul + y

end EQ_MODULO

/-- Equality modulo `2^wordsize` (a proposition). -/
def eqm : Z → Z → Prop := eqmod (modulus wordsize)

/-! ## Bit-level reasoning over type `int` -/

def testbit (x : bit_int wordsize) (i : Z) : Bool := Z.testbit (unsigned wordsize x) i

/-! ## Properties of `Z_one_bits` and `is_power2` -/

/-- Rocq: `two_p` of `Stdlib.ZArith.Zpower` (`2^x`, `0` for a negative `x`), missing from the
Stdlib port; private, not part of this file's port. -/
private def two_p (x : Z) : Z :=
  match x with
  | Z0 => 1
  | Zpos y => two_power_pos y
  | Zneg _ => 0

def powerserie (l : List Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => two_p x + powerserie xs

/-! ## Properties of `one_bits` (decomposition in sum of powers of two) -/

def int_of_one_bits (l : List (bit_int wordsize)) : bit_int wordsize :=
  match l with
  | [] => zero wordsize
  | a :: b => add wordsize (shl wordsize (one wordsize) a) (int_of_one_bits b)

/-! Non-overlapping test -/

def no_overlap (ofs1 : bit_int wordsize) (sz1 : Z) (ofs2 : bit_int wordsize) (sz2 : Z) : Bool :=
  let x1 := unsigned wordsize ofs1
  let x2 := unsigned wordsize ofs2
  proj_sumbool (zlt (x1 + sz1) (modulus wordsize)) &&
    proj_sumbool (zlt (x2 + sz2) (modulus wordsize)) &&
    (proj_sumbool (zle (x1 + sz1) x2) || proj_sumbool (zle (x2 + sz2) x1))

/-! Size of integers, in bits. -/

def Zsize (x : Z) : Z :=
  match x with
  | Zpos p => Zpos (Pos.size p)
  | _ => 0

def size (x : bit_int wordsize) : Z := Zsize (unsigned wordsize x)

end MakeInt

/-! ## Decomposing 64-bit ints as pairs of 32-bit ints -/

def loword (n : bit_int 64) : bit_int 32 := repr 32 (unsigned 64 n)

def hiword (n : bit_int 64) : bit_int 32 := repr 32 (unsigned 64 (shru 64 n (repr 64 32)))

def ofwords (hi lo : bit_int 32) : bit_int 64 :=
  or 64 (shl 64 (repr 64 (unsigned 32 hi)) (repr 64 32)) (repr 64 (unsigned 32 lo))

/-! ## Instances (not part of the port)

Rocq has no counterpart: they let Lean's `deriving DecidableEq` (for types holding a `bit_int`)
use `eq_dec`, and display a `bit_int` by its value. -/

instance (w : positive) : DecidableEq (bit_int w) := eq_dec w

instance (w : positive) : Repr (bit_int w) := ⟨fun x _ => Std.Format.text s!"{x.intval}"⟩

end Vellvm.Numeric.Integers
