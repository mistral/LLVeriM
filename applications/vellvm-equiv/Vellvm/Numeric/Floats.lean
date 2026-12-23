/- SPDX-License-Identifier: LGPL-2.1-or-later
This file is a Lean 4 translation of part of CompCert, as distributed with Vellvm (commit 7f0610c),
copyright INRIA, distributed under the GNU Lesser General Public License version 2.1 or later
(LICENSES/LGPL-2.1.txt) and also under the INRIA Non-Commercial License. The translation, by Mistral
AI (2026), is distributed under the GNU Lesser General Public License version 2.1 or later.
THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Numeric.IEEE754_extra
import Vellvm.Numeric.Integers
import Vellvm.Numeric.Archi
import Vellvm.Numeric.Rocqlib

/-!
# Formalization of floating-point numbers, using the Flocq library (Rocq: `Vellvm.Numeric.Floats`)

The definitions the closure needs (extracted module `Floats`), ported literally in the source
order, in the namespace `Vellvm.Numeric.Floats`, with Rocq's `Module Float` and `Module Float32`
as the nested namespaces `Float` and `Float32`. Lemmas are not ported, except those whose proofs
the definitions use (`normalized_nan`, `quiet_nan_64_proof`, ...), proved with integer reasoning
and marked as not part of the port.

Notes on the port:
* Rocq's `Local Notation __ := (eq_refl Datatypes.Lt)` proves `Prec_gt_0 53`, `Prec_lt_emax 53 1024`
  and so on, which are definitional classes in Rocq; here they are one-field structures (see
  `Flocq/Core/FLX.lean`), so `__` is `⟨rfl⟩`. Where `IEEE754_extra.Bconv` takes the plain
  hypothesis `prec2 < emax2`, Rocq's `eq_refl` is `rfl`.
* Flocq's `Binary` is opened and `BinarySingleNaN` is not (Rocq imports `Binary` last, so its
  names win); `Integers`' names are written qualified (`Integers.repr 32 …`), its width explicit
  (Rocq's `@repr 32`); `Archi`'s are qualified, as Rocq writes them.
* Rocq's `comparison` here is `Integers.comparison` (`Ceq`, …); `Datatypes.comparison` is
  `comparison`.
* Outside this namespace, write `Floats.Float.add` (with `open Vellvm.Numeric`), not `Float.add`:
  Lean's own `Float` would take precedence.
* Rocq's `Global Opaque` declarations have no counterpart (they only affect proofs).
-/

namespace Vellvm.Numeric.Floats

open Vellvm.Numeric
open SpecFloat SpecFloat.Aux Zaux FLX Binary Bits
open BinarySingleNaN (mode mode_NE Prec_lt_emax)
open IEEE754_extra

/-- The type of IEE754 double-precision FP numbers (Rocq: `float`). -/
abbrev float : Type := binary64

/-- The type of IEE754 single-precision FP numbers (Rocq: `float32`). -/
abbrev float32 : Type := binary32

/-- Whether a 64-bit float is exactly representable as a 32-bit float; a NaN is if the low 29 bits
of its payload are zero (Rocq: `is_float_representable_as_float32`). -/
def is_float_representable_as_float32 (f : binary_float 53 1024) : Bool :=
  match f with
  | B754_zero _ => true
  | B754_infinity _ => true
  | B754_nan _ m _ => Z.eqb (Z.modulo (Zpos m) (Z.pow 2 29)) 0
  | B754_finite _ m e_minus_52 _ =>
    let e := Z.add e_minus_52 52
    let necessary_mantissa_zero_bits := Z.max 29 (Z.sub (-97) e)
    Z.leb (-149) e && Z.leb e 127
      && Z.eqb (Z.modulo (Z.modulo (Zpos m) (Z.pow 2 53)) (Z.pow 2 necessary_mantissa_zero_bits)) 0

/-! ## Boolean-valued comparisons -/

/-- Rocq: `cmp_of_comparison`. -/
def cmp_of_comparison (c : Integers.comparison) (x : Option comparison) : Bool :=
  match c with
  | .Ceq =>
    match x with | some .Eq => true | _ => false
  | .Cne =>
    match x with | some .Eq => false | _ => true
  | .Clt =>
    match x with | some .Lt => true | _ => false
  | .Cle =>
    match x with | some .Lt | some .Eq => true | _ => false
  | .Cgt =>
    match x with | some .Gt => true | _ => false
  | .Cge =>
    match x with | some .Gt | some .Eq => true | _ => false

/-- Rocq: `ordered_of_comparison`. -/
def ordered_of_comparison (x : Option comparison) : Bool :=
  match x with
  | none => false
  | some _ => true

/-! ## Normalization of NaN payloads -/

/-- `Z.of_nat n` is `n` (not part of the port). -/
theorem of_nat_toInt (n : Nat) : (Z.of_nat n).toInt = n := by
  have h : ∀ m : Nat, (Pos.of_succ_nat m).toNat = m + 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [Pos.of_succ_nat, Pos.toNat_succ, ih]
  cases n with
  | zero => rfl
  | succ n => simp [Z.of_nat, h]

/-- Rocq: `normalized_nan` (not part of the port). -/
theorem normalized_nan (prec : Z) (n : Nat) (p : positive)
    (H : Z.of_nat n = Z.sub prec (Zpos xH)) (H1 : Z.lt (Zpos xH) prec) :
    nan_pl prec (Z.to_pos (Integers.P_mod_two_p p n)) = true := by
  have hn := congrArg Z.toInt H
  rw [of_nat_toInt, Z.toInt_sub] at hn
  rw [Z.lt_iff_toInt] at H1
  simp only [Z.toInt_Zpos, positive.toNat] at hn H1
  rw [Bits.nan_pl_iff]
  have hr := Integers.P_mod_two_p_range_toInt n p
  generalize Integers.P_mod_two_p p n = v at hr
  cases v with
  | Z0 => simp [Z.to_pos, digits2_pos]; omega
  | Zneg q => simp at hr; have := Pos.toNat_pos q; omega
  | Zpos q =>
    simp only [Z.to_pos]
    simp only [Z.toInt_Zpos] at hr
    have hq : q.toNat < 2 ^ n := by
      have := hr.2; exact_mod_cast this
    have := isDig_upper (digits2_pos_spec q) hq
    omega

/-! Transform a Nan payload to a quiet Nan payload. -/

/-- Rocq: `quiet_nan_64_payload`. -/
def quiet_nan_64_payload (p : positive) : positive :=
  Z.to_pos (Integers.P_mod_two_p (Pos.lor p (iter_nat xO 51 xH)) 52)

/-- Rocq: `quiet_nan_64_proof` (not part of the port). -/
theorem quiet_nan_64_proof (p : positive) : nan_pl 53 (quiet_nan_64_payload p) = true :=
  normalized_nan 53 52 _ rfl rfl

/-- Rocq: `quiet_nan_64`. -/
def quiet_nan_64 (sp : Bool × positive) : {x : float // is_nan 53 1024 x = true} :=
  match sp with
  | (s, p) => ⟨B754_nan s (quiet_nan_64_payload p) (quiet_nan_64_proof p), rfl⟩

/-- Rocq: `default_nan_64`. -/
def default_nan_64 : {x : float // is_nan 53 1024 x = true} := quiet_nan_64 Archi.default_nan_64

/-- Rocq: `quiet_nan_32_payload`. -/
def quiet_nan_32_payload (p : positive) : positive :=
  Z.to_pos (Integers.P_mod_two_p (Pos.lor p (iter_nat xO 22 xH)) 23)

/-- Rocq: `quiet_nan_32_proof` (not part of the port). -/
theorem quiet_nan_32_proof (p : positive) : nan_pl 24 (quiet_nan_32_payload p) = true :=
  normalized_nan 24 23 _ rfl rfl

/-- Rocq: `quiet_nan_32`. -/
def quiet_nan_32 (sp : Bool × positive) : {x : float32 // is_nan 24 128 x = true} :=
  match sp with
  | (s, p) => ⟨B754_nan s (quiet_nan_32_payload p) (quiet_nan_32_proof p), rfl⟩

/-- Rocq: `default_nan_32`. -/
def default_nan_32 : {x : float32 // is_nan 24 128 x = true} := quiet_nan_32 Archi.default_nan_32

/-! Narrowing a NaN payload without quieting it, for the `float 0x...` literal form: the mantissa
field shifted right by 29, the quiet bit not forced. -/

/-- Rocq: `narrow_nan_32_payload`. -/
def narrow_nan_32_payload (p : positive) : positive :=
  Z.to_pos (Integers.P_mod_two_p (Pos.shiftr_nat p 29) 23)

/-- Rocq: `narrow_nan_32_proof` (not part of the port). -/
theorem narrow_nan_32_proof (p : positive) : nan_pl 24 (narrow_nan_32_payload p) = true :=
  normalized_nan 24 23 _ rfl rfl

/-- Rocq: `narrow_nan_32`. -/
def narrow_nan_32 (f : float) : {x : float32 // is_nan 24 128 x = true} :=
  match f with
  | B754_nan s p _ => ⟨B754_nan s (narrow_nan_32_payload p) (narrow_nan_32_proof p), rfl⟩
  | _ => default_nan_32

/-- Converts a 64-bit float to a 32-bit float, or fails if not exactly representable (Rocq:
`float_to_float32`). -/
def float_to_float32 (f : float) : Option float32 :=
  if is_float_representable_as_float32 f
  then some (Bconv 53 1024 24 128 ⟨rfl⟩ rfl narrow_nan_32 mode_NE f)
  else none

/-! ## Double-precision FP numbers -/

namespace Float

/-! ### NaN payload manipulations -/

/-- Rocq: `Float.expand_nan_payload`. -/
def expand_nan_payload (p : positive) : positive := Pos.shiftl_nat p 29

/-- Rocq: `Float.expand_nan_proof` (not part of the port). -/
theorem expand_nan_proof (p : positive) (K : nan_pl 24 p = true) :
    nan_pl 53 (expand_nan_payload p) = true := by
  have hs : ∀ n : Nat, (Pos.shiftl_nat p n).toNat = p.toNat * 2 ^ n := by
    intro n
    induction n with
    | zero => simp [Pos.shiftl_nat]
    | succ n ih => simp only [Pos.shiftl_nat, Pos.toNat_xO, ih, Nat.pow_succ]; ac_rfl
  rw [Bits.nan_pl_iff] at K ⊢
  have hd := digits2_pos_spec (expand_nan_payload p)
  rw [expand_nan_payload, hs] at hd
  have := isDig_unique hd (isDig_mul_pow 29 (digits2_pos_spec p) (Pos.toNat_pos p))
  simp only [expand_nan_payload]
  simp at K ⊢
  omega

/-- Rocq: `Float.expand_nan`. -/
def expand_nan (s : Bool) (p : positive) (H : nan_pl 24 p = true) :
    {x : float // is_nan 53 1024 x = true} :=
  ⟨B754_nan s (expand_nan_payload p) (expand_nan_proof p H), rfl⟩

/-- Rocq: `Float.of_single_nan`. -/
def of_single_nan (f : float32) : {x : float // is_nan 53 1024 x = true} :=
  match f with
  | B754_nan s p H =>
    if Archi.float_of_single_preserves_sNaN
    then expand_nan s p H
    else quiet_nan_64 (s, expand_nan_payload p)
  | _ => default_nan_64

/-- Rocq: `Float.reduce_nan_payload`. -/
def reduce_nan_payload (p : positive) : positive :=
  Pos.shiftr_nat (quiet_nan_64_payload p) 29

/-- Rocq: `Float.to_single_nan`. -/
def to_single_nan (f : float) : {x : float32 // is_nan 24 128 x = true} :=
  match f with
  | B754_nan s p _ => quiet_nan_32 (s, reduce_nan_payload p)
  | _ => default_nan_32

/-! NaN payload operations for opposite and absolute value. -/

/-- Rocq: `Float.neg_nan`. -/
def neg_nan (f : float) : {x : float // is_nan 53 1024 x = true} :=
  match f with
  | B754_nan s p H => ⟨B754_nan (!s) p H, rfl⟩
  | _ => default_nan_64

/-- Rocq: `Float.abs_nan`. -/
def abs_nan (f : float) : {x : float // is_nan 53 1024 x = true} :=
  match f with
  | B754_nan _ p H => ⟨B754_nan false p H, rfl⟩
  | _ => default_nan_64

/-! When an arithmetic operation returns a NaN, its payload is the default one or that of a NaN
argument, chosen by `Archi.choose_nan_64`; signaling NaNs become quiet. -/

/-- Rocq: `Float.cons_pl`. -/
def cons_pl (x : float) (l : List (Bool × positive)) : List (Bool × positive) :=
  match x with
  | B754_nan s p _ => (s, p) :: l
  | _ => l

/-- Rocq: `Float.unop_nan`. -/
def unop_nan (x : float) : {x : float // is_nan 53 1024 x = true} :=
  quiet_nan_64 (Archi.choose_nan_64 (cons_pl x []))

/-- Rocq: `Float.binop_nan`. -/
def binop_nan (x y : float) : {x : float // is_nan 53 1024 x = true} :=
  quiet_nan_64 (Archi.choose_nan_64 (cons_pl x (cons_pl y [])))

/-- The NaN of `fma x y z`, the arguments examined in the order `Archi.fma_order` (Rocq:
`Float.fma_nan_1`). -/
def fma_nan_1 (x y z : float) : {x : float // is_nan 53 1024 x = true} :=
  match Archi.fma_order x y z with
  | ((a, b), c) => quiet_nan_64 (Archi.choose_nan_64 (cons_pl a (cons_pl b (cons_pl c []))))

/-- Rocq: `Float.fma_nan`. -/
def fma_nan (x y z : float) : {x : float // is_nan 53 1024 x = true} :=
  match x, y with
  | B754_infinity _, B754_zero _ | B754_zero _, B754_infinity _ =>
    if Archi.fma_invalid_mul_is_nan
    then quiet_nan_64 (Archi.choose_nan_64 (Archi.default_nan_64 :: cons_pl z []))
    else fma_nan_1 x y z
  | _, _ =>
    fma_nan_1 x y z

/-! ### Operations over double-precision floats -/

/-- The float `+0.0` (Rocq: `Float.zero`). -/
def zero : float := B754_zero false

/-- Rocq: `Float.eq_dec`. -/
def eq_dec : ∀ f1 f2 : float, Decidable (f1 = f2) := Beq_dec _ _

/-! Arithmetic operations -/

/-- Opposite, change sign (Rocq: `Float.neg`). -/
def neg : float → float := Bopp _ _ neg_nan
/-- Absolute value, set sign to `+` (Rocq: `Float.abs`). -/
def abs : float → float := Babs _ _ abs_nan
/-- Square root (Rocq: `Float.sqrt`). -/
def sqrt : float → float :=
  Bsqrt 53 1024 ⟨rfl⟩ ⟨rfl⟩ unop_nan mode_NE
/-- Addition (Rocq: `Float.add`). -/
def add : float → float → float :=
  Bplus 53 1024 ⟨rfl⟩ ⟨rfl⟩ binop_nan mode_NE
/-- Subtraction (Rocq: `Float.sub`). -/
def sub : float → float → float :=
  Bminus 53 1024 ⟨rfl⟩ ⟨rfl⟩ binop_nan mode_NE
/-- Multiplication (Rocq: `Float.mul`). -/
def mul : float → float → float :=
  Bmult 53 1024 ⟨rfl⟩ ⟨rfl⟩ binop_nan mode_NE
/-- Division (Rocq: `Float.div`). -/
def div : float → float → float :=
  Bdiv 53 1024 ⟨rfl⟩ ⟨rfl⟩ binop_nan mode_NE
/-- Fused multiply-add `x * y + z` (Rocq: `Float.fma`). -/
def fma : float → float → float → float :=
  Bfma 53 1024 ⟨rfl⟩ ⟨rfl⟩ fma_nan mode_NE
/-- General comparison (Rocq: `Float.compare`). -/
def compare (f1 f2 : float) : Option comparison :=
  Bcompare 53 1024 f1 f2
/-- Boolean comparison (Rocq: `Float.cmp`). -/
def cmp (c : Integers.comparison) (f1 f2 : float) : Bool :=
  cmp_of_comparison c (compare f1 f2)
/-- Rocq: `Float.ordered`. -/
def ordered (f1 f2 : float) : Bool :=
  ordered_of_comparison (compare f1 f2)

/-! Conversions -/

/-- Rocq: `Float.of_single`. -/
def of_single : float32 → float := Bconv _ _ 53 1024 ⟨rfl⟩ rfl of_single_nan mode_NE
/-- Rocq: `Float.to_single`. -/
def to_single : float → float32 := Bconv _ _ 24 128 ⟨rfl⟩ rfl to_single_nan mode_NE

/-- Conversion to a signed 32-bit int (Rocq: `Float.to_int`). -/
def to_int (f : float) : Option (Integers.bit_int 32) :=
  Rocqlib.option_map (Integers.repr 32)
    (ZofB_range _ _ f (Integers.min_signed 32) (Integers.max_signed 32))
/-- Conversion to an unsigned 32-bit int (Rocq: `Float.to_intu`). -/
def to_intu (f : float) : Option (Integers.bit_int 32) :=
  Rocqlib.option_map (Integers.repr 32) (ZofB_range _ _ f 0 (Integers.max_unsigned 32))
/-- Conversion to a signed 64-bit int (Rocq: `Float.to_long`). -/
def to_long (f : float) : Option (Integers.bit_int 64) :=
  Rocqlib.option_map (Integers.repr 64)
    (ZofB_range _ _ f (Integers.min_signed 64) (Integers.max_signed 64))
/-- Conversion to an unsigned 64-bit int (Rocq: `Float.to_longu`). -/
def to_longu (f : float) : Option (Integers.bit_int 64) :=
  Rocqlib.option_map (Integers.repr 64) (ZofB_range _ _ f 0 (Integers.max_unsigned 64))

/-- Conversion from a signed 32-bit int (Rocq: `Float.of_int`). -/
def of_int (n : Integers.bit_int 32) : float :=
  BofZ 53 1024 ⟨rfl⟩ ⟨rfl⟩ (Integers.signed 32 n)
/-- Conversion from an unsigned 32-bit int (Rocq: `Float.of_intu`). -/
def of_intu (n : Integers.bit_int 32) : float :=
  BofZ 53 1024 ⟨rfl⟩ ⟨rfl⟩ (Integers.unsigned 32 n)

/-- Conversion from a signed 64-bit int (Rocq: `Float.of_long`). -/
def of_long (n : Integers.bit_int 64) : float :=
  BofZ 53 1024 ⟨rfl⟩ ⟨rfl⟩ (Integers.signed 64 n)
/-- Conversion from an unsigned 64-bit int (Rocq: `Float.of_longu`). -/
def of_longu (n : Integers.bit_int 64) : float :=
  BofZ 53 1024 ⟨rfl⟩ ⟨rfl⟩ (Integers.unsigned 64 n)

/-- The float nearest to `intPart * base ^ expPart` (Rocq: `Float.from_parsed`). -/
def from_parsed (base intPart : positive) (expPart : Z) : float :=
  Bparse 53 1024 ⟨rfl⟩ ⟨rfl⟩ base intPart expPart

/-! Conversions between floats and their concrete in-memory representation as a sequence of 64
bits. -/

/-- Rocq: `Float.to_bits`. -/
def to_bits (f : float) : Integers.bit_int 64 := Integers.repr 64 (bits_of_b64 f)
/-- Rocq: `Float.of_bits`. -/
def of_bits (b : Integers.bit_int 64) : float := b64_of_bits (Integers.unsigned 64 b)

/-- Rocq: `Float.from_words`. -/
def from_words (hi lo : Integers.bit_int 32) : float := of_bits (Integers.ofwords hi lo)

/-! ### Properties (not ported), and the constants defined among them -/

/-- Divisions that can be turned into multiplications by an inverse (Rocq:
`Float.exact_inverse`). -/
def exact_inverse : float → Option float := Bexact_inverse 53 1024 ⟨rfl⟩ ⟨rfl⟩

/-- `0x8000_0000` (Rocq: `Float.ox8000_0000`). -/
def ox8000_0000 : Integers.bit_int 32 := Integers.repr 32 (Integers.half_modulus 32)
/-- `0x7FFF_FFFF` (Rocq: `Float.ox7FFF_FFFF`). -/
def ox7FFF_FFFF : Integers.bit_int 32 := Integers.repr 32 (Integers.max_signed 32)

/-- `0x4330_0000` (Rocq: `Float.ox4330_0000`). -/
def ox4330_0000 : Integers.bit_int 32 := Integers.repr 32 1127219200

/-- `0x4530_0000` (Rocq: `Float.ox4530_0000`). -/
def ox4530_0000 : Integers.bit_int 32 := Integers.repr 32 1160773632

end Float

/-! ## Single-precision FP numbers -/

namespace Float32

/-- Rocq: `Float32.neg_nan`. -/
def neg_nan (f : float32) : {x : float32 // is_nan 24 128 x = true} :=
  match f with
  | B754_nan s p H => ⟨B754_nan (!s) p H, rfl⟩
  | _ => default_nan_32

/-- Rocq: `Float32.abs_nan`. -/
def abs_nan (f : float32) : {x : float32 // is_nan 24 128 x = true} :=
  match f with
  | B754_nan _ p H => ⟨B754_nan false p H, rfl⟩
  | _ => default_nan_32

/-- Rocq: `Float32.cons_pl`. -/
def cons_pl (x : float32) (l : List (Bool × positive)) : List (Bool × positive) :=
  match x with
  | B754_nan s p _ => (s, p) :: l
  | _ => l

/-- Rocq: `Float32.unop_nan`. -/
def unop_nan (x : float32) : {x : float32 // is_nan 24 128 x = true} :=
  quiet_nan_32 (Archi.choose_nan_32 (cons_pl x []))

/-- Rocq: `Float32.binop_nan`. -/
def binop_nan (x y : float32) : {x : float32 // is_nan 24 128 x = true} :=
  quiet_nan_32 (Archi.choose_nan_32 (cons_pl x (cons_pl y [])))

/-- Rocq: `Float32.fma_nan_1`. -/
def fma_nan_1 (x y z : float32) : {x : float32 // is_nan 24 128 x = true} :=
  match Archi.fma_order x y z with
  | ((a, b), c) => quiet_nan_32 (Archi.choose_nan_32 (cons_pl a (cons_pl b (cons_pl c []))))

/-- Rocq: `Float32.fma_nan`. -/
def fma_nan (x y z : float32) : {x : float32 // is_nan 24 128 x = true} :=
  match x, y with
  | B754_infinity _, B754_zero _ | B754_zero _, B754_infinity _ =>
    if Archi.fma_invalid_mul_is_nan
    then quiet_nan_32 (Archi.choose_nan_32 (Archi.default_nan_32 :: cons_pl z []))
    else fma_nan_1 x y z
  | _, _ =>
    fma_nan_1 x y z

/-! ### Operations over single-precision floats -/

/-- The float `+0.0` (Rocq: `Float32.zero`). -/
def zero : float32 := B754_zero false

/-- Rocq: `Float32.eq_dec`. -/
def eq_dec : ∀ f1 f2 : float32, Decidable (f1 = f2) := Beq_dec _ _

/-! Arithmetic operations -/

/-- Opposite, change sign (Rocq: `Float32.neg`). -/
def neg : float32 → float32 := Bopp _ _ neg_nan
/-- Absolute value, set sign to `+` (Rocq: `Float32.abs`). -/
def abs : float32 → float32 := Babs _ _ abs_nan
/-- Square root (Rocq: `Float32.sqrt`). -/
def sqrt : float32 → float32 :=
  Bsqrt 24 128 ⟨rfl⟩ ⟨rfl⟩ unop_nan mode_NE
/-- Addition (Rocq: `Float32.add`). -/
def add : float32 → float32 → float32 :=
  Bplus 24 128 ⟨rfl⟩ ⟨rfl⟩ binop_nan mode_NE
/-- Subtraction (Rocq: `Float32.sub`). -/
def sub : float32 → float32 → float32 :=
  Bminus 24 128 ⟨rfl⟩ ⟨rfl⟩ binop_nan mode_NE
/-- Multiplication (Rocq: `Float32.mul`). -/
def mul : float32 → float32 → float32 :=
  Bmult 24 128 ⟨rfl⟩ ⟨rfl⟩ binop_nan mode_NE
/-- Division (Rocq: `Float32.div`). -/
def div : float32 → float32 → float32 :=
  Bdiv 24 128 ⟨rfl⟩ ⟨rfl⟩ binop_nan mode_NE
/-- Fused multiply-add `x * y + z` (Rocq: `Float32.fma`). -/
def fma : float32 → float32 → float32 → float32 :=
  Bfma 24 128 ⟨rfl⟩ ⟨rfl⟩ fma_nan mode_NE
/-- General comparison (Rocq: `Float32.compare`). -/
def compare (f1 f2 : float32) : Option comparison :=
  Bcompare 24 128 f1 f2
/-- Boolean comparison (Rocq: `Float32.cmp`). -/
def cmp (c : Integers.comparison) (f1 f2 : float32) : Bool :=
  cmp_of_comparison c (compare f1 f2)
/-- Rocq: `Float32.ordered`. -/
def ordered (f1 f2 : float32) : Bool :=
  ordered_of_comparison (compare f1 f2)

/-! Conversions -/

/-- Rocq: `Float32.of_double`. -/
def of_double : float → float32 := Float.to_single
/-- Rocq: `Float32.to_double`. -/
def to_double : float32 → float := Float.of_single

/-- Conversion to a signed 32-bit int (Rocq: `Float32.to_int`). -/
def to_int (f : float32) : Option (Integers.bit_int 32) :=
  Rocqlib.option_map (Integers.repr 32)
    (ZofB_range _ _ f (Integers.min_signed 32) (Integers.max_signed 32))
/-- Conversion to an unsigned 32-bit int (Rocq: `Float32.to_intu`). -/
def to_intu (f : float32) : Option (Integers.bit_int 32) :=
  Rocqlib.option_map (Integers.repr 32) (ZofB_range _ _ f 0 (Integers.max_unsigned 32))
/-- Conversion to a signed 64-bit int (Rocq: `Float32.to_long`). -/
def to_long (f : float32) : Option (Integers.bit_int 64) :=
  Rocqlib.option_map (Integers.repr 64)
    (ZofB_range _ _ f (Integers.min_signed 64) (Integers.max_signed 64))
/-- Conversion to an unsigned 64-bit int (Rocq: `Float32.to_longu`). -/
def to_longu (f : float32) : Option (Integers.bit_int 64) :=
  Rocqlib.option_map (Integers.repr 64) (ZofB_range _ _ f 0 (Integers.max_unsigned 64))

/-- Conversion from a signed 32-bit int (Rocq: `Float32.of_int`). -/
def of_int (n : Integers.bit_int 32) : float32 :=
  BofZ 24 128 ⟨rfl⟩ ⟨rfl⟩ (Integers.signed 32 n)
/-- Conversion from an unsigned 32-bit int (Rocq: `Float32.of_intu`). -/
def of_intu (n : Integers.bit_int 32) : float32 :=
  BofZ 24 128 ⟨rfl⟩ ⟨rfl⟩ (Integers.unsigned 32 n)

/-- Conversion from a signed 64-bit int (Rocq: `Float32.of_long`). -/
def of_long (n : Integers.bit_int 64) : float32 :=
  BofZ 24 128 ⟨rfl⟩ ⟨rfl⟩ (Integers.signed 64 n)
/-- Conversion from an unsigned 64-bit int (Rocq: `Float32.of_longu`). -/
def of_longu (n : Integers.bit_int 64) : float32 :=
  BofZ 24 128 ⟨rfl⟩ ⟨rfl⟩ (Integers.unsigned 64 n)

/-- The float nearest to `intPart * base ^ expPart` (Rocq: `Float32.from_parsed`). -/
def from_parsed (base intPart : positive) (expPart : Z) : float32 :=
  Bparse 24 128 ⟨rfl⟩ ⟨rfl⟩ base intPart expPart

/-! Conversions between floats and their concrete in-memory representation as a sequence of 32
bits. -/

/-- Rocq: `Float32.to_bits`. -/
def to_bits (f : float32) : Integers.bit_int 32 := Integers.repr 32 (bits_of_b32 f)
/-- Rocq: `Float32.of_bits`. -/
def of_bits (b : Integers.bit_int 32) : float32 := b32_of_bits (Integers.unsigned 32 b)

/-! ### Properties (not ported), and the definition among them -/

/-- Divisions that can be turned into multiplications by an inverse (Rocq:
`Float32.exact_inverse`). -/
def exact_inverse : float32 → Option float32 := Bexact_inverse 24 128 ⟨rfl⟩ ⟨rfl⟩

end Float32

end Vellvm.Numeric.Floats
