/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Numeric.Floats
import Vellvm.Syntax.LLVMAst
import Stdlib.ZArith.ZArith_dec
import Corelib.Init.Nat

/-!
# Floating-point literals (Rocq: `Vellvm.Semantics.VellvmFloats`)

The definitions the closure needs (extracted module `VellvmFloats`), ported literally in the source
order, in the namespace `Vellvm.Semantics.VellvmFloats`: the denotation of LLVM's float literals
(`float_syntax`) as `Floats.float32` and `Floats.float`; the class `VFloat` and the definitions
`uint_is_zero`, `xx`, `h`, not in the closure, are ported too.

Notes on the port:
* Rocq's `Program Definition hexadecimal_uint_to_bit_int` takes its range proof from its
  obligation, proved by cases on `Pos.of_hex_uint h`; here
  `hexadecimal_uint_to_bit_int_obligation_1` (not part of the port). Rocq's
  `if Z_lt_dec … then … else …` on the `sumbool` is a `match` on the `Decidable`.
* `Floats.Float.zero`, `Floats.Float32.neg`, … are written with the prefix `Floats.`, since Lean's
  own `Float` and `Float32` would take precedence over a bare `Float.zero`.
-/

namespace Vellvm.Semantics.VellvmFloats

open Vellvm.Numeric
open Vellvm.Numeric.Floats (float float32 float_to_float32)
open Vellvm.Syntax.LLVMAst

/-- The denotation of float literals in a float type (Rocq: `VFloat`). -/
class VFloat (FP : Type) : Type where
  -- representation
  denote_fp_syntax : float_syntax → Option FP

export VFloat (denote_fp_syntax)

/-- Semantic comparison of a `uint` with zero (Rocq: `uint_is_zero`). -/
def uint_is_zero (us : Decimal.uint) : Bool :=
  match Pos.of_uint us with
  | N0 => true
  | Npos _ => false

/-- The digits `123` (Rocq: `xx`). -/
def xx : Decimal.uint := Decimal.D1 (Decimal.D2 (Decimal.D3 Decimal.Nil))

/-- The float32 nearest to `xs.ys * 10^exp`, for a nonnegative literal (Rocq:
`positive_decimal_decimal_signed_to_float32`). -/
def positive_decimal_decimal_signed_to_float32 (xs ys : Decimal.uint) (exp : Decimal.signed_int) :
    float32 :=
  match Pos.of_uint xs with
  | N0 =>
    -- xs is 0
    match Pos.of_uint ys with
    | N0 => -- ys is 0: 000.000
      Floats.Float32.zero
    | Npos yyy =>
      -- 000.123e^exp = yyy * 10^(exp -|yyy|)
      Floats.Float32.from_parsed 10 yyy (Z.sub (Z.of_int exp) (Z.of_nat (Decimal.nb_digits ys)))
  | Npos xxx =>
    match Pos.of_uint ys with
    | N0 =>
      -- 12.000 * 10^exp
      Floats.Float32.from_parsed 10 xxx (Z.of_int exp)
    | Npos yyy =>
      -- 12.345 = 12345 * 10^(exp -|yyy|)
      match N.of_nat (Decimal.nb_digits ys) with
      | N0 => Floats.Float32.zero -- Should not happen since Pos.of_uint <> N0
      | Npos ypos =>
        let xxx_shifted := Pos.mul xxx (IEEE754_extra.pos_pow 10 ypos)
        let total := Pos.add xxx_shifted yyy
        Floats.Float32.from_parsed 10 total
          (Z.sub (Z.of_int exp) (Z.of_nat (Decimal.nb_digits ys)))

/-- The same, with the exponent 0 (Rocq: `positive_decimal_decimal_to_float32`). -/
def positive_decimal_decimal_to_float32 (xs ys : Decimal.uint) : float32 :=
  positive_decimal_decimal_signed_to_float32 xs ys (Nat.to_int 0)

/-- The same as `positive_decimal_decimal_signed_to_float32`, producing a `float` (Rocq:
`positive_decimal_decimal_signed_to_float`). -/
def positive_decimal_decimal_signed_to_float (xs ys : Decimal.uint) (exp : Decimal.signed_int) :
    float :=
  match Pos.of_uint xs with
  | N0 =>
    -- xs is 0
    match Pos.of_uint ys with
    | N0 => -- ys is 0: 000.000
      Floats.Float.zero
    | Npos yyy =>
      -- 000.123e^exp = yyy * 10^(exp -|yyy|)
      Floats.Float.from_parsed 10 yyy (Z.sub (Z.of_int exp) (Z.of_nat (Decimal.nb_digits ys)))
  | Npos xxx =>
    match Pos.of_uint ys with
    | N0 =>
      -- 12.000 * 10^exp
      Floats.Float.from_parsed 10 xxx (Z.of_int exp)
    | Npos yyy =>
      -- 12.345 = 12345 * 10^(exp -|yyy|)
      match N.of_nat (Decimal.nb_digits ys) with
      | N0 => Floats.Float.zero -- Should not happen since Pos.of_uint <> N0
      | Npos ypos =>
        let xxx_shifted := Pos.mul xxx (IEEE754_extra.pos_pow 10 ypos)
        let total := Pos.add xxx_shifted yyy
        Floats.Float.from_parsed 10 total
          (Z.sub (Z.of_int exp) (Z.of_nat (Decimal.nb_digits ys)))

/-- The same, with the exponent 0 (Rocq: `positive_decimal_decimal_to_float`). -/
def positive_decimal_decimal_to_float (xs ys : Decimal.uint) : float :=
  positive_decimal_decimal_signed_to_float xs ys (Nat.to_int 0)

/-- A hexadecimal literal, the bits of a double, as a float32 if it is one exactly (Rocq:
`hexadecimal_uint_to_float32`). -/
def hexadecimal_uint_to_float32 (h : Hexadecimal.uint) : Option float32 :=
  float_to_float32 (Bits.b64_of_bits (Z.of_hex_uint h))

/-- Rocq: `float32_of_float_syntax`. -/
def float32_of_float_syntax (fs : float_syntax) : Option float32 :=
  match fs with
  | FS_decimal (.Decimal (.Pos xs) ys) =>
    some (positive_decimal_decimal_to_float32 xs ys)
  | FS_decimal (.Decimal (.Neg xs) ys) =>
    some (Floats.Float32.neg (positive_decimal_decimal_to_float32 xs ys))
  | FS_decimal (.DecimalExp (.Pos i) ui exp) =>
    some (positive_decimal_decimal_signed_to_float32 i ui exp)
  | FS_decimal (.DecimalExp (.Neg i) ui exp) =>
    some (Floats.Float32.neg (positive_decimal_decimal_signed_to_float32 i ui exp))
  | FS_hex FH_X u => hexadecimal_uint_to_float32 u
  | FS_hex _ _ => none

/-- The range proof of `hexadecimal_uint_to_bit_int` (Rocq: its `Program` obligation, proved by
cases on `Pos.of_hex_uint h`; not part of the port). -/
theorem hexadecimal_uint_to_bit_int_obligation_1 (b : positive) (h : Hexadecimal.uint)
    (H : Z.lt (Z.of_hex_uint h) (Integers.modulus b)) :
    Z.lt (-1) (Z.of_hex_uint h) ∧ Z.lt (Z.of_hex_uint h) (Integers.modulus b) := by
  refine ⟨?_, H⟩
  unfold Z.of_hex_uint Z.of_N
  cases Pos.of_hex_uint h <;> rfl

/-- A hexadecimal literal as an integer of width `b`, if it fits (Rocq:
`hexadecimal_uint_to_bit_int`, a `Program` definition). -/
def hexadecimal_uint_to_bit_int {b : positive} (h : Hexadecimal.uint) :
    Option (Integers.bit_int b) :=
  let z := Z.of_hex_uint h
  match Z_lt_dec (Z.of_hex_uint h) (Integers.modulus b) with
  | isTrue H => some (Integers.mkint z (hexadecimal_uint_to_bit_int_obligation_1 b h H))
  | isFalse _ => none

/-- A hexadecimal literal, the bits of a double (Rocq: `hexadecimal_uint_to_float`). -/
def hexadecimal_uint_to_float (h : Hexadecimal.uint) : Option float :=
  match hexadecimal_uint_to_bit_int h with
  | some x => some (Floats.Float.of_bits x)
  | none => none

/-- The hexadecimal digits `31` (Rocq: `h`). -/
def h : Hexadecimal.uint := Hexadecimal.D3 (Hexadecimal.D1 Hexadecimal.Nil)

/-- Rocq: `float_of_float_syntax`. -/
def float_of_float_syntax (fs : float_syntax) : Option float :=
  match fs with
  | FS_decimal (.Decimal (.Pos xs) ys) =>
    some (positive_decimal_decimal_to_float xs ys)
  | FS_decimal (.Decimal (.Neg xs) ys) =>
    some (Floats.Float.neg (positive_decimal_decimal_to_float xs ys))
  | FS_decimal (.DecimalExp (.Pos i) ui exp) =>
    some (positive_decimal_decimal_signed_to_float i ui exp)
  | FS_decimal (.DecimalExp (.Neg i) ui exp) =>
    some (Floats.Float.neg (positive_decimal_decimal_signed_to_float i ui exp))
  | FS_hex FH_X u => hexadecimal_uint_to_float u
  | FS_hex _ _ => none

end Vellvm.Semantics.VellvmFloats
