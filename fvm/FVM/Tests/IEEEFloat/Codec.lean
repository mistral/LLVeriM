import FVM.Libraries.IEEEFloat

/-!
# Tests of the formats, the codec, the classes and the sign operations

The formats' equality and widening (`Format.Widens`), decided in the kernel. Encodings per format,
checked against IEEE 754-2019 §3.4's layout: the canonical NaN, the infinities, the class of one
value of each class in binary32 and of one or two values in each other format, and the sign
operations on NaNs. Then what the reference tables leave out: the values of
encodings as rationals and back (`toRat?`, `ofRat`), a result under a NaN policy (`Out.resolve`),
and conversion to an integer without the inexact flag.
-/

open FVM.IEEEFloat

namespace FVM.Tests.IEEEFloat.Codec

/-! ## Widths and special encodings -/

#guard binary16.numBits == 16 && bfloat16.numBits == 16 && binary32.numBits == 32 &&
  binary64.numBits == 64 && binary128.numBits == 128

-- Formats are equal when their widths are, in the kernel too.
#guard decide (binary32 = Float.Model.Format.binary32) && !decide (binary16 = bfloat16)
example : binary16 ≠ bfloat16 := by decide +kernel

-- Formats that widen: each format to itself, and to every format with as many fraction bits and
-- exponent bits; neither of `binary16` and `bfloat16` to the other.
example : bfloat16.Widens binary32 ∧ binary16.Widens binary32 ∧ binary32.Widens binary64 ∧
    binary64.Widens binary128 ∧ binary16.Widens binary16 := by decide +kernel
example : ¬ binary16.Widens bfloat16 ∧ ¬ bfloat16.Widens binary16 ∧
    ¬ binary64.Widens binary32 := by decide +kernel

#guard canonicalNaN binary16 == 0x7E00#16
#guard canonicalNaN bfloat16 == 0x7FC0#16
#guard canonicalNaN binary32 == 0x7FC00000#32
#guard canonicalNaN binary64 == 0x7FF8000000000000#64
#guard canonicalNaN binary128 == 0x7FFF8000000000000000000000000000#128

#guard infinity binary32 false == 0x7F800000#32
#guard infinity binary32 true == 0xFF800000#32
#guard infinity binary16 true == 0xFC00#16

#guard quietMask binary64 == 0x0008000000000000#64
#guard quiet binary32 0xFF800001#32 == 0xFFC00001#32

/-! ## Classes, one value per class, in IEEE 754-2019 §5.7.2's order -/

def reps : List (Bits binary32) :=
  [0x7F800001#32, 0x7FC00000#32, 0xFF800000#32, 0xBF800000#32, 0x80000001#32, 0x80000000#32,
    0x00000000#32, 0x00000001#32, 0x3F800000#32, 0x7F800000#32]

#guard (reps.map fun x => (classify binary32 x).idx.val) == List.range 10
#guard reps.map (isNaN binary32) == [true, true, false, false, false, false, false, false, false,
  false]
#guard reps.map (isSignaling binary32) == [true, false, false, false, false, false, false, false,
  false, false]

#guard reps.map (isNormal binary32) == [false, false, false, true, false, false, false, false,
  true, false]
#guard reps.map (isSubnormal binary32) == [false, false, false, false, true, false, false, true,
  false, false]
#guard reps.map (isZero binary32) == [false, false, false, false, false, true, true, false, false,
  false]

-- the other formats: a signalling NaN, subnormals, an infinity, normals, a quiet NaN, a zero
#guard classify binary16 0x7C01#16 == .signalingNaN &&
  classify binary16 0x8001#16 == .negativeSubnormal
#guard classify bfloat16 0xFF80#16 == .negativeInfinity &&
  classify bfloat16 0x0080#16 == .positiveNormal
#guard classify binary64 0x7FF8000000000000#64 == .quietNaN &&
  classify binary128 0x80000000000000000000000000000000#128 == .negativeZero

-- Lean's decoding agrees with the class
#guard (reps.map (unpack binary32)).map (·.isNaN) == reps.map (isNaN binary32)
#guard (reps.map (unpack binary32)).map (·.isInf) == reps.map (isInf binary32)

/-! ## Sign operations: the sign bit only, NaNs included -/

#guard neg (0x7FC00001#32) == 0xFFC00001#32
#guard abs (0xFF800001#32) == 0x7F800001#32
#guard copySign (0x3F800000#32) (0xFFC00000#32) == 0xBF800000#32
#guard copySign (0xBF800000#32) (0x00000000#32) == 0x3F800000#32

/-! ## Rationals: an encoding's value and a literal's encoding -/

-- `toRat?`: `±n/d`, `d` a power of two; `none` for an infinity or a NaN
#guard (toRat? binary32 0x3FC00000#32).map (fun (s, n, d) => (s, 2 * n == 3 * d)) ==
  some (false, true)
#guard (toRat? binary32 0xC0400000#32).map (fun (s, n, d) => (s, n == 3 * d)) == some (true, true)
#guard toRat? binary32 0x80000000#32 == some (true, 0, 1)
#guard toRat? binary32 0x7F800000#32 == none && toRat? binary32 0x7FC00000#32 == none

-- `ofRat`: `1/3` rounded by the mode, inexact; a zero numerator gives the zero of its sign, a zero
-- denominator an infinity with division by zero, and `0/0` a NaN with the invalid flag, as `div`
#guard (ofRat {} binary32 .rne false 1 3).toBits (canonicalNaN binary32) ==
  (0x3EAAAAAB#32, { inexact := true })
#guard (ofRat {} binary32 .rtz false 1 3).toBits (canonicalNaN binary32) ==
  (0x3EAAAAAA#32, { inexact := true })
#guard (ofRat {} binary32 .rne true 0 5).toBits (canonicalNaN binary32) == (0x80000000#32, {})
#guard (ofRat {} binary32 .rne true 1 0).toBits (canonicalNaN binary32) ==
  (0xFF800000#32, { divByZero := true })
#guard (ofRat {} binary32 .rne false 0 0).val.isNaN
#guard (ofRat {} binary32 .rne false 0 0).flags == { invalid := true }
#guard (ofRat {} binary32 .rne false 0 0).flags ==
  (div {} binary32 .rne 0x00000000#32 0x00000000#32).flags

-- a value printed with `toRat?` reads back with `ofRat` as the same encoding, exactly
#guard [0x3FC00000#32, 0xC0400000#32, 0x00000001#32, 0x80800000#32, 0x7F7FFFFF#32,
    0x80000000#32].all fun x =>
  match toRat? binary32 x with
  | some (neg, n, d) =>
    (ofRat {} binary32 .rne neg n d).toBits (canonicalNaN binary32) == (x, {})
  | none => false

/-! ## A result under a NaN policy -/

/-- A NaN policy: the first NaN operand made quiet, else the operation's default NaN. -/
def firstNaN (ins : List (Bits binary32)) (dflt : Bits binary32) : Bits binary32 :=
  ((ins.find? (isNaN binary32)).map (quiet binary32)).getD dflt

-- a NaN operand's quiet form, the default NaN of an invalid operation, a number's encoding
#guard (add {} binary32 .rne 0x7F800001#32 0x3F800000#32).resolve firstNaN id
  [0x7F800001#32, 0x3F800000#32] (canonicalNaN binary32) == 0x7FC00001#32
#guard (add {} binary32 .rne 0x7F800000#32 0xFF800000#32).resolve firstNaN id
  [0x7F800000#32, 0xFF800000#32] (canonicalNaN binary32) == 0x7FC00000#32
#guard (add {} binary32 .rne 0x3F800000#32 0x3F800000#32).resolve firstNaN id
  [0x3F800000#32, 0x3F800000#32] (canonicalNaN binary32) == 0x40000000#32

/-! ## Conversion to an integer without the inexact flag -/

-- a rounded value raises nothing; out of range is invalid either way
#guard toInt binary32 .rtz true 32 false 0x3FC00000#32 == (.ok 1#32, {})
#guard toInt binary32 .rne true 8 false 0xC3000000#32 == (.ok 0x80#8, {})
#guard toInt binary32 .rne true 8 false 0xC3010000#32 == (.over true, { invalid := true })
#guard toInt binary32 .rne false 8 false 0x43800000#32 == (.over false, { invalid := true })

end FVM.Tests.IEEEFloat.Codec
