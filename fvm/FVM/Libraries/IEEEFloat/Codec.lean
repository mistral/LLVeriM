import FVM.Libraries.IEEEFloat.Format

/-!
# The codec: encodings and values

A value of format `fmt` is decoded into Lean core's `UnpackedFloat` (`unpack`): a NaN, a signed
infinity, a signed zero, or a signed finite non-zero `m · 2^e`. Decoding forgets a NaN's sign and
payload; the fields (`expField`, `fracField`, the top bit) keep them. `pack` encodes a value rounded
for the format, a NaN as `canonicalNaN`.

* Fields: `expField`, `fracField`, `signMask`, `quietMask` (the top fraction bit, set in a quiet
  NaN, IEEE 754-2019 §6.2.1), `quiet`.
* Special encodings: `canonicalNaN`, `infinity`.

**Credits.** `UnpackedFloat`, its decoding and its encoding are Lean core's; the fields and the
quiet bit are IEEE 754-2019's (§3.4, §6.2.1) (docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model

/-- The value of an encoding (Lean's `unpack`). -/
def unpack (fmt : Format) (x : Bits fmt) : UnpackedFloat := UnpackedFloat.unpack fmt x

/-- The encoding of a value already rounded for `fmt` (Lean's `pack`): a NaN is `canonicalNaN`,
and a finite value beyond the format's range an infinity of its sign. -/
def pack (fmt : Format) (u : UnpackedFloat) : Bits fmt := UnpackedFloat.pack fmt u

/-- The biased exponent field. -/
def expField (fmt : Format) (x : Bits fmt) : BitVec fmt.exponentBits :=
  UnpackedFloat.unpackExponent x

/-- The stored fraction field: a NaN's quiet bit (its top bit) and payload. -/
def fracField (fmt : Format) (x : Bits fmt) : BitVec fmt.mantissaBitsWithoutImplicit :=
  UnpackedFloat.unpackMantissa x

/-- The sign bit of a `w`-bit encoding, its top bit. -/
def signMask (w : Nat) : BitVec w := BitVec.twoPow w (w - 1)

/-- The quiet bit of a NaN, the top bit of the fraction field (IEEE 754-2019 §6.2.1). -/
def quietMask (fmt : Format) : Bits fmt :=
  BitVec.twoPow fmt.numBits (fmt.mantissaBitsWithoutImplicit - 1)

/-- The encoding with its quiet bit set: a NaN made quiet, its sign and payload kept. -/
def quiet (fmt : Format) (x : Bits fmt) : Bits fmt := x ||| quietMask fmt

/-- The positive quiet NaN with an all-zero payload (Lean's `packedNaN`). -/
def canonicalNaN (fmt : Format) : Bits fmt := pack fmt .notANumber

/-- The infinity of sign `neg` (negative when `true`). -/
def infinity (fmt : Format) (neg : Bool) : Bits fmt :=
  UnpackedFloat.packedInfinity fmt (if neg then .negative else .positive)

end FVM.IEEEFloat
