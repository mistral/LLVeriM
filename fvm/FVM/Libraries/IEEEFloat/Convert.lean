import FVM.Libraries.IEEEFloat.Arith

/-!
# Conversions

* `convert`: from one format to another (IEEE 754-2019 §5.4.2 convertFormat), rounded.
  A NaN stays a NaN whose encoding the language's policy chooses (a payload moved, the canonical
  NaN).
* `roundToIntegral`: to an integral value in the same format (§5.3.1), in any mode; with `exact`,
  the inexact flag of roundToIntegralExact.
* `toInt`: to a `w`-bit integer, signed or not (§5.8 convertToInteger), in any mode. A NaN, an
  infinity or a value out of range after rounding is not a number of the integer format; the
  result says which (`IntRes`), and the language maps it (a value it leaves undefined, a
  saturated value, a trap). With `exact`, the inexact flag of convertToIntegerExact.
* `ofInt`: from an integer (§5.4.1 convertFromInt), in any mode.
* `ofRat` and `toRat?`: a rational `±n/d` rounded in any mode, and the rational value of a finite
  encoding; a text front end reads and prints literals with them.

**Credits.** The conversions and their flags are IEEE 754-2019's (§5.3.1, §5.4.1, §5.4.2, §5.8)
(docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model
open Float.Model.UnpackedFloat (Sign Accuracy decreaseExponent shiftToExponent
  accuracyOfFraction)

/-! ## Between formats -/

/-- A value of another format, rounded for `dst` in mode `rm`. -/
def convertU (cfg : Config) (dst : Format) (rm : RoundingMode) :
    UnpackedFloat → UnpackedFloat × Flags
  | .finite s m e _ => round cfg dst rm s m e
  | u => (u, {})

/-- The value of `x`, of format `src`, in format `dst`, rounded in mode `rm`; a signalling NaN
signals invalid. -/
def convert (cfg : Config) (src dst : Format) (rm : RoundingMode) (x : Bits src) : Out dst :=
  let r := convertU cfg dst rm (unpack src x)
  ⟨r.1, r.2 ||| { invalid := isSignaling src x }⟩

/-! ## To an integral value -/

/-- The value rounded to an integral value in mode `rm`, and whether that changed it; a zero
result keeps the operand's sign. -/
def roundToIntegralU (fmt : Format) (rm : RoundingMode) : UnpackedFloat → UnpackedFloat × Bool
  | .finite sg m e h =>
    if 0 ≤ e then (.finite sg m e h, false)
    else
      let k := (-e).toNat
      let q := m / 2 ^ k
      let r := m % 2 ^ k
      let n := q + if roundsUp rm sg q (accuracyOfFraction r (2 ^ k)) then 1 else 0
      (if n = 0 then .zero sg else UnpackedFloat.round fmt sg n 0, r != 0)
  | u => (u, false)

/-- `x` rounded to an integral value of its format in mode `rm` (roundToIntegral); with `exact`,
a changed value signals inexact (roundToIntegralExact). A signalling NaN signals invalid. -/
def roundToIntegral (fmt : Format) (rm : RoundingMode) (exact : Bool) (x : Bits fmt) : Out fmt :=
  let r := roundToIntegralU fmt rm (unpack fmt x)
  ⟨r.1, nanFlags fmt [x] r.1 ||| { inexact := exact && r.2 }⟩

/-! ## To and from integers -/

/-- The result of a conversion to a `w`-bit integer. -/
inductive IntRes (w : Nat) where
  /-- The rounded value, in range. -/
  | ok (v : BitVec w)
  /-- The operand is a NaN. -/
  | nan
  /-- The operand is an infinity, or out of range after rounding: less than the range when
  `neg`, greater than it otherwise. -/
  | over (neg : Bool)
  deriving DecidableEq, Repr

/-- `m · 2^e`, of sign `s`, rounded to an integer in mode `rm`, and whether that changed it. -/
def roundToInteger (rm : RoundingMode) (s : Sign) (m : Nat) (e : Int) : Int × Bool :=
  let (m, e) := decreaseExponent m e 0
  let (em, _) := shiftToExponent m e .exact 0
  (s.apply (em.mantissa + if roundsUp rm s em.mantissa em.accuracy then 1 else 0),
    !isExact em.accuracy)

/-- `x` rounded in mode `rm` to a `w`-bit integer, signed or not. A NaN, an infinity or a value
out of range after rounding signals invalid and is not a number of the integer format
(`IntRes`); with `exact`, an in-range rounded value that changed signals inexact
(convertToIntegerExact). -/
def toInt (fmt : Format) (rm : RoundingMode) (signed : Bool) (w : Nat) (exact : Bool)
    (x : Bits fmt) : IntRes w × Flags :=
  match unpack fmt x with
  | .notANumber => (.nan, { invalid := true })
  | .infinity s => (.over (s == .negative), { invalid := true })
  | .zero _ => (.ok 0, {})
  | .finite s m e _ =>
    let (n, inexact) := roundToInteger rm s m e
    let fits := if signed then -((2 : Int) ^ (w - 1)) ≤ n ∧ n < (2 : Int) ^ (w - 1)
      else 0 ≤ n ∧ n < (2 : Int) ^ w
    if fits then (.ok (BitVec.ofInt w n), { inexact := exact && inexact })
    else (.over (decide (n < 0)), { invalid := true })

/-- The integer `n` rounded for `fmt` in mode `rm`; zero is `+0` (convertFromInt). -/
def ofInt (cfg : Config) (fmt : Format) (rm : RoundingMode) (n : Int) : Out fmt :=
  let r := normalize cfg fmt rm n 0 .positive
  ⟨r.1, r.2⟩

/-! ## Rationals -/

/-- The natural number `n` with sign `s`, as a value (not rounded). -/
def ofNatSigned (s : Sign) (n : Nat) : UnpackedFloat :=
  if h : n = 0 then .zero s else .finite s n 0 (Nat.pos_of_ne_zero h)

/-- `±n/d`, negative when `neg`, rounded for `fmt` in mode `rm`: the quotient of the two integers,
flagged as `div` flags it (`divU`, `Out.ofOp`), so `n = 0` gives the zero of that sign, `d = 0` an
infinity with the division-by-zero flag, and `0/0` a NaN with the invalid flag. A front end that
reads a literal never asks for `d = 0`. -/
def ofRat (cfg : Config) (fmt : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) : Out fmt :=
  .ofOp fmt [] (divU cfg fmt rm (ofNatSigned (if neg then .negative else .positive) n)
    (ofNatSigned .positive d))

/-- The value of an encoding of a zero or a finite value as `(negative, n, d)`, `±n/d` with `d` a
power of two; `none` for an infinity or a NaN. -/
def toRat? (fmt : Format) (x : Bits fmt) : Option (Bool × Nat × Nat) :=
  match unpack fmt x with
  | .zero s => some (s == .negative, 0, 1)
  | .finite s m e _ => some (s == .negative, m * 2 ^ e.toNat, 2 ^ (-e).toNat)
  | _ => none

end FVM.IEEEFloat
