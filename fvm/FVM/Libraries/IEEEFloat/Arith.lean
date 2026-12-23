import FVM.Libraries.IEEEFloat.Out

/-!
# Arithmetic: `add`, `sub`, `mul`, `div`, `fma`, `sqrt`

Each operation takes the flag options (`Config`), the format, the rounding mode and encodings,
and gives an `Out`: the value correctly rounded in that mode and the flags of IEEE 754-2019 §7.
Its value is computed on Lean's `UnpackedFloat` by a function `…U` with Lean's case structure
(`UnpackedFloat.add` …) and Lean's helpers; the rounding is `round`/`roundAcc` in the mode. At
`rne` each value agrees with Lean's operation (`FVM.IEEEFloat.Agree`).

* invalid: a signalling operand, `∞ − ∞`, `0 × ∞`, `0 / 0`, `∞ / ∞`, the square root of a number
  less than zero (`nanFlags`), and `fma(0, ∞, qNaN)` when the flag options say so;
* division by zero: a finite non-zero number divided by zero;
* overflow, underflow, inexact: from the rounding.

**Credits.** The operations and their flags are IEEE 754-2019's (§5.4.1, §7); each value follows
the case structure of Lean core's operation and reuses its helpers
(docs: credits, "IEEE floating point"). The adapted code is Lean 4's (v4.35.0,
`src/Init/Data/Float/Model/Unpacked/`), Copyright (c) 2026 Lean FRO, LLC, under the Apache
License 2.0 (the repository's `LICENSE`); it is changed as this paragraph says.
-/

namespace FVM.IEEEFloat

open Float.Model
open Float.Model.UnpackedFloat (Sign Accuracy decreaseExponent accuracyOfFraction divCore
  sqrtCore roundWithAccuracy)

/-! ## Division and square root at a chosen precision -/

/-- `m₁ · 2^e₁ / (m₂ · 2^e₂)` cut at exponent `t` (or at `e₁ − e₂` if that is smaller): the
quotient's significand, its exponent and the accuracy of the remainder (Lean's `divCore` at a
chosen exponent). -/
def divAt (m₁ : Nat) (e₁ : Int) (m₂ : Nat) (e₂ : Int) (t : Int) : Nat × Int × Accuracy :=
  let t := min (e₁ - e₂) t
  let m := m₁ <<< (e₁ - e₂ - t).toNat
  (m / m₂, t, accuracyOfFraction (m % m₂) m₂)

/-- The square root of `m · 2^e` cut at exponent `t` (or at `⌊e / 2⌋` if that is smaller): the
root's significand, its exponent and the accuracy of the rest (Lean's `sqrtCore` at a chosen
exponent). -/
def sqrtAt (m : Nat) (e : Int) (t : Int) : Nat × Int × Accuracy :=
  let t := min (e.ediv 2) t
  let m := m <<< (e - 2 * t).toNat
  let root := Nat.sqrt m
  let rem := m - root * root
  (root, t, if rem = 0 then .exact else .inexact (if rem ≤ root then .lt else .gt))

/-! ## Values and rounding flags on decoded operands -/

/-- Addition (Lean's `add` in any mode). -/
def addU (cfg : Config) (fmt : Format) (rm : RoundingMode) :
    UnpackedFloat → UnpackedFloat → UnpackedFloat × Flags
  | .notANumber, _ => (.notANumber, {})
  | _, .notANumber => (.notANumber, {})
  | .infinity s₁, .infinity s₂ => (if s₁ == s₂ then .infinity s₁ else .notANumber, {})
  | .infinity s, _ => (.infinity s, {})
  | _, .infinity s => (.infinity s, {})
  | .zero s₁, .zero s₂ => (if s₁ == s₂ then .zero s₁ else .zero (zeroSign rm), {})
  | .zero _, y => (y, {})
  | x, .zero _ => (x, {})
  | .finite s₁ m₁ e₁ _, .finite s₂ m₂ e₂ _ =>
    let e := min e₁ e₂
    let (m₁, _) := decreaseExponent m₁ e₁ e
    let (m₂, _) := decreaseExponent m₂ e₂ e
    normalize cfg fmt rm (s₁.apply m₁ + s₂.apply m₂) e (zeroSign rm)

/-- Subtraction (Lean's `sub` in any mode). -/
def subU (cfg : Config) (fmt : Format) (rm : RoundingMode) :
    UnpackedFloat → UnpackedFloat → UnpackedFloat × Flags
  | .notANumber, _ => (.notANumber, {})
  | _, .notANumber => (.notANumber, {})
  | .infinity s₁, .infinity s₂ => (if s₁ == -s₂ then .infinity s₁ else .notANumber, {})
  | .infinity s, _ => (.infinity s, {})
  | _, .infinity s => (.infinity (-s), {})
  | .zero s₁, .zero s₂ => (if s₁ == -s₂ then .zero s₁ else .zero (zeroSign rm), {})
  | .zero _, .finite s m e hm => (.finite (-s) m e hm, {})
  | x, .zero _ => (x, {})
  | .finite s₁ m₁ e₁ _, .finite s₂ m₂ e₂ _ =>
    let e := min e₁ e₂
    let (m₁, _) := decreaseExponent m₁ e₁ e
    let (m₂, _) := decreaseExponent m₂ e₂ e
    normalize cfg fmt rm (s₁.apply m₁ - s₂.apply m₂) e (zeroSign rm)

/-- Multiplication (Lean's `mul` in any mode). -/
def mulU (cfg : Config) (fmt : Format) (rm : RoundingMode) :
    UnpackedFloat → UnpackedFloat → UnpackedFloat × Flags
  | .notANumber, _ => (.notANumber, {})
  | _, .notANumber => (.notANumber, {})
  | .infinity s₁, .infinity s₂ => (.infinity (s₁ * s₂), {})
  | .infinity s₁, .finite s₂ .. => (.infinity (s₁ * s₂), {})
  | .finite s₁ .., .infinity s₂ => (.infinity (s₁ * s₂), {})
  | .infinity _, .zero _ => (.notANumber, {})
  | .zero _, .infinity _ => (.notANumber, {})
  | .finite s₁ .., .zero s₂ => (.zero (s₁ * s₂), {})
  | .zero s₁, .finite s₂ .. => (.zero (s₁ * s₂), {})
  | .zero s₁, .zero s₂ => (.zero (s₁ * s₂), {})
  | .finite s₁ m₁ e₁ _, .finite s₂ m₂ e₂ _ =>
    roundAcc fmt rm (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) .exact
      (fun _ => cfg.tiny fmt rm (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) .exact)

/-- Division (Lean's `div` in any mode), with the division-by-zero flag. -/
def divU (cfg : Config) (fmt : Format) (rm : RoundingMode) :
    UnpackedFloat → UnpackedFloat → UnpackedFloat × Flags
  | .notANumber, _ => (.notANumber, {})
  | _, .notANumber => (.notANumber, {})
  | .infinity _, .infinity _ => (.notANumber, {})
  | .infinity s₁, .finite s₂ .. => (.infinity (s₁ / s₂), {})
  | .finite s₁ .., .infinity s₂ => (.zero (s₁ / s₂), {})
  | .infinity s₁, .zero s₂ => (.infinity (s₁ / s₂), {})
  | .zero s₁, .infinity s₂ => (.zero (s₁ / s₂), {})
  | .finite s₁ .., .zero s₂ => (.infinity (s₁ / s₂), { divByZero := true })
  | .zero s₁, .finite s₂ .. => (.zero (s₁ / s₂), {})
  | .zero _, .zero _ => (.notANumber, {})
  | .finite s₁ m₁ e₁ _, .finite s₂ m₂ e₂ _ =>
    let (m, e, acc) := divCore fmt m₁ e₁ m₂ e₂
    roundAcc fmt rm (s₁ / s₂) m e acc fun _ =>
      let (m, e, acc) := divAt m₁ e₁ m₂ e₂
        (totalExponent m₁ e₁ - totalExponent m₂ e₂ - fmt.mantissaBits - 1)
      cfg.tiny fmt rm (s₁ / s₂) m e acc

/-- Fused multiply-add `x · y + z`, rounded once (Lean's `fma` in any mode). -/
def fmaU (cfg : Config) (fmt : Format) (rm : RoundingMode) :
    UnpackedFloat → UnpackedFloat → UnpackedFloat → UnpackedFloat × Flags
  | .notANumber, _, _ => (.notANumber, {})
  | _, .notANumber, _ => (.notANumber, {})
  | _, _, .notANumber => (.notANumber, {})
  | .zero _, .infinity _, _ => (.notANumber, {})
  | .infinity _, .zero _, _ => (.notANumber, {})
  | .infinity s₁, .infinity s₂, .infinity s₃ =>
    (if s₁ * s₂ == s₃ then .infinity s₃ else .notANumber, {})
  | .infinity s₁, .finite s₂ .., .infinity s₃ =>
    (if s₁ * s₂ == s₃ then .infinity s₃ else .notANumber, {})
  | .finite s₁ .., .infinity s₂, .infinity s₃ =>
    (if s₁ * s₂ == s₃ then .infinity s₃ else .notANumber, {})
  | .infinity s₁, .infinity s₂, _ => (.infinity (s₁ * s₂), {})
  | .infinity s₁, .finite s₂ .., _ => (.infinity (s₁ * s₂), {})
  | .finite s₁ .., .infinity s₂, _ => (.infinity (s₁ * s₂), {})
  | _, _, .infinity s₃ => (.infinity s₃, {})
  | .zero s₁, .zero s₂, .zero s₃ =>
    (if s₁ * s₂ == s₃ then .zero s₃ else .zero (zeroSign rm), {})
  | .zero s₁, .finite s₂ .., .zero s₃ =>
    (if s₁ * s₂ == s₃ then .zero s₃ else .zero (zeroSign rm), {})
  | .finite s₁ .., .zero s₂, .zero s₃ =>
    (if s₁ * s₂ == s₃ then .zero s₃ else .zero (zeroSign rm), {})
  | .zero _, _, z => (z, {})
  | _, .zero _, z => (z, {})
  | .finite s₁ m₁ e₁ _, .finite s₂ m₂ e₂ _, .zero _ =>
    roundAcc fmt rm (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) .exact
      (fun _ => cfg.tiny fmt rm (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) .exact)
  | .finite s₁ m₁ e₁ _, .finite s₂ m₂ e₂ _, .finite s₃ m₃ e₃ _ =>
    let pm := m₁ * m₂
    let pe := e₁ + e₂
    let e := min pe e₃
    let (pm, _) := decreaseExponent pm pe e
    let (m₃, _) := decreaseExponent m₃ e₃ e
    normalize cfg fmt rm ((s₁ * s₂).apply pm + s₃.apply m₃) e (zeroSign rm)

/-- Square root (Lean's `sqrt` in any mode). -/
def sqrtU (cfg : Config) (fmt : Format) (rm : RoundingMode) : UnpackedFloat → UnpackedFloat × Flags
  | .notANumber => (.notANumber, {})
  | .infinity .positive => (.infinity .positive, {})
  | .infinity .negative => (.notANumber, {})
  | .finite .negative .. => (.notANumber, {})
  | .zero s => (.zero s, {})
  | .finite .positive m e _ =>
    let (r, t, acc) := sqrtCore fmt m e
    roundAcc fmt rm .positive r t acc fun _ =>
      let (r, t, acc) := sqrtAt m e ((totalExponent m e + 1).ediv 2 - fmt.mantissaBits - 1)
      cfg.tiny fmt rm .positive r t acc

/-! ## The operations on encodings -/

/-- `x + y` (IEEE 754-2019 §5.4.1 addition). -/
def add (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) : Out fmt :=
  .ofOp fmt [x, y] (addU cfg fmt rm (unpack fmt x) (unpack fmt y))

/-- `x − y` (§5.4.1 subtraction). -/
def sub (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) : Out fmt :=
  .ofOp fmt [x, y] (subU cfg fmt rm (unpack fmt x) (unpack fmt y))

/-- `x × y` (§5.4.1 multiplication). -/
def mul (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) : Out fmt :=
  .ofOp fmt [x, y] (mulU cfg fmt rm (unpack fmt x) (unpack fmt y))

/-- `x / y` (§5.4.1 division). -/
def div (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) : Out fmt :=
  .ofOp fmt [x, y] (divU cfg fmt rm (unpack fmt x) (unpack fmt y))

/-- Whether one of two factors is a zero and the other an infinity. -/
def zeroTimesInf (fmt : Format) (x y : Bits fmt) : Bool :=
  (isZero fmt x && isInf fmt y) || (isInf fmt x && isZero fmt y)

/-- `x × y + z` rounded once (§5.4.1 fusedMultiplyAdd). Besides `nanFlags`, `0 × ∞ + c` with `c`
a quiet NaN signals invalid when `cfg.fmaZeroInfQNaNInvalid` (§7.2(c)). -/
def fma (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y z : Bits fmt) : Out fmt :=
  let o := Out.ofOp fmt [x, y, z] (fmaU cfg fmt rm (unpack fmt x) (unpack fmt y) (unpack fmt z))
  { o with flags := o.flags |||
      { invalid := cfg.fmaZeroInfQNaNInvalid && zeroTimesInf fmt x y && isNaN fmt z } }

/-- The square root (§5.4.1 squareRoot); `√−0 = −0`. -/
def sqrt (cfg : Config) (fmt : Format) (rm : RoundingMode) (x : Bits fmt) : Out fmt :=
  .ofOp fmt [x] (sqrtU cfg fmt rm (unpack fmt x))

end FVM.IEEEFloat
