import FVM.Libraries.IEEEFloat.Class

/-!
# Rounding in every mode, with the exception flags

Lean core rounds to nearest, ties to even, only (`UnpackedFloat.roundWithAccuracy`). Its pieces
carry enough to round in any mode: a significand truncated at the format's position, with the
`Accuracy` of the dropped part (`shiftToTargetExponent`). This module rounds in the five
modes of IEEE 754-2019 §4.3 (`RoundingMode`) from those pieces and computes the flags of §7
(`Flags`):

* the increment (`roundsUp`), the step of rounding the significand that depends on the mode;
* overflow (§7.4): when the value, rounded with an unbounded exponent range, exceeds the
  largest finite magnitude, the result is an infinity under the two modes to nearest and under
  a directed mode that rounds away from zero for the sign, and the largest finite value of that
  sign under the other directed modes (`overflowValue`);
* underflow (§7.5): a result that is tiny and inexact. Tininess is the implementation's choice
  (`Config.tininess`), between the standard's two ways: after rounding (`tinyAfterRounding`),
  the default (`Config.riscv`), and before rounding (`tinyBeforeRounding`);
* the sign of an exact zero sum of operands of opposite signs (§6.3): `−0` under
  roundTowardNegative, `+0` otherwise (`zeroSign`).

`round` and `normalize` are Lean's `round` and `normalize` in any mode. At `rne` their results
agree with Lean's on the encoding (`FVM.IEEEFloat.Agree`).

**Credits.** The modes, the overflow and underflow rules and the flags are IEEE 754-2019's (§4.3,
§7); the truncated significand and its `Accuracy`, from which every mode rounds here, are Lean
core's. The defaults of `Config` (`Config.riscv`), tininess detected after rounding and
`fma(0, ∞, qNaN)` signalling invalid, and the order of `RoundingMode`, that of the rounding-mode
field's encoding, are RISC-V's, from the RISC-V unprivileged specification's F extension
(docs: credits, "IEEE floating point"). The adapted code is Lean 4's (v4.35.0,
`src/Init/Data/Float/Model/Unpacked/`), Copyright (c) 2026 Lean FRO, LLC, under the Apache
License 2.0 (the repository's `LICENSE`); it is changed as this paragraph says.
-/

namespace FVM.IEEEFloat

open Float.Model
open Float.Model.UnpackedFloat (Sign Accuracy decreaseExponent shiftToExponent
  shiftToTargetExponent)

/-- The rounding-direction attributes of IEEE 754-2019 §4.3, in RISC-V's encoding order of the
rounding-mode field (0 to 4). -/
inductive RoundingMode where
  /-- roundTiesToEven: to the nearest value, ties to the one with an even significand. -/
  | rne
  /-- roundTowardZero. -/
  | rtz
  /-- roundTowardNegative. -/
  | rdn
  /-- roundTowardPositive. -/
  | rup
  /-- roundTiesToAway: to the nearest value, ties away from zero. -/
  | rna
  deriving DecidableEq, Repr, Inhabited

/-- When the tininess of the underflow flag is detected (IEEE 754-2019 §7.5): the standard allows
two ways for binary formats and leaves the choice to the implementation, which fixes one. They
differ only on a result below `2^emin` in magnitude that, rounded as though the exponent range were
unbounded, is `±2^emin`: tiny before rounding, not after. FVM's default is detection after
rounding, RISC-V's (`Config.riscv`). -/
inductive Tininess where
  /-- After rounding: the non-zero result, rounded as though the exponent range were unbounded,
  lies strictly between `±2^emin`. -/
  | afterRounding
  /-- Before rounding: the non-zero result, computed as though both the exponent range and the
  precision were unbounded, lies strictly between `±2^emin`. -/
  | beforeRounding
  deriving DecidableEq, Repr, Inhabited

/-- **FVM's default tininess detection** (`Config.tininess`, part of `Config.riscv`): after
rounding, RISC-V's. Why RISC-V's: `Config.riscv`. -/
abbrev Config.defaultTininess : Tininess := .afterRounding

/-- **FVM's default for `fma(0, ∞, c)` and `fma(∞, 0, c)` with `c` a quiet NaN**
(`Config.fmaZeroInfQNaNInvalid`, part of `Config.riscv`): they signal invalid, as RISC-V's do. Why
RISC-V's: `Config.riscv`. -/
abbrev Config.defaultFmaZeroInfQNaNInvalid : Bool := true

/-- The choices IEEE 754 leaves to the implementation that change only the flags, never a value.
The defaults are RISC-V's, together `Config.riscv`. -/
structure Config where
  /-- How the underflow flag detects tininess. Default: after rounding
  (`Config.defaultTininess`). -/
  tininess : Tininess := Config.defaultTininess
  /-- Whether `fma(0, ∞, c)` and `fma(∞, 0, c)` signal invalid when `c` is a quiet NaN
  (IEEE 754-2019 §7.2(c) leaves it to the implementation; RISC-V signals it). Default: `true`
  (`Config.defaultFmaZeroInfQNaNInvalid`). -/
  fmaZeroInfQNaNInvalid : Bool := Config.defaultFmaZeroInfQNaNInvalid
  deriving DecidableEq, Repr, Inhabited

/-- **FVM's default flag options, RISC-V's**: tininess detected after rounding
(`Config.defaultTininess`), and `fma(0, ∞, c)` and `fma(∞, 0, c)` signal invalid when `c` is a
quiet NaN (`Config.defaultFmaZeroInfQNaNInvalid`). IEEE 754-2019 leaves both to the implementation,
and the two readings of each give some operation different flags, so neither over-approximates the
other. The default is the library's earlier reading, the one it has followed since it came into
FVM: that of RISC-V's F extension, which its tests follow, so a language that leaves the options
unset keeps the flags it had. It is the field defaults of `Config` collected: `{}`. -/
abbrev Config.riscv : Config := {}

/-- The five exception flags of IEEE 754-2019 §7 that one operation raises. -/
structure Flags where
  /-- Invalid operation (§7.2). -/
  invalid : Bool := false
  /-- Division by zero (§7.3). -/
  divByZero : Bool := false
  /-- Overflow (§7.4). -/
  overflow : Bool := false
  /-- Underflow (§7.5): the result is tiny and inexact. -/
  underflow : Bool := false
  /-- Inexact (§7.6). -/
  inexact : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Flags

/-- The flags either raises. -/
protected def or (a b : Flags) : Flags where
  invalid := a.invalid || b.invalid
  divByZero := a.divByZero || b.divByZero
  overflow := a.overflow || b.overflow
  underflow := a.underflow || b.underflow
  inexact := a.inexact || b.inexact

instance : OrOp Flags := ⟨Flags.or⟩

end Flags

/-- Whether the dropped part is zero. -/
def isExact : Accuracy → Bool
  | .exact => true
  | .inexact _ => false

/-- Whether rounding in mode `rm` increments the truncated significand `m` of a value of sign `s`,
the dropped part being described by `acc`. -/
def roundsUp (rm : RoundingMode) (s : Sign) (m : Nat) : Accuracy → Bool
  | .exact => false
  | .inexact o =>
    match rm with
    | .rne => o == .gt || (o == .eq && m % 2 == 1)
    | .rna => o != .lt
    | .rtz => false
    | .rup => s == .positive
    | .rdn => s == .negative

/-- The sign of an exact zero sum of two operands of opposite signs (IEEE 754-2019 §6.3). -/
def zeroSign : RoundingMode → Sign
  | .rdn => .negative
  | _ => .positive

/-- The largest finite value of `fmt` with sign `s`: `(2^p − 1) · 2^(emax + 1 − p)`, `p` the
precision. -/
def maxFinite (fmt : Format) (s : Sign) : UnpackedFloat :=
  .finite s (2 ^ fmt.mantissaBits - 1)
    ((fmt.exponentBias : Int) - fmt.mantissaBitsWithoutImplicit)
    (by
      have : 1 < 2 ^ fmt.mantissaBits :=
        Nat.one_lt_two_pow (by simp only [Format.mantissaBits]; omega)
      omega)

/-- Whether a finite value rounded for `fmt` with exponent `e` exceeds the largest finite
magnitude: the test of Lean's `pack`, which encodes such a value as an infinity. -/
def overflows (fmt : Format) (e : Int) : Bool :=
  2 ^ fmt.exponentBits ≤ (e + fmt.exponentBias + fmt.mantissaBitsWithoutImplicit).toNat + 1

/-- The result of an overflow of sign `s` in mode `rm` (IEEE 754-2019 §7.4): an infinity under
the two modes to nearest and under a directed mode that rounds away from zero for this sign, the
largest finite value of that sign under the other directed modes. -/
def overflowValue (fmt : Format) (rm : RoundingMode) (s : Sign) : UnpackedFloat :=
  match rm, s with
  | .rne, _ | .rna, _ | .rup, .positive | .rdn, .negative => .infinity s
  | _, _ => maxFinite fmt s

/-- Tininess after rounding (IEEE 754-2019 §7.5) of the non-zero value of sign `s` whose
significand cut at some position is `m · 2^e`, `acc` describing the dropped part: rounded in
mode `rm` to the precision of `fmt` with an unbounded exponent range, its magnitude is smaller
than the least normal one, `2^(p − 1) · 2^minExponent`. The answer is exact when `acc` is
exact or `m` has at least `p` bits. -/
def tinyAfterRounding (fmt : Format) (rm : RoundingMode) (s : Sign) (m : Nat) (e : Int)
    (acc : Accuracy) : Bool :=
  let (em, e₁) := shiftToExponent m e acc (totalExponent m e - fmt.mantissaBits)
  let m₁ := em.mantissa + if roundsUp rm s em.mantissa em.accuracy then 1 else 0
  decide (totalExponent m₁ e₁ < fmt.mantissaBits + fmt.minExponent)

/-- Tininess before rounding (IEEE 754-2019 §7.5) of the non-zero value whose significand cut at
some position is `m · 2^e`, the dropped part being less than `2^e`: the exact value is smaller in
magnitude than the least normal one, `2^(p − 1) · 2^minExponent`. The answer reads the cut
only, and it is exact when `m` is not zero: when `m · 2^e` lies below that power of two, `2^e`
divides the power, so the value, less than `(m + 1) · 2^e`, lies below it too. -/
def tinyBeforeRounding (fmt : Format) (m : Nat) (e : Int) : Bool :=
  decide (totalExponent m e < fmt.mantissaBits + fmt.minExponent)

/-- Tininess as the flag options detect it (`Config.tininess`), of the value `tinyAfterRounding`
describes: after rounding in mode `rm`, or before rounding. -/
def Config.tiny (cfg : Config) (fmt : Format) (rm : RoundingMode) (s : Sign) (m : Nat) (e : Int)
    (acc : Accuracy) : Bool :=
  match cfg.tininess with
  | .afterRounding => tinyAfterRounding fmt rm s m e acc
  | .beforeRounding => tinyBeforeRounding fmt m e

/-- **Tininess at the default (`Config.riscv`), after rounding.** Flag options that detect tininess
after rounding, as the default ones do, detect it as `tinyAfterRounding`. -/
theorem Config.tiny_default {cfg : Config} (h : cfg.tininess = .afterRounding)
    (fmt : Format) (rm : RoundingMode) (s : Sign) (m : Nat) (e : Int) (acc : Accuracy) :
    cfg.tiny fmt rm s m e acc = tinyAfterRounding fmt rm s m e acc := by
  simp only [Config.tiny, h]

/-- The value of sign `s` whose significand cut at some position is `m · 2^e`, `acc` describing
the dropped part, rounded for `fmt` in mode `rm` (Lean's `roundWithAccuracy` in any mode), with its
overflow, underflow and inexact flags. `tiny ()` is its tininess, read only when the result is
inexact, not zero and smaller in magnitude than twice the least normal magnitude (a larger
one is not tiny); the caller computes it from enough bits. As in Lean, `m · 2^e` must not lie
past the format's last position: the cut only drops bits. -/
def roundAcc (fmt : Format) (rm : RoundingMode) (s : Sign) (m : Nat) (e : Int) (acc : Accuracy)
    (tiny : Unit → Bool) : UnpackedFloat × Flags :=
  let (em₁, e₁) := shiftToTargetExponent fmt m e acc
  let m₁ := em₁.mantissa + if roundsUp rm s em₁.mantissa em₁.accuracy then 1 else 0
  let (em₂, e₂) := shiftToTargetExponent fmt m₁ e₁ .exact
  let inexact := !isExact em₁.accuracy
  if h : em₂.mantissa = 0 then
    (.zero s, { underflow := inexact, inexact })
  else if overflows fmt e₂ then
    (overflowValue fmt rm s, { overflow := true, inexact := true })
  else
    let low := decide (totalExponent em₂.mantissa e₂ ≤ fmt.mantissaBits + fmt.minExponent)
    (.finite s em₂.mantissa e₂ (Nat.pos_of_ne_zero h),
      { underflow := inexact && low && tiny (), inexact })

/-- The exact finite value `m · 2^e` of sign `s` rounded for `fmt` in mode `rm` (Lean's `round`
in any mode), with its flags. -/
def round (cfg : Config) (fmt : Format) (rm : RoundingMode) (s : Sign) (m : Nat) (e : Int) :
    UnpackedFloat × Flags :=
  let (m, e) := decreaseExponent m e (fmt.targetExponent (totalExponent m e))
  roundAcc fmt rm s m e .exact (fun _ => cfg.tiny fmt rm s m e .exact)

/-- The exact value `mant · 2^e` rounded for `fmt` in mode `rm` (Lean's `normalize` in any mode),
with its flags; zero is the zero of sign `zs`. -/
def normalize (cfg : Config) (fmt : Format) (rm : RoundingMode) (mant : Int) (e : Int)
    (zs : Sign) : UnpackedFloat × Flags :=
  match Ord.compare mant 0 with
  | .lt => round cfg fmt rm .negative (-mant).toNat e
  | .eq => (.zero zs, {})
  | .gt => round cfg fmt rm .positive mant.toNat e

end FVM.IEEEFloat
