import FVM.Libraries.IEEEFloat.Arith
import FVM.Libraries.IEEEFloat.Convert

/-!
# Flush to zero

IEEE 754-2019 computes with gradual underflow: the subnormal numbers fill the gap between zero and
the least normal magnitude `2^emin` (§3.4), and a result below `2^emin` is rounded among them
(§7.5). Some instruction sets have a mode in which subnormal numbers take no part in the
arithmetic: a subnormal operand is read as a zero (the input is flushed), and a subnormal result is
replaced by a zero (the result is flushed). The standard defines no such mode, and the instruction
sets that have one differ in its details. This module states the rule with each such detail a
choice of the language (`Flush`), as a wrapper over the operations of `Arith`, the conversion
between formats, and any operation that gives an `Out` from at most one rounding.

* `zeroOfSign`, `flushToZero`: the zero of an encoding's sign; a subnormal encoding replaced by it,
  every other encoding kept. `flushToZero` is idempotent, keeps the sign, is the identity off the
  subnormal numbers and commutes with negation.
* `Flush`: the language's choices. Whether operands are flushed (`inputs`) and whether results are
  (`results`); which results (`FlushTest`: subnormal after rounding, tiny after rounding, tiny
  before rounding, each tiny test at its own tininess whatever the flag options); the sign of the
  zero that replaces a flushed operand (`inputSign`) and a flushed result (`resultSign`,
  `FlushSign`); the underflow and inexact flags of a flushed result. `Flush.off` flushes nothing.
* `Flush.input`, `Flush.result`: an operand as the rule reads it; an operation's flagged value with
  the rule applied to its result, the operation given as a function of the flag options, rounding
  at most once.
* `Flush.add`, `sub`, `mul`, `div`, `fma`, `sqrt`: the operations with their operands and their
  result flushed; `Flush.convert`, the operand under the source format's rule and the result under
  the destination format's. With nothing flushed, each is the operation (`Flush.add_off` and its
  siblings).
* `Flush.result_of_finite`, `Flush.input_of_finite`, `Flush.div_of_finite`,
  `Flush.sqrt_of_finite`: a finite non-zero result was not flushed, nor were the finite non-zero
  operands of a division or the operand of a square root, so the bounds of
  `FVM.Libraries.IEEEFloat.Error` hold for it.
* `subnormalInput`: whether an operand is subnormal, for a language whose instruction set records
  flushed operands in a flag of its own (IEEE 754 has no such flag).

An operand read as zero is a zero in every case of the operation: a subnormal number times an
infinity is `0 × ∞`, invalid, and a division by a subnormal number divides by zero. Flushing never
changes a NaN, so the invalid flag of a signalling operand, and the NaN a language's `NaNPolicy`
picks, are the same whether it reads the flushed operands or the original ones.

**Credits.** Subnormal numbers, the two tininess detections and the underflow and inexact flags are
IEEE 754-2019's (§3.4, §7.5, §7.6); flushing subnormal numbers to zero is a mode of instruction
sets outside the standard, whose differences this module leaves to the language
(docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model
open Float.Model.UnpackedFloat (Sign)

/-! ## Flushing an encoding -/

section Encoding

variable {w : Nat}

/-- The zero of the sign of `x`: its sign bit kept, every other bit cleared. -/
def zeroOfSign (x : BitVec w) : BitVec w := x &&& signMask w

/-- **Flushing to zero**: a subnormal number becomes the zero of its sign; zeros, normal numbers,
infinities and NaNs are kept. -/
def flushToZero (fmt : Format) (x : Bits fmt) : Bits fmt :=
  if isSubnormal fmt x then zeroOfSign x else x

/-- The sign mask has no bit below the sign bit. -/
theorem getLsbD_signMask_of_lt {i : Nat} (hi : i < w - 1) : (signMask w).getLsbD i = false := by
  simp only [signMask, BitVec.getLsbD_twoPow, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Encodings with the same bits below the sign bit have the same exponent field. -/
theorem expField_eq_of_low {fmt : Format} {x y : Bits fmt}
    (h : ∀ i, i < fmt.numBits - 1 → x.getLsbD i = y.getLsbD i) :
    expField fmt x = expField fmt y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [expField, UnpackedFloat.unpackExponent, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and]
  exact h _ (by simp only [Format.numBits]; omega)

/-- Encodings with the same bits below the sign bit have the same fraction field. -/
theorem fracField_eq_of_low {fmt : Format} {x y : Bits fmt}
    (h : ∀ i, i < fmt.numBits - 1 → x.getLsbD i = y.getLsbD i) :
    fracField fmt x = fracField fmt y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fracField, UnpackedFloat.unpackMantissa, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and]
  exact h _ (by simp only [Format.numBits]; omega)

/-- Negation changes no bit below the sign bit. -/
theorem getLsbD_neg_of_lt {x : BitVec w} {i : Nat} (hi : i < w - 1) :
    (neg x).getLsbD i = x.getLsbD i := by
  simp [neg, BitVec.getLsbD_xor, getLsbD_signMask_of_lt hi]

/-- The zero of a sign has no bit below the sign bit. -/
theorem getLsbD_zeroOfSign_of_lt {x : BitVec w} {i : Nat} (hi : i < w - 1) :
    (zeroOfSign x).getLsbD i = (0#w).getLsbD i := by
  simp [zeroOfSign, BitVec.getLsbD_and, getLsbD_signMask_of_lt hi]

theorem isSubnormal_neg {fmt : Format} (x : Bits fmt) :
    isSubnormal fmt (neg x) = isSubnormal fmt x := by
  have h := fun i (hi : i < fmt.numBits - 1) => getLsbD_neg_of_lt (x := x) hi
  simp only [isSubnormal, expField_eq_of_low h, fracField_eq_of_low h]

theorem isSubnormal_zeroOfSign {fmt : Format} (x : Bits fmt) :
    isSubnormal fmt (zeroOfSign x) = false := by
  have h := fun i (hi : i < fmt.numBits - 1) => getLsbD_zeroOfSign_of_lt (x := x) hi
  have hf : fracField fmt (zeroOfSign x) = 0 := by
    rw [fracField_eq_of_low h]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [fracField, UnpackedFloat.unpackMantissa]
  simp [isSubnormal, hf]

theorem isZero_zeroOfSign {fmt : Format} (x : Bits fmt) : isZero fmt (zeroOfSign x) = true := by
  have h := fun i (hi : i < fmt.numBits - 1) => getLsbD_zeroOfSign_of_lt (x := x) hi
  have he : expField fmt (zeroOfSign x) = 0 := by
    rw [expField_eq_of_low h]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [expField, UnpackedFloat.unpackExponent]
  have hf : fracField fmt (zeroOfSign x) = 0 := by
    rw [fracField_eq_of_low h]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [fracField, UnpackedFloat.unpackMantissa]
  simp [isZero, he, hf]

theorem msb_zeroOfSign {fmt : Format} (x : Bits fmt) : (zeroOfSign x).msb = x.msb := by
  have hw : fmt.numBits - 1 < fmt.numBits := by simp only [Format.numBits]; omega
  simp only [zeroOfSign, signMask, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_and,
    BitVec.getLsbD_twoPow]
  simp [hw]

theorem zeroOfSign_neg (x : BitVec w) : zeroOfSign (neg x) = neg (zeroOfSign x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [zeroOfSign, neg, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases (signMask w).getLsbD i <;> rfl

@[simp] theorem flushToZero_of_not_isSubnormal {fmt : Format} {x : Bits fmt}
    (h : isSubnormal fmt x = false) : flushToZero fmt x = x := by
  simp [flushToZero, h]

theorem flushToZero_of_isSubnormal {fmt : Format} {x : Bits fmt}
    (h : isSubnormal fmt x = true) : flushToZero fmt x = zeroOfSign x := by
  simp [flushToZero, h]

@[simp] theorem isSubnormal_flushToZero {fmt : Format} (x : Bits fmt) :
    isSubnormal fmt (flushToZero fmt x) = false := by
  unfold flushToZero
  split
  · exact isSubnormal_zeroOfSign x
  · next h => simpa using h

@[simp] theorem flushToZero_flushToZero {fmt : Format} (x : Bits fmt) :
    flushToZero fmt (flushToZero fmt x) = flushToZero fmt x :=
  flushToZero_of_not_isSubnormal (isSubnormal_flushToZero x)

@[simp] theorem msb_flushToZero {fmt : Format} (x : Bits fmt) :
    (flushToZero fmt x).msb = x.msb := by
  unfold flushToZero
  split
  · exact msb_zeroOfSign x
  · rfl

theorem flushToZero_neg {fmt : Format} (x : Bits fmt) :
    flushToZero fmt (neg x) = neg (flushToZero fmt x) := by
  simp only [flushToZero, isSubnormal_neg]
  split
  · exact zeroOfSign_neg x
  · rfl

/-- A flushed encoding is the encoding itself or a zero. -/
theorem flushToZero_eq_or_isZero {fmt : Format} (x : Bits fmt) :
    flushToZero fmt x = x ∨ isZero fmt (flushToZero fmt x) = true := by
  unfold flushToZero
  split
  · exact .inr (isZero_zeroOfSign x)
  · exact .inl rfl

end Encoding

/-! ## The language's choices -/

/-- The sign of the zero that replaces a flushed operand or result. -/
inductive FlushSign where
  /-- the sign of the flushed value: `−0` for a negative one. -/
  | keep
  /-- `+0`, whatever the flushed value's sign. -/
  | positive
  deriving DecidableEq, Repr, Inhabited

/-- Which results are flushed. Rounding can carry a non-zero value below the least normal
magnitude `2^emin` up to `2^emin`, or down to zero; the tests differ on those values. Each tiny
test reads the tininess it names, whatever the flag options (`Config.tininess` changes flags, not
which results are flushed). -/
inductive FlushTest where
  /-- the rounded result is a subnormal number. A value rounded up to `2^emin` or down to zero
  is kept, with the flags of its rounding. -/
  | subnormal
  /-- the result is tiny after rounding (IEEE 754-2019 §7.5): non-zero and, rounded as though
  the exponent range were unbounded, smaller in magnitude than `2^emin`. The test runs the
  operation with tininess detected after rounding and reads its result: subnormal, or raising
  the underflow flag. -/
  | tinyAfterRounding
  /-- the exact result, before rounding, is non-zero and smaller in magnitude than `2^emin`: the
  other tininess of IEEE 754-2019 §7.5. A value that rounds up to `2^emin` is flushed. The test
  runs the operation with tininess detected before rounding and reads its result: subnormal, or
  raising the underflow flag. -/
  | tinyBeforeRounding
  deriving DecidableEq, Repr, Inhabited

/-- **A flush-to-zero rule**: what is flushed, which results, to which zeros, with which flags.
No default, since IEEE 754-2019 defines no flushing and the instruction sets that flush choose
each field differently: a default would give a language that chose otherwise a zero where its
instruction set keeps a subnormal number, or the reverse, or a zero of the other sign, or other
flags. -/
structure Flush where
  /-- whether a subnormal operand is read as a zero. -/
  inputs : Bool
  /-- the sign of the zero that replaces a flushed operand. -/
  inputSign : FlushSign
  /-- whether results are flushed. -/
  results : Bool
  /-- which results are flushed, when `results` holds. -/
  test : FlushTest
  /-- the sign of the zero that replaces a flushed result. -/
  resultSign : FlushSign
  /-- whether a flushed result raises the underflow flag. -/
  underflow : Bool
  /-- whether a flushed result raises the inexact flag. -/
  inexact : Bool
  deriving DecidableEq, Repr

/-- The rule that flushes nothing: the operations as IEEE 754 defines them. -/
def Flush.off : Flush where
  inputs := false
  inputSign := .keep
  results := false
  test := .subnormal
  resultSign := .keep
  underflow := false
  inexact := false

/-- The sign of the zero replacing a flushed value of sign `s`. -/
def FlushSign.apply (fs : FlushSign) (s : Sign) : Sign :=
  match fs with
  | .keep => s
  | .positive => .positive

/-- The sign of a decoded value; `+` for a NaN, which has none. -/
def signOfU : UnpackedFloat → Sign
  | .finite s .. => s
  | .zero s => s
  | .infinity s => s
  | .notANumber => .positive

/-- Whether a decoded value, rounded for `fmt`, encodes a subnormal number. -/
def isSubnormalU (fmt : Format) (u : UnpackedFloat) : Bool := isSubnormal fmt (pack fmt u)

/-- Whether a decoded value is a zero. -/
def isZeroU : UnpackedFloat → Bool
  | .zero _ => true
  | _ => false

/-! ## Flushing operands and results -/

/-- **An operand under the rule**: a subnormal number is the zero `inputSign` gives when `inputs`
holds; every other operand is kept. -/
def Flush.input (fz : Flush) (fmt : Format) (x : Bits fmt) : Bits fmt :=
  if fz.inputs && isSubnormal fmt x then
    match fz.inputSign with
    | .keep => zeroOfSign x
    | .positive => 0
  else x

/-- Whether the flagged value `o` of an operation is flushed under the test. `under d` is the same
operation with tininess detected as `d` says, read by the tiny tests alone: the result is tiny
under `d` when it is a subnormal number or raises the underflow flag, which a rounding raises for
a tiny inexact result (IEEE 754-2019 §7.5). -/
def FlushTest.holds (t : FlushTest) (fmt : Format) (o : Out fmt) (under : Tininess → Out fmt) :
    Bool :=
  match t with
  | .subnormal => isSubnormalU fmt o.val
  | .tinyAfterRounding =>
    let z := under .afterRounding
    isSubnormalU fmt z.val || z.flags.underflow
  | .tinyBeforeRounding =>
    let z := under .beforeRounding
    isSubnormalU fmt z.val || z.flags.underflow

/-- **A result under the rule**: the flagged value of `op`, an operation given as a function of
the flag options, under `cfg`. `op` must round at most once:
its value one rounding of an exact value, or no rounding, and its underflow and inexact flags that
rounding's; the rule does not check it. A tiny test reads `op` with tininess detected as it names,
which runs `op` a second time when `cfg` detects tininess the other way. When `results` holds and
the result passes `test`, its value is the zero `resultSign` gives for the result's sign, and its
underflow and inexact flags are the rule's, in place of those of its rounding; its other flags are
the operation's. -/
def Flush.result (fz : Flush) (cfg : Config) (fmt : Format) (op : Config → Out fmt) : Out fmt :=
  let o := op cfg
  let under := fun d => if d = cfg.tininess then o else op { cfg with tininess := d }
  if fz.results && fz.test.holds fmt o under then
    { val := .zero (fz.resultSign.apply (signOfU o.val)),
      flags := { o.flags with underflow := fz.underflow, inexact := fz.inexact } }
  else o

/-- Whether one of the operands `ins` is subnormal: under a rule that flushes inputs, whether the
operation read a zero in place of an operand. -/
def subnormalInput (fmt : Format) (ins : List (Bits fmt)) : Bool := ins.any (isSubnormal fmt)

/-! ## The operations under a rule -/

/-- `x + y` (IEEE 754-2019 §5.4.1 addition), operands and result flushed. -/
def Flush.add (fz : Flush) (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) :
    Out fmt :=
  fz.result cfg fmt fun c => FVM.IEEEFloat.add c fmt rm (fz.input fmt x) (fz.input fmt y)

/-- `x − y` (§5.4.1 subtraction), operands and result flushed. -/
def Flush.sub (fz : Flush) (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) :
    Out fmt :=
  fz.result cfg fmt fun c => FVM.IEEEFloat.sub c fmt rm (fz.input fmt x) (fz.input fmt y)

/-- `x × y` (§5.4.1 multiplication), operands and result flushed. -/
def Flush.mul (fz : Flush) (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) :
    Out fmt :=
  fz.result cfg fmt fun c => FVM.IEEEFloat.mul c fmt rm (fz.input fmt x) (fz.input fmt y)

/-- `x / y` (§5.4.1 division), operands and result flushed. -/
def Flush.div (fz : Flush) (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) :
    Out fmt :=
  fz.result cfg fmt fun c => FVM.IEEEFloat.div c fmt rm (fz.input fmt x) (fz.input fmt y)

/-- `x × y + z` rounded once (§5.4.1 fusedMultiplyAdd), operands and result flushed. -/
def Flush.fma (fz : Flush) (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y z : Bits fmt) :
    Out fmt :=
  fz.result cfg fmt fun c =>
    FVM.IEEEFloat.fma c fmt rm (fz.input fmt x) (fz.input fmt y) (fz.input fmt z)

/-- The square root (§5.4.1 squareRoot), operand and result flushed: a negative subnormal
operand read as `−0` has the root `−0`, not a NaN. -/
def Flush.sqrt (fz : Flush) (cfg : Config) (fmt : Format) (rm : RoundingMode) (x : Bits fmt) :
    Out fmt :=
  fz.result cfg fmt fun c => FVM.IEEEFloat.sqrt c fmt rm (fz.input fmt x)

/-- The conversion from format `src` to format `dst` (§5.4.2), the operand under the source
format's rule `fzSrc` and the result under the destination format's rule `fzDst`: a language
whose rule depends on the format gives the two, and one whose rule does not gives the same rule
twice. -/
def Flush.convert (fzSrc fzDst : Flush) (cfg : Config) (src dst : Format) (rm : RoundingMode)
    (x : Bits src) : Out dst :=
  fzDst.result cfg dst fun c => FVM.IEEEFloat.convert c src dst rm (fzSrc.input src x)

/-! ## Properties of the rule -/

@[simp] theorem Flush.input_off {fmt : Format} (x : Bits fmt) : Flush.off.input fmt x = x := by
  simp [Flush.input, Flush.off]

@[simp] theorem Flush.result_off {cfg : Config} {fmt : Format} (op : Config → Out fmt) :
    Flush.off.result cfg fmt op = op cfg := by
  simp [Flush.result, Flush.off]

theorem Flush.input_of_not_isSubnormal (fz : Flush) {fmt : Format} {x : Bits fmt}
    (h : isSubnormal fmt x = false) : fz.input fmt x = x := by
  simp [Flush.input, h]

/-- Under the sign of the flushed value, flushing an operand is `flushToZero`. -/
theorem Flush.input_eq_flushToZero (fz : Flush) (hi : fz.inputs = true)
    (hs : fz.inputSign = .keep) {fmt : Format} (x : Bits fmt) :
    fz.input fmt x = flushToZero fmt x := by
  simp [Flush.input, flushToZero, hi, hs]

theorem Flush.isSubnormal_input (fz : Flush) (hi : fz.inputs = true) {fmt : Format}
    (x : Bits fmt) : isSubnormal fmt (fz.input fmt x) = false := by
  unfold Flush.input
  split
  · split
    · exact isSubnormal_zeroOfSign x
    · have := isSubnormal_zeroOfSign (fmt := fmt) 0
      simpa [zeroOfSign] using this
  · simp_all

@[simp] theorem Flush.input_input (fz : Flush) {fmt : Format} (x : Bits fmt) :
    fz.input fmt (fz.input fmt x) = fz.input fmt x := by
  cases hi : fz.inputs
  · simp [Flush.input, hi]
  · exact fz.input_of_not_isSubnormal (fz.isSubnormal_input hi x)

/-! With nothing flushed, the operations are those of `Arith` and `Convert`. -/

/-- With nothing flushed, `Flush.add` is `add`. -/
@[simp] theorem Flush.add_off (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) :
    Flush.off.add cfg fmt rm x y = FVM.IEEEFloat.add cfg fmt rm x y := by
  simp [Flush.add]

/-- With nothing flushed, `Flush.sub` is `sub`. -/
@[simp] theorem Flush.sub_off (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) :
    Flush.off.sub cfg fmt rm x y = FVM.IEEEFloat.sub cfg fmt rm x y := by
  simp [Flush.sub]

/-- With nothing flushed, `Flush.mul` is `mul`. -/
@[simp] theorem Flush.mul_off (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) :
    Flush.off.mul cfg fmt rm x y = FVM.IEEEFloat.mul cfg fmt rm x y := by
  simp [Flush.mul]

/-- With nothing flushed, `Flush.div` is `div`. -/
@[simp] theorem Flush.div_off (cfg : Config) (fmt : Format) (rm : RoundingMode) (x y : Bits fmt) :
    Flush.off.div cfg fmt rm x y = FVM.IEEEFloat.div cfg fmt rm x y := by
  simp [Flush.div]

/-- With nothing flushed, `Flush.fma` is `fma`. -/
@[simp] theorem Flush.fma_off (cfg : Config) (fmt : Format) (rm : RoundingMode)
    (x y z : Bits fmt) :
    Flush.off.fma cfg fmt rm x y z = FVM.IEEEFloat.fma cfg fmt rm x y z := by
  simp [Flush.fma]

/-- With nothing flushed, `Flush.sqrt` is `sqrt`. -/
@[simp] theorem Flush.sqrt_off (cfg : Config) (fmt : Format) (rm : RoundingMode) (x : Bits fmt) :
    Flush.off.sqrt cfg fmt rm x = FVM.IEEEFloat.sqrt cfg fmt rm x := by
  simp [Flush.sqrt]

/-- With nothing flushed in either format, `Flush.convert` is `convert`. -/
@[simp] theorem Flush.convert_off (cfg : Config) (src dst : Format) (rm : RoundingMode)
    (x : Bits src) :
    Flush.off.convert Flush.off cfg src dst rm x = FVM.IEEEFloat.convert cfg src dst rm x := by
  simp [Flush.convert]

/-! ## A result that is not flushed

A flushed operand or result is a zero. So a finite non-zero result under a rule is the
operation's own result, and, for a division of finite non-zero operands or a square root, the
operation's result on the operands themselves: every bound that `FVM.Libraries.IEEEFloat.Error`
states on the operation holds for it. -/

/-- A zero encoding decodes to a zero. -/
theorem unpack_of_isZero {fmt : Format} {x : Bits fmt} (h : isZero fmt x = true) :
    ∃ s, unpack fmt x = .zero s := by
  have he := fmt.he
  simp only [isZero, Bool.and_eq_true, beq_iff_eq, expField, fracField] at h
  have hne : (0#fmt.exponentBits) ≠ -1#_ := by
    intro h'
    have := congrArg BitVec.toNat h'
    rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes] at this
    have : 2 ≤ 2 ^ fmt.exponentBits := Nat.le_trans (by decide) (Nat.pow_le_pow_right
      (by decide) (by omega : 1 ≤ fmt.exponentBits))
    simp at *; omega
  exact ⟨Sign.ofBitVec (UnpackedFloat.unpackSign x),
    by simp [unpack, UnpackedFloat.unpack, h.1, h.2, hne]⟩

/-- **An operand under the rule** is the operand, or a zero. -/
theorem Flush.input_eq_or_zero (fz : Flush) {fmt : Format} (x : Bits fmt) :
    fz.input fmt x = x ∨ ∃ s, unpack fmt (fz.input fmt x) = .zero s := by
  unfold Flush.input
  split
  · split
    · exact .inr (unpack_of_isZero (isZero_zeroOfSign x))
    · exact .inr (unpack_of_isZero (by simpa [zeroOfSign] using isZero_zeroOfSign (fmt := fmt) 0))
  · exact .inl rfl

/-- **A result under the rule** is the operation's result, or a zero. -/
theorem Flush.result_eq_or_zero (fz : Flush) {cfg : Config} {fmt : Format}
    (op : Config → Out fmt) :
    fz.result cfg fmt op = op cfg ∨ ∃ s, (fz.result cfg fmt op).val = .zero s := by
  unfold Flush.result
  dsimp only
  split
  · exact .inr ⟨_, rfl⟩
  · exact .inl rfl

/-- **A finite result is not flushed**: a finite non-zero result under a rule is the operation's
own, value and flags. -/
theorem Flush.result_of_finite (fz : Flush) {cfg : Config} {fmt : Format}
    {op : Config → Out fmt} {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (hr : (fz.result cfg fmt op).val = .finite s m e hm) :
    fz.result cfg fmt op = op cfg := by
  rcases fz.result_eq_or_zero op with h | ⟨s', h⟩
  · exact h
  · rw [hr] at h; cases h

/-- **A finite operand is not flushed**: an operand that the rule reads as a finite non-zero
value is the operand itself. -/
theorem Flush.input_of_finite (fz : Flush) {fmt : Format} {x : Bits fmt} {s : Sign} {m : Nat}
    {e : Int} {hm : 0 < m} (hx : unpack fmt (fz.input fmt x) = .finite s m e hm) :
    fz.input fmt x = x := by
  rcases fz.input_eq_or_zero x with h | ⟨s', h⟩
  · exact h
  · rw [hx] at h; cases h

/-- **Division under a rule, finite result.** A finite non-zero quotient of finite non-zero
operands under a rule flushed neither operand nor the result: it is the quotient of the operands
themselves, so the bounds on `div` (`div_rne_normal`, `div_rne_subnormal`) hold for it. -/
theorem Flush.div_of_finite (fz : Flush) {cfg : Config} {fmt : Format} {rm : RoundingMode}
    {x y : Bits fmt} {s₁ s₂ s : Sign} {m₁ m₂ m : Nat} {e₁ e₂ e : Int} {h₁ : 0 < m₁}
    {h₂ : 0 < m₂} {hm : 0 < m}
    (hx : unpack fmt x = .finite s₁ m₁ e₁ h₁) (hy : unpack fmt y = .finite s₂ m₂ e₂ h₂)
    (hr : (fz.div cfg fmt rm x y).val = .finite s m e hm) :
    (FVM.IEEEFloat.div cfg fmt rm x y).val = .finite s m e hm := by
  unfold Flush.div at hr
  rw [fz.result_of_finite hr] at hr
  rcases fz.input_eq_or_zero x with hix | ⟨sx, hix⟩
  · rcases fz.input_eq_or_zero y with hiy | ⟨sy, hiy⟩
    · rwa [hix, hiy] at hr
    · rw [hix] at hr
      simp [FVM.IEEEFloat.div, Out.ofOp, divU, hx, hiy] at hr
  · rcases fz.input_eq_or_zero y with hiy | ⟨sy, hiy⟩
    · rw [hiy] at hr
      simp [FVM.IEEEFloat.div, Out.ofOp, divU, hix, hy] at hr
    · simp [FVM.IEEEFloat.div, Out.ofOp, divU, hix, hiy] at hr

/-- **Square root under a rule, finite result.** A finite non-zero square root under a rule
flushed neither the operand nor the result: it is the root of the operand itself, so the bounds
on `sqrt` (`sqrt_rne_normal`) hold for it. -/
theorem Flush.sqrt_of_finite (fz : Flush) {cfg : Config} {fmt : Format} {rm : RoundingMode}
    {x : Bits fmt} {s : Sign} {m : Nat} {e : Int} {hm : 0 < m}
    (hr : (fz.sqrt cfg fmt rm x).val = .finite s m e hm) :
    (FVM.IEEEFloat.sqrt cfg fmt rm x).val = .finite s m e hm := by
  unfold Flush.sqrt at hr
  rw [fz.result_of_finite hr] at hr
  rcases fz.input_eq_or_zero x with hix | ⟨sx, hix⟩
  · rwa [hix] at hr
  · simp [FVM.IEEEFloat.sqrt, Out.ofOp, sqrtU, hix] at hr

end FVM.IEEEFloat
