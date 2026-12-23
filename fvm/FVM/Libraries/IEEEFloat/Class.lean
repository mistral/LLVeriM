import FVM.Libraries.IEEEFloat.Codec

/-!
# Classes and sign operations

* Classes: the predicates `isNaN`, `isSignaling`, `isInf`, `isZero`, `isSubnormal`, `isNormal`
  read the fields; `classify` gives one of the ten classes of IEEE 754-2019 §5.7.2 (`Class`), and
  `Class.idx` its position in that clause's list. A language encodes the classes as it needs
  (a test mask, an instruction's result bits).
* Sign operations: `neg`, `abs`, `copySign` change the sign bit only, NaNs included, and signal
  nothing (IEEE 754-2019 §5.5.1). They are bit operations on any width.

**Credits.** The classes are those of IEEE 754-2019's `class` operation (§5.7.2), and the sign
operations its quiet-computational operations (§5.5.1) (docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model

/-! ## Classes -/

/-- A NaN: exponent all ones, fraction non-zero. -/
def isNaN (fmt : Format) (x : Bits fmt) : Bool := expField fmt x == -1 && fracField fmt x != 0

/-- `+∞` or `−∞`: exponent all ones, fraction zero. -/
def isInf (fmt : Format) (x : Bits fmt) : Bool := expField fmt x == -1 && fracField fmt x == 0

/-- `+0` or `−0`. -/
def isZero (fmt : Format) (x : Bits fmt) : Bool := expField fmt x == 0 && fracField fmt x == 0

/-- A subnormal number: exponent zero, fraction non-zero. -/
def isSubnormal (fmt : Format) (x : Bits fmt) : Bool :=
  expField fmt x == 0 && fracField fmt x != 0

/-- A normal number: exponent neither zero nor all ones. -/
def isNormal (fmt : Format) (x : Bits fmt) : Bool := expField fmt x != 0 && expField fmt x != -1

/-- A signalling NaN: a NaN with its quiet bit clear (IEEE 754-2019 §6.2.1). -/
def isSignaling (fmt : Format) (x : Bits fmt) : Bool := isNaN fmt x && !(fracField fmt x).msb

/-- The ten classes of IEEE 754-2019 §5.7.2, in that clause's order. -/
inductive Class where
  /-- A signalling NaN. -/
  | signalingNaN
  /-- A quiet NaN. -/
  | quietNaN
  /-- `−∞`. -/
  | negativeInfinity
  /-- A negative normal number. -/
  | negativeNormal
  /-- A negative subnormal number. -/
  | negativeSubnormal
  /-- `−0`. -/
  | negativeZero
  /-- `+0`. -/
  | positiveZero
  /-- A positive subnormal number. -/
  | positiveSubnormal
  /-- A positive normal number. -/
  | positiveNormal
  /-- `+∞`. -/
  | positiveInfinity
  deriving DecidableEq, Repr

/-- The position of a class in IEEE 754-2019 §5.7.2's list, from 0. -/
def Class.idx : Class → Fin 10
  | .signalingNaN => 0
  | .quietNaN => 1
  | .negativeInfinity => 2
  | .negativeNormal => 3
  | .negativeSubnormal => 4
  | .negativeZero => 5
  | .positiveZero => 6
  | .positiveSubnormal => 7
  | .positiveNormal => 8
  | .positiveInfinity => 9

/-- The class of an encoding. -/
def classify (fmt : Format) (x : Bits fmt) : Class :=
  if isNaN fmt x then (if isSignaling fmt x then .signalingNaN else .quietNaN)
  else if isInf fmt x then (if x.msb then .negativeInfinity else .positiveInfinity)
  else if isZero fmt x then (if x.msb then .negativeZero else .positiveZero)
  else if isSubnormal fmt x then (if x.msb then .negativeSubnormal else .positiveSubnormal)
  else (if x.msb then .negativeNormal else .positiveNormal)

/-- A NaN decodes to `notANumber`. -/
theorem unpack_of_isNaN {fmt : Format} {x : Bits fmt} (h : isNaN fmt x = true) :
    unpack fmt x = .notANumber := by
  simp only [isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, expField, fracField] at h
  simp only [unpack, UnpackedFloat.unpack]
  split
  · split
    · exact (h.2 ‹_›).elim
    · rfl
  · exact (‹¬_› h.1).elim

/-! ## Sign operations -/

variable {w : Nat}

/-- Negation: the sign bit flipped. -/
def neg (x : BitVec w) : BitVec w := x ^^^ signMask w

/-- Absolute value: the sign bit cleared. -/
def abs (x : BitVec w) : BitVec w := x &&& ~~~signMask w

/-- The bits of `x` with the sign bit of `y`. -/
def copySign (x y : BitVec w) : BitVec w := abs x ||| (y &&& signMask w)

theorem neg_neg (x : BitVec w) : neg (neg x) = x := by
  simp [neg, BitVec.xor_assoc]

end FVM.IEEEFloat
