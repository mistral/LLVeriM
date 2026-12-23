import FVM.Libraries.IEEEFloat.Out

/-!
# Comparisons

Two values are in exactly one of four relations: less, equal, greater, or unordered when one is a
NaN; `+0` and `−0` are equal (IEEE 754-2019 §5.11). `compare` gives the first three as an
`Ordering` and the fourth as `none` (Lean's `compare`). A comparison is quiet or signalling: both
signal invalid for a signalling NaN operand, a signalling one for any NaN operand (§5.11, §7.2).
`eq`, `lt` and `le` are the predicates with their flags.

**Credits.** The four relations and the quiet and signalling predicates are IEEE 754-2019's
(§5.11, §7.2); `compare` follows Lean core's (docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model

/-- The relation of `x` to `y`: an `Ordering`, or `none` when they are unordered. -/
def compare (fmt : Format) (x y : Bits fmt) : Option Ordering :=
  UnpackedFloat.compare (unpack fmt x) (unpack fmt y)

/-- The flags of a comparison, signalling or quiet. -/
def compareFlags (fmt : Format) (signaling : Bool) (x y : Bits fmt) : Flags :=
  { invalid := isSignaling fmt x || isSignaling fmt y ||
      (signaling && (isNaN fmt x || isNaN fmt y)) }

/-- `x = y` (compareQuietEqual, or compareSignalingEqual when `signaling`). -/
def eq (fmt : Format) (signaling : Bool) (x y : Bits fmt) : Bool × Flags :=
  (compare fmt x y == some .eq, compareFlags fmt signaling x y)

/-- `x < y` (compareSignalingLess, or compareQuietLess when not `signaling`). -/
def lt (fmt : Format) (signaling : Bool) (x y : Bits fmt) : Bool × Flags :=
  (compare fmt x y == some .lt, compareFlags fmt signaling x y)

/-- `x ≤ y` (compareSignalingLessEqual, or compareQuietLessEqual when not `signaling`). -/
def le (fmt : Format) (signaling : Bool) (x y : Bits fmt) : Bool × Flags :=
  ((compare fmt x y).any (·.isLE), compareFlags fmt signaling x y)

end FVM.IEEEFloat
