import FVM.Libraries.IEEEFloat.Round

/-!
# Results and their NaNs

An arithmetic operation, a conversion to a format, or a minimum or maximum gives an `Out`, a
flagged value: its value rounded for the format, as Lean's `UnpackedFloat`, and the flags it
raises. A NaN value is `.notANumber`: the operation says that the result is a NaN, not which
one. Which NaN, sign and payload, is the language's rule, its
`NaNPolicy`: a function of the operands and of the operation's own default NaN, which the
language computes per operation (the first NaN operand made quiet, a payload moved by a
conversion, the canonical NaN). The result type is the language's too: one encoding, or a set of
candidates.

* `Out.resolve`: the result under a policy.
* `Out.toBits`: the encoding and the flags, for a language whose NaN result is one encoding.
* `nanFlags`: the invalid flag that NaNs raise (IEEE 754-2019 §7.2): a signalling operand, or a
  NaN result from operands none of which is a NaN (an invalid operation such as `∞ − ∞`).

**Credits.** The invalid flag of NaNs is IEEE 754-2019's (§7.2). The standard fixes when a result
is a NaN and recommends, without requiring it, which payload the NaN carries (§6.2.3); the
`NaNPolicy` leaves that choice to the language (docs: credits, "IEEE floating point").
-/

namespace FVM.IEEEFloat

open Float.Model

/-- The flagged value of an operation: its value rounded for `fmt` (`.notANumber` for a NaN,
whichever one) and the flags it raises. -/
structure Out (fmt : Format) where
  /-- The value, rounded for `fmt`. -/
  val : UnpackedFloat
  /-- The flags raised. -/
  flags : Flags

/-- A language's rule for the NaN of a NaN result: from the operation's operands, in order, and
the operation's own default NaN, the result (one encoding, or a set of candidates). -/
abbrev NaNPolicy (fmt : Format) (α : Type) : Type := List (Bits fmt) → Bits fmt → α

variable {fmt : Format}

/-- The result of a flagged value whose operands were `ins` and whose operation's default NaN is
`dflt`: `num` of the encoding of a number, `pol ins dflt` for a NaN. -/
def Out.resolve {α : Type} (pol : NaNPolicy fmt α) (num : Bits fmt → α) (ins : List (Bits fmt))
    (dflt : Bits fmt) (o : Out fmt) : α :=
  match o.val with
  | .notANumber => pol ins dflt
  | u => num (pack fmt u)

/-- The encoding of the flagged value, the NaN result being `nan`, and its flags. -/
def Out.toBits (nan : Bits fmt) (o : Out fmt) : Bits fmt × Flags :=
  (match o.val with
    | .notANumber => nan
    | u => pack fmt u, o.flags)

/-- The invalid flag raised by NaNs (IEEE 754-2019 §7.2): an operand is a signalling NaN, or the
value `u` is a NaN while no operand is one (an invalid operation). Exact for the arithmetic
operations, the conversions between formats and the roundings to an integral value, where a NaN
result comes only from a NaN operand or an invalid operation. -/
def nanFlags (fmt : Format) (ins : List (Bits fmt)) (u : UnpackedFloat) : Flags :=
  { invalid := ins.any (isSignaling fmt) || (u.isNaN && !ins.any (isNaN fmt)) }

/-- The flagged value of an operation on the operands `ins` whose value and rounding flags are
`r`, with the invalid flag of its NaNs (`nanFlags`). -/
def Out.ofOp (fmt : Format) (ins : List (Bits fmt)) (r : UnpackedFloat × Flags) : Out fmt :=
  ⟨r.1, r.2 ||| nanFlags fmt ins r.1⟩

end FVM.IEEEFloat
