import FVM.Libraries.IEEEFloat.Format
import FVM.Libraries.IEEEFloat.Codec
import FVM.Libraries.IEEEFloat.Class
import FVM.Libraries.IEEEFloat.Round
import FVM.Libraries.IEEEFloat.Out
import FVM.Libraries.IEEEFloat.Arith
import FVM.Libraries.IEEEFloat.Convert
import FVM.Libraries.IEEEFloat.Compare
import FVM.Libraries.IEEEFloat.MinMax
import FVM.Libraries.IEEEFloat.Agree
import FVM.Libraries.IEEEFloat.Flush
import FVM.Libraries.IEEEFloat.Error
import FVM.Libraries.IEEEFloat.Decoded
import FVM.Libraries.IEEEFloat.Exact

/-!
# IEEE 754 binary floating point

A library beside the core, over Lean core's `Float.Model`: it imports only `Init`, and the core
does not import it. A language uses it for the floating-point values of its machine: at
`rne` without flags, or with an instruction set's rounding modes and accrued flags.

* `Format`: the binary formats over Lean's `Format`, and `Bits fmt`, their encodings.
* `Codec`: decoding to Lean's `UnpackedFloat` and encoding back; the fields; the canonical NaN and
  the infinities.
* `Class`: the classes of IEEE 754-2019 §5.7.2 and the sign operations.
* `Round`: the rounding modes, the exception flags, the flag options (`Config`: the choices
  IEEE 754 leaves to the implementation that change only flags), rounding in every mode.
* `Out`: an operation's flagged value, its value and flags; the language's rule for the NaN of a
  NaN result (`NaNPolicy`), which receives the operation's own default NaN.
* `Arith`: `add`, `sub`, `mul`, `div`, `fma`, `sqrt`.
* `Convert`: between formats, to an integral value, to and from integers, from a rational.
* `Compare`: the comparison relation and the quiet and signalling predicates.
* `MinMax`: `minimum`, `maximum`, `minimumNumber`, `maximumNumber`, and the results a language
  allows when it leaves a choice (signed zeros, a signalling NaN).
* `Agree`: at `rne`, rounding, the arithmetic, conversion between formats and conversion from
  an integer agree with Lean's model on the encoding (Lean's model leaves an overflowed value
  finite, for `pack` to encode as an infinity).
* `Flush`: flushing subnormal operands and results to zero, a mode of some instruction sets
  outside the standard, with each of its choices the language's (`Flush`), over the operations.
* `Error`: at `rne`, how far a finite rounded value lies from the exact one: `2^-p` relative in
  the normal range, half the subnormal spacing below it; for rounding, division and, on squares,
  the square root.
* `Decoded`: the finite values rounding gives are those decoding gives, which encoding then
  decoding keeps; so the rational value of an encoded finite quotient or square root is its value,
  and the bounds of `Error` hold on encodings.
* `Exact` (provisional): at `rne`, rounding a value the format represents returns it; so the
  quotient and the square root of finite operands are exact when the format represents them.

**Credits.** The formats, the rounding modes, the exception flags and the operations are those of
IEEE 754-2019, cited by clause throughout; the choices of `MinMax` also cite IEEE 754-2008. The
values, and rounding at `rne`, are Lean core's `Float.Model`, which the library extends to every
mode. The defaults of the choices the standard leaves to the implementation are RISC-V's, from
the RISC-V unprivileged specification's F extension (docs: credits, "IEEE floating point").
-/
