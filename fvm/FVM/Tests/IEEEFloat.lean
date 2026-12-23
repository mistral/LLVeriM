import FVM.Tests.IEEEFloat.Codec
import FVM.Tests.IEEEFloat.Riscv
import FVM.Tests.IEEEFloat.MinMax
import FVM.Tests.IEEEFloat.Flush
import FVM.Tests.IEEEFloat.Error
import FVM.Tests.IEEEFloat.Decoded
import FVM.Tests.IEEEFloat.Exact

/-!
# Tests of `IEEEFloat`

* `Codec`: formats, fields, special encodings, the classes and the sign operations; values as
  rationals, a result under a NaN policy, and conversion to an integer without the inexact flag.
* `Riscv`: operations of each family under RISC-V's interface (rounding-mode field, accrued
  flags, canonical NaN, saturated conversions), on cases that IEEE 754-2019 and SoftFloat's RISC-V
  build fix, and the other choice of each flag option.
* `MinMax`: the minimum and maximum operations on hand cases, against sail-riscv's `fmin.s`,
  `fmax.s`, `fminm.s` and `fmaxm.s` on a grid, and the choices of IEEE 754-2008.
* `Flush`: flushing to zero on the subnormal edge cases of every format, and the three tests of
  which results are flushed on the values rounding carries over the smallest normal magnitude.
* `Error`: the rounding-error bounds instantiated on edge values of `binary32` and `binary16`.
* `Decoded`: encoding then decoding rounded values, and quotients and square roots read back
  from their encodings, on `binary32` and `binary16`.
* `Exact`: rounding values of the format returns them, on cuts, quotients and square roots.

The reference tables generated from IEEE 754-2019 are an experiment, not a regression test: they
are the library's validation, `FVM.Validations.IEEEFloat`.
-/
