import LLVM2Lean.IR.Value.PVal
import LLVM2Lean.IR.Value.Int
import LLVM2Lean.IR.Value.Intrinsic
import LLVM2Lean.IR.Value.Lanes
import LLVM2Lean.IR.Value.Dyn
import LLVM2Lean.IR.Value.Aggregate
import LLVM2Lean.IR.Value.Refine
import LLVM2Lean.IR.Value.Float

/-!
# The LLVM value layer (docs: types and values, "Values and their types")

* `Value.PVal`: the refinement order `⊑` on `PVal w`, concretisations, poison-propagating lifts.
* `Value.Int`: the integer operation table (binary ops with flags, UB criterion and its executable
  check, `icmp`, conversions, `select`, `freeze`), with per-op monotonicity and UB antitonicity at
  every width.
* `Value.Intrinsic`: `ctlz`/`cttz`/`ctpop`/`abs`/`bswap`/`bitreverse`, min/max, saturating
  arithmetic, funnel shifts, `*.with.overflow`.
* `Value.Lanes`: lane-wise vectors (any lane UB ⇒ UB) and their monotonicity.
* `Value.Dyn`: dynamic `Val`s: typing, the `asInt` bridge, ops on `Val`, `poisonOf`/`zeroOf`,
  refinement, element-wise `freeze`.
* `Value.Aggregate`: `extractelement`/`insertelement`/`shufflevector`, `extractvalue`/`insertvalue`.
* `Value.Refine`: the UB-checked steps on `Val` refine (source UB, or refined results).
* `Value.Float`: floating-point formats, the codec to core's `UnpackedFloat`, classes, bit
  operations, the NaN result set (`FP.Res`), and the IEEE operations (docs: floating point,
  "Operations and rounding").
-/
