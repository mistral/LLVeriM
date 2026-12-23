import FVM.Core.Iteration.Fuel
import FVM.Core.Trace.T

/-!
# The trace base provides `Stuck`

`T E` provides `Stuck` (`FVM.Core.Iteration.Fuel`; docs: iteration layer, "Running a loop with
fuel"): `stuck` is `div Str.empty`, with no event and no value. An unrolling continues with `stuck`
where its fuel runs out, so one that runs out after emitting events is the `div` of those events.
With the `Stuck` instances of the transformers (`FVM.Core.Iteration.Fuel`), `iterFuel` runs on every
monad built from `ExceptT`, `StateT` and `ReaderT` over `T` (docs: bases, "The type classes of T").
-/

namespace FVM

/-- `stuck` is the bottom `div Str.empty`, no event and no value. An unrolling whose fuel runs out
after it emitted events is the `div` of those events. -/
instance T.instStuck {E : Type} : Stuck (T E) where
  stuck := .div Str.empty
  stuck_le := T.bot_le

end FVM
