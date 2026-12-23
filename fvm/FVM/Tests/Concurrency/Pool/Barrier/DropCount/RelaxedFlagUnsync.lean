import FVM.Tests.Concurrency.Pool.Barrier.DropCount.Support

/-!
# A named count and a drop that orders nothing, through a relaxed flag: every interleaving

`RelaxedFlag` with a drop that orders nothing: every run ends with the drop logged at phase `0`
and both leaves of phase `0` following no drop (256200 runs).
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.DropCount

open FVM FVM.Concurrency

#guard summary (allRuns (some .unsync) (some 2) true) ==
  ([(some 0, none, [(0, none), (0, none)])], 256200, 0, true)

end FVM.Tests.Concurrency.Pool.Barrier.DropCount
