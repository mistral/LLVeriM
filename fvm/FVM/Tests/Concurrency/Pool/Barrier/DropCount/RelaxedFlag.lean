import FVM.Tests.Concurrency.Pool.Barrier.DropCount.Support

/-!
# A named count and a drop, through a relaxed flag: every interleaving

`T0` sets the flag relaxed after its drop, and `T2` arrives only once it is set: the drop is always
logged at phase `0`, which completes on `T1`'s and `T2`'s arrivals naming `2` and counts no member
gone: in every run both leaves of phase `0` follow no drop (`none`), and every run ends (256200
runs), each with the write racing with both reads (`FVM.Tests.Memory.Races.HbEveryRun`). With a drop
that orders nothing: `RelaxedFlagUnsync`.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.DropCount

open FVM FVM.Concurrency

#guard summary (allRuns (some .sync) (some 2) true) ==
  ([(some 0, none, [(0, none), (0, none)])], 256200, 0, true)

end FVM.Tests.Concurrency.Pool.Barrier.DropCount
