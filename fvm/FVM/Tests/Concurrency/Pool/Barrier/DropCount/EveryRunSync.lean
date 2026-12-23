import FVM.Tests.Concurrency.Pool.Barrier.DropCount.Support

/-!
# A synchronising drop and a named count: every interleaving

Every interleaving of the program with a synchronising drop, and with `T2` naming a count or not.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.DropCount

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
open FVM.Tests.Concurrency.Pool.Toy (orc)

-- **The program, every interleaving** (163800, none cut): every run ends with no fault, the drop
-- logged at phase `0` (before phase `0` completes on the two arrivals, which do not wait for it)
-- or at phase `1` (after), and in every run both leaves of phase `0` follow no drop (`none`: its
-- count was named); so too when `T2` names no count, `T1`'s count being the phase's. The races of
-- every run: `FVM.Tests.Memory.Races.HbEveryRun`.
#guard summary (allRuns (some .sync) (some 2) false) ==
  ([(some 0, none, [(0, none), (0, none)]), (some 1, none, [(0, none), (0, none)])],
    163800, 0, true)
#guard summary (allRuns (some .sync) none false) ==
  ([(some 0, none, [(0, none), (0, none)]), (some 1, none, [(0, none), (0, none)])],
    163800, 0, true)

end FVM.Tests.Concurrency.Pool.Barrier.DropCount
