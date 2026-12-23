import FVM.Tests.Concurrency.Pool.Barrier.DropCount.Support

/-!
# A drop that orders nothing and a named count: every interleaving

Every interleaving of the program with a drop that orders nothing, and with no drop.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.DropCount

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
open FVM.Tests.Concurrency.Pool.Toy (orc)

-- with a drop that orders nothing, every run ends, the drop logged at phase `0` or `1`; with no
-- drop, too; the leaves of phase `0` follow no drop, its count being named
#guard summary (allRuns (some .unsync) (some 2) false) ==
  ([(some 0, none, [(0, none), (0, none)]), (some 1, none, [(0, none), (0, none)])],
    163800, 0, true)
#guard summary (allRuns none (some 2) false) ==
  ([(none, none, [(0, none), (0, none)])], 9360, 0, true)

end FVM.Tests.Concurrency.Pool.Barrier.DropCount
