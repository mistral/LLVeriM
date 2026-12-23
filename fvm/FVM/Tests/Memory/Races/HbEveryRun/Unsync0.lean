import FVM.Tests.Memory.Races.HbEveryRun.Support

/-!
# A drop that orders nothing: the runs that start with the first ready thread

With a drop that orders nothing, in each of the runs whose first move among several ready threads is
the first of the ready list (`[0]`), the write races with both reads (120120 runs). The other runs,
and the program with no drop: `Unsync1`.
-/

namespace FVM.Tests.Memory.Races.HbEveryRun

open FVM FVM.Concurrency

#guard raceSummary [0] (some .unsync) (some 2) false == ([(some 0, 2), (some 1, 2)], 120120)

end FVM.Tests.Memory.Races.HbEveryRun
