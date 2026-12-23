import FVM.Tests.Memory.Races.HbEveryRun.Support

/-!
# A count named by one member: the runs that start with the first ready thread

`T1` alone arrives naming `2`: in each of the runs whose first move among several ready threads is
the first of the ready list (`[0]`, 120120 runs), the synchronising drop is logged at phase `0` or
`1` and the write races with both reads, as in `Named0`. The other runs: `Named1`.
-/

namespace FVM.Tests.Memory.Races.HbEveryRun

open FVM FVM.Concurrency

#guard raceSummary [0] (some .sync) none false == ([(some 0, 2), (some 1, 2)], 120120)

end FVM.Tests.Memory.Races.HbEveryRun
