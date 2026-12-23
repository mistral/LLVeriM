import FVM.Tests.Memory.Races.HbEveryRun.Support

/-!
# A named count: the runs that start with the first ready thread

`T1` and `T2` arrive naming `2`: in each of the runs whose first move among several ready threads
is the first of the ready list (`[0]`, 120120 runs), the synchronising drop is logged at phase `0`
or `1` and the write races with both reads. `T1` alone naming `2`: `NamedByOne0`; the other runs:
`Named1`.
-/

namespace FVM.Tests.Memory.Races.HbEveryRun

open FVM FVM.Concurrency

#guard raceSummary [0] (some .sync) (some 2) false == ([(some 0, 2), (some 1, 2)], 120120)

end FVM.Tests.Memory.Races.HbEveryRun
