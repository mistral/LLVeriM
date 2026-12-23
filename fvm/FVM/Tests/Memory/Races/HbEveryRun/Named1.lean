import FVM.Tests.Memory.Races.HbEveryRun.Support

/-!
# A named count: the runs that start with the second ready thread

The programs of `Named0` and `NamedByOne0`, the runs whose first move among several ready threads
is the second of the ready list (`[1]`; 43680 runs each, so 163800 with the first ready thread's):
the write races with both reads in every run.
-/

namespace FVM.Tests.Memory.Races.HbEveryRun

open FVM FVM.Concurrency

#guard raceSummary [1] (some .sync) (some 2) false == ([(some 0, 2), (some 1, 2)], 43680)
#guard raceSummary [1] (some .sync) none false == ([(some 0, 2), (some 1, 2)], 43680)

end FVM.Tests.Memory.Races.HbEveryRun
