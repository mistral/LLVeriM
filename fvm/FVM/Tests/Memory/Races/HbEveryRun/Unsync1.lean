import FVM.Tests.Memory.Races.HbEveryRun.Support

/-!
# A drop that orders nothing, or none: the other runs

With a drop that orders nothing, the runs whose first move among several ready threads is the second
of the ready list (`[1]`; 43680 runs, so 163800 with `Unsync0`'s); with no drop, every run (9360):
the write races with both reads in every run.
-/

namespace FVM.Tests.Memory.Races.HbEveryRun

open FVM FVM.Concurrency

#guard raceSummary [1] (some .unsync) (some 2) false == ([(some 0, 2), (some 1, 2)], 43680)
#guard raceSummary [] none (some 2) false == ([(none, 2)], 9360)

end FVM.Tests.Memory.Races.HbEveryRun
