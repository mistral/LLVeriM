import FVM.Tests.Memory.Races.HbEveryRun.Support

/-!
# Every interleaving, no count named

`T1` and `T2` arrive naming no count: phase `0` counts `T0` gone and waits for its synchronising
drop, which orders the write before both reads in every run (55440 runs, none racing).
-/

namespace FVM.Tests.Memory.Races.HbEveryRun

open FVM FVM.Concurrency

#guard raceSummary [] (some .sync) none false (n1 := none) == ([(some 0, 0)], 55440)

end FVM.Tests.Memory.Races.HbEveryRun
