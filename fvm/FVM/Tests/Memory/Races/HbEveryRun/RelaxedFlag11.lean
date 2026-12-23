import FVM.Tests.Memory.Races.HbEveryRun.Support

/-!
# Through a relaxed flag: the runs that start with the second ready thread twice

`RelaxedFlag0`'s program, the runs whose first two moves among several ready threads are the second
of the ready list both times (`[1, 1]`; 93000 runs): the write races with both reads in every run.
-/

namespace FVM.Tests.Memory.Races.HbEveryRun

open FVM FVM.Concurrency

#guard raceSummary [1, 1] (some .sync) (some 2) true == ([(some 0, 2)], 93000)

end FVM.Tests.Memory.Races.HbEveryRun
