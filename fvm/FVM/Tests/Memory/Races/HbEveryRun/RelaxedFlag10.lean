import FVM.Tests.Memory.Races.HbEveryRun.Support

/-!
# Through a relaxed flag: the runs that start with the second ready thread, then the first

`RelaxedFlag0`'s program, the runs whose first two moves among several ready threads are the second,
then the first of the ready list (`[1, 0]`; 67320 runs): the write races with both reads in every
run.
-/

namespace FVM.Tests.Memory.Races.HbEveryRun

open FVM FVM.Concurrency

#guard raceSummary [1, 0] (some .sync) (some 2) true == ([(some 0, 2)], 67320)

end FVM.Tests.Memory.Races.HbEveryRun
