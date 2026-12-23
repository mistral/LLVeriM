import FVM.Tests.Memory.Races.HbEveryRun.Support

/-!
# Through a relaxed flag: the runs that start with the first ready thread

`T2` arrives naming `2` once `T0` has set a flag relaxed after its synchronising drop: in each of
the runs whose first move among several ready threads is the first of the ready list (`[0]`), the
drop is logged at phase `0`, the relaxed flag orders nothing, and the write races with both reads
(95880 runs). The other runs: `RelaxedFlag10`, `RelaxedFlag11`; 256200 in all.
-/

namespace FVM.Tests.Memory.Races.HbEveryRun

open FVM FVM.Concurrency

#guard raceSummary [0] (some .sync) (some 2) true == ([(some 0, 2)], 95880)

end FVM.Tests.Memory.Races.HbEveryRun
