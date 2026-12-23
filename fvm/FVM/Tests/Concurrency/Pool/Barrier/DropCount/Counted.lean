import FVM.Tests.Concurrency.Pool.Barrier.DropCount.Support

/-!
# A synchronising drop at a phase that counts it: every interleaving

With no count named (`T1` and `T2` arrive naming none), phase `0` counts `T0` gone and waits for
its drop: every interleaving ends (55440, none cut), the drop logged at phase `0`, and in every run
both leaves of phase `0` follow it (`some 0`), so the drop orders the write before both reads, in
every run (`FVM.Tests.Memory.Races.HbEveryRun`).
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.DropCount

open FVM FVM.Concurrency

#guard summary (allRuns (some .sync) none false (n1 := none)) ==
  ([(some 0, none, [(0, some 0), (0, some 0)])], 55440, 0, true)

#guard (endOf [] (some .sync) none false (n1 := none)).map (fun p => (dropAt p.1, leavesOf p.1)) ==
  some (some 0, [(0, some 0), (0, some 0)])

end FVM.Tests.Concurrency.Pool.Barrier.DropCount
