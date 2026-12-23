import FVM.Tests.Concurrency.Pool.Barrier.DropCount.Support

/-!
# A synchronising drop orders the first phase it counts in

`T1` and `T2` arrive naming `2` at phase `0` and read `x`, then arrive at phase `1` naming no count
and read it again. Phase `0` completes on the two arrivals and counts no member gone, so its leaves
follow no drop (`none`); phase `1` counts `T0` gone, and its leaves follow the drops logged from
phase `0` on (`some 0`, `Bar.dropsFrom`), the drop's first phase. So the drop orders the second
reads and not the first (`FVM.Tests.Memory.Races.Hb`), whether it is logged at phase `0` (the
default schedule) or `1` (`dropAfter`).

The late drop: `T0` arrives at phase `0` without waiting, writes, and drops; `T1` and `T2` arrive
naming no count at phase `0`, naming `2` at phase `1` and naming none at phase `2`. The drop is
logged at phase `1`, whose count is named, and first counts at phase `2`, whose leaves follow the
drops logged from phase `1` on (`some 1`).
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.DropCount

open FVM FVM.Concurrency

#guard (endOf [] (some .sync) (some 2) false (more := [none])).map
    (fun p => (dropAt p.1, faultOf p.1, p.2.isNone, leavesOf p.1)) ==
  some (some 0, none, true, [(0, none), (0, none), (1, some 0), (1, some 0)])
#guard (endOf dropAfter (some .sync) (some 2) false (more := [none])).map
    (fun p => (dropAt p.1, faultOf p.1, p.2.isNone, leavesOf p.1)) ==
  some (some 1, none, true, [(0, none), (0, none), (1, some 0), (1, some 0)])

-- the late drop
#guard (endOf [] (some .sync) none false none [some 2, none] true).map
    (fun p => (dropAt p.1, faultOf p.1, p.2.isNone, leavesOf p.1)) ==
  some (some 1, none, true,
    [(0, some 0), (0, some 0), (1, none), (1, none), (2, some 1), (2, some 1)])

end FVM.Tests.Concurrency.Pool.Barrier.DropCount
