import FVM.Tests.Concurrency.Pool.Barrier.DropCount.Support

/-!
# A synchronising drop and a named count: the barrier alone, and one run

The barrier object's answers when a synchronising drop and an arrival that names a count meet at
one phase, in either order, and the pool run under the default schedule (`orc []`) and under the
schedule `dropAfter`: the meeting is defined, the phase completes on its arrivals alone, and its
leaves follow no drop.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.DropCount

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
open FVM.Tests.Concurrency.Pool.Toy (orc)

/-! ## The barrier alone -/

/-- An arrival naming the count `2`. -/
def a2 : BarArr := { key := [0], need := some 2 }

/-- The barrier, expecting three members. -/
def b3 : Bar := Bar.mk' bar 3 false false

/-- The phase, the named phases and which drops a leave of phase `0` follows, after `ops`. -/
def after (r : Option Bar) : Option (Nat × List Nat × Option Nat) :=
  r.map fun o => (o.phase, o.named, o.dropsFrom 0)

-- `T1`'s arrival names `2`, `T0` (which has not arrived) drops, `T2`'s arrival completes phase `0`
-- on the two arrivals: the phase is named, and a leave of it follows no drop
#guard after ((b3.arrive .root a2).toOption.bind (·.drop t0 |>.toOption) |>.bind
  (·.arrive t2 a2 |>.toOption)) == some (1, [0], none)
-- the drop first, logged at phase `0`: the same
#guard after ((b3.drop t0).toOption.bind (·.arrive .root a2 |>.toOption) |>.bind
  (·.arrive t2 a2 |>.toOption)) == some (1, [0], none)
-- with no count named, phase `0` waits for the drop's count, and a leave of it follows the drop
#guard after ((b3.drop t0).toOption.bind (·.arrive .root { key := [0] } |>.toOption) |>.bind
  (·.arrive t2 { key := [0] } |>.toOption)) == some (1, [], some 0)

/-! ## One run -/

-- `T0`'s synchronising drop comes after `T1`'s arrival named `2`: logged at phase `0`, no fault,
-- the run ends, and both leaves of phase `0` follow no drop
#guard (endOf [] (some .sync) (some 2) false).map
    (fun p => (dropAt p.1, faultOf p.1, p.2.isNone, leavesOf p.1)) ==
  some (some 0, none, true, [(0, none), (0, none)])
-- under `dropAfter`, the drop is logged at phase `1`, which waits for it, and the run ends
#guard (endOf dropAfter (some .sync) (some 2) false).map
    (fun p => (dropAt p.1, faultOf p.1, p.2.isNone, leavesOf p.1)) ==
  some (some 1, none, true, [(0, none), (0, none)])

end FVM.Tests.Concurrency.Pool.Barrier.DropCount
