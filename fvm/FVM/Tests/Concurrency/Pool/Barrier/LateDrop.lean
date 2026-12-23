import FVM.Tests.Concurrency.Pool.Barrier.Basic

/-!
# Tests of the phase a drop is logged at

A member that arrives in a phase without waiting and then goes counts in that phase by its arrival,
and as gone from the next phase on (`Bar.late`): the phase completes as it would without the drop.
Its drop is logged at the phase it counts in, the next one (`Bar.dropPhase`), so a model of runs
orders it before the leaves of that phase, which wait for it, and not before the leaves of the
phase of its arrival, which do not: that phase orders nothing the member does after arriving.

On the barrier toy (`FVM.Tests.Concurrency.Pool.Barrier.Basic`), a child arrives without waiting,
writes, then goes with a synchronising drop; the main thread arrives, waits, then reads. In the run
where the drop comes before the main thread's arrival, the drop is logged at phase `1`, as it is
when the main thread runs first; a drop by a member that has not arrived in the phase is logged at
it. What a check of races along the run concludes from these logs is tested with that check
(`FVM.Tests.Memory.Races.Hb`): the race of the write and the read, as without the drop, where a drop
logged at phase `0` would hide it.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.LateDrop

open FVM FVM.Concurrency FVM.Tests.Concurrency.Pool.Barrier.Basic
open FVM.Tests.Concurrency.Pool.Toy (orc)

/-- The child arrives without waiting when `arr`, writes (`out 1`), then goes when `dr`; the main
thread arrives, waits for the phase, then reads (`out 2`), and joins the child. -/
def code (arr dr : Bool) : List BIns :=
  [.bnew 0 2 false,
    .spawn 1 ((if arr then [.arrive 0 0 { wait := false }] else []) ++ [.out 1] ++
      if dr then [.drop 0 .sync] else []),
    .arrive 0 0, .out 2, .join 2 1]

/-- The log of the run under the schedule `sch`. -/
def logOf (sch : List Nat) (arr dr : Bool) : Option (List (Ev Nat Unit)) :=
  match run bprog (orc sch) (bstart (code arr dr)) with
  | .ret l _ => some l
  | .div _ => none

/-- The schedule that runs the child's arrival, write and drop before the main thread arrives. -/
def early : List Nat := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1]

/-- The barrier, the child. -/
def bar : Tid := Tid.root.child 0
def kid : Tid := Tid.root.child 1

-- in that run the child's drop comes before the main thread's arrival, and is logged at phase `1`
#guard (logOf early true true).map (·.map (·.2)) == some [.newBar bar, .spawn kid,
  .arrive bar 0 .sync { key := [0] }, .ev 1, .drop bar 1 .sync, .arrive bar 0 .sync { key := [0] },
  .leave bar 0 (some 0), .ev 2, .join kid]
-- under the schedule that runs the main thread first, the drop comes after phase `0` completed
#guard (logOf [] true true).any (·.contains (kid, .drop bar 1 .sync))
-- a drop by a member that has not arrived in the phase is logged at it
#guard (logOf early false true).any (·.contains (kid, .drop bar 0 .sync))

end FVM.Tests.Concurrency.Pool.Barrier.LateDrop
