import FVM.Tests.Concurrency.Pool.Barrier.Basic

/-!
# Tests of the faults that read a barrier's state

* **An arrival that must not complete its phase** (`ArrOpt.noComplete`): it faults `complete`
  exactly when it would complete the phase, and the same arrival without the option completes it.
* **A bound on the pending count** (`ArrOpt.txBound`): an arrival or an operation on the count
  alone faults `txRange` exactly when the count after its change lies outside `[-bound, bound]`;
  without a bound nothing is checked.
* **The `tested` flag** (`Bar.tested`, `Bar.observe`): a true test of the phase before the current
  one sets it, a test of an older phase or a false one does not, and a phase's completion clears
  it; an arrival that needs a test (`ArrOpt.needTested`) faults `untested` exactly at a phase after
  the first whose predecessor no test observed.
* **An arrival above what its phase still expects** (`ArrOpt.noExcess`, `Bar.excess`): such an
  arrival comes when the phase's arrivals are all in and its pending count is not `0`, or at a
  phase complete from its start; with the option it faults `excess`, without it it counts and the
  phase closes once complete; an arrival that comes while the phase still expects one is answered,
  the count it names, or the phase's, standing for what the phase expects.
* **The kinds**: each new fault is undefined behaviour by default and reads no other thread.
* **The pool**, on the barrier toy (`FVM.Tests.Concurrency.Pool.Barrier.Basic`): an arrival that
  needs a test faults `untested` without one, and runs to its end after a polling test, alone or
  with a member that completes the phase before; an arrival above what its phase still expects
  faults `excess` with the option, in a run where an expectation keeps the phase open, and the run
  ends without it.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Faults

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy FVM.Tests.Concurrency.Pool.Barrier.Basic

/-! ## The object -/

/-- A new barrier expecting `n` members, neither strict nor keeping exit order. -/
def fresh (n : Nat) : Bar := Bar.mk' [0] n false false

/-- The fault of an answer, if any. -/
def why (r : Except BarFail Bar) : Option BarFail :=
  match r with
  | .error w => some w
  | .ok _ => none

/-- The barrier an answer gives; the barrier `d` on a fault. -/
def got (d : Bar) (r : Except BarFail Bar) : Bar :=
  match r with
  | .error _ => d
  | .ok o => o

/-- The barrier `o` after thread `[t]`'s arrival `a`; `o` on a fault. -/
def arr (o : Bar) (t : Nat) (a : BarArr) : Bar := got o (o.arrive [t] a)

-- An arrival that must not complete its phase: alone among two members it completes nothing and is
-- answered; as the second one it would complete the phase and faults.
#guard why ((fresh 2).arrive [1] { key := [], noComplete := true }) == none
#guard why ((arr (fresh 2) 1 { key := [] }).arrive [2] { key := [], noComplete := true }) ==
  some .complete
-- Without the option the same arrival completes the phase.
#guard (arr (arr (fresh 2) 1 { key := [] }) 2 { key := [] }).phase == 1
-- A phase whose pending count is not `0` does not complete, so the arrival is answered.
#guard why ((arr (fresh 2) 1 { key := [], tx := 1 }).arrive [2]
  { key := [], noComplete := true }) == none

-- A bound on the pending count: a change that leaves the count within `[-2, 2]` is answered, one
-- that leaves it outside faults, an arrival or an operation on the count alone alike.
#guard why ((fresh 1).arrive [1] { key := [], tx := 2, txBound := some 2 }) == none
#guard why ((fresh 1).arrive [1] { key := [], tx := 3, txBound := some 2 }) == some .txRange
#guard why ((fresh 1).arrive [1] { key := [], tx := -2, arrives := false, txBound := some 2 }) ==
  none
#guard why ((fresh 1).arrive [1] { key := [], tx := -3, arrives := false, txBound := some 2 }) ==
  some .txRange
-- Without a bound nothing is checked.
#guard why ((fresh 1).arrive [1] { key := [], tx := 30 }) == none
-- The bound reads the count after the change: from `3` (raised with no bound), a completion of `2`
-- under the bound `1` is answered, an operation that leaves the count at `3` faults.
#guard (arr (fresh 2) 1 { key := [], tx := 3 }).tx == 3
#guard why ((arr (fresh 2) 1 { key := [], tx := 3 }).arrive [2]
  { key := [], tx := -2, arrives := false, txBound := some 1 }) == none
#guard why ((arr (fresh 2) 1 { key := [], tx := 3 }).arrive [2]
  { key := [], arrives := false, txBound := some 1 }) == some .txRange

/-- The barrier for one member after its first phase has completed: at phase `1`, `tested` false. -/
def past : Bar := arr (fresh 1) 1 { key := [] }

#guard past.phase == 1 && past.tested == false
-- A true test of phase `0`, the one before the current, sets the flag, by number or by parity.
#guard (past.observe (.phase 0)).tested
#guard (past.observe (.parity false false)).tested
-- A false test does not: phase `1` has not completed, and `0` is not odd.
#guard (past.observe (.phase 1)).tested == false
#guard (past.observe (.parity true true)).tested == false
-- A true test of an older phase does not either: at phase `2`, phase `0`'s test leaves it unset.
#guard ((arr past 1 { key := [] }).observe (.phase 0)).tested == false
#guard ((arr past 1 { key := [] }).observe (.phase 1)).tested
-- A phase's completion clears it.
#guard (arr (past.observe (.phase 0)) 1 { key := [] }).tested == false
#guard (arr (past.observe (.phase 0)) 1 { key := [] }).phase == 2

-- An arrival that needs a test: at the first phase it is answered (no phase before it); at phase `1`
-- it faults `untested` until a test observes phase `0`, and is answered after.
#guard why ((fresh 1).arrive [1] { key := [], needTested := true }) == none
#guard why (past.arrive [1] { key := [], needTested := true }) == some .untested
#guard why ((past.observe (.phase 0)).arrive [1] { key := [], needTested := true }) == none
-- An operation on the count alone reads no flag.
#guard why (past.arrive [1] { key := [], arrives := false, needTested := true }) == none
-- Once the observed phase's successor completes, the next one needs its own test.
#guard why ((arr (past.observe (.phase 0)) 1 { key := [] }).arrive [1]
  { key := [], needTested := true }) == some .untested

-- An arrival above what its phase still expects. Two members arrive at a barrier for two, the
-- first raising the pending count, so the phase stays open with its arrivals all in.
/-- A barrier for two at phase `0` whose arrivals are all in, its pending count `1`. -/
def heldOpen : Bar := arr (arr (fresh 2) 1 { key := [], tx := 1 }) 2 { key := [] }
#guard heldOpen.phase == 0 && heldOpen.counted && heldOpen.tx == 1
-- A third arrival that must not exceed faults `excess`; without the option it counts.
#guard why (heldOpen.arrive [3] { key := [], noExcess := true }) == some .excess
#guard why (heldOpen.arrive [3] { key := [] }) == none
#guard (arr heldOpen 3 { key := [] }).arrived.length == 3
-- An operation on the pending count alone is no arrival: the option does not apply to it, and the
-- completion closes the phase.
#guard (arr heldOpen 3 { key := [], tx := -1, arrives := false, noExcess := true }).phase == 1
-- While the phase still expects an arrival, one that must not exceed is answered.
#guard why ((fresh 2).arrive [1] { key := [], noExcess := true }) == none
#guard why ((arr (fresh 2) 1 { key := [], tx := 1 }).arrive [2] { key := [], noExcess := true }) ==
  none
-- The count an arrival names stands for what the phase expects: one arrival in, an arrival naming
-- `1` exceeds it, one naming `2` does not.
#guard why ((arr (fresh 3) 1 { key := [], tx := 1 }).arrive [2]
  { key := [], need := some 1, noExcess := true }) == some .excess
#guard why ((arr (fresh 3) 1 { key := [], tx := 1 }).arrive [2]
  { key := [], need := some 2, noExcess := true }) == none
-- A phase complete from its start, every member gone: an arrival there exceeds it.
#guard why ((got (fresh 1) ((fresh 1).drop [1])).arrive [2] { key := [], noExcess := true }) ==
  some .excess
-- At a phase expecting no member, likewise.
#guard why ((fresh 0).arrive [1] { key := [], noExcess := true }) == some .excess
#guard why ((fresh 0).arrive [1] { key := [] }) == none

/-! ## The kinds -/

#guard decide (BarFail.defaultKind .complete = .ub)
#guard decide (BarFail.defaultKind .txRange = .ub)
#guard decide (BarFail.defaultKind .untested = .ub)
#guard decide (BarFail.defaultKind .excess = .ub)
#guard !BarFail.global .complete && !BarFail.global .txRange && !BarFail.global .untested
#guard !BarFail.global .excess

/-! ## The pool -/

/-- Whether an outcome is the fault of an arrival that lacks its test. -/
def untestedFault (o : List (Option Nat) × Option (Fault TErr)) : Bool :=
  match o.2 with
  | some (.bar _ .untested) => true
  | _ => false

-- Alone at a barrier for one, the main thread completes phase `0`, then arrives needing a test
-- that nobody made: the arrival faults `untested`.
#guard allEnd [.bnew 0 1 false, .arrive 0 0, .arrive 0 0 { needTested := true }] untestedFault

-- With a test of phase `0` in between, true there, the same arrival is answered and the run ends.
#guard allEnd [.bnew 0 1 false, .arrive 0 0, .test 2 0 (.phase 0),
  .arrive 0 0 { needTested := true }] fun o => o == ([some 0], none)

/-- Two members: the main thread arrives without waiting and polls phase `0` up to twice; after a
true answer it arrives needing that test and joins the child, and after two false ones it gives up
and ends. The child arrives at phase `0` and then at phase `1`. -/
def pollTested : List BIns :=
  [.bnew 0 2 false, .spawn 1 [.arrive 0 0, .arrive 0 0],
    .arrive 0 0 { wait := false }, .test 2 0 (.phase 0), .jnz 2 8, .test 2 0 (.phase 0), .jnz 2 8,
    .jnz 0 10, .arrive 0 0 { needTested := true }, .join 3 1]

-- No interleaving of `pollTested` faults, and in some the arrival that needs the test is answered
-- and both threads run to their end.
#guard
  let os := explore 60 (bstart pollTested)
  os.cut == 0 && os.ended.all (fun o => o.2.isNone) && os.ended.any (fun o => o.1.all Option.isSome)

-- Without the polling loop the arrival that needs a test faults in some interleaving: before the
-- child's arrival, the main thread's arrival comes at phase `0` and is answered; after it, the
-- arrival comes at phase `1`, which no test observed.
#guard (explore 60 (bstart [.bnew 0 2 false, .spawn 1 [.arrive 0 0, .arrive 0 0],
  .arrive 0 0 { wait := false }, .arrive 0 0 { needTested := true }, .join 3 1])).ended.any
  untestedFault

/-- Whether an outcome is the fault of an arrival above what its phase still expects. -/
def excessFault (o : List (Option Nat) × Option (Fault TErr)) : Bool :=
  match o.2 with
  | some (.bar _ .excess) => true
  | _ => false

-- Alone at a barrier for one, the main thread arrives without waiting and raises the pending
-- count: the phase stays open with its arrivals all in, and a second arrival that must not exceed
-- faults `excess`.
#guard allEnd [.bnew 0 1 false, .arrive 0 0 { wait := false, tx := 1 },
  .arrive 0 0 { wait := false, noExcess := true }] excessFault

-- Without the option the second arrival counts, and the run ends with no fault.
#guard allEnd [.bnew 0 1 false, .arrive 0 0 { wait := false, tx := 1 },
  .arrive 0 0 { wait := false }] fun o => o.2.isNone

end FVM.Tests.Concurrency.Pool.Barrier.Faults
