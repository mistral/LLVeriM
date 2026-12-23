import FVM.Tests.Concurrency.Pool.Barrier.Basic

/-!
# Tests of a phase's pending count

* **The object** (`Bar.tx`, `BarArr.tx`, `BarArr.arrives`): an arrival that raises the pending
  count does not complete its phase while the count is above `0`, even with every member arrived;
  completions by a thread that is not a member lower it and complete the phase when it reaches `0`;
  completions may come first, the count going below `0`, and then the phase waits for the
  expectation; an operation on the count alone reads no key and no count, and faults only when its
  thread has gone; a phase with a transaction pending is never complete (`Bar.full_of_tx_ne`).
* **The pool**, on the barrier toy of `FVM.Tests.Concurrency.Pool.Barrier.Basic`, every
  interleaving explored: a child that is not a member writes a cell, then completes the
  transaction the main thread expected with its arrival, without waiting; the main thread, released
  at the phase, reads the child's write in every interleaving. Without the expectation, some
  interleaving reads the cell before the write: the completion then lowers the next phase's count.
  Two completions of half the amount each, by two children, release the main thread only once both
  came, and it reads both writes.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.TxCount

open FVM FVM.Concurrency FVM.Tests.Concurrency.Pool.Barrier.Basic

/-! ## The object -/

/-- A barrier expecting one member, not strict, without exit order. -/
def one : Bar := Bar.mk' [0] 1 false false

/-- The phase, the pending count and the number of arrivals of the barrier an answer gives. -/
def view (r : Except BarFail Bar) : Option (Nat × Int × Nat) :=
  r.toOption.map fun o => (o.phase, o.tx, o.arrived.length)

/-- An arrival of thread `[1]` that raises the pending count by `n`, an expectation. -/
def expect (n : Int) : BarArr := { key := [], tx := n }

/-- An operation on the pending count alone that lowers it by `n`, a completion. -/
def complete (n : Int) : BarArr := { key := [], tx := -n, arrives := false }

-- The only member arrives, raising the count by 8: the phase stays open, its count at 8.
#guard view (one.arrive [1] (expect 8)) == some (0, 8, 1)
-- A thread that is not a member completes the 8: the phase completes, the count back at 0.
#guard view (one.arrive [1] (expect 8) >>= (·.arrive [9] (complete 8))) == some (1, 0, 0)
-- Two completions of 4: the first leaves the phase open, the second completes it.
#guard view (one.arrive [1] (expect 8) >>= (·.arrive [9] (complete 4))) == some (0, 4, 1)
#guard view (one.arrive [1] (expect 8) >>= (·.arrive [9] (complete 4)) >>=
  (·.arrive [9] (complete 4))) == some (1, 0, 0)
-- The completion first: the count goes below 0, and the phase waits for the expectation.
#guard view (one.arrive [9] (complete 8)) == some (0, -8, 0)
#guard view (one.arrive [9] (complete 8) >>= (·.arrive [1] (expect 8))) == some (1, 0, 0)
-- An arrival that leaves the count while it is below 0 does not complete the phase.
#guard view (one.arrive [9] (complete 8) >>= (·.arrive [1] { key := [] })) == some (0, -8, 1)
-- An operation on the count alone reads no key: at a strict barrier whose phase has an arrival with
-- key `[5]`, a completion with key `[6]` is no divergence.
#guard view ((Bar.mk' [0] 2 true false).arrive [1] { key := [5], tx := 4 } >>=
  (·.arrive [9] { key := [6], tx := -4, arrives := false })) == some (0, 0, 1)
-- Nor does it read a count: a completion naming another count than the phase's is no fault.
#guard view ((Bar.mk' [0] 2 false false).arrive [1] { key := [], need := some 1, tx := 4 } >>=
  (·.arrive [9] { key := [], need := some 2, tx := -4, arrives := false })) == some (1, 0, 0)
-- With exit order, a completion after a member has gone is no fault; a member gone makes none.
#guard view ((Bar.mk' [0] 2 false true).drop [2] >>= (·.arrive [9] (complete 3))) ==
  some (0, -3, 0)
#guard ((one.drop [2] >>= (·.arrive [2] (complete 3))) matches .error .gone)

/-- A phase with a transaction pending is not complete, whatever its arrivals. -/
example : ({ one with arrived := [([1], { key := [] })], tx := 2 } : Bar).full = false :=
  Bar.full_of_tx_ne (by decide)

/-! ## The pool -/

/-- A request's options for a completion of `n` that does not wait: an operation on the pending
count alone. -/
def done (n : Int) : ArrOpt := { tx := -n, arrives := false, wait := false }

-- The main thread creates a barrier expecting one member, itself; a child that is not a member
-- writes `1` at cell `0`, then completes 8 without waiting; the main thread arrives raising the
-- count by 8, waits, then reads cell `0`: it reads `1` in every interleaving.
#guard allEnd [.bnew 0 1 false, .spawn 1 [.st 0 1, .arrive 0 0 (done 8)], .arrive 0 0 { tx := 8 },
  .ld 3 0, .join 2 1] fun o => o == ([some 1, some 0], none)

-- Without the expectation, the phase completes on the main thread's arrival alone, and some
-- interleaving reads `0`: the completion then lowers the next phase's count.
#guard !allEnd [.bnew 0 1 false, .spawn 1 [.st 0 1, .arrive 0 0 (done 8)], .arrive 0 0, .ld 3 0,
  .join 2 1] fun o => o == ([some 1, some 0], none)

/-- Two children that are not members complete 4 each, after writing `1` at cell `0` and `2` at
cell `1`; the main thread expects 8 with its arrival, then reads cell `x`. -/
def twoAgents (x : Nat) : List BIns :=
  [.bnew 0 1 false,
   .spawn 1 [.st 0 1, .arrive 0 0 (done 4)], .spawn 2 [.st 1 2, .arrive 0 0 (done 4)],
   .arrive 0 0 { tx := 8 }, .ld 3 x, .join 1 1, .join 2 2]

-- The main thread reads both writes in every interleaving.
#guard allEnd (twoAgents 0) fun o => o == ([some 1, some 0, some 0], none)
#guard allEnd (twoAgents 1) fun o => o == ([some 2, some 0, some 0], none)

end FVM.Tests.Concurrency.Pool.Barrier.TxCount
