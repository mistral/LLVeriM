import FVM.Tests.Concurrency.Pool.Barrier.Basic

/-!
# Tests of a test of a barrier phase

* **The object** (`Bar.testDone`, `Bar.answer`): a test of phase `n` finds it completed once the
  barrier's phase is past it; a test by parity finds the last phase completed when its parity is
  the one asked, and nothing before any phase has completed. Past phase `0` a test by parity
  answers true exactly when the current phase's parity differs from the one asked; at phase `0` a
  test of the odd parity answers as the language reads the barrier's start (`prior`), true and
  selecting no phase, or false, and a test of the even parity is false.
* **The pool**, on the barrier toy (`FVM.Tests.Concurrency.Pool.Barrier.Basic`), with every
  interleaving explored: a thread that arrives without waiting and then tests the phase, up to
  twice, reads the value another member wrote before its arrival whenever a test answered true, in
  every interleaving, by phase and by parity, and some interleaving gets each answer; a false
  answer leaves the thread running; a test of the odd parity at phase `0` answers true at once
  and orders nothing when the language reads the barrier as starting after a completed phase: some
  interleaving reads the cell before the other member's write, and false otherwise; a test of a
  barrier that does not exist faults `absent`.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Test

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy FVM.Tests.Concurrency.Pool.Barrier.Basic
open FVM.Tests.Concurrency.Pool.Toy (Runs)

/-! ## The object -/

/-- A barrier for two members, not strict, at phase `n`. -/
def atPhase (n : Nat) : Bar := { Bar.mk' [0] 2 false false with phase := n }

#guard (atPhase 0).testDone (.phase 0) == none
#guard (atPhase 1).testDone (.phase 0) == some 0
#guard (atPhase 1).testDone (.phase 1) == none
#guard (atPhase 3).testDone (.phase 1) == some 1
#guard [false, true].all fun pr =>
  (atPhase 0).testDone (.parity false pr) == none && (atPhase 0).testDone (.parity true pr) == none &&
  (atPhase 1).testDone (.parity false pr) == some 0 && (atPhase 1).testDone (.parity true pr) == none &&
  (atPhase 2).testDone (.parity true pr) == some 1 && (atPhase 2).testDone (.parity false pr) == none

-- The answer: by phase, whether the phase has completed; by parity, past phase `0`, whether the
-- current phase has the other parity, whatever the reading of phase `0`.
#guard !(atPhase 0).answer (.phase 0) && (atPhase 1).answer (.phase 0)
#guard [false, true].all fun pr =>
  (atPhase 1).answer (.parity false pr) && !(atPhase 1).answer (.parity true pr) &&
  !(atPhase 2).answer (.parity false pr) && (atPhase 2).answer (.parity true pr)
-- At phase `0`: a test of the even parity is false; one of the odd parity is true, selecting no
-- phase, when the language reads the barrier as starting after a completed phase, and false when
-- it reads it as starting with none.
#guard !(atPhase 0).answer (.parity false true) && !(atPhase 0).answer (.parity false false)
#guard (atPhase 0).answer (.parity true true) && (atPhase 0).testDone (.parity true true) == none
#guard !(atPhase 0).answer (.parity true false)

/-! ## The pool -/

/-- The main thread creates a barrier for two members and a child that writes `1` at cell `0` and
then arrives (waiting); the main thread arrives without waiting, then tests the phase `sel` selects
up to twice: after a true answer it reads cell `0` into its result, and after two false ones it gives
up with the result `7` (written at cell `1` and read back). It then joins the child. -/
def poll (sel : BarSel) : List BIns :=
  [.bnew 0 2 false, .spawn 1 [.st 0 1, .arrive 0 0], .arrive 0 0 { wait := false },
    .test 2 0 sel, .jnz 2 10, .test 2 0 sel, .jnz 2 10,
    .st 1 7, .ld 3 1, .jnz 3 11,
    .ld 3 0, .join 2 1]

/-- The main thread's result in an outcome. -/
def mainRes (o : List (Option Nat) × Option (Fault TErr)) : Option Nat := (o.1.head?).join

/-- Every interleaving of `poll sel` ends with no fault and a true answer's read of `1`; and some
interleaving gets a true answer and another two false ones. -/
def pollOk (sel : BarSel) : Bool :=
  let os := explore 60 (bstart (poll sel))
  os.cut == 0 && os.ended.all (fun o => o.2.isNone && (mainRes o == some 1 || mainRes o == some 7))
    && os.ended.any (fun o => mainRes o == some 1) && os.ended.any (fun o => mainRes o == some 7)

-- By phase: a true answer is a leave of phase `0`, so the read after it sees the child's write.
#guard pollOk (.phase 0)

-- By parity: phase `0` is even, so a test of the even parity finds it once it has completed.
#guard pollOk (.parity false false) && pollOk (.parity false true)

/-- `poll (.parity true true)` has an interleaving whose first test comes at phase `0`, answers true
and leaves nothing, so the read after it may miss the child's write; every interleaving ends with
no fault. -/
def pollOdd : Bool :=
  let os := explore 60 (bstart (poll (.parity true true)))
  os.cut == 0 && os.ended.all (fun o => o.2.isNone)
    && os.ended.any (fun o => mainRes o != some 1 && mainRes o != some 7)

-- By the odd parity at phase `0`, read as after a completed phase: true at once, without any
-- completion, and ordering nothing.
#guard pollOdd

/-- `poll (.parity true false)`: phase `0` read as starting with no completed phase, a test of the
odd parity is false there, and at phase `1`, which never completes here: every interleaving gives
up with `7`, with no fault. -/
def pollOddNone : Bool :=
  let os := explore 60 (bstart (poll (.parity true false)))
  os.cut == 0 && os.ended.all (fun o => o.2.isNone && mainRes o == some 7)

#guard pollOddNone

-- Alone at a barrier for two, a test of the odd parity at phase `0` answers true (`1`) when the
-- language reads the barrier as starting after a completed phase, false (`0`) otherwise.
#guard allEnd [.bnew 0 2 false, .test 3 0 (.parity true true)] fun o => o == ([some 1], none)
#guard allEnd [.bnew 0 2 false, .test 3 0 (.parity true false)] fun o => o == ([some 0], none)

-- A false answer leaves the thread running: alone at a barrier for two, it tests phase `0`, gets
-- `false` (`0` in its result register) and ends.
#guard allEnd [.bnew 0 2 false, .test 3 0 (.phase 0)] fun o => o == ([some 0], none)

/-- Whether an outcome is a fault of a barrier that does not exist. -/
def absentFault (o : List (Option Nat) × Option (Fault TErr)) : Bool :=
  match o.2 with
  | some (.bar _ .absent) => true
  | _ => false

-- A test of a barrier that does not exist faults `absent`.
#guard allEnd [.test 3 0 (.phase 0)] absentFault

end FVM.Tests.Concurrency.Pool.Barrier.Test
