import FVM.Tests.Concurrency.Pool.Barrier.Basic

/-!
# Tests of the free of a barrier

On the barrier toy (`FVM.Tests.Concurrency.Pool.Barrier.Basic`), whose instruction `free` requests
`BarReq.free`:

* **After a free**: the main thread, alone at a barrier for one member, creates it, arrives, which
  completes phase `0`, and frees it. With no request after the free the run ends with no fault, the
  free's event `free b` last; a later arrival, test, drop or free of the barrier faults `absent`,
  with the event `badBar b .absent` last, for the freed barrier.
* **A free that faults**: a free of a barrier that does not exist faults `absent`, and so does a
  second free.
* **Waits for a phase**, with every interleaving explored: a phase completed before the free may
  still be left, and under a schedule that frees the barrier between the arrival and the leave, it
  is; a phase not completed at the free never completes, so its member waits for good, a stop at a
  barrier that is not strict. Where the free comes before the arrival, the arrival faults `absent`.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Free

open FVM FVM.Concurrency FVM.Tests.Core.Memory.Toy FVM.Tests.Concurrency.Pool.Barrier.Basic
open FVM.Tests.Concurrency.Pool.Toy (orc)

/-! ## After a free -/

/-- The main thread creates a barrier for one member, arrives at it, which completes phase `0`,
leaves that phase, and frees the barrier. -/
def freed : List BIns := [.bnew 0 1 false, .arrive 0 0, .free 0]

/-- The run of `code` from the main thread alone, under the schedule that picks the first thread
ready: the last event of its log, and its fault, if any. -/
def lastAndFault (code : List BIns) : Option (PoolEv Nat Unit) × Option (Fault TErr) :=
  match run bprog (orc []) (bstart code) with
  | .ret l (r, _) =>
    (l.getLast?.map (·.2), match r with
      | .error (_, f) => some f
      | .ok () => none)
  | .div _ => (none, none)

/-- What a request on the freed barrier `bar0` gives: the event `badBar bar0 .absent` last, and
the fault `absent` of that barrier. -/
def absentAtBar0 : Option (PoolEv Nat Unit) × Option (Fault TErr) :=
  (some (.badBar bar0 .absent), some (.bar bar0 .absent))

-- With no request after the free, the run ends with the main thread finished and no fault, the
-- free's event last.
#guard allEnd freed fun o => o == ([some 0], none)
#guard lastAndFault freed == (some (.free bar0), none)

-- A later arrival, test or drop of the freed barrier faults `absent`.
#guard lastAndFault (freed ++ [.arrive 0 0]) == absentAtBar0
#guard lastAndFault (freed ++ [.test 2 0 (.phase 0)]) == absentAtBar0
#guard lastAndFault (freed ++ [.drop 0 .sync]) == absentAtBar0

/-! ## A free that faults -/

-- A second free of the barrier faults `absent`.
#guard lastAndFault (freed ++ [.free 0]) == absentAtBar0

-- A free of a barrier that does not exist (register `0` names none) faults `absent`.
#guard lastAndFault [.free 0] == (some (.badBar .root .absent), some (.bar .root .absent))

/-! ## Waits for a phase -/

/-- The thread the main thread spawns after creating its first barrier: its second child. -/
def kid : Tid := Tid.root.child 1

/-- The main thread creates a barrier for `n` members, not strict, and a child that frees it; it
arrives, waits for phase `0`, and joins the child. -/
def freeWhileWaiting (n : Nat) : List BIns :=
  [.bnew 0 n false, .spawn 1 [.free 0], .arrive 0 0, .join 2 1]

/-- The events of the run of `code` under the schedule `sch`, without their threads. -/
def logOf (code : List BIns) (sch : List Nat) : Option (List (PoolEv Nat Unit)) :=
  match run bprog (orc sch) (bstart code) with
  | .ret l _ => some (l.map (·.2))
  | .div _ => none

-- A barrier for one: the main thread's arrival completes phase `0`. Under the schedule that runs
-- the child's free right after that arrival, the main thread still leaves phase `0`, after the
-- free, and joins the child.
#guard logOf (freeWhileWaiting 1) [0, 0, 0, 0, 0, 1, 1] == some [.newBar bar0, .spawn kid,
  .arrive bar0 0 .sync { key := [0] }, .free bar0, .leave bar0 0 (some 0), .join kid]

-- In every interleaving, both threads finish with no fault, or the free comes before the arrival,
-- which faults `absent`; and some interleaving ends each way.
#guard
  let os := explore 60 (bstart (freeWhileWaiting 1))
  os.cut == 0 &&
    os.ended.all (fun o => o == ([some 0, some 0], none) || o.2 == some (.bar bar0 .absent)) &&
    os.ended.any (fun o => o.2.isNone) && os.ended.any (fun o => o.2.isSome)

-- A barrier for two: the main thread's arrival leaves phase `0` open, and after the free no
-- arrival can complete it. Where the free comes after the arrival, the main thread waits for good,
-- a stop since the barrier is not strict, with the child finished; where it comes before, the
-- arrival faults `absent`; and some interleaving ends each way.
#guard
  let os := explore 60 (bstart (freeWhileWaiting 2))
  os.cut == 0 &&
    os.ended.all (fun o => o == ([none, some 0], none) || o.2 == some (.bar bar0 .absent)) &&
    os.ended.any (fun o => o.2.isNone) && os.ended.any (fun o => o.2.isSome)

end FVM.Tests.Concurrency.Pool.Barrier.Free
