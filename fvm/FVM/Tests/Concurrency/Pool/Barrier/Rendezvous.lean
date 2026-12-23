import FVM.Libraries.Concurrency.Pool.Barrier.Rendezvous

/-!
# Tests of the rendezvous object

The object alone (`Rdv.meet`, `Rdv.quit`, `Rdv.result`), driven by a list of operations: an exchange
between two threads and between four; two groups with disjoint member lists meeting at once at one
rendezvous, interleaved, each gathering its own group's payloads; a member that quits before the
others arrive, and one that quits while they wait, each releasing the meeting without its payload;
at a rendezvous that is not strict, two different member lists that share a thread both wait, and at
a strict one the second arrival faults (`diverge`), unless the lists share only threads that have
quit; an arrival outside its own member list faults (`notMember`); with exit order, an arrival
naming a thread that has quit and a quit while an arrival pends at a meeting listing the quitting
thread fault (`exit`), but a quit of a thread that no meeting lists does not; a thread that has quit
cannot arrive (`gone`); a meeting opened again with the same member list after one completed gets a
new number; one set of threads in two orders makes two meetings, and a thread listed twice is
gathered twice.
-/

namespace FVM.Tests.Concurrency.Pool.Barrier.Rendezvous

open FVM.Concurrency

/-- An operation on a rendezvous: an arrival of thread `i` with member list `ms` and payload `v`
(key `[]`), or a quit. -/
inductive Op where
  /-- thread `i` arrives with member list `ms` and payload `v` -/
  | meet (i : Tid) (ms : List Tid) (v : List Nat)
  /-- thread `i` quits for good -/
  | quit (i : Tid)

/-- Apply the operations in order, stopping at the first fault. -/
def run (o : Rdv) : List Op → Except BarFail Rdv
  | [] => .ok o
  | .meet i ms v :: ops =>
    match o.meet i [] ms v with
    | .ok (o', _) => run o' ops
    | .error f => .error f
  | .quit i :: ops =>
    match o.quit i with
    | .ok o' => run o' ops
    | .error f => .error f

/-- The results of the rendezvous the operations reach, if they meet no fault. -/
def results (o : Rdv) (ops : List Op) : Option (List (Nat × Gather)) :=
  (run o ops).toOption.map (·.done)

/-- Whether the operations meet the fault `f`. -/
def faults (o : Rdv) (ops : List Op) (f : BarFail) : Bool :=
  match run o ops with
  | .error g => g == f
  | .ok _ => false

/-- A rendezvous that is not strict and keeps no exit order. -/
def free : Rdv := Rdv.mk' [0] false false

/-- A strict rendezvous, keeping exit order. -/
def strict : Rdv := Rdv.mk' [0] true true

/-- A strict rendezvous that keeps no exit order. -/
def strictFree : Rdv := Rdv.mk' [0] true false

-- two threads exchange their payloads: one meeting, numbered 0
#guard results free [.meet [1] [[1], [2]] [10], .meet [2] [[1], [2]] [20]] ==
  some [(0, [([1], [10]), ([2], [20])])]
-- the first arrival alone completes nothing
#guard results free [.meet [1] [[1], [2]] [10]] == some []
-- four threads, in any order, gather in member order
#guard results free
  [.meet [3] [[1], [2], [3], [4]] [30], .meet [1] [[1], [2], [3], [4]] [10],
   .meet [4] [[1], [2], [3], [4]] [40], .meet [2] [[1], [2], [3], [4]] [20]] ==
  some [(0, [([1], [10]), ([2], [20]), ([3], [30]), ([4], [40])])]
-- two disjoint groups at one rendezvous, interleaved: each gathers its own
#guard results free
  [.meet [1] [[1], [2]] [10], .meet [3] [[3], [4]] [30], .meet [4] [[3], [4]] [40],
   .meet [2] [[1], [2]] [20]] ==
  some [(1, [([3], [30]), ([4], [40])]), (0, [([1], [10]), ([2], [20])])]
-- the same, at a strict rendezvous: disjoint member lists do not clash
#guard results strict
  [.meet [1] [[1], [2]] [10], .meet [3] [[3], [4]] [30], .meet [4] [[3], [4]] [40],
   .meet [2] [[1], [2]] [20]] ==
  some [(1, [([3], [30]), ([4], [40])]), (0, [([1], [10]), ([2], [20])])]
-- a member quits first: the others meet without it
#guard results free
  [.quit [4], .meet [1] [[1], [2], [3], [4]] [10], .meet [2] [[1], [2], [3], [4]] [20],
   .meet [3] [[1], [2], [3], [4]] [30]] ==
  some [(0, [([1], [10]), ([2], [20]), ([3], [30])])]
-- a member quits while the others wait: its quit completes the meeting
#guard results free
  [.meet [1] [[1], [2]] [10], .quit [2]] == some [(0, [([1], [10])])]
-- two different member lists sharing thread 2: not strict, both wait
#guard results free [.meet [1] [[1], [2]] [10], .meet [2] [[2], [3]] [20]] == some []
-- strict: the second arrival diverges, as does another key with the same list
#guard faults strict [.meet [1] [[1], [2]] [10], .meet [2] [[2], [3]] [20]] .diverge
#guard (do let (o, _) ← strict.meet [1] [5] [[1], [2]] [10]; o.meet [2] [6] [[1], [2]] [20]) matches
  .error .diverge
-- strict, two member lists that share only thread 9, which has quit: no clash, and the second
-- meeting completes at once; sharing thread 3 as well, which has not quit, they clash
#guard results strictFree
  [.quit [9], .meet [1] [[1], [3], [9]] [10], .meet [2] [[2], [9]] [20]] ==
  some [(1, [([2], [20])])]
#guard faults strictFree
  [.quit [9], .meet [1] [[1], [3], [9]] [10], .meet [3] [[3], [9]] [30]] .diverge
-- not strict, another key is another meeting: both wait
#guard ((do let (o, _) ← free.meet [1] [5] [[1], [2]] [10]; o.meet [2] [6] [[1], [2]] [20] :
  Except BarFail (Rdv × Nat)).toOption.map fun p => p.1.done) == some []
-- an arrival outside its own member list
#guard faults free [.meet [1] [[2], [3]] [10]] .notMember
-- exit order: an arrival whose list names a thread that has quit, a quit while an arrival pends at
-- a meeting that lists the quitting thread
#guard faults strict [.quit [2], .meet [1] [[1], [2]] [10]] .exit
#guard faults strict [.meet [1] [[1], [2]] [10], .quit [2]] .exit
-- exit order is per meeting: thread 9, which no meeting lists, quits before an arrival or while
-- one pends, and the meeting completes
#guard results strict [.quit [9], .meet [1] [[1], [2]] [10], .meet [2] [[1], [2]] [20]] ==
  some [(0, [([1], [10]), ([2], [20])])]
#guard results strict [.meet [1] [[1], [2]] [10], .quit [9], .meet [2] [[1], [2]] [20]] ==
  some [(0, [([1], [10]), ([2], [20])])]
-- a thread that has quit cannot arrive, nor quit again
#guard faults free [.quit [1], .meet [1] [[1], [2]] [10]] .gone
#guard faults free [.quit [1], .quit [1]] .gone
-- the same member list meets again: a new meeting, number 1
#guard results free
  [.meet [1] [[1], [2]] [10], .meet [2] [[1], [2]] [20], .meet [2] [[1], [2]] [21],
   .meet [1] [[1], [2]] [11]] ==
  some [(0, [([1], [10]), ([2], [20])]), (1, [([1], [11]), ([2], [21])])]
-- member lists are taken as given: one set in two orders makes two meetings, which both wait when
-- not strict and clash when strict; a thread listed twice is gathered twice
#guard results free [.meet [1] [[1], [2]] [10], .meet [2] [[2], [1]] [20]] == some []
#guard faults strict [.meet [1] [[1], [2]] [10], .meet [2] [[2], [1]] [20]] .diverge
#guard results free [.meet [1] [[1], [1], [2]] [10], .meet [2] [[1], [1], [2]] [20]] ==
  some [(0, [([1], [10]), ([1], [10]), ([2], [20])])]
-- the result of a meeting, by number
#guard ((run free [.meet [1] [[1], [2]] [10], .meet [2] [[1], [2]] [20]]).toOption.bind
  (·.result 0)) == some [([1], [10]), ([2], [20])]

end FVM.Tests.Concurrency.Pool.Barrier.Rendezvous
