import FVM.Tests.SyncObjects.Toy

/-!
# A signal wakes one waiter, a broadcast every one, on the toy instance

The condition variable's signal on the toy instance of `FVM.Tests.SyncObjects.Toy`, with the flag at
`7` and the condition variable at `3`, as there:

* **a signal where a broadcast is needed**: two waiters on the flag (`waiter`) and a thread that
  sets it and signals once (`signaller`). From the configuration where both waiters have blocked
  (`twoBlocked`), the signal wakes one, and every continuation stops with the other blocked for
  good, a deadlock with no fault, which the pool's check of every continuation (`allEnd?`, under
  the usual bad ends `Out.Bad`) counts bad; with a broadcast (`broadcaster`), every continuation
  ends with the three threads done, so the check passes. POSIX's `pthread_cond_signal` need unblock
  only one of the blocked waiters ("at least one"), so the program may deadlock there, as it does
  on implementations that wake one; a signal that woke every waiter would hide that;
* **a signal before the release**: a signal from a thread that does not hold the mutex, made
  between a waiter's read of the counter and its release, finds no waiter in the queue and leaves
  the waiter blocked for good, as POSIX's wait, which releases the mutex and blocks in one atomic
  step, has it.

The checks run at the oracle that chooses no spurious wake-up and wakes the oldest waiter first;
the continuations are every interleaving from the configuration, which the checks read to their
ends.
-/

open FVM.SyncObjects

namespace FVM.Tests.SyncObjects.Signal

open FVM FVM.Concurrency FVM.Tests.SyncObjects.Toy

/-- Sets the flag and broadcasts, under the mutex. -/
def broadcaster : List Op := [.lock 1, .store 7 1, .broadcast 3, .unlock 1]

/-- **The usual bad ends**: every thread error, every fault of the pool, and a stop with a thread
not finished, a deadlock among them. -/
abbrev bad : Out St Mem Err Nat Ctl Nat → Prop := Out.Bad (fun _ => True) {}

/-- How one continuation ends (`ends`): which threads finished, the fault, whether the pool stops,
and the words at `0`–`9`; a finished thread's result, its register, is left out. -/
def endsShape (p : Prog St Mem Err Nat Ctl Nat Unit) (k : Cfg St Mem Nat Ctl Nat) (js : List Nat) :
    Option (List Bool × Option (Fault Err) × Bool × List Nat) :=
  (ends p k js).map fun (rs, f, stop, ws) => (rs.map Option.isSome, f, stop, ws)

/-- Each waiter's first eight moves, its lock, its load and its wait's six steps, up to its block in
the queue: two waiters, then the thread at `s`, which has not moved. -/
def twoBlocked (s : List Op) : Option (Cfg St Mem Nat Ctl Nat) :=
  (sched prog (start [waiter, waiter, s]) (List.replicate 8 0 ++ List.replicate 8 1)).map (·.1)

-- Both waiters are in the queue, counted, and blocked: no thread but the third can move.
#guard (twoBlocked signaller).map (fun k => (k.readyList, (Q.stateAt k.mem).waiters 3)) ==
  some ([startId 2], [startId 0, startId 1])

-- A signal: every continuation stops with exactly one waiter not finished and no fault, a
-- deadlock; the check of every continuation fails.
#guard (twoBlocked signaller).map (fun k =>
    (explore 60 k).all fun (rs, f, _) => f.isNone && rs.count none == 1) == some true
#guard (twoBlocked signaller).map (fun k => allEnd? prog orc bad 60 k) == some false

-- A broadcast: the check of every continuation passes, so every continuation ends with the three
-- threads done (`allEnd_of_check`).
#guard (twoBlocked broadcaster).map (fun k => allEnd? prog orc bad 60 k) == some true

-- One continuation each, move by move: the third thread's five moves (its lock, store, signal or
-- broadcast, unlock and end), then the first waiter's eight (its resumption, its wake-up's step,
-- which resumes from the queue and retakes the mutex, its two leaves, its load, its loop's test,
-- its unlock and its end). After a signal the pool stops, the second waiter in the queue for good;
-- after a broadcast it is woken too, and its eight moves end the run with every thread done.
#guard endsShape prog (start [waiter, waiter, signaller])
    (List.replicate 8 0 ++ List.replicate 8 1 ++ List.replicate 5 2 ++ List.replicate 8 0) ==
  some ([true, false, true], none, true, [0, 0, 1, 2, 1, 1, 0, 1, 0, 0])
#guard endsShape prog (start [waiter, waiter, broadcaster])
    (List.replicate 8 0 ++ List.replicate 8 1 ++ List.replicate 5 2 ++ List.replicate 8 0 ++
      List.replicate 8 1) ==
  some ([true, true, true], none, true, [0, 0, 0, 2, 0, 1, 0, 1, 0, 0])

-- A signal before the release: the waiter (`held`) takes the mutex and counts itself, reads the
-- counter, records the mutex's name and the counter, and counts itself among the mutex's users
-- (six moves); a thread that does not hold the mutex signals and ends; then the waiter's release
-- enters the queue and blocks, and the pool stops with it blocked for good, the counter moved.
#guard endsShape prog (start [held, [.signal 3]]) [0, 0, 0, 0, 0, 0, 1, 1, 0] ==
  some ([false, true], none, true, [0, 0, 1, 2, 1, 1, 0, 0, 0, 0])

end FVM.Tests.SyncObjects.Signal
