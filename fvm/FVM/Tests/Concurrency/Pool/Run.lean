import FVM.Tests.Concurrency.Pool.Basic

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Run`

The unbounded run of the toy pool (`FVM.Tests.Concurrency.Pool.Toy`) computes its outcome and
trace; the projections on the threads are their own events; `Reach.hist` and `run_sound` on an
instance; the executable run (`runExec`) on an instance. Completeness: `n` scheduler-driven steps
read only the first `n` answers (`runN_congr`), and every interleaving is realised at some
scheduler (`reach_complete`).
-/

namespace FVM.Tests.Concurrency.Pool.Run

open FVM FVM.Concurrency FVM.Tests.Concurrency.Pool.Toy
open FVM.Tests.Concurrency.Pool.Basic FVM.Tests.Core.Memory.Toy

-- the unbounded run of the writer and the reader under `spawn` and `join` ends with main's result
#guard (runAll [] (start [mainMP])).map (·.head?.join) = some (some 11)
#guard (runAll [1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (start [mainMP])).isSome
-- a deadlock stops the run, with the blocked threads
#guard runAll [] (start [[.st 2 1, .ld 2 2, .join 0 2], [.join 0 2]]) = some [none, none]

/-- A run where each thread emits: main outputs register 3 (0), its child outputs 7. -/
def emitting : List Ins := [.spawn 2 [.st 3 7, .ld 3 3, .out 3], .out 3, .join 0 2, .out 0]

-- each thread's projection is its own events, in run order
#guard ownProj [] (runAllTrace [] (start [emitting])) = [0, 0]
#guard ownProj [0] (runAllTrace [] (start [emitting])) = [7]
#guard ownProj [0] (runAllTrace [1, 1, 1, 1, 1] (start [emitting])) = [7]
-- the executable run (`runExec`) finishes within its fuel, with the run's events
#guard match runExec prog (orc []) 1000 (start [emitting]) with
  | .done evs _ => ownProj [0] evs.toList = [7] && ownProj [] evs.toList = [0, 0]
  | _ => false
-- the spawn and join events are not projected; the thread tags are thread ids that exist
#guard (runAllTrace [] (start [emitting])).all fun e => e.1 ∈ [[], [0]]

/-- A thread's projection is the log's projection on it, keeping its own events. -/
example (j : Tid) (l : List (Ev Nat Unit)) :
    ownProj j l = (projThr Prod.fst l j).filterMap fun e => e.2.own? := rfl

/-- `run_sound` and `Reach.hist` on an instance: a thread's history at the end is its projection. -/
example (l : List (Ev Nat Unit)) (k : Cfg _ _ _ _ _)
    (h : run prog (orc []) (start [emitting]) = .ret l (.ok (), k)) :
    k.hist [0] = ownProj [0] l := by
  obtain ⟨hr, -⟩ := run_sound prog (orc []) _ h
  rw [Reach.hist (by simpa using hr)]
  simp [Cfg.hist, Cfg.get, start, startId, Tid.root]

-- three steps read only the first three answers of the scheduler
#guard runTrace 3 [1, 0, 1] (start [emitting]) = runTrace 3 [1, 0, 1, 0, 0] (start [emitting])
#guard runTrace 5 [1, 0, 1] (start [emitting]) ≠ runTrace 5 [1, 0, 1, 1, 1] (start [emitting])

/-- **Completeness** on an instance: every interleaving of the toy's run is realised by the
scheduler-driven run at some scheduler, with the threads' oracles kept. -/
example (l : List (Ev Nat Unit)) (k : Cfg _ _ _ _ _)
    (h : Reach prog (orc []) (start [emitting]) l k) :
    ∃ s n, runN prog ⟨(orc []).thr, s⟩ n (0, start [emitting]) = .ret l (.inl (n, k)) ∨
      runN prog ⟨(orc []).thr, s⟩ n (0, start [emitting]) = .ret l (.inr (.ok (), k)) :=
  reach_complete h

end FVM.Tests.Concurrency.Pool.Run
