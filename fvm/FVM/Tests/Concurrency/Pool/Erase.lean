import FVM.Tests.Concurrency.Pool.Basic
import FVM.Libraries.Concurrency.Pool.Erase

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Erase`

A memory-event hook on the toy pool: the value of cell 0 or 1 when a step changed it. The run with
the hook carries the memory events after the step's own events, tagged with its thread; erasing
them gives the run without the hook (`run_noExt` on an instance, `#guard` on the computed runs).
-/

namespace FVM.Tests.Concurrency.Pool.Erase

open FVM FVM.Concurrency FVM.Tests.Concurrency.Pool.Toy
open FVM.Tests.Core.Memory.Toy FVM.Tests.Concurrency.Pool.Basic

/-- The writes a step made to cells 0 and 1, as (cell, value). -/
def writes (m m' : TM) : List (Nat × Nat) :=
  [0, 1].filterMap fun x => if m.data 0 x = m'.data 0 x then none else some (x, m'.data 0 x)

/-- The toy program with the hook. -/
def progW : Prog TM TM TErr Nat Ctl Nat (Nat × Nat) := { prog with ext := writes }

/-- The trace of the unbounded run with the hook. -/
def traceW (sch : List Nat) (k : Cfg TM TM Nat Ctl Nat) : List (Ev Nat (Nat × Nat)) :=
  match run progW (orc sch) k with
  | .ret l _ => l
  | .div _ => []

-- the writer's two stores are memory events of thread `[0]`, the spawned writer
#guard (traceW [] (start [mainMP])).filter (fun e => e.2 matches .mem _) =
  [([0], .mem (0, 1)), ([0], .mem (1, 1))]
-- erasing them gives the run without the hook, event for event
#guard (eraseMem (traceW [] (start [mainMP]))).map (fun e => match e.2 with
    | .ev v => (e.1, 0, v) | .spawn t _ => (e.1, 1, t.enc) | .join t => (e.1, 2, t.enc)
    | .badJoin t _ => (e.1, 4, t.enc) | .mem _ => (e.1, 3, 0) | _ => (e.1, 5, 0)) =
  (runAllTrace [] (start [mainMP])).map (fun e => match e.2 with
    | .ev v => (e.1, 0, v) | .spawn t _ => (e.1, 1, t.enc) | .join t => (e.1, 2, t.enc)
    | .badJoin t _ => (e.1, 4, t.enc) | .mem _ => (e.1, 3, 0) | _ => (e.1, 5, 0))

/-- **Erasure** on the instance. -/
example (po : POrc) (l : List (Ev Nat (Nat × Nat))) (o : Out TM TM TErr Nat Ctl Nat)
    (h : run progW po (start [mainMP]) = .ret l o) :
    run progW.noExt po (start [mainMP]) = .ret (eraseMem l) o :=
  run_noExt progW po _ h

end FVM.Tests.Concurrency.Pool.Erase
