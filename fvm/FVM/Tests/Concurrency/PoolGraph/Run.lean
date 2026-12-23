import FVM.Libraries.Concurrency.PoolGraph.Run

/-!
# Tests of `FVM.Libraries.Concurrency.PoolGraph.Run`

The per-thread view of an interleaved trace: on a finite trace it is the list projection, and a
one-thread trace is its own thread's stream (the conservative extension). The graph of a run of
the trace base: of a finished run, of a diverging one, and monotone along runs.
-/

namespace FVM.Tests.Concurrency.PoolGraph.Run

open FVM FVM.Concurrency Lean.Order

/-- An interleaved trace of two threads. -/
def tr : List (Nat × Char) := [(0, 'a'), (1, 'b'), (0, 'c')]

/-- Thread `0`'s view of the trace is its two events, in order. -/
example : PG.ofRun (Str.ofList tr) 0 = Str.ofList ['a', 'c'] := by
  simp [PG.ofRun, Str.filterMap_ofList, tr, selThr]

/-- A thread with no event has an empty view. -/
example : PG.ofRun (Str.ofList tr) 2 = Str.ofList [] := by
  simp [PG.ofRun, Str.filterMap_ofList, tr, selThr]

/-- A one-thread trace: its graph is its stream at that thread. -/
example (s : FVM.Str (Nat × Char)) (hs : s.GapFree) (h : ∀ n p, s n = some p → p.1 = 0) :
    PG.ofRun s = PG.ofStr 0 (s.map Prod.snd) :=
  PG.ofRun_single hs h

/-! ## The graph of a run of the trace base -/

/-- A finished run's graph is the per-thread view of its trace. -/
example : runGraph (T.ret tr () : T (Nat × Char) Unit) 1 = Str.ofList ['b'] := by
  simp [runGraph, T.events, PG.ofRun, Str.filterMap_ofList, tr, selThr]

/-- A diverging run's graph is the per-thread view of its stream. -/
example (s : FVM.Str (Nat × Char)) : runGraph (T.div s : T (Nat × Char) Unit) = PG.ofRun s := rfl

/-- A run that extends another has a graph that extends the other's. -/
example : runGraph (T.div (Str.ofList tr) : T (Nat × Char) Unit) ⊑
    runGraph (T.ret tr () : T (Nat × Char) Unit) :=
  runGraph_mono (.divRet _ _ _ PartialOrder.rel_refl)

end FVM.Tests.Concurrency.PoolGraph.Run
