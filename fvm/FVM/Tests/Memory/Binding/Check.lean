import FVM.Libraries.Memory.Binding.Check

/-!
# Tests of `FVM.Libraries.Memory.Binding.Check`

A run of two threads whose events carry their labels and keys (`Ent`: a label, the key of the write
a read takes, the coherence key of a write). Thread `0` writes `x := 1`, then `y := 1`; thread `1`
reads `y = 0` with no source, reads `x = 1` from the first write, then writes `x := 2`, after it in
coherence. Its reads-from and coherence pairs are computed (`rfList`, `coList`), its graph is the
graph of these lists (`poolGraph_eq_mkG`), and SC over memories that start at `0` accepts it,
decided (`sc_of_checks`); a run whose sourceless read returns `1` fails the initial-value check.
-/

open FVM.Memory.Binding

namespace FVM.Tests.Memory.Binding.Check

open FVM.Concurrency Graph
open FVM.Concurrency.Check (mkG)

/-- An event of the run: its label, the key of the write it reads from, its own coherence key. -/
abbrev Ent := Lab Unit Nat Nat Empty × Option Nat × Option Nat

/-- the label of an event -/
def entLab (p : Ent) : Option (Lab Unit Nat Nat Empty) := some p.1
/-- the key of the write an event reads from -/
def entSrc (p : Ent) : Option Nat := p.2.1
/-- the coherence key of an event -/
def entKey (p : Ent) : Option Nat := p.2.2

/-- The run, each event tagged with its thread; `v` is the value of the read of `y`. -/
def run (v : Nat) : List (Nat × Ent) :=
  [(0, (.wr () 0 1, none, some 1)), (1, (.rd () 1 v, none, none)),
   (1, (.rd () 0 1, some 1, none)), (0, (.wr () 1 1, none, some 1)),
   (1, (.wr () 0 2, none, some 2))]

#guard rfList entLab entSrc entKey (run 0) 2 == [(⟨1, 1⟩, ⟨0, 0⟩)]
#guard coList entLab entKey (run 0) 2 == [(⟨0, 0⟩, ⟨1, 2⟩)]
#guard initB (poolGraph entLab entSrc entKey (run 0) 2 : Graph Unit Nat Nat Empty)
#guard !initB (poolGraph entLab entSrc entKey (run 1) 2 : Graph Unit Nat Nat Empty)

theorem run_graph (v : Nat) :
    (poolGraph entLab entSrc entKey (run v) 2 : Graph Unit Nat Nat Empty) =
      mkG (poolLabels entLab (run v) 2).thr (rfList entLab entSrc entKey (run v) 2)
        (coList entLab entKey (run v) 2) :=
  poolGraph_eq_mkG entLab entSrc entKey (by simp [run])

example : (poolGraph entLab entSrc entKey (run 0) 2 : Graph Unit Nat Nat Empty).InitVal
    fun _ => 0 :=
  initVal_of_initB (by decide +kernel)

/-- SC over memories that start at `0` accepts the run's graph, decided through its lists. -/
example : (poolGraph entLab entSrc entKey (run 0) 2 : Graph Unit Nat Nat Empty).Wf ∧
    (SC.splitInit (fun _ => (0 : Nat)) : SplitModel Unit Nat Nat Empty).cons
      (poolGraph entLab entSrc entKey (run 0) 2) := by
  rw [run_graph]
  exact sc_of_checks (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.Check
