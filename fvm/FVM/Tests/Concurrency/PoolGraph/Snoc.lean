import FVM.Libraries.Concurrency.PoolGraph.Snoc

/-!
# Tests of `FVM.Libraries.Concurrency.PoolGraph.Snoc`

Runs whose entries carry their label, the key of the write they read from and their own key. A
log's threads are one more than its largest tag. Appending a write with a key to the empty run
appends it to the empty graph; appending to it a read naming that key reads from it; a read naming
a key no write has gives the missing source.
-/

namespace FVM.Tests.Concurrency.PoolGraph.Snoc

open FVM.Concurrency Graph

/-- An entry: a label, the key of its source, its key. -/
abbrev P := Lab Unit Nat Nat Empty × Option Nat × Option Nat

def lab (p : P) : Option (Lab Unit Nat Nat Empty) := some p.1
def src (p : P) : Option Nat := p.2.1
def key (p : P) : Option Nat := p.2.2

def w1 : P := (.wr () 0 1, none, some 1)
def r1 : P := (.rd () 0 1, some 1, none)

example : numThr [(0, w1), (3, r1)] = 4 := rfl
example : numThr ([] : List (Nat × P)) = 0 := rfl

/-- **A keyed write appended to the empty run is the empty graph's write.** -/
theorem snoc_w1 : poolGraph lab src key ([] ++ [(2, w1)]) (numThr ([] ++ [(2, w1)])) =
    (poolGraph lab src key ([] : List (Nat × P)) (numThr ([] : List (Nat × P)))).snoc 2 (.wr () 0 1)
      none :=
  poolGraph_snoc lab src key (fun k => Nat.lt_irrefl k) (fun _ _ _ => Nat.lt_trans) rfl
    (poolGraph_nil_wf _ _ _ _) none (fun _ => rfl) (fun _ h => by cases h)
    (fun _ => .inr fun w hw => absurd (mem_of_has hw) (poolGraph_nil_mem _ _ _ _ w))

/-- The new write is event `⟨2, 0⟩`, thread `1` created empty. -/
example : (poolGraph lab src key [(2, w1)] (numThr [(2, w1)])).thr = [[], [], [.wr () 0 1]] := by
  decide

/-- **A read naming the write's key reads from it**; one naming a key no write has gets the
missing source, so the graph is not well formed. -/
example : (poolGraph lab src key [(2, w1), (0, r1)] 3).rf ⟨0, 0⟩ = some ⟨2, 0⟩ := by decide
example : (poolGraph lab src key [(0, r1)] 1).rf ⟨0, 0⟩ = some (missingSrc 1) := by decide

end FVM.Tests.Concurrency.PoolGraph.Snoc
