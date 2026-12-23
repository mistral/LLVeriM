import FVM.Libraries.Concurrency.PoolGraph.Take

/-!
# Tests of `FVM.Libraries.Concurrency.PoolGraph.Take`

Runs whose entries carry their label (or none), the key of the write they read from and their own
key. `labCount` counts each thread's labelled entries, the bounds of a prefix's graph.
* **Message passing, logged in order** (`mp`): the prefix of four entries keeps both writes and the
  read of `flag`, and the source of that read; the graph of the prefix is the restriction of the
  log's graph (`poolGraph_take`), with both hypotheses discharged.
* **A read logged before the write it reads from** (`early`): the prefix of one entry keeps the
  read but not its source, so it is not closed under reads-from, and the two graphs differ: the
  prefix's graph gives the read the missing source, the restriction gives it its source.
* **Checking each prefix is acceptance step by step** (`stepwise_iff_take`), with well-formedness
  as the check: every prefix of `mp` has a well-formed graph, so its labelled run is accepted step
  by step; `early`'s graph is well formed, but its prefix of one entry is not, so its labelled run
  is not.
-/

namespace FVM.Tests.Concurrency.PoolGraph.Take

open FVM.Concurrency Graph

abbrev Lbl := Lab Unit Nat Nat Nat

/-- An entry: its label, if any, the key of its source, its key. -/
abbrev P := Option Lbl × Option Nat × Option Nat

def lab (p : P) : Option Lbl := p.1
def src (p : P) : Option Nat := p.2.1
def key (p : P) : Option Nat := p.2.2

/-- A reads-from check over the graph's events, to which `RfClosed` reduces on a well-formed
graph. -/
theorem rfClosed_of_events {G : Graph Unit Nat Nat Nat} (hW : G.Wf) {c : Nat → Nat}
    (h : ∀ r ∈ G.events, ∀ w ∈ G.events, G.rf r = some w → r.idx < c r.tid → w.idx < c w.tid) :
    G.RfClosed c := fun r w hrw hr =>
  h r ((mem_events r).mpr (mem_of_rf hW hrw).1) w ((mem_events w).mpr (mem_of_rf hW hrw).2) hrw
    hr

/-! ## Message passing, logged in order

Locations `data` (`0`) and `flag` (`1`). Thread `0` writes `data` with key `0`, has an unlabelled
event, then writes `flag` with key `1`; thread `1` reads `flag` naming key `1`, then `data` naming
key `0`. -/

def mp : List (Nat × P) :=
  [(0, (some (.wr () 0 1), none, some 0)), (0, (none, none, none)),
   (0, (some (.wr () 1 1), none, some 1)),
   (1, (some (.rd () 1 1), some 1, none)), (1, (some (.rd () 0 1), some 0, none))]

-- The unlabelled event takes no index: thread `0` has two labelled events, the first two
-- entries one.
#guard labCount lab mp 0 == 2
#guard labCount lab (mp.take 2) 0 == 1
#guard labCount lab (mp.take 4) 0 == 2 && labCount lab (mp.take 4) 1 == 1

theorem mp_wf : (poolGraph lab src key mp 2).Wf :=
  poolGraph_wf lab Nat.lt_irrefl (fun _ _ _ => Nat.lt_trans) (fun _ _ h => Nat.lt_or_gt_of_ne h)
    (by decide) (by decide) (by decide) (by decide)

/-- **The graph of the first four entries is the restriction of the log's graph**: the log's
graph is well formed and the prefix keeps the source of its read. -/
theorem mp_take : poolGraph lab src key (mp.take 4) 2 =
    (poolGraph lab src key mp 2).restrict (labCount lab (mp.take 4)) :=
  poolGraph_take lab 4 mp_wf (rfClosed_of_events mp_wf (by decide))

/-- The restriction's read of `flag` reads from the write of `flag`, as in the prefix's graph. -/
example : ((poolGraph lab src key mp 2).restrict (labCount lab (mp.take 4))).rf ⟨1, 0⟩ =
    some ⟨0, 1⟩ := by
  rw [← mp_take]; decide

/-! ## A read logged before the write it reads from -/

def early : List (Nat × P) :=
  [(1, (some (.rd () 0 1), some 0, none)), (0, (some (.wr () 0 1), none, some 0))]

/-- The prefix of one entry keeps the read, not its source. -/
example : ¬ (poolGraph lab src key early 2).RfClosed (labCount lab (early.take 1)) := fun h =>
  absurd (h ⟨1, 0⟩ ⟨0, 0⟩ (by decide) (by decide)) (by decide)

/-- The prefix's graph gives the read the missing source; the restriction keeps its source. -/
example : (poolGraph lab src key (early.take 1) 2).rf ⟨1, 0⟩ = some (missingSrc 2) := by decide
example : ((poolGraph lab src key early 2).restrict (labCount lab (early.take 1))).rf ⟨1, 0⟩ =
    some ⟨0, 0⟩ := by decide

/-! ## Checking each prefix -/

/-- **`mp`'s labelled run is accepted step by step**: every prefix of the log has a well-formed
graph. -/
example : (labelRun lab mp).Stepwise Graph.Wf 2 (poolGraph lab src key mp 2).rf
    (poolGraph lab src key mp 2).co := by
  refine (stepwise_iff_take lab (fun _ h => h) (by decide) mp_wf).mpr fun m => ?_
  match m with
  | 0 | 1 | 2 | 3 | 4 =>
    exact poolGraph_wf lab Nat.lt_irrefl (fun _ _ _ => Nat.lt_trans)
      (fun _ _ h => Nat.lt_or_gt_of_ne h) (by decide) (by decide) (by decide) (by decide)
  | m + 5 => rw [List.take_of_length_le (by simp [mp])]; exact mp_wf

theorem early_wf : (poolGraph lab src key early 2).Wf :=
  poolGraph_wf lab Nat.lt_irrefl (fun _ _ _ => Nat.lt_trans) (fun _ _ h => Nat.lt_or_gt_of_ne h)
    (by decide) (by decide) (by decide) (by decide)

/-- **`early`'s labelled run is not accepted step by step**: its prefix of one entry names a
source it does not hold. -/
example : ¬ (labelRun lab early).Stepwise Graph.Wf 2 (poolGraph lab src key early 2).rf
    (poolGraph lab src key early 2).co := fun h =>
  not_wf_of_srcOf_missing lab (r := ⟨1, 0⟩) (by decide)
    ((stepwise_iff_take lab (fun _ h => h) (by decide) early_wf).mp h 1)

end FVM.Tests.Concurrency.PoolGraph.Take
