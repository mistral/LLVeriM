import FVM.Libraries.Concurrency.PoolGraph.Exact
import FVM.Tests.Concurrency.Graph.Construct

/-!
# Tests of `FVM.Libraries.Concurrency.PoolGraph.Exact`

The correspondence for sequential consistency (`FVM.Tests.Concurrency.Graph.sc`, prefix-closed
and porf-acyclic) on the spawn-and-join litmus graph of `FVM.Tests.Concurrency.Graph.Construct`:
thread `1` spawns `2`, writes `x := 1`, spawns `3`; thread `2` joins `3` and reads `x = 1` from
thread `1`'s write; thread `3` runs a fence; coherence orders the initial write before `x := 1`.
So it has spawns, a join, reads-from and coherence. The consistent graph has a step-by-step
accepted run that respects `porf` (`corresponds`); the stale-read graph, not consistent, has none.

For the pool's own runs (`Reach.poolRunGraph_take_iff`), a statement check: along every run of a
pool from its start, under SC, every prefix of the log passes the step check exactly when the
run's graph is well formed and consistent and the run's order respects `porf`.
-/

namespace FVM.Tests.Concurrency.PoolGraph.Exact

open FVM.Concurrency Graph FVM.Tests.Concurrency.Graph
  FVM.Tests.Concurrency.Graph.Construct

theorem fresh_wf : (freshJ [.fence ()]).Wf :=
  (check_sound (by decide : check (thrJ [.fence ()] 1) [(⟨2, 1⟩, ⟨1, 1⟩)] coJ)).1

theorem fresh_sc : sc.cons (freshJ [.fence ()]) :=
  sc_of_checks (base := [0, 3, 7, 6]) (by decide) (by decide)

/-- **The consistent graph is the graph of a run the checking memory accepts step by step.** -/
example : ∃ r : LabRun Unit Nat Nat Empty,
    r.Stepwise (fun G => G.Wf ∧ sc.cons G) 4 (freshJ [.fence ()]).rf (freshJ [.fence ()]).co ∧
      r.graph 4 (freshJ [.fence ()]).rf (freshJ [.fence ()]).co = freshJ [.fence ()] ∧
      r.Respects (freshJ [.fence ()]) :=
  (corresponds sc 4 (freshJ [.fence ()]) rfl fresh_wf).mp fresh_sc

theorem stale_wf : (staleJ [.fence ()]).Wf :=
  (check_sound (by decide : check (thrJ [.fence ()] 0) [(⟨2, 1⟩, ⟨0, 0⟩)] coJ)).1

/-- **The stale read is the graph of no run the checking memory accepts.** -/
example : ¬ ∃ r : LabRun Unit Nat Nat Empty,
    r.Stepwise (fun G => G.Wf ∧ sc.cons G) 4 (staleJ [.fence ()]).rf (staleJ [.fence ()]).co ∧
      r.graph 4 (staleJ [.fence ()]).rf (staleJ [.fence ()]).co = staleJ [.fence ()] ∧
      r.Respects (staleJ [.fence ()]) :=
  fun h => staleJ_fence_not_sc ((corresponds sc 4 (staleJ [.fence ()]) rfl stale_wf).mpr h)

/-- **Along every run of a pool from its start, the step check passes at every prefix exactly when
the run's graph is well formed and consistent and the run's order respects it**: the start agrees
with the empty log (`Cfg.init_shapeInv`), and its pool objects are sound (`Cfg.init_objsOk`). -/
example {σ μ ε E C R : Type} {p : Prog σ μ ε E C R (Access Nat Nat Unit)} {po : POrc} {m : μ}
    {s₀ : σ} {c₀ : C} {L : List (Ev E (Access Nat Nat Unit))} {k : Cfg σ μ E C R}
    (h : Reach p po (Cfg.init m s₀ c₀) L k) (rsrc wkey : Unit → Option Nat) :
    (∀ j, (poolRunGraph (fun _ => (none : Option Empty)) rsrc wkey (L.take j) k.width).Wf ∧
        sc.cons (poolRunGraph (fun _ => (none : Option Empty)) rsrc wkey (L.take j) k.width)) ↔
      ((poolRunGraph (fun _ => (none : Option Empty)) rsrc wkey L k.width).Wf ∧
          sc.cons (poolRunGraph (fun _ => (none : Option Empty)) rsrc wkey L k.width)) ∧
        (labelRun (PoolEv.lab (fun _ => (none : Option Empty))) (numLog L)).Respects
          (poolRunGraph (fun _ => (none : Option Empty)) rsrc wkey L k.width) :=
  h.poolRunGraph_take_iff sc (Cfg.init_shapeInv m s₀ c₀) (Cfg.init_objsOk m s₀ c₀)
    (fun _ => (none : Option Empty)) rsrc wkey

end FVM.Tests.Concurrency.PoolGraph.Exact
