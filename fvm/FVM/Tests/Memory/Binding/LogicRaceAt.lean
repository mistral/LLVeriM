import FVM.Tests.Memory.Binding.LogicRace
import FVM.Libraries.Memory.Binding.LogicRaceAt

/-!
# Tests of `FVM.Libraries.Memory.Binding.LogicRaceAt`: the join permissions as a component

The fork and join of `FVM.Tests.Memory.Binding.LogicRace` (`ForkJoin`: main spawns a child that
writes a cell, joins it, and writes the cell), proved at the join permissions, has race-free graphs
through the generic theorem at a component that holds resources: the join permissions are a
component with no holder (`joinHoldSplit`), the guard discipline carries over
(`PSpec.Guarded.toK`), and `PSpec.race_free_graph_modes_of_K` gives the same conclusion as the
test's own `ForkJoin.race_free_graph`, through `PSpec.race_free_graph_modesK` and the run-level
order with barriers and rendezvous (`RunHBS`).
-/

namespace FVM.Tests.Memory.Binding.LogicRaceAt

open FVM FVM.Memory FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
open FVM.Tests.Core.Memory.Toy
open FVM.Tests.Memory.Binding.LogicRace
open FVM.Tests.Memory.Binding.LogicRace.ForkJoin
open FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin (K k₀)

/-- **The fork and join's graphs are race-free through the generic theorem**, for every run from
the start, under RC11's happens-before and SC's. -/
theorem forkJoin_race_free_graphK (po : POrc) {Lf : List (Ev Nat Acc)} {kf : Cfg TM TM Nat K Nat}
    (hr : Reach prog' po k₀ Lf kf) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n) :
    ¬ (graphOf n Lf).Racy ((RC11.hb RC11.rs11).den (graphOf n Lf)) ∧
      ¬ (graphOf n Lf).Racy ((SC.cat : Cat Pl (Nat × Nat) Nat Unit).hb.den (graphOf n Lf)) := by
  refine spec'.race_free_graph_modes_of_K guarded (.of_noApart spec' fun _ _ => rfl)
    (start_inv' po) (noReuse po) hr (fun _ => none) hn rfl ?_ rs11_chain
  intro q x l vr vw m w hq _ _ _
  have := no_update po hr x _ (mem_of_getElem? hq)
  simp [Access.isUpdate] at this

end FVM.Tests.Memory.Binding.LogicRaceAt
