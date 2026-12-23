import FVM.Tests.Concurrency.Graph.Litmus
import FVM.Libraries.Concurrency.Graph.Lin

/-!
# Tests of `FVM.Libraries.Concurrency.Graph.Lin`

A built graph has an interleaving that respects `po ∪ rf` (`exists_lin`), and an order respecting a
relation makes it acyclic (`IsLin.acyclic`).
-/

namespace FVM.Tests.Concurrency.Graph.Lin

open FVM.Concurrency Graph FVM.Tests.Concurrency.Graph

/-- Message passing's SC outcome is an interleaving of its threads that respects `po ∪ rf`. -/
example : ∃ l, mpOk.IsLin mpOk.porf l :=
  exists_lin _ _ (GraphModel.PorfAcyclic.porf (m := sc) _ mpOk_wf mpOk_sc)
    fun _ _ h => mem_of_porf mpOk_wf h

/-- Thread `0`, then thread `1`, then thread `2`: every event once. -/
def order : List Eid := [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 0⟩, ⟨2, 1⟩]

#guard order.length == mpOk.events.length && order.all (mpOk.events.contains ·)

/-- A linearization of a relation makes it acyclic. -/
example (l : List Eid) (h : mpOk.IsLin mpOk.porf l) : Acyclic mpOk.porf := h.acyclic

end FVM.Tests.Concurrency.Graph.Lin
