import FVM.Libraries.Memory.Binding.DRF.PoOrderedLogs
import FVM.Tests.Memory.Binding.ToyLang

/-!
# Tests of DRF-SC over a binding's logs by program order (`DRF.PoOrderedLogs`)

`Binding.drfSc_of_shape` applies to the toy language bound to coherence-only in its SC-per-location
formulation (`locToy`): a log consistent as a whole has a well-formed graph that the model accepts,
so the model's obligation, communication along program order once the graph is race-free by program
order, is discharged by `Graph.CommPo.of_locCat`; what remains is acyclic `po ∪ cau` and the shape
of the logs' graphs.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.DRF.PoOrderedLogs

open FVM.Concurrency Graph
open FVM.Tests.Memory.Binding.ToyLang

/-- the toy bound to coherence-only in its SC-per-location formulation, every read with a source -/
abbrev locToy : Binding (Req Nat) Empty Empty Nat Nat Nat Empty :=
  binding (.ofCat .forbidden Coh.locCat fun _ => True) RaceRule.none

example {Logs : TLog Nat Empty → Prop}
    (hpc : ∀ L, Logs L → locToy.WCons L →
      Acyclic (Rel.union (locToy.graph L).po (locToy.graph L).cau))
    (hshape : ∀ L, Logs L → locToy.WCons L → ∃ H : Graph Nat Nat Nat Empty,
      locToy.LogLabs Logs H.lab ∧ H.Wf ∧ (SC.cat : Cat Nat Nat Nat Empty).cons .forbidden H ∧
        H.SameShape (locToy.graph L)) :
    locToy.DrfSc Logs .forbidden Graph.PoOrdered fun L => (locToy.graph L).PoOrdered ∧
      (locToy.graph L).CommPo ∧ (SC.cat : Cat Nat Nat Nat Empty).cons .forbidden (locToy.graph L) :=
  Binding.drfSc_of_shape (c := Coh.locCat)
    (fun L hL hw => ⟨hw.2.1, hpc L hL hw, CommPo.of_locCat hw.1 hw.2.1⟩) hshape

end FVM.Tests.Memory.Binding.DRF.PoOrderedLogs
