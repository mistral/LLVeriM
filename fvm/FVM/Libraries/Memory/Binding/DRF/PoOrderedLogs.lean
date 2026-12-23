import FVM.Libraries.Memory.Binding.DRF.PoOrdered
import FVM.Libraries.Memory.Binding.Chain

/-!
# DRF-SC over a binding's logs, by program order

The `hdrf` link of the chain (`FVM.Memory.Binding.Binding.safe_of_chain`) for a program whose
conflicting accesses are ordered by program order, race freedom being `Graph.PoOrdered`
(`FVM.Libraries.Memory.Binding.DRF.PoOrdered`; docs: bindings, "Race freedom by program order").
Provisional: this module has no language user yet, so a release may change or remove it without an
alias (docs: building a language on FVM, "Keeping in step with FVM").

`Binding.drfSc_of_shape`: when every log consistent as a whole has a graph that some model `c`
accepts (for its values and sourceless reads), with acyclic `po ∪ cau`, on which communication runs
along program order once the graph is race-free by program order, and that graph has the shape of an
SC graph of the logs' label functions (the program's event set is fixed by its inputs), then race
freedom of those SC graphs makes every such log race-free, with communication along program order,
so one source per read (`Graph.CommPo.rf_latest`), and SC.
-/

namespace FVM.Memory.Binding

open FVM.Concurrency

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} [DecidableEq X] {b : Binding Q Err E Md X V O}

/-- **DRF-SC over a binding's logs by program order** (the `hdrf` link of `Binding.safe_of_chain`,
with `Graph.PoOrdered` for race freedom): when every log of `Logs` consistent as a whole has a graph
that some model `c` accepts, with acyclic `po ∪ cau`, on which communication runs along program
order once it is race-free by program order (`hgr`), and that has the shape of a well-formed SC
graph whose labels are a log's of `Logs` (`hshape`), race freedom of the SC graphs of the logs'
label functions makes each such log race-free by program order, with communication along it, and SC.
Provisional. -/
theorem drfSc_of_shape {Logs : List (Ev E (Access X V b.AMd)) → Prop} {src : Sourceless}
    {c : Cat Md X V O}
    (hgr : ∀ L, Logs L → b.WCons L → c.cons src (b.graph L) ∧
      Acyclic (Rel.union (b.graph L).po (b.graph L).cau) ∧
      ((b.graph L).PoOrdered → (b.graph L).CommPo))
    (hshape : ∀ L, Logs L → b.WCons L → ∃ H : Graph Md X V O, b.LogLabs Logs H.lab ∧
      H.Wf ∧ (SC.cat : Cat Md X V O).cons src H ∧ H.SameShape (b.graph L)) :
    b.DrfSc Logs src Graph.PoOrdered fun L => (b.graph L).PoOrdered ∧ (b.graph L).CommPo ∧
      (SC.cat : Cat Md X V O).cons src (b.graph L) := by
  intro hsc L hL hw
  obtain ⟨hc, hpc, hcomm⟩ := hgr L hL hw
  obtain ⟨H, hlab, hHW, hHsc, hsh⟩ := hshape L hL hw
  have hpo : (b.graph L).PoOrdered := Graph.PoOrdered.of_shape hsh (hsc H hlab hHW hHsc)
  exact ⟨hpo, hcomm hpo, (hcomm hpo).sc_of_cons hc hpc⟩

end Binding

end FVM.Memory.Binding
