import FVM.Libraries.Memory.WeakModels.Extension.RC11.Extend
import FVM.Libraries.Memory.WeakModels.Extension.RC11.OneThread

/-!
# Binding a language to RC11

What binding a language to RC11 needs from the model, over either release sequence (docs: weak
memory models, "What a binding needs of the models"):

* **Extensibility** (`FVM.Libraries.Memory.WeakModels.Extension.RC11.Extend`): RC11 with initial
  values (`RC11.splitInit`) keeps a well-formed consistent graph consistent when a thread no event
  joins gets a read from a coherence-maximal write (or of the initial value) or a write
  coherence-last at its location (`RC11.snoc_pre`). The new event is a sink of the base relations
  and of program order (`newSink_snoc`, `poSink_snoc`, `Model.Extension.Extend`), hence of every
  relation of RC11 (`Model.Sink`); the decoder of a language bound to RC11 answers with such
  choices.
* **One thread** (`FVM.Libraries.Memory.WeakModels.Extension.RC11.OneThread`): on one thread, a
  consistent graph's reads see the latest write (`RC11.seesLatest_of_graph`), by RC11's coherence
  axiom alone (`RC11.noPoCom`, then `seesLatest_of_noPoCom` of `Model.Extension.OneThread`).

RC11 is truncation-exact (`RC11.truncExact_init`), so judging a run in order loses no
RC11-consistent graph.
-/
