import FVM.Libraries.Concurrency.Model.Extension.Extend
import FVM.Libraries.Memory.WeakModels.Sink

/-!
# RC11 with initial values is extensible

`RC11.splitInit init rs` is RC11 over the release sequence `rs`, sourceless reads allowed and
returning the initial value `init` of their location (`SplitModel.withInit`, `Model.Init`).

The extension a decoder makes (`Graph.snoc`, `ExtOk`, `Model.Extension.Extend`): a read from a
coherence-maximal write (or of the initial value, when its location has no write), or a write
coherence-last at its location, appended to a thread no event joins. The new event is a sink of
the base relations (`newSink_snoc`) and of program order (`poSink_snoc`), so it is a sink of every
relation of RC11 (`Model.Sink`, `RC11.axs_leaves`), whatever the release sequence, as long as
the sequence only loops at it (`RC11.RsLoops`; `rs11` and `rs20` do). The axioms then
survive (`Cat.cons_of_sink`), values follow reads-from and sourceless reads return the initial
value as for SC (`valOk_snoc`, `initVal_snoc`), and the extended graph is RC11-consistent
(`RC11.snoc_pre`). With `exists_readSrc` (every location has such a source) this is the
extensibility a decoder of RC11 needs: every request of a consistent partial run has a consistent
answer. The proof is SC's (`SC.snoc_pre_of_sink`, `Model.Extension.Extend`) with RC11's axioms in
place of SC's.
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency

open Graph RE

variable {Md X V O : Type}

/-! ## RC11 -/

namespace RC11

section
variable [ModeClass Md] [DecidableEq X]

/-- **A release sequence that only loops at a sink of program order**: `rs11` and `rs20`
(`rs11_loops`, `rs20_loops`). -/
def RsLoops (rs : RE Md X V O) : Prop :=
  ∀ (G' : Graph Md X V O) (e : Eid), PoSink G' e → rs.Leaves G' e .loop

theorem rs11_loops : RsLoops (rs11 : RE Md X V O) := fun _ _ h => rs11_leaves h

omit [DecidableEq X] in
theorem rs20_loops : RsLoops (rs20 : RE Md X V O) := fun _ _ _ => rs20_leaves

/-- **RC11 over the release sequence `rs`, on memories that start at `init`**: sourceless reads
allowed, returning the initial value. -/
abbrev splitInit (init : X → V) (rs : RE Md X V O) : SplitModel Md X V O :=
  (split .anyValue rs).withInit init

theorem truncExact_init (init : X → V) (rs : RE Md X V O) : (splitInit init rs).TruncExact :=
  (truncExact .anyValue rs).withInit init

/-- An RC11-consistent graph with every read sourced is consistent under initial values. -/
theorem pre_of_forbidden {init : X → V} {rs : RE Md X V O} {G : Graph Md X V O}
    (h : (cat rs).cons .forbidden G) : (splitInit init rs).pre G :=
  Cat.preInit_of_forbidden h

/-- **RC11 with initial values is extensible**: appending to a thread no event joins a read from a
coherence-maximal write (or of the initial value), or a write coherence-last at its location,
keeps a well-formed consistent graph well formed and consistent, for a release sequence that only
loops at a sink. -/
theorem snoc_pre {init : X → V} {rs : RE Md X V O} (hrs : RsLoops rs) {G : Graph Md X V O}
    {t : Nat} {l : Lab Md X V O} {x : X} {src : Option Eid} (hw : G.Wf)
    (hc : (splitInit init rs).pre G) (hlive : ∀ a, G.lab a ≠ some (.join t))
    (h : ExtOk init G l x src) :
    (G.snoc t l src).Wf ∧ (splitInit init rs).pre (G.snoc t l src) := by
  have hp := poSink_snoc hlive h
  exact ⟨wf_snoc hw h, Cat.cons_of_sink (newSink_snoc hw h) (axs_leaves hp (hrs _ _ hp))
    (valOk_snoc hw hc.1.1 h) trivial hc.1, initVal_snoc hc.2 h⟩

end

end RC11

end FVM.Memory.WeakModels
