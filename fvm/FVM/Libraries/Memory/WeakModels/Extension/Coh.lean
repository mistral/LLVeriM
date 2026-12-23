import FVM.Libraries.Memory.WeakModels.Extension.RC11.Extend
import FVM.Libraries.Memory.WeakModels.Extension.RC11.OneThread
import FVM.Libraries.Memory.WeakModels.Coh
import FVM.Libraries.Memory.WeakModels.Infinite

/-!
# Binding a language to coherence-only

`Coh.splitInit init rs` is the coherence-only model (`Coh.cat rs`: RC11 without no-thin-air, its
happens-before formulation, `FVM.Libraries.Memory.WeakModels.Coh`) over the release sequence `rs`,
sourceless reads allowed and returning the initial value `init` of their location
(`SplitModel.withInit`). It admits load buffering, so it is not truncation-exact
(`FVM.Tests.Memory.WeakModels.Coh`), and a language bound to it is judged on whole runs. What
binding a language to it needs (docs: weak memory models, "What a binding needs of the models"):

* **Extensibility** (`Coh.snoc_pre`): RC11's (`RC11.snoc_pre`) with coherence-only's axioms, which
  are RC11's without no-thin-air and so sinks where RC11's are (`Coh.axs_leaves`). The decoder
  offers the in-order continuations; load buffering is reached through the program's choices.
* **One thread** (`Coh.seesLatest_of_graph`, `Coh.seesLatestR_of_graph`): on one thread, a
  consistent graph's reads see the latest write, by the coherence axiom alone, as for RC11
  (`RC11.noPoCom`); its updates too, as no event reads from itself (`Coh.rf_irrefl`).
* **The infinite form** (`Coh.cons_restrict`, `Coh.readsEvents`): the model's consistency survives
  closed prefixes and reads only events, the hypotheses under which the whole-run judgement of an
  infinite run is the judgement of the whole log on a log's stream.
* **Accesses of several events**: update atomicity among joint sources (`Coh.catJ`,
  `FVM.Libraries.Memory.WeakModels.Extension.JointUpd`: extensible, one thread, infinite form), no
  tearing (`ExtList.snocs_pre_noTear_coh`, `ExtList.snocs_pre_noTearJ_coh`,
  `FVM.Libraries.Memory.WeakModels.Extension.Group`; its infinite form,
  `SplitModel.readsEvents_withNoTearJ`, `SplitModel.cons_restrict_withNoTearJ`). Together, its
  fitness for a language judged on whole runs (`Coh.fitW`, `Coh.fitWJ`,
  `FVM.Libraries.Memory.WeakModels.Extension.Fit`).
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency

open Graph RE

variable {Md X V O : Type}

namespace Coh

variable [ModeClass Md] [DecidableEq X] {G : Graph Md X V O}

/-- **Coherence-only over the release sequence `rs`, on memories that start at `init`**:
sourceless reads allowed, returning the initial value. -/
abbrev splitInit (init : X → V) (rs : RE Md X V O) : SplitModel Md X V O :=
  (SplitModel.ofCat .anyValue (cat rs) trueFin).withInit init

/-- **Coherence-only with initial values is extensible**: appending to a thread no event joins a
read from a coherence-maximal write (or of the initial value), or a write coherence-last at its
location, keeps a well-formed consistent graph well formed and consistent, for a release sequence
that only loops at a sink (`RC11.snoc_pre`'s proof, with coherence-only's axioms). -/
theorem snoc_pre {init : X → V} {rs : RE Md X V O} (hrs : RC11.RsLoops rs)
    {t : Nat} {l : Lab Md X V O} {x : X} {src : Option Eid} (hw : G.Wf)
    (hc : (splitInit init rs).pre G) (hlive : ∀ a, G.lab a ≠ some (.join t))
    (h : ExtOk init G l x src) :
    (G.snoc t l src).Wf ∧ (splitInit init rs).pre (G.snoc t l src) := by
  have hp := poSink_snoc hlive h
  exact ⟨wf_snoc hw h, Cat.cons_of_sink (newSink_snoc hw h) (Coh.axs_leaves hp (hrs _ _ hp))
    (valOk_snoc hw hc.1.1 h) trivial hc.1, initVal_snoc hc.2 h⟩

/-- **A one-thread coherence-only consistent graph makes every read see the latest earlier
write**: the coherence axiom forbids `po ; com` two-cycles (`RC11.noPoCom`). -/
theorem seesLatest_of_graph {init : X → V} {rs : RE Md X V O} {ls : List (Lab Md X V O)}
    (hlab : ∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none) (hW : G.Wf)
    (hc : (splitInit init rs).pre G) : SeesLatest init ls :=
  seesLatest_of_noPoCom hlab hW hc.1.1 hc.2 (RC11.noPoCom (irrefl_hb_eco hc.1))

/-- **A one-thread coherence-only consistent graph makes every reading event, a read or an update,
see the latest earlier write** (`seesLatestR_of_noPoCom`): no `po ; com` two-cycle, and no event
reads from itself (`Coh.rf_irrefl`). -/
theorem seesLatestR_of_graph {init : X → V} {rs : RE Md X V O} {ls : List (Lab Md X V O)}
    (hlab : ∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none) (hW : G.Wf)
    (hc : (splitInit init rs).pre G) :
    ∀ i (hil : i < ls.length) x a, ls[i].loc? = some x → ls[i].rval? = some a →
      a = regs init (ls.take i) x :=
  seesLatestR_of_noPoCom hlab hW hc.1.1 hc.2 (RC11.noPoCom (irrefl_hb_eco hc.1))
    (rf_irrefl hW hc.1)

/-- Coherence-only with initial values keeps its consistency on closed prefixes. -/
theorem cons_restrict {init : X → V} {rs : RE Md X V O} (G : Graph Md X V O) (k : Nat → Nat)
    (hW : G.Wf) (hk : G.PorfClosed k) (h : (splitInit init rs).cons G) :
    (splitInit init rs).cons (G.restrict k) :=
  Cat.cons_restrict_init G k hW hk h

/-- Coherence-only with initial values reads only events. -/
theorem readsEvents (init : X → V) (rs : RE Md X V O) : ReadsEvents (splitInit init rs).cons :=
  Cat.readsEvents_init init .anyValue (cat rs)

end Coh

end FVM.Memory.WeakModels
