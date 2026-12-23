import FVM.Libraries.Concurrency.Model.Extension.JointUpd
import FVM.Libraries.Concurrency.Model.Infinite

/-!
# A model fit for a language judged on whole runs

What a language bound to a model and judged on whole runs asks of the model, on memories that
start at `init` (`SplitModel.FitW`; docs: graphs and models, "How the parts fit"):
* the whole-run part adds nothing to `pre` (`fin_of_pre`), and `pre` accepts the graph with no
  event (`pre_empty`);
* **extensibility by a sink** (`snoc_pre`): a read from a coherence-maximal write (or of the
  initial value), or a write coherence-last at its location, appended to a thread no event joins,
  keeps a well-formed `pre`-consistent graph so;
* **one thread** (`seesLatest`): on one thread, a `pre`-consistent graph's reads see the latest
  earlier write.
Truncation-exactness is not asked: a model fit for a language judged in order is one that is also
truncation-exact (`SplitModel.Fit`). A model that admits load buffering through `po ∪ rf` is not
truncation-exact, so it is fit on whole runs at most.

**Fit for the labels a language admits** (`SplitModel.FitWOn ok init`): a language whose memories
fail every access a test `ok` on its mode and location rejects asks the four clauses of graphs and
labels that pass the test only (`Lab.AdmBy`, `Graph.AdmBy`), with updates in the one-thread clause
(`SeesLatestR`, for reads and updates). A model that leaves some one-thread runs nondeterministic
(a read through a second path to memory that may see an older write of its own thread) meets it
when the test rejects those accesses. A model fit on whole runs whose one-thread updates see the
latest write is fit for every test (`SplitModel.FitW.fitWOn`).

SC with initial values is fit in order (`SC.fit`), and so is it with update atomicity among joint
sources, for a reading bounded at a sink (`SC.fitJ`, the per-event one by default).

A language judged on whole runs also asks, for its infinite runs, that the model's consistency read
only events and survive closed prefixes. No tearing keeps both
(`SplitModel.readsEvents_withNoTear`, `SplitModel.readsEvents_withNoTearJ`,
`SplitModel.readsEvents_withNoTearC`; `SplitModel.cons_restrict_withNoTear`,
`SplitModel.cons_restrict_withNoTearJ`, `SplitModel.cons_restrict_withNoTearC`, `Model.NoTear`).
-/

namespace FVM.Concurrency

open Graph RE

variable {Md X V O : Type}

/-- **A split model fit for a language judged on whole runs**, on memories that start at `init`. -/
structure SplitModel.FitW [DecidableEq X] (init : X → V) (sm : SplitModel Md X V O) : Prop where
  /-- the whole-run part adds nothing to `pre`: a graph `pre` accepts is consistent -/
  fin_of_pre : ∀ G : Graph Md X V O, sm.pre G → sm.fin G
  /-- `pre` accepts the well-formed graph with no event -/
  pre_empty : ∀ G : Graph Md X V O, G.Wf → (∀ e, ¬ G.mem e) → sm.pre G
  /-- **extensibility**: a read from a coherence-maximal write (or of the initial value), or a
  write coherence-last at its location, by a thread not joined, keeps a well-formed
  `pre`-consistent graph so -/
  snoc_pre : ∀ {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O} {x : X} {src : Option Eid},
    G.Wf → sm.pre G → (∀ a, G.lab a ≠ some (.join t)) → ExtOk init G l x src →
      (G.snoc t l src).Wf ∧ sm.pre (G.snoc t l src)
  /-- **one thread**: a well-formed one-thread graph `pre` accepts makes every read see the
  latest earlier write -/
  seesLatest : ∀ {G : Graph Md X V O} {ls : List (Lab Md X V O)},
    (∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none) → G.Wf → sm.pre G →
      SeesLatest init ls

/-- **A split model fit for a language judged in order**: fit on whole runs and truncation-exact. -/
structure SplitModel.Fit [DecidableEq X] (init : X → V) (sm : SplitModel Md X V O) : Prop
    extends SplitModel.FitW init sm where
  /-- the model is truncation-exact -/
  trunc_exact : sm.TruncExact

/-- **A cat model with initial values accepts the well-formed graph with no event.** -/
theorem SplitModel.pre_empty_init (init : X → V) (src : Sourceless) (c : Cat Md X V O)
    (G : Graph Md X V O) (hW : G.Wf) (hm : ∀ e, ¬ G.mem e) :
    ((SplitModel.ofCat src c trueFin).withInit init).pre G :=
  ⟨Cat.cons_empty src c hW hm, fun r _ _ _ _ hv => by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact absurd (mem_of_lab hl) (hm r)⟩

/-! ## Fit for the labels a language admits -/

/-- **An admissible label** under the test `ok`: a label with a mode has a mode and a location
(none for a fence) that pass it; a label with no mode (a pool event) is admissible. -/
def Lab.AdmBy (ok : Md → Option X → Bool) (l : Lab Md X V O) : Prop :=
  ∀ m, l.mode? = some m → ok m l.loc? = true

/-- **An admissible graph** under `ok`: every label is admissible. -/
def Graph.AdmBy (ok : Md → Option X → Bool) (G : Graph Md X V O) : Prop :=
  ∀ e l, G.lab e = some l → l.AdmBy ok

/-- **Every read and update sees the latest earlier write**, from the registers `init`
(`SeesLatest`, for reads only, with updates; the conclusion of `seesLatestR_of_noPoCom`). -/
def SeesLatestR [DecidableEq X] (init : X → V) (ls : List (Lab Md X V O)) : Prop :=
  ∀ i (hi : i < ls.length) x a, ls[i].loc? = some x → ls[i].rval? = some a →
    a = regs init (ls.take i) x

/-- **A split model fit on whole runs for admissible labels**, on memories that start at `init`:
`SplitModel.FitW` asked of graphs and labels that pass `ok` only, its one-thread clause for reads
and updates (`SeesLatestR`). -/
structure SplitModel.FitWOn [DecidableEq X] (ok : Md → Option X → Bool) (init : X → V)
    (sm : SplitModel Md X V O) : Prop where
  /-- the whole-run part adds nothing to `pre` on admissible graphs -/
  fin_of_pre : ∀ G : Graph Md X V O, G.AdmBy ok → sm.pre G → sm.fin G
  /-- `pre` accepts the well-formed graph with no event -/
  pre_empty : ∀ G : Graph Md X V O, G.Wf → (∀ e, ¬ G.mem e) → sm.pre G
  /-- **extensibility**, for admissible graphs and labels: a read or an update from a
  coherence-maximal write (or of the initial value), a write coherence-last at its location, or a
  label with no location, by a thread not joined, keeps a well-formed `pre`-consistent graph so -/
  snoc_pre : ∀ {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O} {x : X} {src : Option Eid},
    G.Wf → sm.pre G → G.AdmBy ok → l.AdmBy ok → (∀ a, G.lab a ≠ some (.join t)) →
      ExtOk init G l x src → (G.snoc t l src).Wf ∧ sm.pre (G.snoc t l src)
  /-- **one thread**, admissible labels: a well-formed one-thread graph `pre` accepts makes every
  read and update see the latest earlier write -/
  seesLatest : ∀ {G : Graph Md X V O} {ls : List (Lab Md X V O)}, (∀ l ∈ ls, l.AdmBy ok) →
    (∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none) → G.Wf → sm.pre G →
      SeesLatestR init ls

/-- **Extensibility by a sink for admissible labels**, the clause `SplitModel.FitWOn.snoc_pre`
alone: what extending a log asks of a model, without the one-thread clause. -/
abbrev SplitModel.SnocPreOn [DecidableEq X] (ok : Md → Option X → Bool) (init : X → V)
    (sm : SplitModel Md X V O) : Prop :=
  ∀ {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O} {x : X} {src : Option Eid},
    G.Wf → sm.pre G → G.AdmBy ok → l.AdmBy ok → (∀ a, G.lab a ≠ some (.join t)) →
      ExtOk init G l x src → (G.snoc t l src).Wf ∧ sm.pre (G.snoc t l src)

/-- **A model fit for admissible labels is extensible by a sink for them.** -/
theorem SplitModel.FitWOn.snocPreOn [DecidableEq X] {ok : Md → Option X → Bool} {init : X → V}
    {sm : SplitModel Md X V O} (h : sm.FitWOn ok init) : sm.SnocPreOn ok init :=
  h.snoc_pre

/-- **A model fit on whole runs whose one-thread graphs' updates see the latest write is fit for
every admissibility test.** -/
theorem SplitModel.FitW.fitWOn [DecidableEq X] {init : X → V} {sm : SplitModel Md X V O}
    (h : sm.FitW init) (ok : Md → Option X → Bool)
    (hu : ∀ {G : Graph Md X V O} {ls : List (Lab Md X V O)},
      (∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none) → G.Wf → sm.pre G →
        SeesLatestR init ls) : sm.FitWOn ok init where
  fin_of_pre G _ := h.fin_of_pre G
  pre_empty := h.pre_empty
  snoc_pre hW hc _ _ hJ hx := h.snoc_pre hW hc hJ hx
  seesLatest _ hlab hW hc := hu hlab hW hc

/-! ## No tearing on whole runs -/

section NoTear
variable [ModeClass Md] {γ : Type} {grp : Md → Option γ} {pos : Md → Nat}

/-- **No tearing reads only events**: a model whose consistency does keeps it with no tearing
(`Graph.NoTear.of_lab_rf`). -/
theorem SplitModel.readsEvents_withNoTear {s : SplitModel Md X V O} {untorn : Md → Bool}
    (h : ReadsEvents s.cons) : ReadsEvents (s.withNoTear grp pos untorn).cons := by
  intro G G' hl hr hc hm
  have h' := h G G' hl hr hc ⟨hm.1.1, hm.2⟩
  exact ⟨⟨h'.1, hm.1.2.of_lab_rf hl hr⟩, h'.2⟩

/-- **No tearing among joint sources reads only events** (`Graph.NoTearJ.of_lab_rf`). -/
theorem SplitModel.readsEvents_withNoTearJ {s : SplitModel Md X V O} {untorn : Md → Bool}
    (h : ReadsEvents s.cons) : ReadsEvents (s.withNoTearJ grp pos untorn).cons := by
  intro G G' hl hr hc hm
  have h' := h G G' hl hr hc ⟨hm.1.1, hm.2⟩
  exact ⟨⟨h'.1, hm.1.2.of_lab_rf hl hr⟩, h'.2⟩

/-- **No tearing in coherence reads only events** (`Graph.NoTearC.of_lab_rf_co`). -/
theorem SplitModel.readsEvents_withNoTearC {s : SplitModel Md X V O} {untorn : Md → Bool}
    (h : ReadsEvents s.cons) : ReadsEvents (s.withNoTearC grp pos untorn).cons := by
  intro G G' hl hr hc hm
  have h' := h G G' hl hr hc ⟨hm.1.1, hm.2⟩
  exact ⟨⟨h'.1, hm.1.2.of_lab_rf_co hl hr hc⟩, h'.2⟩

end NoTear

section Models
variable [DecidableEq X] {init : X → V}

/-- **SC with initial values is fit in order.** -/
theorem SC.fit : (SC.splitInit init : SplitModel Md X V O).Fit init where
  fin_of_pre _ _ := trivial
  pre_empty := SplitModel.pre_empty_init init .anyValue SC.cat
  snoc_pre := snoc_pre
  seesLatest := seesLatest_of_graph
  trunc_exact := SC.truncExact_init init

variable [ModeClass Md]

section Joint
variable {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O}

/-- **SC with update atomicity among joint sources is fit in order**, for a reading bounded at a
sink. -/
theorem SC.fitJ (hJ : J.Bounded := by exact JointRel.event_bounded) :
    (SC.splitInitJ grp pos init J : SplitModel Md X V O).Fit init where
  fin_of_pre _ _ := trivial
  pre_empty := SplitModel.pre_empty_init init .anyValue (SC.catJ grp pos J)
  snoc_pre hw hc hlive h := SC.snoc_preJ hw hc hlive h hJ
  seesLatest hlab hW hc :=
    have hac := hc.1.2.2 (.acyclic (RE.ordJ grp pos J)) (by simp [SC.catJ])
    seesLatest_of_noPoCom hlab hW hc.1.1 hc.2 (SC.noPoComJ hW hac)
  trunc_exact := SC.truncExact_initJ grp pos init

end Joint

end Models

end FVM.Concurrency
