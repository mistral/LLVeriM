import FVM.Libraries.Memory.Binding.DRF.Stamped.Graph
import FVM.Libraries.Memory.Binding.DRF.Stamped.Interleave

/-!
# The run of a time-stamped execution is accepted under a race rule over SC

A language whose model is given by time stamps, judged under sequential consistency with a race
rule that gives racing reads the language's value (docs: bindings, "Time-stamped executions"),
needs every valid execution of the model to be a run its binding accepts. The run performs the
execution's events in a rank that agrees with the time stamps, with the execution's values; what
is left to choose is which reads name a source.

* **Which reads name a source** (`Graph.runSrc`): a read that races in the run must name none, and
  whether a read races depends, through the rule's order, on which reads name one. The run's
  sourced reads are the least set that contains every read not racing when exactly the reads of
  the set take their latest writes (`Graph.latestAt`); it is a fixpoint when the rule's order grows
  with the sources (`RaceRule.RfMono`): a read is sourced exactly when it does not race
  (`Graph.runSrc_iff`). Sourcing the execution's own non-racing reads does not do: a racing read of
  the execution that synchronises gives happens-before an edge the run lacks, so a read the
  execution orders may race in the run.
* **They do not race in the execution** (`StampedExec.OnGraph.runSrc_notRacy`): when the rule's
  order lies inside happens-before once the execution's non-racing reads take their sources
  (`StampedExec.HbInside`), a read racing in the execution races there, so the execution's
  non-racing reads contain the least set. Each sourced read then takes, in the run, the write it
  takes in the execution (`StampedExec.read_tot_latest`). The run may source strictly fewer reads,
  and then race where the execution does not.
* **The run is accepted** (`StampedExec.OnGraph.run_accepted`): its graph is well formed, its
  racing reads name no source, and given their latest writes' values the graph is the
  interleaving's, which is SC-consistent (`Graph.interleave_sc`): the graph passes the rule's
  whole-run judgement over SC (`Graph.RaceRuleOk`).
-/

namespace FVM.Memory.Binding

open FVM.Concurrency

variable {Md X V O : Type}

/-- **The rule's order grows with the sources**: on two graphs with the same events and
coherence, the second's sources extending the first's, an edge of the first's order is one of the
second's. A hypothesis of the theorems that choose which reads of a run name a source. -/
def RaceRule.RfMono (r : RaceRule Md X V O) : Prop :=
  ∀ G G' : Graph Md X V O, G'.thr = G.thr → G'.co = G.co →
    (∀ e w, G.rf e = some w → G'.rf e = some w) → ∀ a b, r.hb G a b → r.hb G' a b

/-- **A rule of C11's shape grows with the sources** when its release sequence reads neither
coherence nor values (`RE.RfOnly`, as both of RC11's do): RC11's happens-before reads sources only
through reads-from (`RE.den_mono`). -/
theorem RaceRule.C11.rfMono [ModeClass Md] {r : RaceRule Md X V O} {rs : RE Md X V O}
    (h : r.C11 rs) (hrs : rs.RfOnly) : r.RfMono := by
  intro G G' hthr _ hrf a b hab
  rw [h.hb] at hab ⊢
  exact RE.den_mono (fun e => .inl (by unfold Graph.lab; rw [hthr])) hrf _ (RE.rfOnly_hb hrs) a b
    hab

/-- **The race rule grows with the sources**, over a release sequence that reads neither coherence
nor values. -/
theorem RaceRule.raceVal_rfMono [ModeClass Md] {rs : RE Md X V O} (hrs : rs.RfOnly)
    (ok : Lab Md X V O → Prop) : (RaceRule.raceVal rs ok).RfMono :=
  (RaceRule.raceVal_c11 rs ok).rfMono hrs

end FVM.Memory.Binding

namespace FVM.Concurrency.Graph

open FVM.Memory.Binding

variable {Md X V O : Type} (G : Graph Md X V O) (τ : Eid → Nat) (r : RaceRule Md X V O)

open Classical in
/-- **`G` with the reads of `S` taking their latest writes**: `G`'s events, each event of `S`
reading from the latest write before it in the rank `τ` (`Graph.latestW`), the others from none,
and coherence the rank. -/
noncomputable def latestAt (S : Eid → Prop) : Graph Md X V O where
  thr := G.thr
  rf e := if S e then G.latestW τ e else none
  co := G.rankCo τ

/-- **The run's sourced reads** under the rule `r`: the least set `S` that contains every read of
`G` not racing under `r` in `G.latestAt τ S`. -/
def runSrc : Eid → Prop := fun g => ∀ S : Eid → Prop,
  (∀ e, G.isR e → ¬ (G.latestAt τ S).RacyReadR r e → S e) → S g

variable {G τ r}

theorem exists_loc_of_isR {g : Eid} (h : G.isR g) : ∃ x, G.loc? g = some x := by
  obtain ⟨l, hl, hR⟩ := h
  cases l <;> simp_all [Lab.isR, Graph.loc?, Lab.loc?]

theorem latestAt_rf_mono {S S' : Eid → Prop} (hS : ∀ e, S e → S' e) {e w : Eid}
    (h : (G.latestAt τ S).rf e = some w) : (G.latestAt τ S').rf e = some w := by
  by_cases he : S e
  · simp only [latestAt, he, hS e he, ite_true] at h ⊢; exact h
  · simp only [latestAt, he, ite_false] at h; cases h

/-- **With more sources, fewer racing reads**, when the rule's order grows with the sources. -/
theorem racyReadR_latestAt_anti (hm : r.RfMono) {S S' : Eid → Prop} (hS : ∀ e, S e → S' e)
    {g : Eid} (h : (G.latestAt τ S').RacyReadR r g) : (G.latestAt τ S).RacyReadR r g :=
  RacyReadR.anti (G := G.latestAt τ S) (r := { r with hb := fun _ => r.hb (G.latestAt τ S') })
    (r' := r) (fun _ _ _ _ h => h)
    (hm _ _ rfl rfl fun _ _ h => latestAt_rf_mono hS h) h

/-- A read that does not race with the run's reads sourced is sourced. -/
theorem runSrc_of (hm : r.RfMono) {g : Eid} (hR : G.isR g)
    (hn : ¬ (G.latestAt τ (G.runSrc τ r)).RacyReadR r g) : G.runSrc τ r g :=
  fun S hS => hS g hR fun h => hn (racyReadR_latestAt_anti hm (fun _ he => he S hS) h)

/-- **The run's sourced reads are exactly its reads that do not race** with them sourced. -/
theorem runSrc_iff (hm : r.RfMono) {g : Eid} :
    G.runSrc τ r g ↔ G.isR g ∧ ¬ (G.latestAt τ (G.runSrc τ r)).RacyReadR r g := by
  refine ⟨fun hg => hg (fun e => G.isR e ∧ ¬ (G.latestAt τ (G.runSrc τ r)).RacyReadR r e)
    fun e hR hn => ⟨hR, fun h => hn ?_⟩, fun ⟨hR, hn⟩ => runSrc_of hm hR hn⟩
  exact racyReadR_latestAt_anti hm (fun _ he => runSrc_of hm he.1 he.2) h

/-- The least set lies in every set that contains the reads not racing with it sourced. -/
theorem runSrc_le {S : Eid → Prop}
    (hS : ∀ e, G.isR e → ¬ (G.latestAt τ S).RacyReadR r e → S e) {g : Eid}
    (h : G.runSrc τ r g) : S g :=
  h S hS

/-- **`G` with reads taking their latest writes is well formed**, when the rank is injective. -/
theorem latestAt_wf (hinj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b) {S : Eid → Prop}
    (hS : ∀ e, S e → G.isR e) : (G.latestAt τ S).Wf :=
  wf_of_rank (G := G.latestAt τ S) hinj (fun _ _ => Iff.rfl) fun e w h => by
    by_cases he : S e
    · simp only [latestAt, he, ite_true] at h; exact ⟨hS e he, latestW_some h⟩
    · simp only [latestAt, he, ite_false] at h; cases h

end FVM.Concurrency.Graph

namespace FVM.Concurrency.Lab

variable {Md X V O : Type}

/-- Setting the value a label reads to the one it reads changes nothing. -/
theorem setRval_of_rval {l : Lab Md X V O} {v : V} (h : l.rval? = some v) : l.setRval v = l := by
  cases l <;> simp_all [rval?, setRval]

/-- Setting the value a label that reads nothing reads changes nothing. -/
theorem setRval_of_not_isR {l : Lab Md X V O} (h : l.isR = false) (v : V) : l.setRval v = l := by
  cases l <;> simp_all [isR, setRval]

end FVM.Concurrency.Lab

namespace FVM.Memory.Binding

namespace StampedExec

open FVM.Concurrency Graph

variable {E X Md V O : Type} (T : StampedExec E X) (ev : E → X → Eid) (G : Graph Md X V O)
  (r : RaceRule Md X V O) (τ : Eid → Nat)

/-- **The rank `τ` orders `G` as `T`'s time stamps do**: it is injective on `G`'s events, agrees
with the time stamps between two accesses to one location, and program order and the causal
edges go forward in it. -/
structure Rank : Prop where
  /-- two events of the graph have two ranks -/
  inj : ∀ a b, G.mem a → G.mem b → τ a = τ b → a = b
  /-- between two accesses to one location, the rank is the time stamps' order -/
  tot : ∀ a b x, T.Acc a x → T.Acc b x → (τ (ev a x) < τ (ev b x) ↔ T.t a < T.t b)
  /-- program order goes forward -/
  po : ∀ a b, G.po a b → τ a < τ b
  /-- the causal edges go forward -/
  cau : ∀ a b, G.cau a b → τ a < τ b

/-- **The graph event of a read not racing in `T`.** -/
def NotRacyAt (g : Eid) : Prop := ∃ e x, ev e x = g ∧ T.rd e x ∧ ¬ T.Racy x e

/-- **The rule's order lies inside happens-before** on `G` with the reads not racing in `T` taking
their latest writes in the rank (`Graph.latestAt`), which are their sources in `T`
(`StampedExec.OnGraph.latestAt_src`): between two accesses to one location, an edge of the rule's
order there is one of happens-before. -/
def HbInside : Prop :=
  ∀ a b x, T.Acc a x → T.Acc b x → r.hb (G.latestAt τ (T.NotRacyAt ev)) (ev a x) (ev b x) →
    T.hb a b

variable {T ev G r τ}

/-- The execution is on `G` with any sources and coherence. -/
theorem OnGraph.latestAt (h : T.OnGraph ev G r) (S : Eid → Prop) :
    T.OnGraph ev (G.latestAt τ S) r :=
  ⟨h.inj, h.onto, h.loc, h.wr, h.rd, h.sync⟩

/-- **The latest write in `tot` is the latest in the rank.** -/
theorem OnGraph.isLatest (h : T.OnGraph ev G r) (hk : T.Rank ev G τ) {x : X} {e w : E}
    (he : T.Acc e x) (hw : T.wr w x) (hl : T.Latest x e w) : G.IsLatest τ (ev e x) (ev w x) := by
  have hwa : T.Acc w x := .inr hw
  refine ⟨(h.wr w x hwa).1 hw, ⟨x, h.loc e x he, h.loc w x hwa⟩, (hk.tot w e x hwa he).2 hl.1, ?_⟩
  intro g hg ⟨y, hy1, hy2⟩ h1 h2
  have hgx : G.loc? g = some x := by rw [hy2, ← hy1]; exact h.loc e x he
  obtain ⟨u, hu, rfl⟩ := h.onto g x hgx
  exact hl.2 u ((h.wr u x hu).2 hg) ((hk.tot w u x hwa hu).1 h1) ((hk.tot u e x hu he).1 h2)

/-- **A read not racing in a valid execution takes, in the rank, the write it takes in `T`.** -/
theorem OnGraph.latestW_ev (h : T.OnGraph ev G r) (hk : T.Rank ev G τ) (hv : T.Valid) {x : X}
    {e w : E} (hr : T.rd e x) (hn : ¬ T.Racy x e) (hrf : T.rf e x w) :
    G.latestW τ (ev e x) = some (ev w x) := by
  obtain ⟨-, hw, hne, hc, hs⟩ := hv e x w hrf
  exact latestW_eq hk.inj (h.isLatest hk (.inl hr) hw (T.read_tot_latest hr hw hne hc hs hn))

/-- **Sourcing reads not racing in `T` gives them `T`'s sources**: in `G.latestAt τ S`, with `S`
among the graph events of reads not racing in `T`, every source is the one the read takes in `T`. -/
theorem OnGraph.latestAt_src (h : T.OnGraph ev G r) (hk : T.Rank ev G τ) (hv : T.Valid)
    (hsrc : ∀ e x, T.rd e x → ∃ w, T.rf e x w) {S : Eid → Prop}
    (hS : ∀ g, S g → T.NotRacyAt ev g) {g w : Eid} (hgw : (G.latestAt τ S).rf g = some w) :
    ∃ e u x, ev e x = g ∧ ev u x = w ∧ T.rf e x u := by
  by_cases hg : S g
  · simp only [Graph.latestAt, hg, ite_true] at hgw
    obtain ⟨e', x', rfl, hr', hn'⟩ := hS g hg
    obtain ⟨u, hu⟩ := hsrc e' x' hr'
    rw [h.latestW_ev hk hv hr' hn' hu] at hgw
    exact ⟨e', u, x', rfl, Option.some.inj hgw, hu⟩
  · simp only [Graph.latestAt, hg, ite_false] at hgw; cases hgw

/-- **The run's sourced reads do not race in the execution**, when the rule's order lies inside
happens-before on `G` with the execution's non-racing reads sourced: those reads contain every read
not racing there. -/
theorem OnGraph.runSrc_notRacy (h : T.OnGraph ev G r) (hhb : T.HbInside ev G r τ) {g : Eid}
    (hg : G.runSrc τ r g) : T.NotRacyAt ev g := by
  refine runSrc_le (fun g hR hn => ?_) hg
  obtain ⟨x, hx⟩ := exists_loc_of_isR hR
  obtain ⟨e, he, rfl⟩ := h.onto g x hx
  have hr : T.rd e x := (h.rd e x he).2 hR
  exact ⟨e, x, rfl, hr, fun hy => hn ((h.latestAt _).racyReadR hhb hr hy)⟩

/-- **The run's order lies inside happens-before**: the run sources fewer reads than the
execution's non-racing ones, and the rule's order grows with the sources. -/
theorem OnGraph.runSrc_hb (h : T.OnGraph ev G r) (hm : r.RfMono) (hhb : T.HbInside ev G r τ) :
    ∀ a b x, T.Acc a x → T.Acc b x →
      r.hb (G.latestAt τ (G.runSrc τ r)) (ev a x) (ev b x) → T.hb a b :=
  fun a b x ha hb hab => hhb a b x ha hb
    (hm (G.latestAt τ (G.runSrc τ r)) (G.latestAt τ (T.NotRacyAt ev)) rfl rfl
      (fun _ _ he => latestAt_rf_mono (fun _ hs => h.runSrc_notRacy hhb hs) he) _ _ hab)

/-- **The run of a valid time-stamped execution is accepted** under a rule over SC that gives
racing reads the language's value (docs: bindings, "Time-stamped executions"). `G` carries the
execution's events and values, every read of the execution taking each location it reads from
some write; the rank orders `G` as the time stamps do; the rule's order grows with the sources and
lies inside happens-before with the execution's non-racing reads sourced; and `ok` passes the
labels of racing reads. Then `G` with the run's sourced reads taking their latest writes and the
others none (`Graph.runSrc`) is well formed, and passes the rule's whole-run judgement over SC. -/
theorem OnGraph.run_accepted (h : T.OnGraph ev G r) (hk : T.Rank ev G τ) (hv : T.Valid)
    (hsrcT : ∀ e x, T.rd e x → ∃ w, T.rf e x w)
    (hval : ∀ e x w, T.rf e x w →
      (G.lab (ev e x)).bind Lab.rval? = (G.lab (ev w x)).bind Lab.wval?)
    (hm : r.RfMono) (hhb : T.HbInside ev G r τ)
    {ok : Graph Md X V O → Eid → Lab Md X V O → Prop}
    (hok : ∀ H : Graph Md X V O, H.thr = G.thr → ∀ g l, H.RacyReadR r g → H.lab g = some l →
      ok H g l)
    {src : Sourceless}
    (hsrc : src = .anyValue ∨ ∀ g, G.isR g → ∃ w, G.isW w ∧ G.sameLoc g w ∧ τ w < τ g) :
    (G.latestAt τ (G.runSrc τ r)).Wf ∧
      (G.latestAt τ (G.runSrc τ r)).RaceRuleOk r ok ((SC.cat : Cat Md X V O).cons src) := by
  have hSR : ∀ g, G.runSrc τ r g → G.isR g := fun g hg => ((runSrc_iff hm).1 hg).1
  have hsc := interleave_sc (src := src) hk.inj hk.po hk.cau hsrc
  refine ⟨latestAt_wf hk.inj hSR, fun g hg => ?_, G.interleave τ, hsc.1, ⟨rfl, ?_, ?_⟩, hsc.2⟩
  · have hn : ¬ G.runSrc τ r g := fun hs => ((runSrc_iff hm).1 hs).2 hg
    obtain ⟨l, hl, -⟩ := hg.1
    exact ⟨by simp only [Graph.latestAt, hn, ite_false], l, hl,
      hok (G.latestAt τ (G.runSrc τ r)) rfl g l hg hl⟩
  · intro e he
    by_cases hR : G.isR e
    · have hs : G.runSrc τ r e := runSrc_of hm hR he
      simp only [Graph.interleave, Graph.latestAt, hR, hs, ite_true]
    · have hs : ¬ G.runSrc τ r e := fun hs => hR (hSR e hs)
      simp only [Graph.interleave, Graph.latestAt, hR, hs, ite_false]
  · intro e
    rw [interleave_lab]
    show _ = G.lab e ∨ _ ∧ ∃ v, _ = (G.lab e).map _
    by_cases hrac : (G.latestAt τ (G.runSrc τ r)).RacyReadR r e
    · cases hv' : G.latestVal τ e with
      | some v => exact .inr ⟨hrac, v, rfl⟩
      | none => exact .inl (by cases G.lab e <;> rfl)
    · refine .inl ?_
      cases hl : G.lab e with
      | none => rfl
      | some l =>
        simp only [Option.map_some]
        congr 1
        cases hR : l.isR with
        | false => cases G.latestVal τ e <;> simp [Lab.setRval_of_not_isR hR]
        | true =>
          have hs : G.runSrc τ r e := runSrc_of hm ⟨l, hl, hR⟩ hrac
          obtain ⟨e', x, rfl, hr, hn⟩ := h.runSrc_notRacy hhb hs
          obtain ⟨w, hw⟩ := hsrcT e' x hr
          have hlv : G.latestVal τ (ev e' x) = l.rval? := by
            rw [latestVal, h.latestW_ev hk hv hr hn hw, Option.bind_some, ← hval e' x w hw, hl,
              Option.bind_some]
          rw [hlv]
          cases hrv : l.rval? with
          | none => rfl
          | some v => exact Lab.setRval_of_rval hrv

end StampedExec

end FVM.Memory.Binding
