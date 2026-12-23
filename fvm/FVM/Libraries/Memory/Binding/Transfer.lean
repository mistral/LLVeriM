import FVM.Libraries.Memory.Binding.Chain
import FVM.Libraries.Memory.Binding.DRF.Program

/-!
# DRF-SC along a compilation mapping

A language whose memory model has no DRF-SC theorem of its own may get one from another model that
has one, along a **mapping** of its executions to that model's: the language is the **target** (its
graphs `Graph Md X V O`, its model `M`), the model with DRF-SC the **source** (`Graph Md' X' V' O'`,
`M'`), as when the target's programs are compiled from the source's. A relation `R G H` says that
the source graph `H` is an execution of the target graph `G` (its events, program order, reads-from,
coherence and synchronisation, read through the mapping). Provisional: no language uses the transfer
yet, so a release may change or remove it without an alias (docs: building a language on FVM,
"Keeping in step with FVM").

* `ProgDrfSc P Sc M Free RF`: DRF-SC for the program whose graphs have labels in `P`: when every
  SC execution (`Sc`) satisfies `Free` (race freedom, as the model measures it), every execution the
  model accepts (`M`) satisfies `RF` (race freedom and SC, say). The program-level theorems are of
  this shape (`GraphProg.progDrfSc`, from `drf_scA`). It is not the one-graph DRF-SC `GraphDrfSc`
  (`FVM.Libraries.Memory.Binding.DRF.Lift`, H1: a race-free graph the model accepts is SC), which
  the lift turns into this one with a race witness (`GraphProg.drf_sc_of_witness`).
* `DrfMap`: **the mapping's soundness obligations**, proved once for a language:
  - `cons`: every target execution the target model accepts has a source execution the source model
    accepts (the mapping's soundness, as a compilation scheme's correctness proof states it);
  - `back`: the source's conclusion on that execution gives the target's (for a mapping that keeps
    events, reads-from and coherence, SC carries back, and race freedom when the target's race
    notion is the source's read through the mapping);
  - `sc`: every source SC execution with the source's labels comes from a target SC execution
    whose race freedom gives its own, so the target's race freedom carries to the source.
* `ProgDrfSc.transfer`: the source's DRF-SC and the obligations give the target's.
* `Binding.drfSc_of_prog`: DRF-SC over graphs gives a binding's DRF-SC over the label functions of
  a set of its logs (`Binding.DrfSc`), the chain's `hdrf` (`Binding.safe_of_chain`).

**The relabelling form.** When the mapping keeps every event and maps only the modes (`f : Md →
Md'`, `Graph.mapMd`: the same threads, labels but for their modes, reads-from and coherence), the
graph obligations need no proof: well-formedness and SC read no mode (`Graph.wf_mapMd_iff`,
`SC.cons_mapMd_iff`), and every source graph over the mapped labels is the image of a target graph
(`Graph.exists_mapMd_eq`). `ProgDrfSc.of_mapMd` leaves three obligations: the mapping's soundness
(`M G → M' (G.mapMd f)`), race reflection on SC executions, and the conclusion carried back. With
the target's race freedom and conclusion read through the mapping (`Free G := Free' (G.mapMd f)`),
the last two hold by definition (`ProgDrfSc.of_mapMd_image`), and only the soundness is left.

**What the models must have.** The transfer reads no axiom of either model; the obligations carry
them. `DrfMap.cons` asks the source model to accept the image of every execution the target model
accepts, so the source must allow whatever the target allows, read through the mapping. The source
in this shape that FVM has, RC11 with SC modes (`GraphProg.progDrfSc`, from `drf_scA`), forbids
cycles of program order and reads-from, so a target model that allows load buffering cannot meet
`cons` with it under the relabelling: its load-buffering executions have no RC11-consistent image.
Such a target needs a source whose DRF-SC holds without acyclic program order and reads-from, such
as coherence-only under the race rule (`drf_sc_ruleA_coh`), whose theorem is stated over the rule's
executions; fitting it to `ProgDrfSc` (its `Sc` the rule's SC executions) is not done here.

**The test** (`FVM.Tests.Memory.Binding.Transfer`) maps RC11 over a toy language's modes to RC11 over
C11's orderings (`RC11.cons11_mapMd`): it shows the plumbing of the relabelling form, not the
transfer between two different models.

**Not covered.** A mapping that adds or removes events (a fence emitted before an access, an
access split in two) needs its own `R` and the three graph obligations of `DrfMap`: the relabelling
form keeps the events.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels

section Graphs

variable {Md X V O Md' X' V' O' : Type}

/-- **DRF-SC over the graphs with labels in `P`**: when every well-formed graph with labels in `P`
that `Sc` accepts (the SC executions) satisfies `Free`, every well-formed graph with labels in `P`
that `M` accepts (the model's executions) satisfies `RF`. -/
def ProgDrfSc (P : (Eid → Option (Lab Md X V O)) → Prop) (Sc M Free RF : Graph Md X V O → Prop) :
    Prop :=
  (∀ H : Graph Md X V O, P H.lab → H.Wf → Sc H → Free H) →
    ∀ G : Graph Md X V O, P G.lab → G.Wf → M G → RF G

/-- **The soundness obligations of a mapping** from target graphs (labels in `P`, SC executions
`Sc`, model `M`, race freedom `Free`, conclusion `RF`) to source graphs (`P'`, `Sc'`, `M'`, `Free'`,
`RF'`), along the relation `R G H`: `H` is a source execution of the target execution `G`. -/
structure DrfMap (R : Graph Md X V O → Graph Md' X' V' O' → Prop)
    (P : (Eid → Option (Lab Md X V O)) → Prop) (Sc M Free RF : Graph Md X V O → Prop)
    (P' : (Eid → Option (Lab Md' X' V' O')) → Prop) (Sc' M' Free' RF' : Graph Md' X' V' O' → Prop) :
    Prop where
  /-- the mapping's soundness: a target execution the target model accepts has a source execution
  with the source's labels that the source model accepts -/
  cons : ∀ G, P G.lab → G.Wf → M G → ∃ H, R G H ∧ P' H.lab ∧ H.Wf ∧ M' H
  /-- the source's conclusion on a source execution gives the target's on the target execution -/
  back : ∀ G H, P G.lab → G.Wf → M G → R G H → RF' H → RF G
  /-- a source SC execution with the source's labels comes from a target SC execution whose race
  freedom gives its own -/
  sc : ∀ H, P' H.lab → H.Wf → Sc' H → ∃ G, P G.lab ∧ G.Wf ∧ Sc G ∧ (Free G → Free' H)

variable {R : Graph Md X V O → Graph Md' X' V' O' → Prop}
  {P : (Eid → Option (Lab Md X V O)) → Prop} {Sc M Free RF : Graph Md X V O → Prop}
  {P' : (Eid → Option (Lab Md' X' V' O')) → Prop} {Sc' M' Free' RF' : Graph Md' X' V' O' → Prop}

/-- **DRF-SC transfers along a sound mapping**: the source's DRF-SC and the mapping's obligations
give the target's. The race freedom of the target's SC executions gives the source's (`DrfMap.sc`),
so the source's DRF-SC concludes on the source execution of each target execution the target model
accepts (`DrfMap.cons`), and the conclusion carries back (`DrfMap.back`). -/
theorem ProgDrfSc.transfer (hS : ProgDrfSc P' Sc' M' Free' RF')
    (hm : DrfMap R P Sc M Free RF P' Sc' M' Free' RF') : ProgDrfSc P Sc M Free RF := by
  intro hfree G hP hW hM
  obtain ⟨H, hR, hP', hW', hM'⟩ := hm.cons G hP hW hM
  refine hm.back G H hP hW hM hR (hS ?_ H hP' hW' hM')
  intro H' hP'' hW'' hSc'
  obtain ⟨G', hPG, hWG, hScG, hf⟩ := hm.sc H' hP'' hW'' hSc'
  exact hf (hfree G' hPG hWG hScG)

/-- **Fewer executions, a weaker conclusion**: DRF-SC over graphs holds for a model that accepts
fewer of the graphs with labels in `P`, with a conclusion that follows from the old one. -/
theorem ProgDrfSc.mono {M₀ RF₀ : Graph Md X V O → Prop} (h : ProgDrfSc P Sc M Free RF)
    (hM : ∀ G, P G.lab → G.Wf → M₀ G → M G) (hRF : ∀ G, RF G → RF₀ G) :
    ProgDrfSc P Sc M₀ Free RF₀ :=
  fun hfree G hP hW hM₀ => hRF G (h hfree G hP hW (hM G hP hW hM₀))

end Graphs

end FVM.Memory.Binding

namespace FVM.Concurrency

section MapMd

variable {Md X V O Md' : Type} {f : Md → Md'}

/-- **Well-formedness reads no mode.** -/
theorem Graph.wf_mapMd_iff {G : Graph Md X V O} : (G.mapMd f).Wf ↔ G.Wf := by
  have hR : ∀ e, (G.mapMd f).isR e ↔ G.isR e := fun e => by
    simp only [Graph.isR, Graph.has, Graph.lab_mapMd]
    cases G.lab e <;> simp
  have hW : ∀ e, (G.mapMd f).isW e ↔ G.isW e := fun e => by
    simp only [Graph.isW, Graph.has, Graph.lab_mapMd]
    cases G.lab e <;> simp
  have hL : ∀ a b, (G.mapMd f).sameLoc a b ↔ G.sameLoc a b := fun a b => by
    simp only [Graph.sameLoc, Graph.loc?, Graph.lab_mapMd]
    cases G.lab a <;> cases G.lab b <;> simp
  constructor
  · intro h
    exact ⟨fun r w hr => by
        have := h.rf_dom r w hr; rwa [hR, hW, hL] at this,
      fun a b hab => by have := h.co_dom a b hab; rwa [hW, hW, hL] at this,
      h.co_irrefl, h.co_trans,
      fun a b ha hb hs hne => h.co_total a b ((hW a).mpr ha) ((hW b).mpr hb) ((hL a b).mpr hs) hne⟩
  · intro h
    exact ⟨fun r w hr => by
        have := h.rf_dom r w hr; rwa [← hR, ← hW, ← hL] at this,
      fun a b hab => by have := h.co_dom a b hab; rwa [← hW, ← hW, ← hL] at this,
      h.co_irrefl, h.co_trans,
      fun a b ha hb hs hne => h.co_total a b ((hW a).mp ha) ((hW b).mp hb) ((hL a b).mp hs) hne⟩

/-- **SC reads no mode**: pulled back along any map of modes, it is itself. -/
theorem SC.cat_comap : (SC.cat : Cat Md' X V O).comap f = SC.cat := by
  simp only [SC.cat, Cat.comap, List.map_cons, List.map_nil, Cat.causalAx_comap]
  simp [Ax.comap, RE.comap, RE.po, RE.poStep, RE.com, RE.frAll, RE.atomicity, RE.filt]

/-- **SC accepts the mapped graph exactly when it accepts the graph.** -/
theorem SC.cons_mapMd_iff {src : Sourceless} {G : Graph Md X V O} :
    (SC.cat : Cat Md' X V O).cons src (G.mapMd f) ↔ (SC.cat : Cat Md X V O).cons src G := by
  rw [Cat.cons_mapMd, SC.cat_comap]

/-- **Every graph over mapped labels is the image of a graph over the labels**: when `H`'s label
function is `lab`'s with the modes mapped by `f`, the graph with `H`'s threads relabelled by `lab`,
and `H`'s reads-from and coherence, has `lab` as its label function and `H` as its image. -/
theorem Graph.exists_mapMd_eq {H : Graph Md' X V O} {lab : Eid → Option (Lab Md X V O)}
    (h : ∀ e, H.lab e = (lab e).map (Lab.mapMd f)) :
    ∃ G : Graph Md X V O, G.lab = lab ∧ G.mapMd f = H := by
  let G : Graph Md X V O :=
    ⟨H.thr.mapIdx fun t row => row.mapIdx fun i _ => (lab ⟨t, i⟩).getD (.join 0), H.rf, H.co⟩
  have hlab : ∀ e, G.lab e = lab e := by
    intro ⟨t, i⟩
    have he := h ⟨t, i⟩
    simp only [Graph.lab, G, List.getElem?_mapIdx] at he ⊢
    cases hr : H.thr[t]? with
    | none =>
      rw [hr] at he
      cases hl : lab ⟨t, i⟩ <;> simp_all
    | some row =>
      rw [hr] at he
      simp only [Option.map_some, Option.bind_some, List.getElem?_mapIdx] at he ⊢
      cases hi : row[i]? with
      | none => rw [hi] at he; cases hl : lab ⟨t, i⟩ <;> simp_all
      | some l => rw [hi] at he; cases hl : lab ⟨t, i⟩ <;> simp_all
  refine ⟨G, funext hlab, ?_⟩
  have hthr : (G.mapMd f).thr = H.thr := by
    apply List.ext_getElem?
    intro t
    simp only [Graph.mapMd, G, List.getElem?_map, List.getElem?_mapIdx]
    cases hr : H.thr[t]? with
    | none => rfl
    | some row =>
      simp only [Option.map_some, Option.some.injEq]
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_map, List.getElem?_mapIdx]
      have he := h ⟨t, i⟩
      simp only [Graph.lab, hr, Option.bind_some] at he
      cases hi : row[i]? with
      | none => rfl
      | some l =>
        rw [hi] at he
        cases hl : lab ⟨t, i⟩ <;> simp_all
  cases H
  simp only [Graph.mapMd, G] at hthr ⊢
  rw [hthr]

end MapMd

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels

/-! ## The relabelling form -/

section MapMd

variable {Md X V O Md' : Type} (f : Md → Md')

/-- **The label functions of `P` with their modes mapped by `f`**. -/
def MapLabs (P : (Eid → Option (Lab Md X V O)) → Prop) : (Eid → Option (Lab Md' X V O)) → Prop :=
  fun lab' => ∃ lab, P lab ∧ ∀ e, lab' e = (lab e).map (Lab.mapMd f)

variable {f}

/-- **DRF-SC through a map of modes**: a target over the modes `Md` gets the source's DRF-SC over
the modes `Md'` along `f`, which keeps every event, its place, reads-from and coherence, from
* `hsc`: the target's SC executions are the graphs whose images the source's `Sc'` accepts
  (`SC.cons_mapMd_iff` for SC on both sides);
* `hcons`: the mapping's soundness, the target model's executions mapped into the source model's;
* `hfree`: race reflection, the race freedom of a target SC execution giving its image's;
* `hback`: the source's conclusion on the image giving the target's. -/
theorem ProgDrfSc.of_mapMd {P : (Eid → Option (Lab Md X V O)) → Prop}
    {Sc M Free RF : Graph Md X V O → Prop} {Sc' M' Free' RF' : Graph Md' X V O → Prop}
    (hS : ProgDrfSc (MapLabs f P) Sc' M' Free' RF')
    (hsc : ∀ G, P G.lab → G.Wf → Sc' (G.mapMd f) → Sc G)
    (hcons : ∀ G, P G.lab → G.Wf → M G → M' (G.mapMd f))
    (hfree : ∀ G, P G.lab → G.Wf → Sc G → Free G → Free' (G.mapMd f))
    (hback : ∀ G, P G.lab → G.Wf → M G → RF' (G.mapMd f) → RF G) :
    ProgDrfSc P Sc M Free RF :=
  hS.transfer (R := fun G H => H = G.mapMd f)
    { cons := fun G hP hW hM =>
        ⟨G.mapMd f, rfl, ⟨G.lab, hP, Graph.lab_mapMd f G⟩, Graph.wf_mapMd_iff.mpr hW,
          hcons G hP hW hM⟩
      back := fun G _ hP hW hM hR h => hback G hP hW hM (hR ▸ h)
      sc := fun H ⟨lab, hP, hl⟩ hW hSc => by
        obtain ⟨G, rfl, rfl⟩ := Graph.exists_mapMd_eq hl
        have hWG := Graph.wf_mapMd_iff.mp hW
        have hScG := hsc G hP hWG hSc
        exact ⟨G, hP, hWG, hScG, hfree G hP hWG hScG⟩ }

/-- **DRF-SC through a map of modes, race freedom and conclusion read through the map**: with the
target's race freedom and conclusion those of its image, only the mapping's soundness (`hcons`) is
left, beside SC on both sides. A target race notion read through the mapping counts what the
source counts: a race of the image, between accesses whose mapped modes the source does not
exempt. -/
theorem ProgDrfSc.of_mapMd_image {P : (Eid → Option (Lab Md X V O)) → Prop} {src : Sourceless}
    {M : Graph Md X V O → Prop} {M' Free' RF' : Graph Md' X V O → Prop}
    (hS : ProgDrfSc (MapLabs f P) ((SC.cat : Cat Md' X V O).cons src) M' Free' RF')
    (hcons : ∀ G, P G.lab → G.Wf → M G → M' (G.mapMd f)) :
    ProgDrfSc P ((SC.cat : Cat Md X V O).cons src) M (fun G => Free' (G.mapMd f))
      (fun G => RF' (G.mapMd f)) :=
  hS.of_mapMd (fun _ _ _ h => SC.cons_mapMd_iff.mp h) hcons (fun _ _ _ _ h => h)
    fun _ _ _ _ h => h

end MapMd

/-! ## Programs and bindings -/

section Prog

variable {Md X V O : Type} [ModeClass Md] [ScLaws Md] [DecidableEq X] {rs : RE Md X V O}
  {src : Sourceless}

/-- **The program-level DRF-SC theorem is DRF-SC over graphs** (`drf_scA`): over the label
functions of a program given by them, SC executions with no race of either kind give every
execution RC11 accepts with SC modes no race and SC. A source of this shape transfers. -/
theorem GraphProg.progDrfSc (Q : GraphProg Md X V O) (hrs : RsOk rs) :
    ProgDrfSc Q.runs ((SC.cat : Cat Md X V O).cons src)
      (fun G => (RC11.cat rs).cons src G ∧ G.ScModes) (fun G => G.RaceFreeA rs)
      (fun G => G.RaceFreeA rs ∧ (SC.cat : Cat Md X V O).cons src G) :=
  fun hfree _ hP hW hM => drf_scA Q hrs hfree hP hW hM.1 hM.2

end Prog

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} [DecidableEq X]
  {b : Binding Q Err E Md X V O}

/-- **DRF-SC over graphs gives a binding's DRF-SC** over the label functions of a set of its logs
(`Binding.DrfSc`, the chain's `hdrf`): when the binding's model accepts only graphs the model `M`
accepts on the logs' graphs (`hM`), and the conclusion on a log's graph gives the log's (`hRF`). With
`ProgDrfSc.transfer` or `ProgDrfSc.of_mapMd` it gives a binding whose model has no DRF-SC of its
own the source's. -/
theorem drfSc_of_prog {Logs : List (Ev E (Access X V b.AMd)) → Prop} {src : Sourceless}
    {Free : Graph Md X V O → Prop} {RF : List (Ev E (Access X V b.AMd)) → Prop}
    {M RFG : Graph Md X V O → Prop}
    (hG : ProgDrfSc (b.LogLabs Logs) ((SC.cat : Cat Md X V O).cons src) M Free RFG)
    (hM : ∀ L, Logs L → b.WCons L → M (b.graph L))
    (hRF : ∀ L, Logs L → b.WCons L → RFG (b.graph L) → RF L) : b.DrfSc Logs src Free RF :=
  fun hsc L hL hW => hRF L hL hW (hG hsc (b.graph L) ⟨L, hL, rfl⟩ hW.1 (hM L hL hW))

end Binding

end FVM.Memory.Binding
