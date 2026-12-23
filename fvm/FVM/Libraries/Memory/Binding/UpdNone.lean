import FVM.Libraries.Memory.Binding.RaceVal
import FVM.Libraries.Concurrency.Model.Extension.OneThread
import FVM.Libraries.Memory.WeakModels.Infinite

/-!
# Updates that read no write

Under update atomicity among joint sources (`Coh.catJ`,
`FVM.Libraries.Memory.WeakModels.Extension.JointUpd`) with every source joint (`JointRel.any`), an
update that reads a write is atomic towards it, and an update that reads no write (the initial
value) is read in two parts: other writes may come before it in coherence. Such an update still
**sees its coherence-immediate predecessor**: it reads and writes atomically, so it reads the last
write before its own in coherence. Its value is the instance's (the initial value, an undefined
value) only when, in the execution where it reads that predecessor, no write to its location happens
before it; when the predecessor synchronises with it (a releasing write read by an acquiring
update), the predecessor happens before it, and the update cannot read no write.

* **The coherence-immediate predecessor** (`Graph.CoImm p w`): `p` is coherence-before `w` with no
  write coherence-between; unique in a well-formed graph (`Graph.CoImm.unique`), and every write
  with a coherence predecessor has one (`Graph.exists_coImm`).
* **The updates the rule constrains** (`Graph.UpdNone racy u`): an update that reads no write and
  is not racing (`racy`, the race rule's racing reads, which name no source and read the
  instance's value anyway).
* **The graph where they read their predecessors** (`Graph.readPred racy`): every such update with
  a coherence-immediate predecessor reads it, all at once; labels, coherence and the other sources
  unchanged (`Graph.readPred_rf_of`, `Graph.readPred_rf_off`, `Graph.readPred_eq`).
* **The rule** (`Graph.UpdNoneOk hbOf racy`): for every such update `u` with a
  coherence-immediate predecessor, no other write to `u`'s location happens before `u` in that
  graph, happens-before measured with `hbOf` (RC11's over a release sequence, for the race rule).
  It is a whole-run condition: whether an update races, and what happens before it once its
  predecessor is read, depend on the whole run, so it is judged on whole runs, as the race rule
  is.
* **It is not closed under prefixes.** A closed prefix (`Graph.PorfClosed`) keeps the `po ∪ rf`
  predecessors of its events, not their coherence predecessors, so it may cut the write an update
  races with, and the rule then constrains the update, or cut the update's coherence-immediate
  predecessor, and an earlier write becomes it. When that predecessor releases and the update
  acquires, the rule rejects the prefix of a graph it accepts: an SC update that reads no write,
  coherence-after an SC write and then a relaxed one, each in a thread of its own, is accepted,
  and rejected once the relaxed write is cut (`FVM.Tests.Memory.Binding.UpdNone`,
  `not_prefixClosed`).
* **It reads only events** (`Graph.readsEvents_updNoneOk`, `Graph.readsEvents_updNoneOk_rc11`):
  labels, reads-from and coherence, when `hbOf` and `racy` do.
* **It holds on one-thread graphs with no `po ; com` two-cycle** (`Graph.UpdNoneOk.of_oneThread`):
  there an update that reads no write is first in coherence, so the rule asks nothing. SC, RC11
  and coherence-only forbid such two-cycles, with every update atomic or among joint sources
  (`Graph.NoPoCom`: `SC.noPoCom`, `RC11.noPoCom`, `SC.noPoComJ`, `RC11.noPoComJ`,
  `Coh.noPoComJ`).

What the rule gives (`FVM.Libraries.Memory.Binding.DRF.GraphAny`): where every synchronising event
is SC, an update that reads no write and does not race is first in coherence, and one-graph DRF-SC
holds over every source joint with no convexity hypothesis.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

namespace Graph

variable (G : Graph Md X V O)

/-! ## The coherence-immediate predecessor -/

/-- **`p` is immediately before `w` in coherence**: coherence-before it, with no write
coherence-between the two. -/
def CoImm (p w : Eid) : Prop := G.co p w ∧ ∀ x, G.co p x → ¬ G.co x w

variable {G}

/-- **The coherence-immediate predecessor is unique** in a well-formed graph. -/
theorem CoImm.unique (hW : G.Wf) {p p' w : Eid} (h : G.CoImm p w) (h' : G.CoImm p' w) :
    p = p' := by
  refine Classical.byContradiction fun hne => ?_
  have hp := hW.co_dom p w h.1
  have hp' := hW.co_dom p' w h'.1
  rcases hW.co_total p p' hp.1 hp'.1 (sameLoc_trans hp.2.2 (sameLoc_symm hp'.2.2)) hne with
    hc | hc
  · exact h.2 p' hc h'.1
  · exact h'.2 p hc h.1

/-- **A write with a coherence predecessor has a coherence-immediate one** in a well-formed graph,
whose events are finitely many. -/
theorem exists_coImm (hW : G.Wf) {w0 w : Eid} (h : G.co w0 w) : ∃ p, G.CoImm p w := by
  classical
  let r : Rel := fun a b => G.co a b ∧ G.co b w
  have hac : Acyclic r := by
    intro a ha
    have : ∀ x y, Relation.TransGen r x y → G.co x y := by
      intro x y hxy
      induction hxy with
      | single h1 => exact h1.1
      | tail _ h2 ih => exact hW.co_trans _ _ _ ih h2.1
    exact hW.co_irrefl a (this a a ha)
  let S := G.events.filter fun x => decide (G.co x w)
  have hS : ∀ a b, r a b → b ∈ S := fun a b hab =>
    List.mem_filter.mpr ⟨(mem_events b).mpr (mem_of_isW (hW.co_dom a b hab.1).2.1),
      decide_eq_true hab.2⟩
  have h0 : w0 ∈ S := List.mem_filter.mpr ⟨(mem_events w0).mpr (mem_of_isW (hW.co_dom w0 w h).1),
    decide_eq_true h⟩
  obtain ⟨p, hp, hmax⟩ := exists_maximal r S hS hac w0 h0
  exact ⟨p, of_decide_eq_true (List.mem_filter.mp hp).2, fun x hpx hxw => hmax x ⟨hpx, hxw⟩⟩

/-! ## The updates that read no write, and the graph where they read their predecessors -/

variable (G)

/-- **An update that reads no write and does not race** (`racy`). -/
def UpdNone (racy : Eid → Prop) (u : Eid) : Prop := G.has Lab.isU u ∧ G.rf u = none ∧ ¬ racy u

open Classical in
/-- **The source of an event in `readPred`**: the coherence-immediate predecessor of an update that
reads no write and does not race, when it has one; every other event's own. -/
noncomputable def predSrc (racy : Eid → Prop) (e : Eid) : Option Eid :=
  if h : G.UpdNone racy e ∧ ∃ p, G.CoImm p e then some h.2.choose else G.rf e

/-- **The graph where every update that reads no write and does not race reads its
coherence-immediate predecessor**, all at once; labels, coherence and every other source
unchanged. -/
noncomputable def readPred (racy : Eid → Prop) : Graph Md X V O := { G with rf := G.predSrc racy }

/-- **Updates that read no write see their predecessors** (docs: bindings, "What a binding is"): for
every update `u` that reads no write, does not race (`racy G`) and has a coherence-immediate
predecessor, no other write to `u`'s location happens before `u` (under `hbOf`) in the graph where
every such update reads its predecessor (`readPred`). -/
def UpdNoneOk (hbOf : Graph Md X V O → Rel) (racy : Graph Md X V O → Eid → Prop) : Prop :=
  ∀ u p, G.UpdNone (racy G) u → G.CoImm p u → ∀ w, w ≠ u → G.isW w → G.sameLoc w u →
    ¬ hbOf (G.readPred (racy G)) w u

/-- **The racing reads under `hbOf`**: the race rule's (`Graph.RacyRead`), races measured in each
graph with its own happens-before; the rule's usual second argument
(`G.UpdNoneOk hbOf (racyOf hbOf)`). -/
abbrev racyOf [ModeClass Md] (hbOf : Graph Md X V O → Rel) (H : Graph Md X V O) : Eid → Prop :=
  H.RacyRead (hbOf H)

variable {G} {racy : Eid → Prop}

@[simp] theorem readPred_thr : (G.readPred racy).thr = G.thr := rfl
@[simp] theorem readPred_lab : (G.readPred racy).lab = G.lab := rfl
@[simp] theorem readPred_co : (G.readPred racy).co = G.co := rfl
theorem readPred_rf : (G.readPred racy).rf = G.predSrc racy := rfl

/-- An update that reads no write and does not race is an event that reads and writes. -/
theorem UpdNone.isR_isW {u : Eid} (h : G.UpdNone racy u) : G.isR u ∧ G.isW u := by
  obtain ⟨l, hl, hU⟩ := h.1
  exact ⟨⟨l, hl, by cases l <;> simp_all [Lab.isU, Lab.isR]⟩,
    ⟨l, hl, by cases l <;> simp_all [Lab.isU, Lab.isW]⟩⟩

/-- **Such an update reads its coherence-immediate predecessor in `readPred`**, in a well-formed
graph. -/
theorem readPred_rf_of (hW : G.Wf) {u p : Eid} (hu : G.UpdNone racy u) (hp : G.CoImm p u) :
    (G.readPred racy).rf u = some p := by
  have h : G.UpdNone racy u ∧ ∃ p, G.CoImm p u := ⟨hu, p, hp⟩
  rw [readPred_rf, predSrc, dite_eq_left h]
  exact congrArg some (CoImm.unique hW h.2.choose_spec hp)

/-- **Every other event keeps its source in `readPred`.** -/
theorem readPred_rf_off {e : Eid} (h : ∀ p, G.UpdNone racy e → ¬ G.CoImm p e) :
    (G.readPred racy).rf e = G.rf e := by
  have h' : ¬ (G.UpdNone racy e ∧ ∃ p, G.CoImm p e) := fun ⟨hu, p, hp⟩ => h p hu hp
  simp only [readPred_rf, predSrc, h', dite_false]

/-- **`readPred` is the graph with the sources `f`**, when `f` gives each update that reads no
write, does not race and has a coherence-immediate predecessor that predecessor, and every other
event its own source. -/
theorem readPred_eq {f : Eid → Option Eid}
    (hon : ∀ u p, G.UpdNone racy u → G.CoImm p u → f u = some p)
    (hoff : ∀ e, (∀ p, G.UpdNone racy e → ¬ G.CoImm p e) → f e = G.rf e) :
    G.readPred racy = { G with rf := f } := by
  unfold readPred
  congr 1
  funext e
  unfold predSrc
  split
  · next h => exact (hon e _ h.1 h.2.choose_spec).symm
  · next h => exact (hoff e fun p hu hp => h ⟨hu, p, hp⟩).symm

/-! ## It reads only events -/

/-- **The rule reads only events** (labels, reads-from and coherence) when its happens-before and
its racing reads do. -/
theorem readsEvents_updNoneOk {hbOf : Graph Md X V O → Rel} {racy : Graph Md X V O → Eid → Prop}
    (hhb : ∀ G H : Graph Md X V O, G.lab = H.lab → G.rf = H.rf → G.co = H.co → hbOf G = hbOf H)
    (hracy : ∀ G H : Graph Md X V O, G.lab = H.lab → G.rf = H.rf → G.co = H.co →
      racy G = racy H) :
    ReadsEvents fun G : Graph Md X V O => G.UpdNoneOk hbOf racy := by
  intro G H hl hr hc h u p hu hp w hne hw hwl hhw
  have hR := hracy G H hl hr hc
  have hU : ∀ e, H.UpdNone (racy H) e ↔ G.UpdNone (racy G) e := fun e => by
    simp only [UpdNone, Graph.has, hl, hr, hR]
  have hI : ∀ a b, H.CoImm a b ↔ G.CoImm a b := fun a b => by simp only [CoImm, hc]
  have hsrc : H.predSrc (racy H) = G.predSrc (racy G) := by
    funext e
    unfold predSrc
    by_cases h1 : G.UpdNone (racy G) e ∧ ∃ p, G.CoImm p e
    · have h2 : H.UpdNone (racy H) e ∧ ∃ p, H.CoImm p e :=
        ⟨(hU e).mpr h1.1, let ⟨p, hp⟩ := h1.2; ⟨p, (hI p e).mpr hp⟩⟩
      rw [dite_eq_left h1, dite_eq_left h2]
      have key : ∀ (P Q : Eid → Prop) (hP : ∃ p, P p) (hQ : ∃ p, Q p), P = Q →
          hP.choose = hQ.choose := by
        intro P Q hP hQ e; subst e; rfl
      exact congrArg some (key _ _ _ _ (funext fun p => propext (hI p e)))
    · have h2 : ¬ (H.UpdNone (racy H) e ∧ ∃ p, H.CoImm p e) := fun ⟨a, p, hp⟩ =>
        h1 ⟨(hU e).mp a, p, (hI p e).mp hp⟩
      rw [dite_eq_right h1, dite_eq_right h2, hr]
  have hP := hhb (G.readPred (racy G)) (H.readPred (racy H)) (by simp [hl]) (by
    simp only [readPred_rf, hsrc]) (by simp [hc])
  refine h u p ((hU u).mp hu) ((hI p u).mp hp) w hne (by simpa only [Graph.isW, Graph.has, hl]
    using hw) (by simpa only [Graph.sameLoc, Graph.loc?, hl] using hwl) ?_
  rw [hP]; exact hhw

/-- **Racing reads read only labels**: a racing read of one graph is one of every graph with its
labels, under one happens-before. -/
theorem racyRead_congr [ModeClass Md] {G H : Graph Md X V O} (hl : G.lab = H.lab) (hb : Rel) :
    G.RacyRead hb = H.RacyRead hb := by
  funext r
  simp only [Graph.RacyRead, Graph.MaySee, Graph.Race, Graph.ApartRace, Graph.Apart,
    Graph.IsAtomic, Graph.isR, Graph.isW, Graph.has, Graph.sameLoc, Graph.loc?, hl]

/-- **The rule over RC11's happens-before, racing reads measured with it, reads only events.** -/
theorem readsEvents_updNoneOk_rc11 [ModeClass Md] [DecidableEq X] (rs : RE Md X V O) :
    ReadsEvents fun G : Graph Md X V O => G.UpdNoneOk (RC11.hb rs).den (racyOf (RC11.hb rs).den) :=
  readsEvents_updNoneOk (fun _ _ hl hr hc => RE.den_congr hl hr hc _)
    fun _ _ hl hr hc => by simp only [racyOf]; rw [RE.den_congr hl hr hc, racyRead_congr hl]

/-! ## On one thread -/

/-- **On a well-formed graph of one thread with no `po ; com` two-cycle, an update that reads no
write is first in coherence**: a write coherence-before it is after it in program order (a
coherence edge against program order) or before it (the update's from-read of it against program
order). -/
theorem not_co_of_oneThread (hW : G.Wf) (hpc : G.NoPoCom) {t : Nat}
    (h : ∀ e, G.mem e → e.tid = t) {u p : Eid} (hu : G.has Lab.isU u) (hnone : G.rf u = none)
    (hco : G.co p u) : False := by
  obtain ⟨hpW, huW, hl⟩ := hW.co_dom p u hco
  have huR : G.isR u := by
    obtain ⟨l, hl, hU⟩ := hu
    exact ⟨l, hl, by cases l <;> simp_all [Lab.isU, Lab.isR]⟩
  have hne : p ≠ u := fun e => hW.co_irrefl p (e ▸ hco)
  have hmp := mem_of_isW hpW
  have hmu := mem_of_isW huW
  have ht : p.tid = u.tid := (h p hmp).trans (h u hmu).symm
  have hi : p.idx ≠ u.idx := fun hi => hne (by cases p; cases u; simp_all)
  rcases Nat.lt_or_gt_of_ne hi with hi | hi
  · exact hpc p u (.single (poStep_iff_union.mpr (.inl ⟨ht, hi, hmu⟩)))
      (.inr (.inr (.inr ⟨Ne.symm hne, hnone, huR, hpW, sameLoc_symm hl⟩)))
  · exact hpc u p (.single (poStep_iff_union.mpr (.inl ⟨ht.symm, hi, hmp⟩))) (.inr (.inl hco))

/-- **The rule holds where every update that reads no write is first in coherence**, whatever its
happens-before and racing reads: it asks nothing there. -/
theorem UpdNoneOk.of_first {hbOf : Graph Md X V O → Rel} {racy : Graph Md X V O → Eid → Prop}
    (h : ∀ u, G.has Lab.isU u → G.rf u = none → ∀ w, ¬ G.co w u) : G.UpdNoneOk hbOf racy :=
  fun _ _ hu hp => absurd hp.1 (h _ hu.1 hu.2.1 _)

/-- **The rule holds on a well-formed graph of one thread with no `po ; com` two-cycle**, whatever
its happens-before and racing reads: there no update that reads no write has a coherence
predecessor (`not_co_of_oneThread`). -/
theorem UpdNoneOk.of_oneThread {hbOf : Graph Md X V O → Rel}
    {racy : Graph Md X V O → Eid → Prop} (hW : G.Wf) (hpc : G.NoPoCom) {t : Nat}
    (h : ∀ e, G.mem e → e.tid = t) : G.UpdNoneOk hbOf racy :=
  UpdNoneOk.of_first fun _ hu hn _ hco => not_co_of_oneThread hW hpc h hu hn hco

end Graph

end FVM.Concurrency
