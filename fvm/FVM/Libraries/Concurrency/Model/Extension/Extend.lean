import FVM.Libraries.Concurrency.Model.Init
import FVM.Libraries.Concurrency.Model.Sink
import FVM.Libraries.Concurrency.Graph.Ext

/-!
# SC with initial values is extensible

`Graph.snoc G t l src` (`Graph.Ext`) appends the label `l` to thread `t`; the new event
(`Graph.next G t`) reads from `src` and, if it writes, is coherence-last at its location. When
nothing joins thread `t` and the new event is a read or an update from a coherence-maximal write at
its location (or a sourceless one reading the initial value when the location has no write), a
write, or a label with no location and no edge of its own, causal edges included (a fence or an
observable event) (`ExtOk`), the new event is a sink of the base
relations (`newSink_snoc`: reads-from, coherence and from-reads have no edge leaving it, and lie
inside the old ones off it) and of program order (`poSink_snoc`), so of every relation of SC
(`Model.Sink`, `SC.axs_leaves`). The axioms survive (`Cat.cons_of_sink`), values follow reads-from
and sourceless reads return the initial value (`valOk_snoc`, `initVal_snoc`), so an
`SC.splitInit`-consistent (`Model.Init`) well-formed graph stays one (`SC.snoc_pre_of_sink`,
`snoc_pre`), and every location has such a source (`exists_readSrc`). This is the extensibility a
decoder of SC needs: every request of a consistent partial run has a consistent answer (docs: graphs
and models, "Extension by a sink").

The join condition is needed: a `join t` makes every event of `t`, the new one included,
`po`-before it, so the new event would not be a sink. A pool never runs a joined thread (a join
waits for the thread to finish), so the logs it produces satisfy it.

**Credits.** Extensibility is that of GenMC's graph models (M. Kokologiannakis, A. Raad,
V. Vafeiadis, "Model Checking for Weakly Consistent Libraries", PLDI 2019, Def. 3.5) (docs:
credits, "Graphs and models").
-/

namespace FVM.Concurrency

open Graph RE

variable {Md X V O : Type}

/-! ## The extension stays SC-consistent -/

/-- The source of a read of `x` with value `v`, in `G`: a coherence-maximal write of `v` to `x`,
or none when `x` has no write and `v` is its initial value. -/
def ReadSrc (init : X → V) (G : Graph Md X V O) (x : X) (v : V) (src : Option Eid) : Prop :=
  (∃ w, src = some w ∧ G.isW w ∧ G.loc? w = some x ∧ (∀ b, ¬ G.co w b) ∧
    (G.lab w).bind Lab.wval? = some v) ∨
  (src = none ∧ (∀ w, G.isW w → G.loc? w ≠ some x) ∧ v = init x)

/-- **Every location has a source** in a well-formed graph: a coherence-maximal write (coherence
is acyclic on a finite graph), or none. -/
theorem exists_readSrc (init : X → V) {G : Graph Md X V O} (hw : G.Wf) (x : X) :
    ∃ v src, ReadSrc init G x v src := by
  classical
  by_cases hx : ∃ w, G.isW w ∧ G.loc? w = some x
  · obtain ⟨w₀, hw₀, hx₀⟩ := hx
    let r : Rel := fun a b => G.co a b ∧ G.loc? a = some x
    let S := G.events.filter fun e => decide (G.isW e ∧ G.loc? e = some x)
    have hS : ∀ a b, r a b → b ∈ S := fun a b ⟨hab, hax⟩ => by
      obtain ⟨_, hb, y, hy1, hy2⟩ := hw.co_dom a b hab
      rw [hax] at hy1; cases hy1
      simp [S, (mem_events b).mpr (mem_of_has hb), hb, hy2]
    have hac : Acyclic r := by
      intro a ha
      have : G.co a a := by
        have h2 : ∀ b c, Relation.TransGen r b c → G.co b c := by
          intro b c h
          induction h with
          | single h1 => exact h1.1
          | tail _ h2 ih => exact hw.co_trans _ _ _ ih h2.1
        exact h2 a a ha
      exact hw.co_irrefl a this
    obtain ⟨w, hwS, hmax⟩ := exists_maximal r S hS hac w₀
      (by simp [S, (mem_events w₀).mpr (mem_of_has hw₀), hw₀, hx₀])
    simp only [S, List.mem_filter, decide_eq_true_eq] at hwS
    obtain ⟨_, hW, hwx⟩ := hwS
    obtain ⟨lw, hlw, hWl⟩ := hW
    cases hv : lw.wval? with
    | none => cases lw <;> simp_all [Lab.isW, Lab.wval?]
    | some v =>
      exact ⟨v, some w, .inl ⟨w, rfl, ⟨lw, hlw, hWl⟩, hwx, fun b hb => hmax b ⟨hb, hwx⟩,
        by simp [hlw, hv]⟩⟩
  · exact ⟨init x, none, .inr ⟨rfl, fun w h1 h2 => hx ⟨w, h1, h2⟩, rfl⟩⟩

/-- What the extension needs of the new label and its source: a read or an update of `x` from a
source (`ReadSrc`), a write to `x` with no source, or a label with no location and no edge, causal
edges included, of its own (a fence or an observable event) with no source. An unordered spawn, a
detach, and an arrival or a drop that orders nothing may start a causal edge into the graph
(`not_cauSrc`). An update is allowed: reading the coherence-maximal write and
becoming coherence-last, it is still a sink, since from-reads relates no event to itself. -/
structure ExtOk (init : X → V) (G : Graph Md X V O) (l : Lab Md X V O) (x : X)
    (src : Option Eid) : Prop where
  /-- the label accesses `x`, or no location -/
  loc : l.loc? = none ∨ l.loc? = some x
  /-- the label is no synchronising creation of a thread -/
  not_spawn : ∀ u, l ≠ .spawn u
  /-- the label waits for no thread -/
  not_join : ∀ u, l ≠ .join u
  /-- the label is no failed join -/
  not_bad : ∀ u, l ≠ .early u ∧ l ≠ .rejoin u
  /-- the label is no synchronising barrier arrival, and no leave -/
  not_bar : ∀ β n, l ≠ .arrive β n ∧ ∀ d, l ≠ .leave β n d
  /-- the label is no synchronising drop -/
  not_drop : ∀ β n, l ≠ .drop β n .sync := by intro _ _ h; cases h
  /-- no causal edge may leave the label: it is no unsynchronised spawn, detach, or
  unsynchronised arrival or drop -/
  not_cauSrc : l.cauSrc = false := by rfl
  /-- a source is a write to `x`, last in its coherence order, whose value the label reads -/
  src_some : ∀ w, src = some w → l.isR = true ∧ G.isW w ∧ G.loc? w = some x ∧
    (∀ b, ¬ G.co w b) ∧ (G.lab w).bind Lab.wval? = l.rval?
  /-- a reading label with no source reads `x`'s initial value, and the graph has no write to
  `x` -/
  src_none : src = none → l.isR = true → (∀ w, G.isW w → G.loc? w ≠ some x) ∧
    l.rval? = some (init x)

theorem ExtOk.write {init : X → V} {G : Graph Md X V O} (m : Md) (x : X) (v : V) :
    ExtOk init G (.wr m x v) x none where
  loc := .inr rfl
  not_spawn _ h := by cases h
  not_join _ h := by cases h
  not_bad _ := ⟨fun h => (by cases h), fun h => (by cases h)⟩
  not_bar _ _ := ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
  src_some _ h := by cases h
  src_none _ h := by cases h

theorem ExtOk.read {init : X → V} {G : Graph Md X V O} {m : Md} {x : X} {v : V}
    {src : Option Eid} (h : ReadSrc init G x v src) : ExtOk init G (.rd m x v) x src where
  loc := .inr rfl
  not_spawn _ h := by cases h
  not_join _ h := by cases h
  not_bad _ := ⟨fun h => (by cases h), fun h => (by cases h)⟩
  not_bar _ _ := ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
  src_some w hw := by
    rcases h with ⟨w', rfl, h1, h2, h3, h4⟩ | ⟨rfl, _⟩
    · cases hw; exact ⟨rfl, h1, h2, h3, h4⟩
    · cases hw
  src_none hs _ := by
    rcases h with ⟨w', rfl, _⟩ | ⟨_, h1, h2⟩
    · cases hs
    · exact ⟨h1, by rw [h2]; rfl⟩

/-- A reading label of an extension accesses `x`. -/
theorem ExtOk.loc_of_isR {init : X → V} {G : Graph Md X V O} {l : Lab Md X V O} {x : X}
    {src : Option Eid} (h : ExtOk init G l x src) (hR : l.isR = true) : l.loc? = some x :=
  h.loc.resolve_left fun hn => by cases l <;> simp_all [Lab.loc?, Lab.isR]

/-- A writing label of an extension accesses `x`. -/
theorem ExtOk.loc_of_isW {init : X → V} {G : Graph Md X V O} {l : Lab Md X V O} {x : X}
    {src : Option Eid} (h : ExtOk init G l x src) (hW : l.isW = true) : l.loc? = some x :=
  h.loc.resolve_left fun hn => by cases l <;> simp_all [Lab.loc?, Lab.isW]

section Ext

variable {init : X → V} {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O} {x : X} {src : Option Eid}

open Graph

theorem co_snoc_out (hw : G.Wf) (b : Eid) : ¬ (G.snoc t l src).co (G.next t) b := by
  rintro (h1 | ⟨_, _, h1, _⟩)
  · exact not_mem_next (mem_of_isW (hw.co_dom _ _ h1).1)
  · exact not_mem_next (mem_of_isW h1)

theorem co_snoc {a b : Eid} (hab : (G.snoc t l src).co a b) : G.co a b ∨ b = G.next t :=
  hab.imp id fun h => h.1

theorem rf_snoc {a b : Eid} (hab : (G.snoc t l src).rfE a b) : G.rfE a b ∨ b = G.next t := by
  by_cases hb : b = G.next t
  · exact .inr hb
  · exact .inl (by simpa [Graph.rfE, rf_snoc_ne hb] using hab)

theorem rf_snoc_out (hw : G.Wf) (h : ExtOk init G l x src) (b : Eid) :
    ¬ (G.snoc t l src).rfE (G.next t) b := by
  intro hb
  unfold Graph.rfE at hb
  by_cases hbn : b = G.next t
  · rw [hbn, rf_snoc_next] at hb
    exact not_mem_next (mem_of_isW (h.src_some _ hb).2.1)
  · rw [rf_snoc_ne hbn] at hb
    exact not_mem_next (mem_of_rf hw hb).2

theorem fr_snoc (h : ExtOk init G l x src) {a b : Eid}
    (hab : (G.snoc t l src).fr a b) : G.fr a b ∨ b = G.next t := by
  obtain ⟨hne, w0, h0, hco⟩ := hab
  by_cases hb : b = G.next t
  · exact .inr hb
  have hco' : G.co w0 b := by rcases hco with hco | hco; exact hco; exact absurd hco.1 hb
  by_cases ha : a = G.next t
  · rw [ha, rf_snoc_next] at h0
    exact absurd hco' ((h.src_some _ h0).2.2.2.1 b)
  · rw [rf_snoc_ne ha] at h0
    exact .inl ⟨hne, w0, h0, hco'⟩

theorem not_fr_snoc_next (hw : G.Wf) (h : ExtOk init G l x src) (b : Eid) :
    ¬ (G.snoc t l src).fr (G.next t) b := by
  intro hb
  rcases fr_snoc h hb with h1 | h1
  · exact not_mem_next (mem_of_rf hw h1.2.choose_spec.1).1
  · exact hb.1 h1.symm

theorem frNone_snoc (h : ExtOk init G l x src) {a b : Eid} (hab : (G.snoc t l src).frNone a b) :
    G.frNone a b ∨ b = G.next t := by
  obtain ⟨hne, hn, hR, hW, hl⟩ := hab
  by_cases hb : b = G.next t
  · exact .inr hb
  rw [isW_snoc_ne hb] at hW
  by_cases ha : a = G.next t
  · subst ha
    rw [rf_snoc_next] at hn
    have hRl : l.isR = true := has_snoc_next.mp hR
    obtain ⟨y, hy1, hy2⟩ := hl
    rw [loc_snoc_next, h.loc_of_isR hRl] at hy1; cases hy1
    rw [loc_snoc_ne hb] at hy2
    exact absurd hy2 ((h.src_none hn hRl).1 b hW)
  · rw [rf_snoc_ne ha] at hn
    rw [isR_snoc_ne ha] at hR
    exact .inl ⟨hne, hn, hR, hW, (sameLoc_snoc_ne ha hb).mp hl⟩

theorem not_frNone_snoc_next (h : ExtOk init G l x src) (b : Eid) :
    ¬ (G.snoc t l src).frNone (G.next t) b := fun hb => by
  rcases frNone_snoc h hb with h1 | h1
  · exact not_mem_next (mem_of_has h1.2.2.1)
  · exact hb.1 h1.symm

theorem wf_snoc (hw : G.Wf) (h : ExtOk init G l x src) : (G.snoc t l src).Wf where
  rf_dom r w hrw := by
    by_cases hr : r = G.next t
    · subst hr
      rw [rf_snoc_next] at hrw
      obtain ⟨hR, hW, hx, _⟩ := h.src_some w hrw
      have hwn := ne_next (t := t) (mem_of_isW hW)
      refine ⟨has_snoc_next.mpr hR, (has_snoc_ne hwn).mpr hW, x, ?_, ?_⟩
      · rw [loc_snoc_next, h.loc_of_isR hR]
      · rw [loc_snoc_ne hwn, hx]
    · rw [rf_snoc_ne hr] at hrw
      obtain ⟨hR, hW, hl⟩ := hw.rf_dom r w hrw
      have hwn := ne_next (t := t) (mem_of_isW hW)
      exact ⟨(has_snoc_ne hr).mpr hR, (has_snoc_ne hwn).mpr hW, (sameLoc_snoc_ne hr hwn).mpr hl⟩
  co_dom a b hab := by
    rcases hab with hab | ⟨rfl, hWl, hWa, hla⟩
    · obtain ⟨hWa, hWb, hl⟩ := hw.co_dom a b hab
      have ha := ne_next (t := t) (mem_of_isW hWa)
      have hb := ne_next (t := t) (mem_of_isW hWb)
      exact ⟨(has_snoc_ne ha).mpr hWa, (has_snoc_ne hb).mpr hWb, (sameLoc_snoc_ne ha hb).mpr hl⟩
    · have ha := ne_next (t := t) (mem_of_isW hWa)
      refine ⟨(has_snoc_ne ha).mpr hWa, has_snoc_next.mpr hWl, x, ?_, ?_⟩
      · rw [loc_snoc_ne ha, hla, h.loc_of_isW hWl]
      · rw [loc_snoc_next, h.loc_of_isW hWl]
  co_irrefl a ha := by
    rcases ha with ha | ⟨rfl, _, hWa, _⟩
    · exact hw.co_irrefl a ha
    · exact not_mem_next (mem_of_isW hWa)
  co_trans a b c hab hbc := by
    rcases hbc with hbc | ⟨rfl, hWl, hWb, hlb⟩
    · rcases hab with hab | ⟨rfl, _, hWb, _⟩
      · exact .inl (hw.co_trans a b c hab hbc)
      · exact absurd (hw.co_dom _ _ hbc).1 (fun h' => not_mem_next (mem_of_isW h'))
    · rcases hab with hab | ⟨rfl, _, hWb', _⟩
      · obtain ⟨hWa, _, y, hy1, hy2⟩ := hw.co_dom a b hab
        exact .inr ⟨rfl, hWl, hWa, by rw [hy1, ← hy2, hlb]⟩
      · exact absurd hWb (fun h' => not_mem_next (mem_of_isW h'))
  co_total a b ha hb hab hne := by
    by_cases han : a = G.next t
    · subst han
      have hbn : b ≠ G.next t := fun h' => hne h'.symm
      rw [isW_snoc_ne hbn] at hb
      obtain ⟨y, hy1, hy2⟩ := hab
      rw [loc_snoc_next] at hy1; rw [loc_snoc_ne hbn] at hy2
      exact .inr (.inr ⟨rfl, has_snoc_next.mp ha, hb, by rw [hy1, hy2]⟩)
    · by_cases hbn : b = G.next t
      · subst hbn
        rw [isW_snoc_ne han] at ha
        obtain ⟨y, hy1, hy2⟩ := hab
        rw [loc_snoc_ne han] at hy1; rw [loc_snoc_next] at hy2
        exact .inl (.inr ⟨rfl, has_snoc_next.mp hb, ha, by rw [hy1, hy2]⟩)
      · rw [isW_snoc_ne han] at ha; rw [isW_snoc_ne hbn] at hb
        exact (hw.co_total a b ha hb ((sameLoc_snoc_ne han hbn).mp hab) hne).imp .inl .inl

/-- **The extension's new event is a sink of the base relations.** -/
theorem newSink_snoc (hw : G.Wf) (h : ExtOk init G l x src) :
    NewSink G (G.snoc t l src) (G.next t) where
  lab _ ha := lab_snoc_ne ha
  rf _ _ _ hb hab := (rf_snoc hab).resolve_right hb
  co _ _ _ hb hab := (co_snoc hab).resolve_right hb
  fr _ _ _ hb hab := (fr_snoc h hab).resolve_right hb
  frNone _ _ _ hb hab := (frNone_snoc h hab).resolve_right hb
  rf_out := rf_snoc_out hw h
  co_out := co_snoc_out hw
  fr_out := not_fr_snoc_next hw h
  frNone_out := not_frNone_snoc_next h

/-- **The extension's new event is a sink of program order**, on a thread no event joins. -/
theorem poSink_snoc (hlive : ∀ a, G.lab a ≠ some (.join t)) (h : ExtOk init G l x src) :
    PoSink (G.snoc t l src) (G.next t) where
  last b hb ht := by
    rcases mem_snoc.mp hb with hb | rfl
    · have := (mem_iff b).mp hb
      simp only [Graph.next] at ht ⊢; rw [ht] at this; omega
    · exact Nat.le_refl _
  not_spawn u hu := h.not_spawn u (Option.some.inj (lab_snoc_next ▸ hu))
  not_joined b hb := by
    by_cases hbn : b = G.next t
    · subst hbn; rw [lab_snoc_next] at hb; exact h.not_join _ (Option.some.inj hb)
    · rw [lab_snoc_ne hbn] at hb; exact hlive b hb
  not_bad := not_badE_of_lab lab_snoc_next (fun u => (h.not_bad u).1) h.not_join
  not_bar := not_barE_of_lab lab_snoc_next (fun β n => (h.not_bar β n).1) h.not_drop
  not_cau := Graph.not_cau_of_lab lab_snoc_next h.not_cauSrc

/-- Values follow reads-from in the extension. -/
theorem valOk_snoc (hw : G.Wf) (hv : G.ValOk) (h : ExtOk init G l x src) :
    (G.snoc t l src).ValOk := by
  intro r w hrw
  by_cases hr : r = G.next t
  · subst hr
    rw [rf_snoc_next] at hrw
    obtain ⟨_, hW, _, _, hval⟩ := h.src_some w hrw
    rw [lab_snoc_next, lab_snoc_of_mem (mem_of_isW hW), hval]; rfl
  · rw [rf_snoc_ne hr] at hrw
    rw [lab_snoc_ne hr, lab_snoc_of_mem (mem_of_rf hw hrw).2]
    exact hv r w hrw

/-- Sourceless reads return the initial value in the extension. -/
theorem initVal_snoc (hi : G.InitVal init) (h : ExtOk init G l x src) :
    (G.snoc t l src).InitVal init := by
  intro r y v hrf hloc hval
  by_cases hr : r = G.next t
  · subst hr
    rw [rf_snoc_next] at hrf
    rw [lab_snoc_next] at hval
    have hR : l.isR = true := by cases l <;> simp_all [Lab.rval?, Lab.isR]
    obtain ⟨_, hl0⟩ := h.src_none hrf hR
    rw [loc_snoc_next, h.loc_of_isR hR] at hloc; cases hloc
    simp only [Option.bind_some, hl0, Option.some.injEq] at hval
    exact hval.symm
  · rw [rf_snoc_ne hr] at hrf; rw [loc_snoc_ne hr] at hloc; rw [lab_snoc_ne hr] at hval
    exact hi r y v hrf hloc hval

/-- **SC with initial values is extensible**, through the structural lemma: the new event is a
sink of SC's relations (`SC.axs_leaves`), so its axioms survive (`Cat.cons_of_sink`). -/
theorem SC.snoc_pre_of_sink (hw : G.Wf) (hc : (SC.splitInit init : SplitModel Md X V O).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (h : ExtOk init G l x src) :
    (SC.splitInit init : SplitModel Md X V O).pre (G.snoc t l src) :=
  ⟨Cat.cons_of_sink (newSink_snoc hw h) (SC.axs_leaves (poSink_snoc hlive h))
    (valOk_snoc hw hc.1.1 h) trivial hc.1, initVal_snoc hc.2 h⟩

/-- **SC with initial values is extensible**: appending to a thread no event joins a read or an
update from a coherence-maximal write (or of the initial value), a write coherence-last at its
location, or a fence, keeps a well-formed consistent graph well formed and consistent. -/
theorem snoc_pre (hw : G.Wf) (hc : (SC.splitInit init : SplitModel Md X V O).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (h : ExtOk init G l x src) :
    (G.snoc t l src).Wf ∧ (SC.splitInit init : SplitModel Md X V O).pre (G.snoc t l src) :=
  ⟨wf_snoc hw h, SC.snoc_pre_of_sink hw hc hlive h⟩

end Ext

end FVM.Concurrency
