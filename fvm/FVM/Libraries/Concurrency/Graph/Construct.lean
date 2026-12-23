import FVM.Libraries.Concurrency.Graph.Prefix

/-!
# Graph models and the step-by-step construction of consistent graphs

**Graph models.** A `GraphModel` is a consistency predicate on graphs with a happens-before
relation, with which a binding's race rule may measure races. Two class hypotheses carry the
construction theorem:
* `GraphModel.PorfAcyclic`: a consistent graph has no cycle of program order, reads-from and the
  causal edges (`po ∪ rf ∪ cau`, `Graph.porfc`), so none of `po ∪ rf` (`PorfAcyclic.porf`);
* `GraphModel.PrefixClosed`: a closed prefix (`PorfClosed`) of a consistent graph is consistent.
SC and split models are built on them (`Model`) (docs: graphs and models, "Graph models"; graphs
and models, "Closed prefixes and the construction").

**The construction.** `Built m G`: `G` is reached from a graph with no event by appending one
event at a time to the end of a thread, with well-formedness and `m.cons` checked on every
intermediate graph, and each new event added after everything it is related to: it has no
`po ∪ rf` successor in the graph it completes. So each read takes its source among the events
already present, a thread's events come after its synchronising `spawn`, and a `join` after the
joined thread's synchronising `spawn` and events. The initialising thread comes first only when
the graph says so (`InitFirst`): its events then precede every other event in program order. The
definition reads the construction backwards: `G` is built when `G.dropLast t` is built and the last
event of `t` is a `po ∪ rf` sink of `G`.

Theorems:
* `Built.wf_cons`: a built graph is well-formed and consistent (by construction);
* `Built.porf_acyclic`: a built graph has no `po ∪ rf` cycle, whatever the model;
* `drop_maximal`: in a consistent graph of a prefix-closed model, dropping any `po ∪ rf`-maximal
  event leaves a well-formed consistent graph, so any order extending `po ∪ rf` builds the graph;
* `built_iff_porf`: for a prefix-closed model, built ⇔ well-formed, consistent and with no
  `po ∪ rf` cycle;
* `built_iff`: for a prefix-closed porf-acyclic model, built ⇔ well-formed and consistent.

Extensibility (a consistent graph can always take the next read or write of a thread) is not
stated: `built_iff` describes a set of graphs, not a handler's progress, and without
extensibility a step-by-step handler can get stuck. For a new event that is a sink it is proved
once for every cat model whose axioms pass the sink theorem's bound (`Cat.cons_of_sink`; SC:
`SC.axs_leaves`), and for SC with what a language bound to it needs besides (`Model.Extension`).

**Credits.** `GraphModel.PrefixClosed` is the prefix-closedness of GenMC's graph models
(M. Kokologiannakis, A. Raad, V. Vafeiadis, "Model Checking for Weakly Consistent Libraries",
PLDI 2019, Def. 3.4) without blocking events, and the extensibility left to each model is theirs
(Def. 3.5) (docs: credits, "Graphs and models").
-/

namespace FVM.Concurrency
open Graph

variable {Md X V O : Type}

/-- A graph model: consistency and happens-before. -/
structure GraphModel (Md X V O : Type) where
  /-- the graphs the model accepts -/
  cons : Graph Md X V O → Prop
  /-- the model's happens-before on a graph, with which a binding's race rule may measure races -/
  hb : Graph Md X V O → Rel

namespace GraphModel

/-- Consistent graphs have no `po ∪ rf ∪ cau` cycle: the causal edges order events as program
order and reads-from do (docs: graphs and models, "The causal order"). -/
class PorfAcyclic (m : GraphModel Md X V O) : Prop where
  /-- a well-formed consistent graph has no cycle of program order, reads-from and the causal
  edges -/
  porfc : ∀ G : Graph Md X V O, G.Wf → m.cons G → Acyclic G.porfc

/-- A well-formed consistent graph has no `po ∪ rf` cycle. -/
theorem PorfAcyclic.porf {m : GraphModel Md X V O} [h : m.PorfAcyclic] (G : Graph Md X V O)
    (hw : G.Wf) (hc : m.cons G) : Acyclic G.porf :=
  Acyclic.mono (fun _ _ => .inl) (h.porfc G hw hc)

/-- A closed prefix of a consistent graph is consistent. -/
class PrefixClosed (m : GraphModel Md X V O) : Prop where
  /-- the restriction of a well-formed consistent graph to a `po ∪ rf`-closed prefix is
  consistent -/
  restrict : ∀ (G : Graph Md X V O) (n : Nat → Nat), G.Wf → G.PorfClosed n → m.cons G →
    m.cons (G.restrict n)

end GraphModel

/-! ## Finite acyclic relations have maximal elements -/

theorem countP_lt {α : Type} {l : List α} {p q : α → Bool}
    (hpq : ∀ x ∈ l, p x = true → q x = true) {x : α} (hx : x ∈ l) (hq : q x = true)
    (hp : p x = false) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.countP_cons]
    have hmono : l.countP p ≤ l.countP q :=
      List.countP_mono_left fun z hz => hpq z (List.mem_cons_of_mem _ hz)
    have hy := hpq y (List.mem_cons_self ..)
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hq, hp]; omega
    · have := ih (fun z hz => hpq z (List.mem_cons_of_mem _ hz)) hx
      cases hpy : p y <;> cases hqy : q y <;> simp_all <;> omega

/-- Every element of a finite set closed under an acyclic relation lies below a maximal one; in
particular a nonempty such set has an element with no successor. -/
theorem exists_maximal (r : Rel) (S : List Eid) (hS : ∀ a b, r a b → b ∈ S) (hac : Acyclic r)
    (a : Eid) (ha : a ∈ S) : ∃ e ∈ S, ∀ b, ¬ r e b := by
  classical
  let f : Eid → Nat := fun x => S.countP fun b => decide (Relation.TransGen r x b)
  have key : ∀ x b, r x b → f b < f x := by
    intro x b hxb
    apply countP_lt (x := b)
    · intro c _ hc
      simp only [decide_eq_true_eq] at hc ⊢
      exact Relation.TransGen.trans (.single hxb) hc
    · exact hS x b hxb
    · simpa using Relation.TransGen.single hxb
    · simpa using hac b
  have : ∀ k a, a ∈ S → f a ≤ k → ∃ e ∈ S, ∀ b, ¬ r e b := by
    intro k
    induction k with
    | zero => intro a ha hk; exact ⟨a, ha, fun b hab => by have := key a b hab; omega⟩
    | succ k ih =>
      intro a ha hk
      by_cases h : ∃ b, r a b
      · obtain ⟨b, hab⟩ := h
        exact ih b (hS a b hab) (by have := key a b hab; omega)
      · exact ⟨a, ha, fun b hb => h ⟨b, hb⟩⟩
  exact this _ a ha (Nat.le_refl _)

/-- A path that ends away from a sink `e` never visits `e`. -/
theorem transGen_avoid {r : Rel} {e a b : Eid} (hsink : ∀ x, ¬ r e x)
    (h : Relation.TransGen r a b) (hb : b ≠ e) :
    Relation.TransGen (fun x y => r x y ∧ x ≠ e ∧ y ≠ e) a b := by
  induction h with
  | single h1 => exact .single ⟨h1, fun hx => hsink _ (hx ▸ h1), hb⟩
  | tail _ h2 ih =>
    rename_i c _ _
    have hc : c ≠ e := fun hc => hsink _ (hc ▸ h2)
    exact .tail (ih hc) ⟨h2, hc, hb⟩

theorem transGen_head {r : Rel} {a b : Eid} (h : Relation.TransGen r a b) : ∃ c, r a c := by
  induction h with
  | single h1 => exact ⟨_, h1⟩
  | tail _ _ ih => exact ih

theorem transGen_last {r : Rel} {a b : Eid} (h : Relation.TransGen r a b) : ∃ c, r c b := by
  cases h with
  | single h1 => exact ⟨_, h1⟩
  | tail _ h2 => exact ⟨_, h2⟩

/-! ## The construction -/

/-- `G` is built from a graph with no event, one event at a time, each new event a `po ∪ rf`
sink of the graph it completes, checking `Wf` and `m.cons` on every graph. -/
inductive Built (m : GraphModel Md X V O) : Graph Md X V O → Prop
  /-- a well-formed consistent graph with no event -/
  | empty {G : Graph Md X V O} : G.size = 0 → G.Wf → m.cons G → Built m G
  /-- a well-formed consistent graph whose last event of thread `t` is a `po ∪ rf` sink, built
  from the graph without it -/
  | add {G : Graph Md X V O} (t : Nat) : 0 < G.len t → Built m (G.dropLast t) →
      (∀ b, ¬ G.porfStep (G.lastOf t) b) → G.Wf → m.cons G → Built m G

variable {m : GraphModel Md X V O}

theorem Built.wf_cons {G : Graph Md X V O} (h : Built m G) : G.Wf ∧ m.cons G := by
  cases h with
  | empty _ hw hc => exact ⟨hw, hc⟩
  | add _ _ _ _ hw hc => exact ⟨hw, hc⟩

/-- The edges of `G` that avoid the last event of `t` are edges of `G.dropLast t`. -/
theorem porfStep_dropLast {G : Graph Md X V O} {t : Nat} (hG : G.Wf) {x y : Eid}
    (h : G.porfStep x y) (hx : x ≠ G.lastOf t) (hy : y ≠ G.lastOf t) :
    (G.dropLast t).porfStep x y :=
  have hm := mem_of_porfStep hG h
  porfStep_of_kept h ⟨hm.1, lt_lensDrop hm.1 hx⟩ ⟨hm.2, lt_lensDrop hm.2 hy⟩

/-- Built graphs have no `po ∪ rf` cycle, whatever the model. -/
theorem Built.porfStep_acyclic {G : Graph Md X V O} (h : Built m G) : Acyclic G.porfStep := by
  induction h with
  | empty hs hw _ =>
    intro a ha
    obtain ⟨c, hc⟩ := transGen_last ha
    exact size_eq_zero hs a (mem_of_porfStep hw hc).2
  | @add G t _ _ hsink hw _ ih =>
    intro a ha
    have hae : a ≠ G.lastOf t := by
      rintro rfl; obtain ⟨c, hc⟩ := transGen_head ha; exact hsink c hc
    apply ih a
    exact transGen_mono (fun x y hxy => porfStep_dropLast hw hxy.1 hxy.2.1 hxy.2.2)
      (transGen_avoid hsink ha hae)

theorem Built.porf_acyclic {G : Graph Md X V O} (h : Built m G) : Acyclic G.porf :=
  acyclic_porf_iff.mpr h.porfStep_acyclic

/-- Dropping a `po ∪ rf`-maximal event of a consistent graph: it is the last of its thread, and
what remains is a closed prefix, so it is well-formed and consistent. -/
theorem drop_maximal [m.PrefixClosed] {G : Graph Md X V O} (hG : G.Wf) (hc : m.cons G) {e : Eid}
    (he : G.mem e) (hmax : ∀ b, ¬ G.porfStep e b) :
    e = G.lastOf e.tid ∧ (G.dropLast e.tid).Wf ∧ m.cons (G.dropLast e.tid) := by
  have hlast : e = G.lastOf e.tid := by
    have hlt := (mem_iff e).mp he
    have : ¬ e.idx + 1 < G.len e.tid := fun h =>
      hmax ⟨e.tid, e.idx + 1⟩ (.inl (poStep_iff_union.mpr (.inl ⟨rfl, by simp, (mem_iff _).mpr h⟩)))
    cases e; simp [lastOf] at *; omega
  have hcl : G.PorfClosed (G.lensDrop e.tid) := by
    intro a b h _
    exact lt_lensDrop (mem_of_porfStep hG h).1 (fun ha => hmax b (hlast ▸ ha ▸ h))
  exact ⟨hlast, hG.restrict hcl.rfClosed, GraphModel.PrefixClosed.restrict G _ hG hcl hc⟩

/-- Completeness: a well-formed consistent graph of a prefix-closed model with no `po ∪ rf` cycle
is built. -/
theorem built_of_cons [m.PrefixClosed] : ∀ (k : Nat) (G : Graph Md X V O), G.size ≤ k → G.Wf →
    m.cons G → Acyclic G.porfStep → Built m G := by
  intro k
  induction k with
  | zero => intro G hs hw hc _; exact .empty (by omega) hw hc
  | succ k ih =>
    intro G hs hw hc hac
    by_cases h0 : G.size = 0
    · exact .empty h0 hw hc
    obtain ⟨a, ha⟩ := exists_mem_of_size h0
    obtain ⟨e, he, hmax⟩ := exists_maximal G.porfStep G.events
      (fun a b h => (mem_events b).mpr (mem_of_porfStep hw h).2) hac a ((mem_events a).mpr ha)
    have hem := (mem_events e).mp he
    obtain ⟨hlast, hDw, hDc⟩ := drop_maximal hw hc hem hmax
    have hpos : 0 < G.len e.tid := by have := (mem_iff e).mp hem; omega
    have hsz := size_dropLast hpos
    have hB := ih (G.dropLast e.tid) (by omega) hDw hDc
      (Acyclic.mono (porfStep_restrict _) hac)
    exact .add e.tid hpos hB (hlast ▸ hmax) hw hc

/-- For a prefix-closed model, the built graphs are exactly the well-formed consistent graphs
without a `po ∪ rf` cycle. -/
theorem built_iff_porf [m.PrefixClosed] (G : Graph Md X V O) :
    Built m G ↔ G.Wf ∧ m.cons G ∧ Acyclic G.porf :=
  ⟨fun h => ⟨h.wf_cons.1, h.wf_cons.2, h.porf_acyclic⟩,
   fun ⟨hw, hc, hac⟩ =>
    built_of_cons _ G (Nat.le_refl _) hw hc (acyclic_porf_iff.mp hac)⟩

/-- **The construction theorem**: for a prefix-closed porf-acyclic model, the built graphs are
exactly the well-formed consistent graphs. -/
theorem built_iff [m.PrefixClosed] [m.PorfAcyclic] (G : Graph Md X V O) :
    Built m G ↔ G.Wf ∧ m.cons G :=
  ⟨fun h => h.wf_cons,
   fun ⟨hw, hc⟩ => (built_iff_porf G).mpr ⟨hw, hc, GraphModel.PorfAcyclic.porf G hw hc⟩⟩

end FVM.Concurrency
