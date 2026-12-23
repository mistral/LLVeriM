import FVM.Libraries.Concurrency.Model.SC

/-!
# DRF-SC on one graph, from five laws of a race measure

The graph-level half of DRF-SC, for any order races are measured with (docs: bindings, "DRF-SC
for any race measure"). SC's cat model (`SC.cat`) asks that `po ∪ com` be acyclic, besides values,
sources and update atomicity. Let `po` be program order, `com` the communication relations
(`rf ∪ co ∪ fr`), `hb` the race measure, `sync` the events that may conflict unordered without a
race (every event that acts together with another among them), and `so` an order among them. If
1. `po` is inside `hb`;
2. every `com` edge is inside `hb`, or joins two `sync` events and is inside `so`;
3. `hb` is transitive and irreflexive;
4. `so` relates `sync` events only, and `hb` between two `sync` events is an `so` path;
5. `so` is acyclic,
then `po ∪ com` is acyclic (`DrfLaws.acyclic`), so a graph whose reads take their sources' values,
that meets the sourceless rule and keeps update atomicity and the causal axiom is SC-consistent
(`DrfLaws.sc_cons`).
Law 2 is the conjunction of race freedom (a `com` edge joins two `sync` events, or `hb` orders it
one way), coherence agreement (`hb` never runs against a `com` edge) and `so` containing the `com`
edges between `sync` events (`DrfLaws.ofParts`).

**The proof** is the argument of RC11's graph-level theorem
(`FVM.Libraries.Memory.Binding.DRF.Graph`), with RC11's happens-before and its partial SC order
replaced by any `hb` and `so`. The order `drfOrd hb so` (`hb`, or an `so` path with `hb` or nothing
at both ends) contains `po ∪ com` under the laws, is transitive and is irreflexive. No law mentions
the acyclicity of `po ∪ rf`: the graph-level half holds for models that allow load buffering, and
only the step from one graph to a program needs more (`FVM.Libraries.Memory.Binding.DRF.Lift`).

**What a measure must leave out.** A measure that is transitive and contains `rf ∪ co ∪ fr` makes
every well-formed graph race-free (`Graph.raceFreeR_of_com_sub`), so race freedom says nothing:
store buffering is then race-free, yet no measure meets the laws on it (`DrfLaws.acyclic`), and
graph-level DRF-SC fails for any model that allows it (`FVM.Tests.Memory.Binding.DRF.Lift`).

**Credits.** The argument is the graph-level step of RC11's DRF-SC (Lahav, Vafeiadis, Kang, Hur and
Dreyer, 2017), with the partial SC order `psc` as `so`; here over any race measure that meets the
five laws (docs: credits, "Bindings").
-/

namespace FVM.Memory.Binding

open FVM.Concurrency Graph RE

section Abstract
variable {α : Type}

theorem transGen_ends {r : α → α → Prop} {p : α → Prop} (hr : ∀ a b, r a b → p a ∧ p b)
    {a b : α} (h : Relation.TransGen r a b) : p a ∧ p b := by
  induction h with
  | single h => exact hr _ _ h
  | tail _ h ih => exact ⟨ih.1, (hr _ _ h).2⟩

/-- **The five laws of a race measure** `hb` on one graph, with program order `po`, communication
`com`, the events `sync` that may conflict unordered without a race and an order `so` among them
(docs: bindings, "DRF-SC for any race measure"). -/
structure DrfLaws (po com hb so : α → α → Prop) (sync : α → Prop) : Prop where
  /-- law 1: program order is inside the measure -/
  po_hb : ∀ a b, po a b → hb a b
  /-- law 2: a communication edge is inside the measure, or joins two `sync` events in `so` -/
  com_hb : ∀ a b, com a b → hb a b ∨ (sync a ∧ sync b ∧ so a b)
  /-- law 3: the measure is transitive -/
  hb_trans : ∀ a b c, hb a b → hb b c → hb a c
  /-- law 3: the measure is irreflexive -/
  hb_irrefl : ∀ a, ¬ hb a a
  /-- law 4: `so` relates `sync` events only -/
  so_sync : ∀ a b, so a b → sync a ∧ sync b
  /-- law 4: the measure between two `sync` events is an `so` path -/
  hb_so : ∀ a b, sync a → sync b → hb a b → Relation.TransGen so a b
  /-- law 5: `so` is acyclic -/
  so_acyclic : ∀ a, ¬ Relation.TransGen so a a

/-- **Law 2 from its three parts**: race freedom (a `com` edge joins two `sync` events, or `hb`
orders it), coherence agreement (`hb` never runs against a `com` edge), and `so` containing the
`com` edges between `sync` events. -/
theorem DrfLaws.ofParts {po com hb so : α → α → Prop} {sync : α → Prop}
    (po_hb : ∀ a b, po a b → hb a b)
    (raceFree : ∀ a b, com a b → (sync a ∧ sync b) ∨ hb a b ∨ hb b a)
    (cohAgree : ∀ a b, com a b → ¬ hb b a)
    (comSo : ∀ a b, com a b → sync a → sync b → so a b)
    (hb_trans : ∀ a b c, hb a b → hb b c → hb a c) (hb_irrefl : ∀ a, ¬ hb a a)
    (so_sync : ∀ a b, so a b → sync a ∧ sync b)
    (hb_so : ∀ a b, sync a → sync b → hb a b → Relation.TransGen so a b)
    (so_acyclic : ∀ a, ¬ Relation.TransGen so a a) : DrfLaws po com hb so sync where
  po_hb := po_hb
  com_hb a b h := by
    rcases raceFree a b h with ⟨hs, ht⟩ | h' | h'
    · exact .inr ⟨hs, ht, comSo a b h hs ht⟩
    · exact .inl h'
    · exact absurd h' (cohAgree a b h)
  hb_trans := hb_trans
  hb_irrefl := hb_irrefl
  so_sync := so_sync
  hb_so := hb_so
  so_acyclic := so_acyclic

/-- **The order of the proof**: `hb`, or an `so` path with `hb` or nothing at both ends. Under the
laws it contains `po ∪ com`, is transitive and is irreflexive. -/
def drfOrd (hb so : α → α → Prop) (a b : α) : Prop :=
  hb a b ∨ ∃ s t, (a = s ∨ hb a s) ∧ Relation.TransGen so s t ∧ (t = b ∨ hb t b)

namespace DrfLaws
variable {po com hb so : α → α → Prop} {sync : α → Prop}

theorem star_trans (h : DrfLaws po com hb so sync) {a b c : α} (h1 : a = b ∨ hb a b)
    (h2 : b = c ∨ hb b c) : a = c ∨ hb a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact .inr h1
    · exact .inr (h.hb_trans _ _ _ h1 h2)

/-- Two `so` paths joined by `hb` or nothing are one `so` path. -/
theorem join (h : DrfLaws po com hb so sync) {s t s' t' : α} (hst : Relation.TransGen so s t)
    (hts : t = s' ∨ hb t s') (hst' : Relation.TransGen so s' t') : Relation.TransGen so s t' := by
  rcases hts with rfl | hts
  · exact hst.trans hst'
  · exact (hst.trans (h.hb_so _ _ (transGen_ends h.so_sync hst).2
      (transGen_ends h.so_sync hst').1 hts)).trans hst'

theorem drfOrd_trans (h : DrfLaws po com hb so sync) {a b c : α} (h1 : drfOrd hb so a b)
    (h2 : drfOrd hb so b c) : drfOrd hb so a c := by
  rcases h1 with hab | ⟨s, t, hs, hst, ht⟩ <;> rcases h2 with hbc | ⟨s', t', hs', hst', ht'⟩
  · exact .inl (h.hb_trans _ _ _ hab hbc)
  · exact .inr ⟨s', t', h.star_trans (.inr hab) hs', hst', ht'⟩
  · exact .inr ⟨s, t, hs, hst, h.star_trans ht (.inr hbc)⟩
  · exact .inr ⟨s, t', hs, h.join hst (h.star_trans ht hs') hst', ht'⟩

theorem drfOrd_irrefl (h : DrfLaws po com hb so sync) (a : α) : ¬ drfOrd hb so a a := by
  rintro (haa | ⟨s, t, hs, hst, ht⟩)
  · exact h.hb_irrefl a haa
  · rcases h.star_trans ht hs with rfl | hts
    · exact h.so_acyclic _ hst
    · exact h.so_acyclic s (hst.trans
        (h.hb_so _ _ (transGen_ends h.so_sync hst).2 (transGen_ends h.so_sync hst).1 hts))

/-- Every `po ∪ com` path is in `drfOrd`. -/
theorem drfOrd_of_transGen (h : DrfLaws po com hb so sync) {a b : α}
    (hp : Relation.TransGen (fun x y => po x y ∨ com x y) a b) : drfOrd hb so a b := by
  have step : ∀ x y, (po x y ∨ com x y) → drfOrd hb so x y := fun x y hxy => by
    rcases hxy with hp | hc
    · exact .inl (h.po_hb _ _ hp)
    · rcases h.com_hb _ _ hc with hh | ⟨-, -, hs⟩
      · exact .inl hh
      · exact .inr ⟨x, y, .inl rfl, .single hs, .inl rfl⟩
  induction hp with
  | single hxy => exact step _ _ hxy
  | tail _ hxy ih => exact h.drfOrd_trans ih (step _ _ hxy)

/-- **DRF-SC on one graph, abstractly**: under the five laws, `po ∪ com` is acyclic. -/
theorem acyclic (h : DrfLaws po com hb so sync) (a : α) :
    ¬ Relation.TransGen (fun x y => po x y ∨ com x y) a a :=
  fun hp => h.drfOrd_irrefl a (h.drfOrd_of_transGen hp)

end DrfLaws

end Abstract

/-! ## On a graph -/

variable {Md X V O : Type}

/-- **DRF-SC on one graph**: a graph whose reads take their sources' values, which meets the
sourceless rule, update atomicity and the causal axiom, and whose program order and communication
meet the five laws for some measure, is SC-consistent. A weak model's own atomicity and causal
axioms give `hat` and `hca`. -/
theorem DrfLaws.sc_cons {src : Sourceless} {G : Graph Md X V O} {hb so : Rel} {sync : Eid → Prop}
    (hval : G.ValOk) (hsrc : src.ok G) (hat : Irrefl ((atomicity : RE Md X V O).den G))
    (hca : (Cat.causalAx : Ax Md X V O).holds G)
    (h : DrfLaws G.po ((com : RE Md X V O).den G) hb so sync) :
    (SC.cat : Cat Md X V O).cons src G := by
  refine ⟨hval, hsrc, fun ax hax => ?_⟩
  simp only [SC.cat, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl
  · intro a hp
    exact h.acyclic a (transGen_mono (fun x y hxy => by
      rcases hxy with hp | hc
      · exact .inl (den_po ▸ hp)
      · exact .inr hc) hp)
  · exact hat
  · exact hca

end FVM.Memory.Binding
