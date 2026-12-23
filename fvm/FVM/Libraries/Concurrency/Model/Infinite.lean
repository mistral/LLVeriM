import FVM.Libraries.Concurrency.Model.SC
import FVM.Libraries.Concurrency.Model.Init
import FVM.Libraries.Concurrency.Graph.Infinite

/-!
# The models on possibly infinite graphs

`ConsistentInf m G` (`Graph.Infinite`): `G` is well-formed and every well-formed closed finite
prefix of it satisfies `m` (docs: graphs and models, "Infinite graphs"). Two hypotheses on `m` make
it usable, and every cat model has both:
* consistent on graphs with no event (`Cat.cons_empty`), so `ConsistentInf (c.cons src)` is
  **admissible** (`Cat.adm_consistentInf`): if every graph of a chain is consistent, so is the
  chain's supremum;
* prefix-closed (`Cat.prefixClosed`) and reading only events (`Cat.readsEvents`: labels,
  reads-from and coherence), so on a finite graph `ConsistentInf` **is** the model
  (`Cat.consistentInf_ofGraph`).

For a split model the lift is `ConsistentInf pre ∧ finInf` (`SplitModel.InfCons`), where the
whole-run part `finInf` of a possibly infinite graph is the language's: it is not read off finite
prefixes. With `pre` a cat model the first conjunct is admissible (`SplitModel.adm_ofCat`) and on
a finite graph the lift is `pre ∧ fin` (`SplitModel.infCons_ofGraph`).

SC, instantiated: `SC.adm`. A cat model with initial values keeps its consistency on closed
prefixes and reads only events (`Cat.cons_restrict_init`, `Cat.readsEvents_init`). A liveness
condition (eventual visibility of a write) is not of this form and is not covered.
-/

open Lean.Order

namespace FVM.Concurrency
open Graph

variable {Md X V O : Type}

namespace RE

/-- An expression reads a graph only through its labels, reads-from and coherence. -/
theorem den_congr {G H : Graph Md X V O} (hl : G.lab = H.lab) (hr : G.rf = H.rf)
    (hc : G.co = H.co) : ∀ e : RE Md X V O, e.den G = e.den H
  | stat s => by simp only [den, hl]
  | rf => by funext a b; simp only [den, Graph.rfE, hr]
  | co => by simp only [den, hc]
  | fr => by funext a b; simp only [den, Graph.fr, hr, hc]
  | frNone => by
    funext a b
    simp only [den, Graph.frNone, Graph.isR, Graph.isW, Graph.has, Graph.sameLoc, Graph.loc?, hl,
      hr]
  | union a b => by simp only [den, den_congr hl hr hc a, den_congr hl hr hc b]
  | inter a b => by simp only [den, den_congr hl hr hc a, den_congr hl hr hc b]
  | seq a b => by simp only [den, den_congr hl hr hc a, den_congr hl hr hc b]
  | plus a => by simp only [den, den_congr hl hr hc a]
  | inv a => by simp only [den, den_congr hl hr hc a]

/-- On a well-formed graph with no event every expression is empty. -/
theorem den_empty {G : Graph Md X V O} (hG : G.Wf) (hm : ∀ e, ¬ G.mem e) :
    ∀ (e : RE Md X V O) (a b : Eid), ¬ e.den G a b
  | stat _, a, _, ⟨_, _, ha, _⟩ => hm a (mem_of_lab ha)
  | rf, _, b, h => hm b (mem_of_rf hG h).1
  | co, a, b, h => hm a (mem_of_has (hG.co_dom a b h).1)
  | fr, a, _, ⟨_, _, h, _⟩ => hm a (mem_of_rf hG h).1
  | frNone, a, _, ⟨_, _, h, _⟩ => hm a (mem_of_has h)
  | union x y, a, b, h => h.elim (den_empty hG hm x a b) (den_empty hG hm y a b)
  | inter x _, a, b, h => den_empty hG hm x a b h.1
  | seq x _, a, _, ⟨c, h, _⟩ => den_empty hG hm x a c h
  | plus x, a, _, h => let ⟨c, hc⟩ := transGen_head h; den_empty hG hm x a c hc
  | inv x, a, b, h => den_empty hG hm x b a h

end RE

theorem Ax.holds_empty {G : Graph Md X V O} (hG : G.Wf) (hm : ∀ e, ¬ G.mem e) :
    ∀ ax : Ax Md X V O, ax.holds G
  | .acyclic r => fun a h => let ⟨c, hc⟩ := transGen_head h; RE.den_empty hG hm r a c hc
  | .irrefl r => fun a h => RE.den_empty hG hm r a a h
  | .empty r => RE.den_empty hG hm r

namespace Cat

/-- A cat model accepts a well-formed graph with no event. -/
theorem cons_empty (src : Sourceless) (c : Cat Md X V O) {G : Graph Md X V O} (hG : G.Wf)
    (hm : ∀ e, ¬ G.mem e) : c.cons src G := by
  refine ⟨fun r w h => absurd (mem_of_rf hG h).1 (hm r), ?_,
    fun ax _ => Ax.holds_empty hG hm ax⟩
  cases src with
  | forbidden => exact fun r hr => absurd (mem_of_has hr) (hm r)
  | anyValue => trivial

/-- A cat model reads a graph only through its labels, reads-from and coherence. -/
theorem readsEvents (src : Sourceless) (c : Cat Md X V O) : ReadsEvents (c.cons src) := by
  intro G H hl hr hc h
  have hden := RE.den_congr hl hr hc
  refine ⟨fun r w hrw => ?_, ?_, fun ax hax => ?_⟩
  · have := h.1 r w (hr ▸ hrw); simpa only [hl] using this
  · cases src with
    | forbidden =>
      intro r hR
      have : G.isR r := by simpa only [Graph.isR, Graph.has, hl] using hR
      simpa only [hr] using h.2.1 r this
    | anyValue => trivial
  · have := h.2.2 ax hax
    cases ax <;> simpa only [Ax.holds, hden] using this

/-- **Consistency of possibly infinite graphs under a cat model is admissible.** -/
theorem adm_consistentInf (src : Sourceless) (c : Cat Md X V O) :
    admissible (ConsistentInf (c.cons src)) :=
  FVM.Concurrency.adm_consistentInf _ fun _ hW hm => cons_empty src c hW hm

/-- **On a well-formed finite graph, `ConsistentInf` of a cat model is the model.** -/
theorem consistentInf_ofGraph (src : Sourceless) (c : Cat Md X V O) (G : Graph Md X V O)
    (hW : G.Wf) : ConsistentInf (c.cons src) (IG.ofGraph G) ↔ c.cons src G :=
  FVM.Concurrency.consistentInf_ofGraph _ (Cat.prefixClosed src c).restrict
    (readsEvents src c) G hW

end Cat

namespace SplitModel

/-- Consistency of a possibly infinite graph under a split model: consistent under `pre` (every
well-formed closed finite prefix satisfies `pre`), and the whole-run condition `finInf`, which the
instance supplies. -/
def InfCons (s : SplitModel Md X V O) (finInf : IG Md X V O → Prop) (G : IG Md X V O) : Prop :=
  ConsistentInf s.pre G ∧ finInf G

/-- With `pre` a cat model, the `pre` part of the lift is admissible. -/
theorem adm_ofCat (src : Sourceless) (c : Cat Md X V O) (fin : Graph Md X V O → Prop) :
    admissible (ConsistentInf (ofCat src c fin).pre) :=
  Cat.adm_consistentInf src c

/-- On a well-formed finite graph the lift of a split model whose `pre` is a cat model is
`pre ∧ fin`, given a whole-run condition that agrees with `fin` on finite graphs. -/
theorem infCons_ofGraph (src : Sourceless) (c : Cat Md X V O) (fin : Graph Md X V O → Prop)
    (finInf : IG Md X V O → Prop)
    (hfin : ∀ H : Graph Md X V O, H.Wf → (finInf (IG.ofGraph H) ↔ fin H))
    (G : Graph Md X V O) (hW : G.Wf) :
    (ofCat src c fin).InfCons finInf (IG.ofGraph G) ↔ (ofCat src c fin).cons G := by
  unfold InfCons cons
  rw [hfin G hW]
  exact and_congr_left' (Cat.consistentInf_ofGraph src c G hW)

end SplitModel

/-! ## Cat models with initial values -/

/-- **A cat model with initial values keeps its consistency on closed prefixes**: its step-checked
part by `pre_restrict`, and it has no whole-run part. -/
theorem Cat.cons_restrict_init {init : X → V} {src : Sourceless} {c : Cat Md X V O}
    (G : Graph Md X V O) (k : Nat → Nat) (hW : G.Wf) (hk : G.PorfClosed k)
    (h : ((SplitModel.ofCat src c trueFin).withInit init).cons G) :
    ((SplitModel.ofCat src c trueFin).withInit init).cons (G.restrict k) :=
  ⟨((SplitModel.ofCat src c trueFin).withInit init).pre_restrict G k hW hk h.1, trivial⟩

/-- **A cat model with initial values reads only events**: labels, reads-from and coherence
(`Cat.readsEvents`, and the initial values through the labels and reads-from). -/
theorem Cat.readsEvents_init (init : X → V) (src : Sourceless) (c : Cat Md X V O) :
    ReadsEvents ((SplitModel.ofCat src c trueFin).withInit init).cons := by
  intro G H hl hr hc h
  refine ⟨⟨Cat.readsEvents src c G H hl hr hc h.1.1, fun r x v hrf hloc hv => ?_⟩, trivial⟩
  refine h.1.2 r x v (by rw [hr]; exact hrf) ?_ (by rw [hl]; exact hv)
  simpa only [Graph.loc?, hl] using hloc

/-! ## SC -/

theorem SC.adm (src : Sourceless) : admissible (ConsistentInf ((SC.cat : Cat Md X V O).cons src)) :=
  Cat.adm_consistentInf src _

end FVM.Concurrency
