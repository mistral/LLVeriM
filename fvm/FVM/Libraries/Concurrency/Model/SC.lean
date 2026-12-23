import FVM.Libraries.Concurrency.Model.Split

/-!
# Sequential consistency

SC as a cat model (as Dat3M's `sc.cat`; docs: graphs and models, "Sequential consistency"),
with one event per update (herd's `rmw` pair is one `upd` here): `acyclic (po ∪ rf ∪ co ∪ fr)`,
update atomicity and the causal axiom (`Cat.causalAx`; docs: graphs and models, "The causal
order"), which its order leaves to a separate axiom: the causal edges carry no visibility. It reads
no mode. Program order is the graph's, cross-thread edges included
(`RE.po`), and from-reads include those of sourceless reads (`RE.frAll`), so under
`Sourceless.anyValue` a sourceless read precedes every write to its location in the total order.
Dat3M is under the MIT licence (`fvm/LICENSES/Dat3M-MIT.txt`).

* `SC.cat`; porf-acyclic because `po ∪ rf` is inside the acyclic relation and the causal axiom
  keeps `po ∪ rf ∪ cau` acyclic with it (`SC.porfAcyclic`);
  prefix-closed as every cat model, so the construction theorem applies (`SC.built_iff`), and its
  split form is truncation-exact (`SC.truncExact`).
* `SC.sees_of_po`: a read sees every write to its location that precedes it in program order; in
  particular a write before a synchronising `spawn u` is seen by `u`, and a write of `u` after
  `join u`.
-/

namespace FVM.Concurrency
open Graph RE

variable {Md X V O : Type}

namespace SC

/-- **Sequential consistency.** -/
def cat : Cat Md X V O where
  axs := [.acyclic (union po com), .irrefl atomicity, Cat.causalAx]
  hb := plus (union po rf)

/-- the acyclic relation of SC -/
def ord : RE Md X V O := union po com

theorem po_sub_ord {G : Graph Md X V O} : Rel.Sub G.po ((ord : RE Md X V O).den G) :=
  fun _ _ h => .inl (den_po ▸ h)

theorem frAll_sub_ord {G : Graph Md X V O} : Rel.Sub (frAll.den G) ((ord : RE Md X V O).den G) :=
  fun _ _ h => .inr (.inr (.inr h))

theorem acyclic_of_cons {src : Sourceless} {G : Graph Md X V O} (h : cat.cons src G) :
    Acyclic ((ord : RE Md X V O).den G) :=
  h.2.2 (.acyclic ord) (by simp [cat, ord])

/-- SC is porf-acyclic. -/
instance porfAcyclic (src : Sourceless) : ((cat : Cat Md X V O).toModel src).PorfAcyclic :=
  Cat.porfAcyclic_of src cat ord (by simp [cat, ord]) (by simp [cat]) fun _ _ =>
    porf_sub po_sub_ord fun _ _ h => .inr (.inl h)

/-- **The construction theorem for SC.** -/
theorem built_iff (src : Sourceless) (G : Graph Md X V O) :
    Built ((cat : Cat Md X V O).toModel src) G ↔ G.Wf ∧ cat.cons src G :=
  FVM.Concurrency.built_iff G

/-- SC as a split model with no whole-run part. -/
abbrev split (src : Sourceless) : SplitModel Md X V O := .ofCat src cat trueFin

theorem truncExact (src : Sourceless) : (split src : SplitModel Md X V O).TruncExact :=
  SplitModel.truncExact_ofCat src cat

/-- **A write before a read in program order is visible to it**, thread-creation and join edges
included. -/
theorem sees_of_po {src : Sourceless} {G : Graph Md X V O} (hG : G.Wf) (hc : cat.cons src G)
    {r w : Eid} (hpo : G.po w r) (hr : G.isR r) (hw : G.isW w) (hl : G.sameLoc r w) :
    G.Sees r w := by
  have hac := acyclic_of_cons hc
  have hne : r ≠ w := by rintro rfl; exact hac r (.single (po_sub_ord _ _ hpo))
  refine hG.sees_of_not_fr hr hw hl hne (fun h => ?_) (fun h => ?_)
  · exact hac w (.tail (.single (po_sub_ord _ _ hpo)) (frAll_sub_ord _ _ (.inl h)))
  · exact hac w (.tail (.single (po_sub_ord _ _ hpo)) (frAll_sub_ord _ _ (.inr h)))

end SC

end FVM.Concurrency
