import FVM.Libraries.Memory.Binding.DRF.Basic
import FVM.Libraries.Concurrency.Model.SC

/-!
# A sequentially consistent graph is RC11-consistent

Every SC-consistent graph is RC11-consistent, with either release sequence (`rc11_of_sc`,
`rc11_of_sc11`, `rc11_of_sc20`); Lahav, Vafeiadis, Kang, Hur and Dreyer (PLDI 2017) state it for
their model. Every relation RC11's axioms read is inside SC's acyclic order `po ∪ com` up to
closure: happens-before is a `po ∪ rf` path (`hb_porf`), the extended coherence order is a `com`
path, and the partial SC order is built from these, program order, coherence and from-reads.
So a cycle of any of them, or an edge of `hb ; eco?` from an event to itself, is a cycle of SC's
order; update atomicity is the same axiom in both models. No mode is read: the inclusion holds for
every graph, inside the fragment of the DRF-SC theorem or not.

With it, the DRF-SC theorem's conclusion is an equivalence on race-free graphs of the fragment
(`FVM.Libraries.Memory.Binding.DRF.Graph`): RC11 and SC accept the same ones.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] {G : Graph Md X V O}
  {rs : RE Md X V O}

namespace SC

open FVM.Concurrency.SC
/-- an edge of `r` is a loop or a path of SC's order -/
abbrev Ord? (G : Graph Md X V O) (a b : Eid) : Prop :=
  a = b ∨ Rel.plus ((ord : RE Md X V O).den G) a b

omit [ModeClass Md] [DecidableEq X] in
theorem plus_ord_of_porf {a b : Eid} (h : Rel.plus G.porf a b) :
    Rel.plus ((ord : RE Md X V O).den G) a b :=
  transGen_flatten (transGen_mono (fun _ _ h => h.elim (fun h => .single (po_sub_ord _ _ h))
    fun h => .single (.inr (.inl h))) h)

omit [DecidableEq X] in
theorem hb_sub_ord (hrs : rs.Back) {a b : Eid} (h : (RC11.hb rs).den G a b) :
    Rel.plus ((ord : RE Md X V O).den G) a b :=
  plus_ord_of_porf (hb_porf hrs h)

omit [ModeClass Md] [DecidableEq X] in
theorem eco_sub_ord {a b : Eid} (h : (eco : RE Md X V O).den G a b) :
    Rel.plus ((ord : RE Md X V O).den G) a b :=
  transGen_mono (fun _ _ h => .inr h) h

omit [DecidableEq X] in
theorem optHb_sub_ord (hrs : rs.Back) {a b : Eid} (h : (opt (RC11.hb rs)).den G a b) :
    Ord? G a b :=
  h.elim (fun h => .inl (den_id.mp h).1) fun h => .inr (hb_sub_ord hrs h)

theorem scb_sub_ord (hrs : rs.Back) {a b : Eid} (h : (RC11.scb rs).den G a b) :
    Rel.plus ((ord : RE Md X V O).den G) a b := by
  rcases h with h | ⟨c, h1, d, h2, h3⟩ | ⟨h, -⟩ | h | h
  · exact .single (.inl h)
  · exact (Relation.TransGen.single (.inl h1.1)).trans
      ((hb_sub_ord hrs h2).trans (.single (.inl h3.1)))
  · exact hb_sub_ord hrs h
  · exact .single (.inr (.inr (.inl h)))
  · exact .single (frAll_sub_ord _ _ h)

/-- **The partial SC order is inside SC's order**, up to closure. -/
theorem psc_sub_ord (hrs : rs.Back) {a b : Eid} (h : (RC11.psc rs).den G a b) :
    Rel.plus ((ord : RE Md X V O).den G) a b := by
  rcases h with ⟨c, h1, d, h2, h3⟩ | ⟨c, h1, d, h2, h3⟩
  · have hl : Ord? G a c := by
      rcases h1 with h1 | ⟨e, h1, h1'⟩
      · exact .inl (den_filt.mp h1).1
      · obtain ⟨rfl, -⟩ := den_filt.mp h1; exact optHb_sub_ord hrs h1'
    have hr : Ord? G d b := by
      rcases h3 with h3 | ⟨e, h3, h3'⟩
      · exact .inl (den_filt.mp h3).1
      · obtain ⟨rfl, -⟩ := den_filt.mp h3'; exact optHb_sub_ord hrs h3
    exact plus_star (star_plus hl (scb_sub_ord hrs h2)) hr
  · obtain ⟨rfl, -⟩ := den_filt.mp h1
    obtain ⟨rfl, -⟩ := den_filt.mp h3
    rcases h2 with h2 | ⟨f, h2, g, h4, h5⟩
    · exact hb_sub_ord hrs h2
    · exact (hb_sub_ord hrs h2).trans ((eco_sub_ord h4).trans (hb_sub_ord hrs h5))

end SC

/-- **An SC-consistent graph is RC11-consistent**, for any release sequence that follows
`po ∪ rf` (both of RC11's do). -/
theorem rc11_of_sc (hrs : rs.Back) {src : Sourceless}
    (h : (SC.cat : Cat Md X V O).cons src G) : (RC11.cat rs).cons src G := by
  have hac := SC.acyclic_of_cons h
  have hcyc : ∀ a, ¬ Rel.plus ((SC.ord : RE Md X V O).den G) a a := hac
  refine ⟨h.1, h.2.1, fun ax hm => ?_⟩
  simp only [RC11.cat, RC11.cohAxs, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · rintro a ⟨c, h1, h2 | h2⟩
    · obtain ⟨rfl, -⟩ := den_id.mp h2; exact hcyc _ (SC.hb_sub_ord hrs h1)
    · exact hcyc _ ((SC.hb_sub_ord hrs h1).trans (SC.eco_sub_ord h2))
  · rintro a ⟨c, h1, h2⟩
    obtain ⟨rfl, -⟩ := den_filt.mp h1
    exact hcyc _ (SC.eco_sub_ord h2)
  · exact h.2.2 (.irrefl atomicity) (by simp [SC.cat])
  · exact Acyclic.mono (fun _ _ h => SC.psc_sub_ord hrs h) (acyclic_plus_iff.mpr hac)
  · exact Acyclic.mono (fun _ _ h => h.elim (fun h => .inl h) fun h => .inr (.inl h)) hac
  · exact h.2.2 Cat.causalAx (by simp [SC.cat])

/-- An SC-consistent graph is RC11-consistent with the C++11 release sequence. -/
theorem rc11_of_sc11 {src : Sourceless} (h : (SC.cat : Cat Md X V O).cons src G) :
    (RC11.cat11 : Cat Md X V O).cons src G :=
  rc11_of_sc rs11_ok.back h

/-- An SC-consistent graph is RC11-consistent with the C++20 release sequence. -/
theorem rc11_of_sc20 {src : Sourceless} (h : (SC.cat : Cat Md X V O).cons src G) :
    (RC11.cat20 : Cat Md X V O).cons src G :=
  rc11_of_sc rs20_ok.back h

end FVM.Memory.Binding
