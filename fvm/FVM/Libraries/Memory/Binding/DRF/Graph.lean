import FVM.Libraries.Memory.Binding.DRF.SCsubRC11

/-!
# DRF-SC on one graph

**An RC11-consistent graph whose synchronising events are SC, with no data race and no reads-from
edge that is an apart race, is SC-consistent** (`sc_of_rc11A`), for either release sequence; so is
one with no race of either kind (`sc_of_rc11_raceFreeA`), and a race-free one of the narrow fragment
(`sc_of_rc11`). With `rc11_of_sc` the two models then accept the same graphs with no race of either
kind (`rc11_iff_scA`, `rc11_iff_sc`). This is the graph-level half of the DRF-SC theorem of Lahav,
Vafeiadis, Kang, Hur and Dreyer (PLDI 2017) for RC11, and of Boehm and Adve's (PLDI 2008) for C++;
`FVM.Libraries.Memory.Binding.DRF.Prefix` and `FVM.Libraries.Memory.Binding.DRF.Program` add the
step from one graph to a program.

**The proof.** SC asks `po ∪ com` to be acyclic. In such a graph each edge of it is either in
happens-before or between two SC events:
* program order is happens-before, and reads-from is (K, `rf_sub_hbA`);
* a coherence or from-reads edge between two accesses that are not both atomic would be a race
  unless happens-before orders them, and coherence (`irrefl (hb ; eco?)`) forbids the backward
  order; between two atomic accesses, both are SC (`Graph.ScSync`) and the edge is in the partial
  SC order `psc` (`atomic_or_hb`, `psc_of_scb`).
Happens-before between two SC events is a `psc` path (`psc_of_hbA`): every synchronisation edge
starts at a releasing event and ends at an acquiring one, both SC in the fragment, and is itself in
`psc` (`psc_of_swA`; through `hb ∩ loc` when no fence is involved, through `[Fsc] ; hb?` or
`hb? ; [Fsc]` when one is), and program order between SC events is in `psc`. So a cycle of
`po ∪ com` is a cycle of `hb`, or gives a cycle of `psc` once the `hb` stretches between its SC
edges are replaced by `psc` paths; RC11 forbids both. The relation `drfOrd` (happens-before, or a
`psc` path with happens-before at both ends) packages the argument: it contains `po ∪ com`, is
transitive and is irreflexive.

**Outside the fragment the theorem fails**, already for one acquire read
(`FVM.Tests.Memory.Binding.DRF.Graph`, `counter`): thread `1` writes `y := 1` (SC); thread `2`
reads `y = 1` with acquire, then `x = 0` (SC); thread `3` writes `x := 1` (SC), then reads
`y = 0` (SC). Every access is atomic, so there is no race; the graph is RC11-consistent, since the
acquire read is not SC and its synchronisation with thread `1` reaches thread `2`'s SC read at
another location, which `psc` does not order; and SC forbids it (`po ∪ com` has the cycle through
all five accesses).
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-! ## Labels -/

namespace Graph

/-- `e` is sequentially consistent: its mode is classified SC (an access or a fence). -/
def IsSc (G : Graph Md X V O) (e : Eid) : Prop := G.has (Lab.md ModeClass.sc) e

omit [ModeClass Md] in
theorem has_of_filt_tgt {p : Lab Md X V O → Bool} {a b : Eid} (h : (filt p).den G a b) :
    G.has p b := by
  obtain ⟨rfl, hp⟩ := den_filt.mp h; exact hp

theorem isSc_of_fsc {e : Eid} (h : G.has (fun l => l.isF && l.md ModeClass.sc) e) : G.IsSc e :=
  let ⟨l, hl, hp⟩ := h; ⟨l, hl, ((Bool.and_eq_true _ _).mp hp).2⟩

theorem fsc_of {e : Eid} (hF : G.has Lab.isF e) (hs : G.IsSc e) :
    G.has (fun l => l.isF && l.md ModeClass.sc) e := by
  obtain ⟨l, hl, hf⟩ := hF
  obtain ⟨l', hl', hs⟩ := hs
  rw [hl] at hl'; cases hl'
  exact ⟨l, hl, by simp [hf, hs]⟩

/-- An event of the fragment whose mode passes a synchronising test is SC. -/
theorem ScModes.isSc {p : Md → Bool} (h : G.ScModes)
    (hp : ∀ m, p m = true → ModeClass.syncs m = true) {e : Eid} (he : G.has (Lab.md p) e) :
    G.IsSc e :=
  let ⟨l, hl, hm⟩ := he; ⟨l, hl, h e l hl (Lab.md_mono hp l hm)⟩

theorem ScModes.isSc_of_atomic (h : G.ScModes) {e : Eid} (he : G.IsAtomic e) : G.IsSc e :=
  h.isSc (fun m hm => by simp [ModeClass.syncs, hm]) he

theorem ScModes.isSc_of_rel (h : G.ScModes) {e : Eid} (he : G.has (Lab.md ModeClass.rel) e) :
    G.IsSc e :=
  h.isSc (fun m hm => by simp [ModeClass.syncs, hm]) he

theorem ScModes.isSc_of_acq (h : G.ScModes) {e : Eid} (he : G.has (Lab.md ModeClass.acq) e) :
    G.IsSc e :=
  h.isSc (fun m hm => by simp [ModeClass.syncs, hm]) he

omit [ModeClass Md] in
theorem sb_po {a b : Eid} (h : G.sb a b) : G.po a b := .single (Graph.poStep_iff_union.mpr (.inl h))

omit [ModeClass Md] in
theorem po_of_den {a b : Eid} (h : (RE.po : RE Md X V O).den G a b) : G.po a b := den_po ▸ h

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-! ## The parts of synchronises-with -/

/-- **The parts of a synchronises-with edge** from `a` to `b`: a releasing event `a`, a fence
followed by program order to `c` or `a` itself; the release sequence from `c` to `w`; an atomic
read `r` of `w`, `w`'s mode not apart from `r`'s (`RE.rfS`); and `r` itself or program order to
an acquiring fence `b`. -/
theorem sw_parts {a b : Eid} (h : (RC11.sw rs).den G a b) :
    ∃ c w r, (c = a ∨ (G.has Lab.isF a ∧ G.sb a c)) ∧ rs.den G c w ∧
      (RE.rfS : RE Md X V O).den G w r ∧
      G.has (fun l => l.isR && l.md ModeClass.atomic) r ∧ (b = r ∨ (G.sb r b ∧ G.has Lab.isF b)) ∧
      G.has (Lab.md ModeClass.rel) a ∧ G.has (Lab.md ModeClass.acq) b := by
  obtain ⟨c1, h1, c2, h2, c3, h3, c4, h4, c5, h5, c6, h6, h7⟩ := h
  obtain ⟨e1, hrel⟩ := den_filt.mp h1
  obtain ⟨e5, hR⟩ := den_filt.mp h5
  obtain ⟨e7, hacq⟩ := den_filt.mp h7
  subst e1 e5 e7
  refine ⟨_, _, _, ?_, h3, h4, hR, ?_, hrel, hacq⟩
  · rcases h2 with h2 | ⟨d, hd, hs⟩
    · exact .inl (den_id.mp h2).1.symm
    · obtain ⟨rfl, hF⟩ := den_filt.mp hd
      exact .inr ⟨hF, by rw [← den_sb]; exact hs⟩
  · rcases h6 with h6 | ⟨d, hs, hd⟩
    · exact .inl (den_id.mp h6).1.symm
    · obtain ⟨rfl, hF⟩ := den_filt.mp hd
      exact .inr ⟨by rw [← den_sb]; exact hs, hF⟩

/-- Synchronises-with starts at a releasing event. -/
theorem sw_rel {a b : Eid} (h : (RC11.sw rs).den G a b) : G.has (Lab.md ModeClass.rel) a :=
  let ⟨_, h1, _⟩ := h; (den_filt.mp h1).2

/-- Synchronises-with ends at an acquiring event. -/
theorem sw_acq {a b : Eid} (h : (RC11.sw rs).den G a b) : G.has (Lab.md ModeClass.acq) b :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, h7⟩ := h; has_of_filt_tgt h7

/-! ## The partial SC order between SC events -/

section Psc
variable [DecidableEq X]

/-- **An SC-before edge between SC events is a partial-SC edge.** -/
theorem psc_of_scb {a b : Eid} (ha : G.IsSc a) (hb : G.IsSc b) (h : (RC11.scb rs).den G a b) :
    (RC11.psc rs).den G a b :=
  .inl ⟨a, .inl (den_filt.mpr ⟨rfl, ha⟩), b, h, .inl (den_filt.mpr ⟨rfl, hb⟩)⟩

/-- Program order between SC events is a partial-SC edge. -/
theorem psc_of_po {a b : Eid} (ha : G.IsSc a) (hb : G.IsSc b) (h : G.po a b) :
    (RC11.psc rs).den G a b :=
  psc_of_scb ha hb (.inl (den_po ▸ h))

/-- The ends of a partial-SC edge are SC events. -/
theorem psc_ends {a b : Eid} (h : (RC11.psc rs).den G a b) : G.IsSc a ∧ G.IsSc b := by
  rcases h with ⟨c, h1, d, -, h3⟩ | ⟨c, h1, d, -, h3⟩
  · refine ⟨?_, ?_⟩
    · rcases h1 with h1 | ⟨y, hf, -⟩
      · exact (den_filt.mp h1).2
      · exact isSc_of_fsc (den_filt.mp hf).2
    · rcases h3 with h3 | ⟨y, -, hf⟩
      · exact has_of_filt_tgt h3
      · exact isSc_of_fsc (has_of_filt_tgt hf)
  · exact ⟨isSc_of_fsc (den_filt.mp h1).2, isSc_of_fsc (has_of_filt_tgt h3)⟩

/-- The ends of a partial-SC path are SC events. -/
theorem pscPlus_ends {a b : Eid} (h : Rel.plus ((RC11.psc rs).den G) a b) :
    G.IsSc a ∧ G.IsSc b :=
  ⟨(psc_ends (transGen_head h).choose_spec).1, (psc_ends (transGen_last h).choose_spec).2⟩

end Psc

/-! ## DRF-SC on one graph -/

/-- **A coherence-ordered pair that may race is atomic or happens-before ordered**: two accesses
to one location, one a write, related by the extended coherence order, are both atomic, or
happens-before orders them in the same direction (the other direction contradicts coherence). -/
theorem atomic_or_hb [DecidableEq X] {src : Sourceless} (hc : (Coh.cat rs).cons src G)
    (hfree : G.RaceFree rs) {a b : Eid} (hne : a ≠ b) (hl : G.sameLoc a b) (hw : G.isW a ∨ G.isW b)
    (heco : (eco : RE Md X V O).den G a b) :
    (G.IsAtomic a ∧ G.IsAtomic b) ∨ (RC11.hb rs).den G a b := by
  by_cases hat : G.IsAtomic a ∧ G.IsAtomic b
  · exact .inl hat
  · refine .inr (Classical.byContradiction fun hnot => hfree ?_)
    exact ⟨a, b, hne, hl, hw, hat, hnot, fun hba => Coh.irrefl_hb_eco hc b ⟨a, hba, .inr heco⟩⟩

omit [ModeClass Md] in
/-- A from-reads edge, sourceless reads included, joins two events at one location, the second a
write. -/
theorem frAll_facts [DecidableEq X] (hG : G.Wf) {a b : Eid} (h : (frAll : RE Md X V O).den G a b) :
    a ≠ b ∧ G.sameLoc a b ∧ G.isW b := by
  rcases h with ⟨hne, w0, hrf, hco⟩ | ⟨hne, -, -, hW, hl⟩
  · exact ⟨hne, sameLoc_trans (hG.rf_dom a w0 hrf).2.2 (hG.co_dom w0 b hco).2.2,
      (hG.co_dom w0 b hco).2.1⟩
  · exact ⟨hne, hl, hW⟩

section L1
variable [ScLaws Md] [DecidableEq X] {src : Sourceless}
variable (hrs : RsOk rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G) (hsync : G.ScModes)
  (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs)
include hrs hG hc hsync hfree hrfa

/-- In a race-free graph of the general fragment, a `po ∪ rf` path is happens-before. -/
theorem hb_of_porfA {a b : Eid} (h : Rel.plus G.porf a b) : (RC11.hb rs).den G a b := by
  have hstep : ∀ x y, G.porf x y → (RC11.hb rs).den G x y := fun x y h =>
    h.elim (fun h => RC11.po_sub_hb rs _ _ h) fun h => rf_sub_hbA hrs hG hc hsync hfree hrfa h
  induction h with
  | single h1 => exact hstep _ _ h1
  | tail _ h2 ih => exact Relation.TransGen.trans ih (hstep _ _ h2)

/-- **Synchronises-with in the fragment is a partial-SC edge**: through `hb ∩ loc` when neither
end is a fence, through `[Fsc] ; hb?` or `hb? ; [Fsc]` when one is, through `[Fsc] ; hb ; [Fsc]`
when both are. -/
theorem psc_of_swA {a b : Eid} (h : (RC11.sw rs).den G a b) : (RC11.psc rs).den G a b := by
  have hhb : (RC11.hb rs).den G a b := .single (.inr h)
  obtain ⟨c, w, r, hpre, hcw, hrfS, -, hpost, hrel, hacq⟩ := sw_parts h
  have hrf : G.rf r = some w := hrfS.1
  have hsa := hsync.isSc_of_rel hrel
  have hsb := hsync.isSc_of_acq hacq
  have hcw' : c = w ∨ (RC11.hb rs).den G c w :=
    (hrs.back.porf G c w hcw).imp id (hb_of_porfA hrs hG hc hsync hfree hrfa)
  have hwr : (RC11.hb rs).den G w r := rf_sub_hbA hrs hG hc hsync hfree hrfa hrf
  have hlcr : G.sameLoc c r := sameLoc_trans (hrs.loc G hG c w hcw)
    (sameLoc_symm (hG.rf_dom r w hrf).2.2)
  have hcr : (RC11.hb rs).den G c r := star_plus hcw' hwr
  have hlwr : G.sameLoc w r := sameLoc_symm (hG.rf_dom r w hrf).2.2
  rcases hpre with hca | ⟨hFa, hsbac⟩ <;> rcases hpost with hbr | ⟨hsbrb, hFb⟩
  · subst hca hbr
    exact psc_of_scb hsa hsb (.inr (.inr (.inl ⟨hhb, den_loc.mpr hlcr⟩)))
  · subst hca
    exact .inl ⟨_, .inl (den_filt.mpr ⟨rfl, hsa⟩), _, .inr (.inr (.inl ⟨hcr, den_loc.mpr hlcr⟩)),
      .inr ⟨_, .inr (RC11.po_sub_hb rs _ _ (sb_po hsbrb)), den_filt.mpr ⟨rfl, fsc_of hFb hsb⟩⟩⟩
  · subst hbr
    have haw : (RC11.hb rs).den G a w := plus_star (RC11.po_sub_hb rs _ _ (sb_po hsbac)) hcw'
    exact .inl ⟨_, .inr ⟨_, den_filt.mpr ⟨rfl, fsc_of hFa hsa⟩, .inr haw⟩, _,
      .inr (.inr (.inl ⟨hwr, den_loc.mpr hlwr⟩)), .inl (den_filt.mpr ⟨rfl, hsb⟩)⟩
  · exact .inr ⟨a, den_filt.mpr ⟨rfl, fsc_of hFa hsa⟩, b, .inl hhb,
      den_filt.mpr ⟨rfl, fsc_of hFb hsb⟩⟩

/-- **Happens-before between SC events is a partial-SC path** (or a loop), in a race-free graph of
the fragment: synchronisation starts and ends at SC events and is in `psc` (`psc_of_swA`), program
order between SC events is in `psc`. -/
theorem psc_of_hbA {a b : Eid} (ha : G.IsSc a) (hb : G.IsSc b) (h : (RC11.hb rs).den G a b) :
    a = b ∨ Rel.plus ((RC11.psc rs).den G) a b := by
  have hsrc : ∀ {x y}, (RC11.sw rs).den G x y → G.IsSc x := fun h => hsync.isSc_of_rel (sw_rel h)
  have htgt : ∀ {x y}, (RC11.sw rs).den G x y → G.IsSc y := fun h => hsync.isSc_of_acq (sw_acq h)
  have key : ∀ x, Relation.TransGen (Rel.union (RE.po.den G) ((RC11.sw rs).den G)) a x →
      ∃ c, G.IsSc c ∧ (a = c ∨ Rel.plus ((RC11.psc rs).den G) a c) ∧ (c = x ∨ G.po c x) := by
    intro x hx
    induction hx with
    | single h1 =>
      rcases h1 with h1 | h1
      · exact ⟨a, ha, .inl rfl, .inr (po_of_den h1)⟩
      · exact ⟨_, htgt h1, .inr (.single (psc_of_swA hrs hG hc hsync hfree hrfa h1)), .inl rfl⟩
    | @tail y z _ h2 ih =>
      obtain ⟨c, hc', hac, hcy⟩ := ih
      rcases h2 with h2 | h2
      · refine ⟨c, hc', hac, .inr ?_⟩
        rcases hcy with rfl | hcy
        · exact po_of_den h2
        · exact hcy.trans (po_of_den h2)
      · have hcy' : c = y ∨ Rel.plus ((RC11.psc rs).den G) c y :=
          hcy.imp id fun h => .single (psc_of_po hc' (hsrc h2) h)
        exact ⟨_, htgt h2, .inr (star_plus (star_trans hac hcy')
          (.single (psc_of_swA hrs hG hc hsync hfree hrfa h2))), .inl rfl⟩
  obtain ⟨c, hc', hac, hcb⟩ := key b h
  rcases hcb with rfl | hcb
  · exact hac
  · exact .inr (star_plus hac (.single (psc_of_po hc' hb hcb)))

/-- **DRF-SC on one graph, in the general fragment**: an RC11-consistent graph whose synchronising
events are SC, with no data race and no reads-from edge that is an apart race, is SC-consistent. A
graph with no race of either kind has both (`sc_of_rc11_raceFreeA`). -/
theorem sc_of_rc11A : (SC.cat : Cat Md X V O).cons src G := by
  have hpsc : Acyclic ((RC11.psc rs).den G) :=
    hc.2.2 (.acyclic (RC11.psc rs)) (by simp [RC11.cat, RC11.cohAxs])
  have hirr := hb_irrefl hrs.back hG hc
  -- happens-before, or a `psc` path with happens-before (or nothing) at both ends
  let U : Rel := fun a b => (RC11.hb rs).den G a b ∨ ∃ s t, (s = a ∨ (RC11.hb rs).den G a s) ∧
    Rel.plus ((RC11.psc rs).den G) s t ∧ (t = b ∨ (RC11.hb rs).den G t b)
  have hstar : ∀ {a b c}, (a = b ∨ (RC11.hb rs).den G a b) → (b = c ∨ (RC11.hb rs).den G b c) →
      a = c ∨ (RC11.hb rs).den G a c := fun h1 h2 => star_trans h1 h2
  have mid : ∀ {t s}, Rel.plus ((RC11.psc rs).den G) s t → (t = s ∨ (RC11.hb rs).den G t s) →
      Rel.plus ((RC11.psc rs).den G) s s := fun hst h =>
    plus_star hst (h.elim .inl (psc_of_hbA hrs hG hc hsync hfree hrfa (pscPlus_ends hst).2
      (pscPlus_ends hst).1))
  have htrans : ∀ a b c, U a b → U b c → U a c := by
    rintro a b c (hab | ⟨s, t, hs, hst, ht⟩) (hbc | ⟨s', t', hs', hst', ht'⟩)
    · exact .inl (Relation.TransGen.trans hab hbc)
    · exact .inr ⟨s', t', .inr (plus_star hab (hs'.imp Eq.symm id)), hst', ht'⟩
    · exact .inr ⟨s, t, hs, hst, .inr (star_plus ht hbc)⟩
    · have hts : t = s' ∨ (RC11.hb rs).den G t s' := hstar ht (hs'.imp Eq.symm id)
      have hts' : t = s' ∨ Rel.plus ((RC11.psc rs).den G) t s' :=
        hts.elim .inl
          (psc_of_hbA hrs hG hc hsync hfree hrfa (pscPlus_ends hst).2 (pscPlus_ends hst').1)
      exact .inr ⟨s, t', hs, (plus_star hst hts').trans hst', ht'⟩
  have hirrU : ∀ a, ¬ U a a := by
    rintro a (h | ⟨s, t, hs, hst, ht⟩)
    · exact hirr a h
    · exact hpsc s (mid hst (hstar ht (hs.imp Eq.symm id)))
  have hsub : ∀ a b, (SC.ord : RE Md X V O).den G a b → U a b := by
    intro a b h
    rcases h with h | h | h | h
    · exact .inl (RC11.po_sub_hb rs _ _ (den_po ▸ h))
    · exact .inl (rf_sub_hbA hrs hG hc hsync hfree hrfa h)
    all_goals
      have hf : a ≠ b ∧ G.sameLoc a b ∧ G.isW b := by
        first
          | exact ⟨fun e => hG.co_irrefl a (e ▸ h), (hG.co_dom a b h).2.2, (hG.co_dom a b h).2.1⟩
          | exact frAll_facts hG h
      have hscb : (RC11.scb rs).den G a b ∧ (eco : RE Md X V O).den G a b := by
        first
          | exact ⟨.inr (.inr (.inr (.inl h))), .single (.inr (.inl h))⟩
          | exact ⟨.inr (.inr (.inr (.inr h))), .single (.inr (.inr h))⟩
      rcases atomic_or_hb (Coh.of_rc11 hc) hfree hf.1 hf.2.1 (.inr hf.2.2) hscb.2 with
        ⟨ha, hb⟩ | hab
      · exact .inr ⟨a, b, .inl rfl, .single (psc_of_scb (hsync.isSc_of_atomic ha)
          (hsync.isSc_of_atomic hb) hscb.1), .inl rfl⟩
      · exact .inl hab
  refine ⟨hc.1, hc.2.1, fun ax hm => ?_⟩
  simp only [SC.cat, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · intro a ha
    have hU : ∀ x y, Relation.TransGen ((SC.ord : RE Md X V O).den G) x y → U x y := by
      intro x y h
      induction h with
      | single h1 => exact hsub _ _ h1
      | tail _ h2 ih => exact htrans _ _ _ ih (hsub _ _ h2)
    exact hirrU a (hU a a ha)
  · exact hc.2.2 (.irrefl atomicity) (by simp [RC11.cat, RC11.cohAxs])
  · exact hc.2.2 Cat.causalAx (by simp [RC11.cat, RC11.cohAxs])

end L1

section Narrow
variable [ScLaws Md] [DecidableEq X] {src : Sourceless}

/-- **DRF-SC on one graph**: a race-free RC11-consistent graph whose synchronising events are SC,
with no two atomic accesses to one location apart, is SC-consistent (`sc_of_rc11A`). -/
theorem sc_of_rc11 (hrs : RsOk rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G) (hsync : G.ScSync)
    (hfree : G.RaceFree rs) : (SC.cat : Cat Md X V O).cons src G :=
  sc_of_rc11A hrs hG hc hsync.scModes hfree (hfree.rfApartFree hsync.nap)

/-- **DRF-SC on one graph with races of either kind**: an RC11-consistent graph whose synchronising
events are SC and that has no race of either kind is SC-consistent. -/
theorem sc_of_rc11_raceFreeA (hrs : RsOk rs) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.ScModes) (hfree : G.RaceFreeA rs) : (SC.cat : Cat Md X V O).cons src G :=
  sc_of_rc11A hrs hG hc hsync hfree.raceFree hfree.rfApartFree

end Narrow

/-! ## Over coherence-only -/

section CohOnly
variable [ScLaws Md] [DecidableEq X] {src : Sourceless}

/-- **A race-free coherence-only consistent graph of the general fragment is RC11-consistent**:
its reads-from edges are in happens-before (`rf_sub_hbA_coh`), so it is in the coincidence
fragment (`Coh.rc11_iff_of_rf_hb`). -/
theorem rc11_of_cohA (hrs : RsOk rs) (hG : G.Wf) (hc : (Coh.cat rs).cons src G)
    (hsync : G.ScModes) (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs) :
    (RC11.cat rs).cons src G :=
  (Coh.rc11_iff_of_rf_hb hG fun _ _ h => rf_sub_hbA_coh hrs hG hc hsync hfree hrfa h).mpr hc

/-- **DRF-SC on one graph over coherence-only, in the general fragment**: a coherence-only
consistent graph whose synchronising events are SC, with no data race and no reads-from edge that
is an apart race, is SC-consistent (`rc11_of_cohA`, `sc_of_rc11A`). -/
theorem sc_of_cohA (hrs : RsOk rs) (hG : G.Wf) (hc : (Coh.cat rs).cons src G)
    (hsync : G.ScModes) (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs) :
    (SC.cat : Cat Md X V O).cons src G :=
  sc_of_rc11A hrs hG (rc11_of_cohA hrs hG hc hsync hfree hrfa) hsync hfree hrfa

/-- **DRF-SC on one graph over coherence-only** (`sc_of_cohA`). -/
theorem sc_of_coh (hrs : RsOk rs) (hG : G.Wf) (hc : (Coh.cat rs).cons src G) (hsync : G.ScSync)
    (hfree : G.RaceFree rs) : (SC.cat : Cat Md X V O).cons src G :=
  sc_of_cohA hrs hG hc hsync.scModes hfree (hfree.rfApartFree hsync.nap)

/-- **DRF-SC on one graph over coherence-only, with races of either kind** (`sc_of_cohA`). -/
theorem sc_of_coh_raceFreeA (hrs : RsOk rs) (hG : G.Wf) (hc : (Coh.cat rs).cons src G)
    (hsync : G.ScModes) (hfree : G.RaceFreeA rs) : (SC.cat : Cat Md X V O).cons src G :=
  sc_of_cohA hrs hG hc hsync hfree.raceFree hfree.rfApartFree

/-- **Coherence-only and SC accept the same graphs of the general fragment with no race of either
kind.** -/
theorem coh_iff_scA (hrs : RsOk rs) (hG : G.Wf) (hsync : G.ScModes) (hfree : G.RaceFreeA rs) :
    (Coh.cat rs).cons src G ↔ (SC.cat : Cat Md X V O).cons src G :=
  ⟨fun hc => sc_of_coh_raceFreeA hrs hG hc hsync hfree,
    fun h => Coh.of_rc11 (rc11_of_sc hrs.back h)⟩

/-- **Coherence-only and SC accept the same race-free graphs of the fragment.** -/
theorem coh_iff_sc (hrs : RsOk rs) (hG : G.Wf) (hsync : G.ScSync) (hfree : G.RaceFree rs) :
    (Coh.cat rs).cons src G ↔ (SC.cat : Cat Md X V O).cons src G :=
  ⟨fun hc => sc_of_coh hrs hG hc hsync hfree, fun h => Coh.of_rc11 (rc11_of_sc hrs.back h)⟩

end CohOnly

/-- **RC11 and SC accept the same graphs of the general fragment with no race of either kind.** -/
theorem rc11_iff_scA [ScLaws Md] [DecidableEq X] {src : Sourceless} (hrs : RsOk rs) (hG : G.Wf)
    (hsync : G.ScModes) (hfree : G.RaceFreeA rs) :
    (RC11.cat rs).cons src G ↔ (SC.cat : Cat Md X V O).cons src G :=
  ⟨fun hc => sc_of_rc11_raceFreeA hrs hG hc hsync hfree, rc11_of_sc hrs.back⟩

/-- **RC11 and SC accept the same race-free graphs of the fragment.** -/
theorem rc11_iff_sc [ScLaws Md] [DecidableEq X] {src : Sourceless} (hrs : RsOk rs) (hG : G.Wf)
    (hsync : G.ScSync) (hfree : G.RaceFree rs) :
    (RC11.cat rs).cons src G ↔ (SC.cat : Cat Md X V O).cons src G :=
  ⟨fun hc => sc_of_rc11 hrs hG hc hsync hfree, rc11_of_sc hrs.back⟩

end FVM.Memory.Binding
