import FVM.Libraries.Memory.Binding.DRF.Graph
import FVM.Libraries.Memory.WeakModels.Extension.JointUpd

/-!
# DRF-SC on one graph with update atomicity among joint sources

**A graph consistent under coherence-only with update atomicity among the joint sources of `J`
(`Coh.catJ`), whose synchronising events are SC, with no data race and no reads-from edge that is an
apart race, and whose accesses are convex in program order (`Graph.AccConvex`), is consistent under
SC with update atomicity among the same joint sources (`SC.catJ`)** (`sc_of_cohJA`); so is one in
the narrow fragment (`sc_of_cohJ`), and one RC11-consistent through updates read in two parts
(`sc_of_rc11JA`). The split forms keep the initial values and no tearing among joint sources
(`pre_noTearJ_of_cohJA`): both read only labels and reads-from, which the theorem does not change.
It is the analogue of `sc_of_cohA` (`FVM.Libraries.Memory.Binding.DRF.Graph`) for the models of
`FVM.Libraries.Memory.WeakModels.Extension.JointUpd`.

**The proof** follows `sc_of_rc11A`. Reads-from is happens-before (`rf_sub_hb_cohJ`), as for
coherence-only: the self-read clause of `Coh.catJ` and its coherence axiom
(`irrefl (hb ; ecoJ?)`, every communication edge being in `ecoJ`) replace coherence-only's. So
happens-before between two SC events is a path of the partial SC order through updates read in
two parts (`pscJ_of_hb`): synchronisation is in `pscJ` (`pscJ_of_sw`), whose parts without
from-reads are `psc`'s. Each edge of SC's order through such updates (`RE.ordJ`) is then in
happens-before, or between two SC events in `pscJ`, as in `sc_of_rc11A`, except the from-reads
of an update `u` read in two parts after an edge from `m` into its read part:
* when `u` and the target `v` are not both atomic, happens-before orders them (`u` before `v`,
  as `v` before `u` contradicts coherence), and the edge is happens-before;
* when `m` is at `u`'s location, it is a reads-from edge or program order there: from an SC `m`
  the pair is a `pscJ` edge (through `hb ∩ loc` into the read part), from a non-atomic `m`
  happens-before orders `m` before `v`, since they race otherwise;
* otherwise `m` is before `u` in program order and not of its access at another location
  (`RE.poR`), and the pair is kept as an **entry**: an SC event `t` that reaches `m` by
  happens-before reaches `v` by a `pscJ` path (`pscJ_of_entry`). Happens-before from `t` to `m`
  is a `pscJ` path to an SC event `c`, then program order to `m` (`pscJ_po_of_hb`); `c` is before
  `u` in program order, and not of `u`'s access at another location, since `m` would be of that
  access too by convexity, at another location than `u`; so `c` enters `u`'s read part and the
  edge from `c` to `v` is in `pscJ`.
The relation of the proof is happens-before, or a `pscJ` path with happens-before (or nothing) at
both ends, or an entry followed by a `pscJ` path or nothing, with happens-before (or nothing) at
both ends. It contains SC's order through updates read in two parts, is transitive (an SC end
followed by happens-before into an entry is a `pscJ` path, `pscJ_of_entry`) and irreflexive, as
`pscJ` is acyclic and happens-before irreflexive.

**Convexity is needed** (`FVM.Tests.Memory.Binding.DRF.GraphJ`, `split`): thread `0` writes
`y` (SC), writes a private `w` plainly, then updates `z` reading its initial value (SC), the update
in one access with the write of `y` (one group, positions `0` and `2`), the plain write in
another; thread `1` writes `z`, coherence-before the update, then reads the initial value of `y`
(both SC). There is no race, the graph is consistent under coherence-only through updates read in
two parts, and SC through them rejects it: program order from the plain write enters the
update's read part (`RE.poR`), so its from-read of thread `1`'s write closes the cycle of store
buffering, while `pscJ` reaches the update only by program order from the write of `y`, of its
access, which does not enter the read part.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-! ## Accesses convex in program order -/

section Convex
variable {γ : Type} [DecidableEq γ]

/-- **Accesses are convex in program order**: an event that program order puts between two events
of one access (`RE.accB`, by the groups `grp` and positions `pos`) is of that access. It is meant
for graphs that log each access's events consecutively in its thread: such runs (`Graph.AccRuns`)
with acyclic program order give it (`Graph.accConvex_of_accRuns`, below), and an instance derives
the runs from how it logs its accesses. -/
def Graph.AccConvex (G : Graph Md X V O) (grp : Md → Option γ) (pos : Md → Nat) : Prop :=
  ∀ a m b la lm lb, G.lab a = some la → G.lab m = some lm → G.lab b = some lb →
    G.po a m → G.po m b → accB grp pos a la b lb = true → accB grp pos a la m lm = true

omit [ModeClass Md] in
/-- **Accesses of one event each are convex** when program order is irreflexive: two events of
one access are then one event. -/
theorem Graph.accConvex_none (hpo : ∀ a, ¬ G.po a a) (pos : Md → Nat) :
    G.AccConvex (fun _ => (none : Option γ)) pos := by
  intro a m b la lm lb _ _ _ ham hmb h
  have hn : ∀ l : Lab Md X V O, l.mode?.bind (fun _ => (none : Option γ)) = none := fun l => by
    cases l.mode? <;> rfl
  simp only [accB, hn, decide_eq_true_eq] at h
  subst h
  exact absurd (ham.trans hmb) (hpo a)

variable [DecidableEq X] {grp : Md → Option γ} {pos : Md → Nat}

end Convex

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

section Convex
variable {γ : Type} [DecidableEq γ]

variable [DecidableEq X] {grp : Md → Option γ} {pos : Md → Nat}

omit [ModeClass Md] in
/-- Two events of one access at different locations are two events of one access. -/
theorem accB_of_sameAccB {a b : Eid} {la lb : Lab Md X V O}
    (h : sameAccB grp pos a la b lb = true) : accB grp pos a la b lb = true := by
  unfold sameAccB at h; unfold accB
  revert h
  cases la.mode?.bind grp <;> cases lb.mode?.bind grp <;> simp_all

omit [ModeClass Md] in
/-- **An event of the access of `c`, at another location than `u`, is of one access with `u` at
another location** when `c` and `u` are. -/
theorem sameAccB_of_accB {c m u : Eid} {lc lm lu : Lab Md X V O}
    (hcu : sameAccB grp pos c lc u lu = true) (hcm : accB grp pos c lc m lm = true)
    (hl : locB lm lu = false) : sameAccB grp pos m lm u lu = true := by
  unfold sameAccB at hcu ⊢; unfold accB at hcm
  revert hcu hcm
  cases lc.mode?.bind grp <;> cases lm.mode?.bind grp <;> cases lu.mode?.bind grp <;> simp [hl]
  intro h1 h2 h3 _ h5 h6 h7
  exact ⟨h5.symm.trans h1, h6.symm.trans h2, by omega⟩

end Convex

/-! ## Coherence only through updates read in two parts, in the fragment -/

section Frag
variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O} {src : Sourceless}

/-- **Happens-before does not run against a step of extended coherence through updates read in
two parts**, in a consistent graph (its coherence axiom). -/
theorem not_hb_of_ecoJ (hc : (Coh.catJ grp pos rs J).cons src G) {a b : Eid}
    (h : (RC11.ecoJ J).den G a b) : ¬ (RC11.hb rs).den G b a :=
  fun hba => Coh.irrefl_hb_ecoJ hc b ⟨a, hba, .inr h⟩

/-- Happens-before is irreflexive in a consistent graph. -/
theorem hb_irrefl_cohJ (hrs : rs.Back) (hG : G.Wf) (hc : (Coh.catJ grp pos rs J).cons src G)
    (a : Eid) : ¬ (RC11.hb rs).den G a a := fun h =>
  Coh.irrefl_hb_ecoJ hc a ⟨a, h, .inl (den_id.mpr ⟨rfl, (mem_of_porf hG
    (transGen_head (hb_porf hrs h)).choose_spec).1⟩)⟩

/-- **A coherence-ordered pair that may race is atomic or happens-before ordered**, through
updates read in two parts (`atomic_or_hb`). -/
theorem atomic_or_hb_cohJ (hc : (Coh.catJ grp pos rs J).cons src G) (hfree : G.RaceFree rs)
    {a b : Eid} (hne : a ≠ b) (hl : G.sameLoc a b) (hw : G.isW a ∨ G.isW b)
    (heco : (RC11.ecoJ J).den G a b) : (G.IsAtomic a ∧ G.IsAtomic b) ∨ (RC11.hb rs).den G a b := by
  by_cases hat : G.IsAtomic a ∧ G.IsAtomic b
  · exact .inl hat
  · exact .inr (Classical.byContradiction fun hnot =>
      hfree ⟨a, b, hne, hl, hw, hat, hnot, not_hb_of_ecoJ hc heco⟩)

variable [ScLaws Md]

/-- **K through updates read in two parts: reads-from is happens-before** in a consistent graph
of the general fragment with no data race and no reads-from edge that is an apart race
(`rf_sub_hbA_coh`): no event reads from itself (`Coh.rf_irreflJ`), and reads-from is a step of
extended coherence through such updates (`RC11.com_sub_ecoJ`). -/
theorem rf_sub_hb_cohJ (hrs : RsOk rs) (hG : G.Wf) (hc : (Coh.catJ grp pos rs J).cons src G)
    (hsync : G.ScModes) (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs) {w r : Eid}
    (hrf : G.rf r = some w) : (RC11.hb rs).den G w r := by
  obtain ⟨hr, hw, hl⟩ := hG.rf_dom r w hrf
  have hne : w ≠ r := by
    rintro rfl
    exact Coh.rf_irreflJ hc w hrf
  have hrw : ¬ (RC11.hb rs).den G r w := not_hb_of_ecoJ hc (RC11.com_sub_ecoJ hG (.inl hrf))
  by_cases hat : G.IsAtomic w ∧ G.IsAtomic r
  · obtain ⟨⟨lw, hlw, haw⟩, ⟨lr, hlr, har⟩⟩ := hat
    obtain ⟨_, hlw', hW⟩ := hw
    obtain ⟨_, hlr', hR⟩ := hr
    rw [hlw] at hlw'; cases hlw'
    rw [hlr] at hlr'; cases hlr'
    cases hap : lw.apart lr
    · exact .single (.inr (RC11.sw_of_rf (hrs.refl G w lw hlw (by simp [hW, haw])) hlw
        (Lab.md_mono (fun m => ScLaws.sc_rel m) lw (hsync.sc_of_atomic hlw haw)) hlr
        (by simp [hR, har]) (Lab.md_mono (fun m => ScLaws.sc_acq m) lr (hsync.sc_of_atomic hlr har))
        hrf hap))
    · exact Classical.byContradiction fun hnot => hrfa w r hrf
        ⟨hne, sameLoc_symm hl, .inl ⟨lw, hlw, hW⟩, ⟨lw, lr, hlw, hlr, hap⟩, hnot, hrw⟩
  · refine Classical.byContradiction fun hnot => hfree ?_
    exact ⟨w, r, hne, sameLoc_symm hl, .inl hw, hat, hnot, hrw⟩

/-- In such a graph, a `po ∪ rf` path is happens-before. -/
theorem hb_of_porf_cohJ (hrs : RsOk rs) (hG : G.Wf) (hc : (Coh.catJ grp pos rs J).cons src G)
    (hsync : G.ScModes) (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs) {a b : Eid}
    (h : Rel.plus G.porf a b) : (RC11.hb rs).den G a b := by
  have hstep : ∀ x y, G.porf x y → (RC11.hb rs).den G x y := fun x y h =>
    h.elim (fun h => RC11.po_sub_hb rs _ _ h) fun h => rf_sub_hb_cohJ hrs hG hc hsync hfree hrfa h
  induction h with
  | single h1 => exact hstep _ _ h1
  | tail _ h2 ih => exact Relation.TransGen.trans ih (hstep _ _ h2)

end Frag

/-! ## The partial SC order through updates read in two parts between SC events -/

section Psc
variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O}

/-- An SC-before edge through updates read in two parts between SC events is a partial-SC
edge. -/
theorem pscJ_of_scbJ {a b : Eid} (ha : G.IsSc a) (hb : G.IsSc b)
    (h : (RC11.scbJ grp pos rs J).den G a b) : (RC11.pscJ grp pos rs J).den G a b :=
  .inl ⟨a, .inl (den_filt.mpr ⟨rfl, ha⟩), b, h, .inl (den_filt.mpr ⟨rfl, hb⟩)⟩

/-- Program order between SC events is a partial-SC edge. -/
theorem pscJ_of_po {a b : Eid} (ha : G.IsSc a) (hb : G.IsSc b) (h : G.po a b) :
    (RC11.pscJ grp pos rs J).den G a b :=
  pscJ_of_scbJ ha hb (.inl (den_po ▸ h))

/-- The ends of a partial-SC edge are SC events. -/
theorem pscJ_ends {a b : Eid} (h : (RC11.pscJ grp pos rs J).den G a b) :
    G.IsSc a ∧ G.IsSc b := by
  have hend : ∀ {x y : Eid},
      (union RC11.esc (seq (opt (RC11.hb rs)) RC11.fsc) : RE Md X V O).den G x y → G.IsSc y :=
    fun h => by
      rcases h with h | ⟨_, -, hf⟩
      · exact has_of_filt_tgt h
      · exact isSc_of_fsc (has_of_filt_tgt hf)
  rcases h with ⟨c, h1, d, -, h3⟩ | ⟨c, h1, d, -, e, -, h3⟩ | ⟨c, h1, d, -, h3⟩
  · refine ⟨?_, hend h3⟩
    rcases h1 with h1 | ⟨y, hf, -⟩
    · exact (den_filt.mp h1).2
    · exact isSc_of_fsc (den_filt.mp hf).2
  · exact ⟨isSc_of_fsc (den_filt.mp h1).2, hend h3⟩
  · exact ⟨isSc_of_fsc (den_filt.mp h1).2, isSc_of_fsc (has_of_filt_tgt h3)⟩

/-- The ends of a partial-SC path are SC events. -/
theorem pscJ_plus_ends {a b : Eid} (h : Rel.plus ((RC11.pscJ grp pos rs J).den G) a b) :
    G.IsSc a ∧ G.IsSc b :=
  ⟨(pscJ_ends (transGen_head h).choose_spec).1, (pscJ_ends (transGen_last h).choose_spec).2⟩

variable [ScLaws Md] {src : Sourceless}
variable (hrs : RsOk rs) (hG : G.Wf) (hc : (Coh.catJ grp pos rs J).cons src G)
  (hsync : G.ScModes) (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs)
include hrs hG hc hsync hfree hrfa

/-- **Synchronises-with in the fragment is a partial-SC edge through updates read in two parts**
(`psc_of_swA`): its parts that do not read from-reads are `psc`'s. -/
theorem pscJ_of_sw {a b : Eid} (h : (RC11.sw rs).den G a b) :
    (RC11.pscJ grp pos rs J).den G a b := by
  have hhb : (RC11.hb rs).den G a b := .single (.inr h)
  obtain ⟨c, w, r, hpre, hcw, hrfS, -, hpost, hrel, hacq⟩ := sw_parts h
  have hrf : G.rf r = some w := hrfS.1
  have hsa := hsync.isSc_of_rel hrel
  have hsb := hsync.isSc_of_acq hacq
  have hcw' : c = w ∨ (RC11.hb rs).den G c w :=
    (hrs.back.porf G c w hcw).imp id (hb_of_porf_cohJ hrs hG hc hsync hfree hrfa)
  have hwr : (RC11.hb rs).den G w r := rf_sub_hb_cohJ hrs hG hc hsync hfree hrfa hrf
  have hlcr : G.sameLoc c r := sameLoc_trans (hrs.loc G hG c w hcw)
    (sameLoc_symm (hG.rf_dom r w hrf).2.2)
  have hcr : (RC11.hb rs).den G c r := star_plus hcw' hwr
  have hlwr : G.sameLoc w r := sameLoc_symm (hG.rf_dom r w hrf).2.2
  rcases hpre with hca | ⟨hFa, hsbac⟩ <;> rcases hpost with hbr | ⟨hsbrb, hFb⟩
  · subst hca hbr
    exact pscJ_of_scbJ hsa hsb (.inr (.inr (.inl ⟨hhb, den_loc.mpr hlcr⟩)))
  · subst hca
    exact .inl ⟨_, .inl (den_filt.mpr ⟨rfl, hsa⟩), _, .inr (.inr (.inl ⟨hcr, den_loc.mpr hlcr⟩)),
      .inr ⟨_, .inr (RC11.po_sub_hb rs _ _ (sb_po hsbrb)), den_filt.mpr ⟨rfl, fsc_of hFb hsb⟩⟩⟩
  · subst hbr
    have haw : (RC11.hb rs).den G a w := plus_star (RC11.po_sub_hb rs _ _ (sb_po hsbac)) hcw'
    exact .inl ⟨_, .inr ⟨_, den_filt.mpr ⟨rfl, fsc_of hFa hsa⟩, .inr haw⟩, _,
      .inr (.inr (.inl ⟨hwr, den_loc.mpr hlwr⟩)), .inl (den_filt.mpr ⟨rfl, hsb⟩)⟩
  · exact .inr (.inr ⟨a, den_filt.mpr ⟨rfl, fsc_of hFa hsa⟩, b, .inl hhb,
      den_filt.mpr ⟨rfl, fsc_of hFb hsb⟩⟩)

/-- **Happens-before from an SC event is a partial-SC path to an SC event, then program order**
(or nothing): synchronisation ends at an SC event and is in `pscJ` (`pscJ_of_sw`), program order
between SC events is in `pscJ`. -/
theorem pscJ_po_of_hb {a b : Eid} (ha : G.IsSc a) (h : (RC11.hb rs).den G a b) :
    ∃ c, G.IsSc c ∧ (a = c ∨ Rel.plus ((RC11.pscJ grp pos rs J).den G) a c) ∧
      (c = b ∨ G.po c b) := by
  have hsrc : ∀ {x y}, (RC11.sw rs).den G x y → G.IsSc x := fun h => hsync.isSc_of_rel (sw_rel h)
  have htgt : ∀ {x y}, (RC11.sw rs).den G x y → G.IsSc y := fun h => hsync.isSc_of_acq (sw_acq h)
  induction h with
  | single h1 =>
    rcases h1 with h1 | h1
    · exact ⟨a, ha, .inl rfl, .inr (po_of_den h1)⟩
    · exact ⟨_, htgt h1, .inr (.single (pscJ_of_sw hrs hG hc hsync hfree hrfa h1)), .inl rfl⟩
  | @tail y z _ h2 ih =>
    obtain ⟨c, hc', hac, hcy⟩ := ih
    rcases h2 with h2 | h2
    · refine ⟨c, hc', hac, .inr ?_⟩
      rcases hcy with rfl | hcy
      · exact po_of_den h2
      · exact hcy.trans (po_of_den h2)
    · have hcy' : c = y ∨ Rel.plus ((RC11.pscJ grp pos rs J).den G) c y :=
        hcy.imp id fun h => .single (pscJ_of_po hc' (hsrc h2) h)
      exact ⟨_, htgt h2, .inr (star_plus (star_trans hac hcy')
        (.single (pscJ_of_sw hrs hG hc hsync hfree hrfa h2))), .inl rfl⟩

/-- **Happens-before between SC events is a partial-SC path** (or a loop) through updates read in
two parts (`psc_of_hbA`). -/
theorem pscJ_of_hb {a b : Eid} (ha : G.IsSc a) (hb : G.IsSc b) (h : (RC11.hb rs).den G a b) :
    a = b ∨ Rel.plus ((RC11.pscJ grp pos rs J).den G) a b := by
  obtain ⟨c, hc', hac, hcb⟩ := pscJ_po_of_hb hrs hG hc hsync hfree hrfa ha h
  rcases hcb with rfl | hcb
  · exact hac
  · exact .inr (star_plus hac (.single (pscJ_of_po hc' hb hcb)))

/-- **An entry into the read part of an update read in two parts, reached from an SC event by
happens-before, is a partial-SC path**: from the SC event `t`, happens-before (or nothing) to `m`,
program order from `m` into the read part of the SC update `u` (`RE.poR`, `m` not at `u`'s
location), and `u`'s from-read of the SC event `v`, give a `pscJ` path from `t` to `v`, when
accesses are convex in program order. The last SC event `c` on the way to `m` is before `u` in
program order and enters its read part, since `m` is of `c`'s access when `c` is of `u`'s. -/
theorem pscJ_of_entry (hconv : G.AccConvex grp pos) {t m u v : Eid} (ht : G.IsSc t)
    (htm : t = m ∨ (RC11.hb rs).den G t m) (hmu : (poR grp pos : RE Md X V O).den G m u)
    (hl : ¬ G.sameLoc m u) (hu : G.IsSc u) (huv : (frU J).den G u v) (hv : G.IsSc v) :
    Rel.plus ((RC11.pscJ grp pos rs J).den G) t v := by
  have step : ∀ c, G.IsSc c → (poR grp pos : RE Md X V O).den G c u →
      (RC11.pscJ grp pos rs J).den G c v := fun c hc' h =>
    pscJ_of_scbJ hc' hv
      (.inr (.inr (.inr (.inr (.inr ⟨u, .inl h, u, den_filt.mpr ⟨rfl, hu⟩, huv⟩)))))
  rcases htm with rfl | htm
  · exact .single (step t ht hmu)
  obtain ⟨c, hc', htc, hcm⟩ := pscJ_po_of_hb hrs hG hc hsync hfree hrfa ht htm
  rcases hcm with rfl | hcm
  · exact star_plus htc (.single (step c hc' hmu))
  have hmu' : G.po m u := po_of_den hmu.1
  obtain ⟨lm, lu, hlm, hlu, hnot⟩ := hmu.2
  obtain ⟨lc, hlc, -⟩ := id hc'
  refine star_plus htc (.single (step c hc' ⟨den_po ▸ hcm.trans hmu', lc, lu, hlc, hlu, ?_⟩))
  cases hs : sameAccB grp pos c lc u lu
  · simp [hs]
  · exfalso
    have hcm' := hconv c m u lc lm lu hlc hlm hlu hcm hmu' (accB_of_sameAccB hs)
    have hloc : locB lm lu = false := by
      cases hb : locB lm lu
      · rfl
      · exact absurd (den_loc.mp ⟨lm, lu, hlm, hlu, hb⟩) hl
    simp [sameAccB_of_accB hs hcm' hloc] at hnot

end Psc

/-! ## DRF-SC through updates read in two parts -/

section Main
variable [ScLaws Md] [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ}
  {pos : Md → Nat} {J : JointRel Md X V O} {src : Sourceless}

/-- **DRF-SC on one graph through updates read in two parts, in the general fragment**: a graph
consistent under coherence-only with update atomicity among the joint sources of `J`, whose
synchronising events are SC, with no data race and no reads-from edge that is an apart race, and
whose accesses are convex in program order, is consistent under SC with update atomicity among
the same joint sources (module doc). -/
theorem sc_of_cohJA (hrs : RsOk rs) (hG : G.Wf) (hc : (Coh.catJ grp pos rs J).cons src G)
    (hsync : G.ScModes) (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs)
    (hconv : G.AccConvex grp pos) : (SC.catJ grp pos J).cons src G := by
  have hpsc : Acyclic ((RC11.pscJ grp pos rs J).den G) :=
    hc.2.2 (.acyclic (RC11.pscJ grp pos rs J)) (by simp [Coh.catJ, RC11.cohAxsJ])
  have hirr := hb_irrefl_cohJ hrs.back hG hc
  have hhp : ∀ {a b}, G.IsSc a → G.IsSc b → (a = b ∨ (RC11.hb rs).den G a b) →
      a = b ∨ Rel.plus ((RC11.pscJ grp pos rs J).den G) a b := fun ha hb h =>
    h.elim .inl (pscJ_of_hb hrs hG hc hsync hfree hrfa ha hb)
  -- an entry into the read part of an update read in two parts, then its from-read
  let Ent : Eid → Eid → Prop := fun m v => ∃ u, (poR grp pos : RE Md X V O).den G m u ∧
    ¬ G.sameLoc m u ∧ G.IsSc u ∧ (frU J).den G u v ∧ G.IsSc v
  have hanc : ∀ {t m v}, G.IsSc t → (t = m ∨ (RC11.hb rs).den G t m) → Ent m v →
      Rel.plus ((RC11.pscJ grp pos rs J).den G) t v := fun ht htm ⟨_, hmu, hl, hu, huv, hv⟩ =>
    pscJ_of_entry hrs hG hc hsync hfree hrfa hconv ht htm hmu hl hu huv hv
  have hsct : ∀ {v t}, G.IsSc v → (v = t ∨ Rel.plus ((RC11.pscJ grp pos rs J).den G) v t) →
      G.IsSc t := fun hv h => h.elim (fun h => h ▸ hv) fun h => (pscJ_plus_ends h).2
  -- happens-before; or a `pscJ` path with happens-before (or nothing) at both ends; or an entry,
  -- then a `pscJ` path or nothing, with happens-before (or nothing) at both ends
  let U : Rel := fun a b => (RC11.hb rs).den G a b ∨
    (∃ s t, (s = a ∨ (RC11.hb rs).den G a s) ∧ Rel.plus ((RC11.pscJ grp pos rs J).den G) s t ∧
      (t = b ∨ (RC11.hb rs).den G t b)) ∨
    (∃ m v t, (m = a ∨ (RC11.hb rs).den G a m) ∧ Ent m v ∧
      (v = t ∨ Rel.plus ((RC11.pscJ grp pos rs J).den G) v t) ∧ (t = b ∨ (RC11.hb rs).den G t b))
  have htrans : ∀ a b c, U a b → U b c → U a c := by
    rintro a b c (hab | ⟨s, t, hs, hst, ht⟩ | ⟨m, v, t, hm, hent, hvt, ht⟩)
      (hbc | ⟨s', t', hs', hst', ht'⟩ | ⟨m', v', t', hm', hent', hvt', ht'⟩)
    · exact .inl (Relation.TransGen.trans hab hbc)
    · exact .inr (.inl ⟨s', t', .inr (plus_star hab (hs'.imp Eq.symm id)), hst', ht'⟩)
    · exact .inr (.inr ⟨m', v', t', .inr (plus_star hab (hm'.imp Eq.symm id)), hent', hvt', ht'⟩)
    · exact .inr (.inl ⟨s, t, hs, hst, .inr (star_plus ht hbc)⟩)
    · have hts := hhp (pscJ_plus_ends hst).2 (pscJ_plus_ends hst').1
        (star_trans ht (hs'.imp Eq.symm id))
      exact .inr (.inl ⟨s, t', hs, (plus_star hst hts).trans hst', ht'⟩)
    · have hanc' := hanc (pscJ_plus_ends hst).2 (star_trans ht (hm'.imp Eq.symm id)) hent'
      exact .inr (.inl ⟨s, t', hs, plus_star (hst.trans hanc') hvt', ht'⟩)
    · exact .inr (.inr ⟨m, v, t, hm, hent, hvt, .inr (star_plus ht hbc)⟩)
    · have hts := hhp (hsct hent.choose_spec.2.2.2.2 hvt) (pscJ_plus_ends hst').1
        (star_trans ht (hs'.imp Eq.symm id))
      exact .inr (.inr ⟨m, v, t', hm, hent, .inr (star_plus (star_trans hvt hts) hst'), ht'⟩)
    · have hanc' := hanc (hsct hent.choose_spec.2.2.2.2 hvt) (star_trans ht (hm'.imp Eq.symm id))
        hent'
      exact .inr (.inr ⟨m, v, t', hm, hent, .inr (plus_star (star_plus hvt hanc') hvt'), ht'⟩)
  have hirrU : ∀ a, ¬ U a a := by
    rintro a (h | ⟨s, t, hs, hst, ht⟩ | ⟨m, v, t, hm, hent, hvt, ht⟩)
    · exact hirr a h
    · exact hpsc s (plus_star hst (hhp (pscJ_plus_ends hst).2 (pscJ_plus_ends hst).1
        (star_trans ht (hs.imp Eq.symm id))))
    · exact hpsc t (plus_star (hanc (hsct hent.choose_spec.2.2.2.2 hvt)
        (star_trans ht (hm.imp Eq.symm id)) hent) hvt)
  have hsub : ∀ a b, (ordJ grp pos J : RE Md X V O).den G a b → U a b := by
    intro a b h
    rcases h with h | h | h | h | ⟨u, hm, hfr⟩
    · exact .inl (RC11.po_sub_hb rs _ _ (den_po ▸ h))
    · exact .inl (rf_sub_hb_cohJ hrs hG hc hsync hfree hrfa h)
    · have hf : a ≠ b ∧ G.sameLoc a b ∧ G.isW b :=
        ⟨fun e => hG.co_irrefl a (e ▸ h), (hG.co_dom a b h).2.2, (hG.co_dom a b h).2.1⟩
      rcases atomic_or_hb_cohJ hc hfree hf.1 hf.2.1 (.inr hf.2.2)
          (RC11.com_sub_ecoJ hG (.inr (.inl h))) with ⟨ha, hb⟩ | hab
      · exact .inr (.inl ⟨a, b, .inl rfl, .single (pscJ_of_scbJ (hsync.isSc_of_atomic ha)
          (hsync.isSc_of_atomic hb) (.inr (.inr (.inr (.inl h))))), .inl rfl⟩)
      · exact .inl hab
    · have hf := frAll_facts hG (frK_sub h)
      rcases atomic_or_hb_cohJ hc hfree hf.1 hf.2.1 (.inr hf.2.2)
          (RC11.com_sub_ecoJ hG (.inr (.inr (frK_sub h)))) with ⟨ha, hb⟩ | hab
      · exact .inr (.inl ⟨a, b, .inl rfl, .single (pscJ_of_scbJ (hsync.isSc_of_atomic ha)
          (hsync.isSc_of_atomic hb) (.inr (.inr (.inr (.inr (.inl h)))))), .inl rfl⟩)
      · exact .inl hab
    · have hau : (RC11.hb rs).den G a u := hm.elim
        (fun h => RC11.po_sub_hb rs _ _ (po_of_den h.1))
        (fun h => rf_sub_hb_cohJ hrs hG hc hsync hfree hrfa h)
      have hf := frAll_facts hG (frU_sub hfr)
      have heco : (RC11.ecoJ J).den G u b := RC11.com_sub_ecoJ hG (.inr (.inr (frU_sub hfr)))
      rcases atomic_or_hb_cohJ hc hfree hf.1 hf.2.1 (.inr hf.2.2) heco with ⟨hua, hba⟩ | hub
      · have hsu := hsync.isSc_of_atomic hua
        have hsb := hsync.isSc_of_atomic hba
        by_cases hl : G.sameLoc a u
        · by_cases haa : G.IsAtomic a
          · exact .inr (.inl ⟨a, b, .inl rfl, .single (pscJ_of_scbJ (hsync.isSc_of_atomic haa) hsb
              (.inr (.inr (.inr (.inr (.inr ⟨u, .inr (.inr ⟨hau, den_loc.mpr hl⟩), u,
                den_filt.mpr ⟨rfl, hsu⟩, hfr⟩)))))), .inl rfl⟩)
          · have hne : a ≠ b := by
              rintro rfl
              exact not_hb_of_ecoJ hc heco hau
            exact .inl (Classical.byContradiction fun hnot => hfree ⟨a, b, hne,
              sameLoc_trans hl hf.2.1, .inr hf.2.2, fun h => haa h.1, hnot,
              fun hba => not_hb_of_ecoJ hc heco (Relation.TransGen.trans hba hau)⟩)
        · rcases hm with hm | hm
          · exact .inr (.inr ⟨a, b, b, .inl rfl, ⟨u, hm, hl, hsu, hfr, hsb⟩, .inl rfl, .inl rfl⟩)
          · exact absurd (sameLoc_symm (hG.rf_dom u a hm).2.2) hl
      · exact .inl (Relation.TransGen.trans hau hub)
  refine ⟨hc.1, hc.2.1, fun ax hm => ?_⟩
  simp only [SC.catJ, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · intro a ha
    have hU : ∀ x y, Relation.TransGen ((ordJ grp pos J : RE Md X V O).den G) x y → U x y := by
      intro x y h
      induction h with
      | single h1 => exact hsub _ _ h1
      | tail _ h2 ih => exact htrans _ _ _ ih (hsub _ _ h2)
    exact hirrU a (hU a a ha)
  · exact hc.2.2 (.irrefl (atomicityJ J)) (by simp [Coh.catJ, RC11.cohAxsJ])
  · exact hc.2.2 Cat.causalAx (by simp [Coh.catJ])

/-- **DRF-SC on one graph through updates read in two parts** (`sc_of_cohJA`), in the narrow
fragment: no two atomic accesses to one location apart. -/
theorem sc_of_cohJ (hrs : RsOk rs) (hG : G.Wf) (hc : (Coh.catJ grp pos rs J).cons src G)
    (hsync : G.ScSync) (hfree : G.RaceFree rs) (hconv : G.AccConvex grp pos) :
    (SC.catJ grp pos J).cons src G :=
  sc_of_cohJA hrs hG hc hsync.scModes hfree (hfree.rfApartFree hsync.nap) hconv

/-- **DRF-SC on one graph through updates read in two parts, from RC11 through them**
(`Coh.cons_of_rc11J`, `sc_of_cohJA`). -/
theorem sc_of_rc11JA (hrs : RsOk rs) (hG : G.Wf) (hc : (RC11.catJ grp pos rs J).cons src G)
    (hsync : G.ScModes) (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs)
    (hconv : G.AccConvex grp pos) : (SC.catJ grp pos J).cons src G :=
  sc_of_cohJA hrs hG (Coh.cons_of_rc11J hc) hsync hfree hrfa hconv

/-- **The split forms, with no tearing among joint sources** (`sc_of_cohJA`): the initial values
and no tearing among joint sources read only labels and reads-from, which the theorem keeps. -/
theorem pre_noTearJ_of_cohJA {init : X → V} {untorn : Md → Bool} (hrs : RsOk rs) (hG : G.Wf)
    (hc : ((Coh.splitInitJ grp pos init rs J).withNoTearJ grp pos untorn).pre G)
    (hsync : G.ScModes) (hfree : G.RaceFree rs) (hrfa : G.RfApartFree rs)
    (hconv : G.AccConvex grp pos) :
    ((SC.splitInitJ grp pos init J).withNoTearJ grp pos untorn).pre G :=
  ⟨⟨sc_of_cohJA hrs hG hc.1.1 hsync hfree hrfa hconv, hc.1.2⟩, hc.2⟩

end Main

end FVM.Memory.Binding

/-! ## Program order within a thread, and convexity from runs (Core) -/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

section Core
variable {Md X V O : Type} {G : Graph Md X V O}

/-- **An immediate edge of program order is within its thread, a spawn's, or ends at a label with
no mode**: the join, spawn-to-join, failed-join and barrier edges end at a join, a spawn, a failed
join after a join or a leave. -/
theorem Graph.poStep_cases {x y : Eid} (h : G.poStep x y) :
    G.sb x y ∨ G.spawnE x y ∨ ∃ l, G.lab y = some l ∧ l.mode? = none := by
  rcases Graph.poStep_iff_union.mp h with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨_, h.1, rfl⟩)
  · obtain ⟨u, -, h⟩ := h; exact .inr (.inr ⟨_, h, rfl⟩)
  · rcases h with ⟨u, -, h⟩ | ⟨u, -, h⟩ <;> exact .inr (.inr ⟨_, h, rfl⟩)
  · obtain ⟨b, n, ⟨-, d, h⟩ | ⟨-, m, k, h, -⟩⟩ := h <;> exact .inr (.inr ⟨_, h, rfl⟩)

/-- **Program order within a thread follows the thread's order** when it has no cycle: an event
program order puts after `a`, in `a`'s thread, is later in it; the thread's order would close a
cycle otherwise. -/
theorem Graph.idx_lt_of_po (hpo : ∀ e, ¬ G.po e e) {a x : Eid} (ha : G.mem a)
    (ht : x.tid = a.tid) (h : G.po a x) : a.idx < x.idx := by
  rcases Nat.lt_trichotomy a.idx x.idx with hlt | heq | hgt
  · exact hlt
  · have hxa : x = a := by
      obtain ⟨xt, xi⟩ := x; obtain ⟨t, i⟩ := a
      simp only at ht heq; subst ht; subst heq; rfl
    subst hxa; exact absurd h (hpo _)
  · exact absurd (Relation.TransGen.tail h (Graph.poStep_iff_union.mpr (.inl ⟨ht, hgt, ha⟩))) (hpo a)

/-- **Program order between two events of one thread does not leave it** when it has no cycle and
the thread's events after `a`, up to `b`, have modes: an event program order puts between `a` and
`b` is in their thread, between them. Back from `b`, each edge into an event of the thread between
them is the thread's own order, from an earlier event: any other edge ends at a label with no mode
(`poStep_cases`), which none of them has, or is a spawn of the thread, which also precedes `a` and
so closes a cycle. -/
theorem Graph.po_within (hpo : ∀ e, ¬ G.po e e) {a m b : Eid} (ha : G.mem a)
    (ht : b.tid = a.tid)
    (hmd : ∀ e l, e.tid = a.tid → a.idx < e.idx → e.idx ≤ b.idx → G.lab e = some l →
      l.mode?.isSome = true)
    (ham : G.po a m) (hmb : G.po m b) : m.tid = a.tid ∧ a.idx < m.idx ∧ m.idx < b.idx := by
  have hsp : ∀ {x y : Eid}, G.po a x → G.spawnE x y → y.tid = a.tid → False :=
    fun hax hxy hy => hpo a (Relation.TransGen.tail hax
      (Graph.poStep_iff_union.mpr (.inr (.inl ⟨by rw [← hy]; exact hxy.1, ha⟩))))
  have hnm : ∀ {y : Eid} {l : Lab Md X V O}, G.po a y → y.tid = a.tid → y.idx ≤ b.idx →
      G.lab y = some l → l.mode? = none → False := fun hay hy hyb hl hn => by
    have := hmd _ _ hy (idx_lt_of_po hpo ha hy hay) hyb hl
    rw [hn] at this; cases this
  suffices H : ∀ y, Relation.TransGen G.poStep m y → y.tid = a.tid → y.idx ≤ b.idx →
      m.tid = a.tid ∧ a.idx < m.idx ∧ m.idx < y.idx from H b hmb ht (Nat.le_refl _)
  intro y hy
  induction hy with
  | single hmy =>
    intro hyt hyb
    rcases poStep_cases hmy with h | h | ⟨l, hl, hn⟩
    · exact ⟨h.1.trans hyt, idx_lt_of_po hpo ha (h.1.trans hyt) ham, h.2.1⟩
    · exact (hsp ham h hyt).elim
    · exact (hnm (Relation.TransGen.tail ham hmy) hyt hyb hl hn).elim
  | tail hmz hzy ih =>
    intro hyt hyb
    rcases poStep_cases hzy with h | h | ⟨l, hl, hn⟩
    · have h2 := h.2.1
      obtain ⟨h3, h4, h5⟩ := ih (h.1.trans hyt) (by omega)
      exact ⟨h3, h4, by omega⟩
    · exact (hsp (Relation.TransGen.trans ham hmz) h hyt).elim
    · exact (hnm (Relation.TransGen.trans ham (Relation.TransGen.tail hmz hzy)) hyt hyb hl
        hn).elim

variable {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}

end Core

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

section Core
variable {Md X V O : Type} {G : Graph Md X V O}

variable {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}

/-- Two events of one access are in one thread. -/
theorem accB_tid {a b : Eid} {la lb : Lab Md X V O} (h : accB grp pos a la b lb = true) :
    b.tid = a.tid := by
  unfold accB at h
  revert h
  cases la.mode?.bind grp <;> cases lb.mode?.bind grp <;> simp
  · rintro rfl; rfl
  · intro _ h _; exact h.symm

/-- An event of one access with another event has a mode: an event of no group is an access of
its own. -/
theorem accB_mode {a e : Eid} {la le : Lab Md X V O} (h : accB grp pos a la e le = true)
    (hne : a ≠ e) : le.mode?.isSome = true := by
  unfold accB at h
  revert h
  cases le.mode? with
  | none => cases la.mode?.bind grp <;> simp [hne]
  | some _ => simp

end Core

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

section Core
variable {Md X V O : Type} {G : Graph Md X V O}

variable {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}

/-- **Accesses are runs of their thread** (by the groups `grp` and positions `pos`): an event of a
thread between two events of one access (`RE.accB`), in the thread's order, is an event of that
access. A graph that logs each access's events consecutively in its thread has it; with acyclic
program order, it gives convexity in program order (`Graph.accConvex_of_accRuns`). -/
def Graph.AccRuns (G : Graph Md X V O) (grp : Md → Option γ) (pos : Md → Nat) : Prop :=
  ∀ a b e la lb le, G.lab a = some la → G.lab b = some lb → G.lab e = some le →
    accB grp pos a la b lb = true → e.tid = a.tid → a.idx ≤ e.idx → e.idx ≤ b.idx →
      accB grp pos a la e le = true

/-- **Accesses that are runs of their thread are convex in program order** when program order has
no cycle: an event program order puts between two events of one access is in their thread between
them (`Graph.po_within`, the events there being of the access, so with modes, `accB_mode`), so of
that access. -/
theorem Graph.accConvex_of_accRuns (hpo : ∀ e, ¬ G.po e e) (h : G.AccRuns grp pos) :
    G.AccConvex grp pos := by
  intro a m b la lm lb ha hm hb ham hmb hab
  have hmd : ∀ e l, e.tid = a.tid → a.idx < e.idx → e.idx ≤ b.idx → G.lab e = some l →
      l.mode?.isSome = true := fun e l he h1 h2 hl =>
    accB_mode (h a b e la lb l ha hb hl hab he (Nat.le_of_lt h1) h2)
      (fun hae => by subst hae; omega)
  obtain ⟨h1, h2, h3⟩ := po_within hpo (mem_of_lab ha) (accB_tid hab) hmd ham hmb
  exact h a b m la lb lm ha hb hm hab h1 (Nat.le_of_lt h2) (Nat.le_of_lt h3)

end Core

end FVM.Concurrency
