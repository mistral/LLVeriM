import FVM.Libraries.Memory.Binding.DRF.LockChain

/-!
# DRF-SC with locks under the race rule: the execution with another coherence order

The witness of `FVM.Libraries.Memory.Binding.DRF.Rule`'s theorem (`drf_sc_ruleA_coh`): under the
race rule, an execution that coherence-only accepts (RC11 among them, `Coh.of_rc11`), in the general
fragment of locks (`Graph.LockModes`), whose atomic accesses to ordered locations are ordered
(`Graph.OrdFreeAtomic`), is SC on the events that are not gate reads once its coherence order is
re-chosen (`Graph.RaceValOk.scOn_setCo_lock`; over memories that start at initial values,
`Graph.RaceValOk.scOnInit_setCo_lock`), with the same labels and races, but for the causal axiom,
which the execution itself keeps. The axiom is not asked of the revaluation: SC's order may leave a
racing read no source but a write of a thread spawned unordered after it, which the axiom forbids
(`FVM.Tests.Memory.Binding.DRF.Cau`), while under the rule the read takes no write. The fragment
where every synchronising event is SC is the case with no ordered location and no gate read
(`Graph.ScModes.lockModes`).

**The proof** is that of `FVM.Libraries.Memory.Binding.DRF.Binding`: the execution with another
coherence order, its racing reads reading from the last write before them in an order `l`, is
accepted by SC under the rule on its kept events but for the causal axiom (`RvCtx.scRev_scOnO`), and
has the execution's labels and races; the execution keeps the axiom of its coherence-only
revaluation (`Graph.RevalAt.causalAx`). The order `l` extends happens-before and the partial SC
order between **cut points** (SC events off the ordered locations, `Graph.Cut`; `RC11.hbPscCut`),
since happens-before between two SC accesses to an ordered location is no partial-SC path. It is
acyclic, races or not: happens-before between two cut points is a partial-SC path
(`psc_of_hb_cut_rule`), since a synchronisation edge between cut points is one (`sw_cut_psc_rule`:
at an ordered location both ends are fences; elsewhere the release sequence starts at an SC write,
`RsRule`). The setting of the revaluation (`RvCtx.exists_lock`) needs, between two atomic accesses
to one location, a communication edge in `l`: at an ordered location it is happens-before by the
order and coherence; elsewhere both are SC, cut points. Only atomic pairs are asked to be ordered: a
plain access at an ordered location may race, as at any other, and the rule judges it.

**Gate reads** stay in the race judgement and leave the SC check. A failed attempt may read a
stale value of the lock word, which no order `l` explains (`FVM.Tests.Memory.Binding.DRF.Lock`,
`retry_not_sc`): the revaluation keeps the reads that are not gate reads (`RvCtx` with `keep`),
and is SC on them (`Graph.ScOn`). The hypothesis then ranges over the program's executions under
the rule that are SC but at their gate reads (`ScRuleGateFree`, and `ScRuleGateFreeA` in
`FVM.Libraries.Memory.Binding.DRF.Rule`; gate reads are a function of the run's labels).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

open FVM.Memory.WeakModels.RC11 in
/-- **Happens-before, or a partial-SC path between cut points with happens-before (or nothing) at
both ends**: the order the SC revaluation of a graph of the fragment of locks extends. -/
def RC11.hbPscCut [DecidableEq X] (ord : X → Bool) (rs : RE Md X V O) (G : Graph Md X V O) :
    Rel := fun a b =>
  (RC11.hb rs).den G a b ∨ ∃ s t, G.Cut ord s ∧ G.Cut ord t ∧
    (s = a ∨ (RC11.hb rs).den G a s) ∧ Rel.plus ((RC11.psc rs).den G) s t ∧
    (t = b ∨ (RC11.hb rs).den G t b)

section Psc
variable [ScLaws Md] [DecidableEq X] {G : Graph Md X V O} {rs : RE Md X V O} {ord : X → Bool}
  {gate : Eid → Prop}

/-- **A synchronisation edge between two cut points is a partial-SC edge, races or not**: at an
ordered location both ends are fences (`sw_cut_ord`); elsewhere the reader is SC, and so is the
first atomic write of the release sequence (`RsRule.start`), which synchronises with it
directly. -/
theorem sw_cut_psc_rule (hrs : RsOk rs) (hst : RsRule rs) (hG : G.Wf)
    (hsync : G.LockModes ord gate) {a b : Eid} (h : (RC11.sw rs).den G a b) (ha : G.Cut ord a)
    (hb : G.Cut ord b) : (RC11.psc rs).den G a b := by
  have hhb : (RC11.hb rs).den G a b := .single (.inr h)
  obtain ⟨c, w, r, hpre, hcw, hrfS, hR, hpost, hrel, -⟩ := sw_parts h
  have hrf : G.rf r = some w := hrfS.1
  by_cases ho : G.OrdAcc ord r
  · exact sw_cut_ord hrs hG h ha hb hpre hcw hrf hpost ho
  have hsa := ha.1
  have hsb := hb.1
  have hRa : G.IsAtomic r := let ⟨l, hl, hp⟩ := hR; ⟨l, hl, ((Bool.and_eq_true _ _).mp hp).2⟩
  have hacqr : G.has (Lab.md ModeClass.acq) r :=
    let ⟨l, hl, hs⟩ := hsync.isSc_of_atomic hRa ho
    ⟨l, hl, Lab.md_mono (fun m => ScLaws.sc_acq m) l hs⟩
  have hlwr : G.sameLoc w r := sameLoc_symm (hG.rf_dom r w hrf).2.2
  rcases hpre with hca | ⟨hFa, hsbac⟩ <;> rcases hpost with hbr | ⟨hsbrb, hFb⟩
  · subst hca hbr
    exact psc_of_scb hsa hsb
      (.inr (.inr (.inl ⟨hhb, den_loc.mpr (sameLoc_trans (hrs.loc G hG _ w hcw) hlwr)⟩)))
  · subst hca
    have har : (RC11.hb rs).den G _ r := .single (.inr (sw_of_rs hrel hcw hrfS hR hacqr))
    exact .inl ⟨_, .inl (den_filt.mpr ⟨rfl, hsa⟩), _,
      .inr (.inr (.inl ⟨har, den_loc.mpr (sameLoc_trans (hrs.loc G hG _ w hcw) hlwr)⟩)),
      .inr ⟨_, .inr (RC11.po_sub_hb rs _ _ (sb_po hsbrb)), den_filt.mpr ⟨rfl, fsc_of hFb hsb⟩⟩⟩
  · subst hbr
    obtain ⟨w', hcw', hW', hrs'⟩ := hst.start G c w hcw
    have hlw' : G.sameLoc w' _ := sameLoc_trans (hrs.loc G hG w' w hrs') hlwr
    have hrelw : G.has (Lab.md ModeClass.rel) w' := by
      obtain ⟨l, hl, hp⟩ := hW'
      obtain ⟨l', hl', hs⟩ := hsync.isSc_of_atomic ⟨l, hl, ((Bool.and_eq_true _ _).mp hp).2⟩
        fun h => ho (h.of_sameLoc hlw')
      exact ⟨l', hl', Lab.md_mono (fun m => ScLaws.sc_rel m) l' hs⟩
    have hw'r : (RC11.hb rs).den G w' _ := .single (.inr (sw_of_rs hrelw hrs' hrfS hR hacqr))
    have haw' : (RC11.hb rs).den G a w' := by
      rcases hcw' with rfl | h'
      · exact RC11.po_sub_hb rs _ _ (sb_po hsbac)
      · exact RC11.po_sub_hb rs _ _ ((sb_po hsbac).trans (sb_po h'))
    exact .inl ⟨_, .inr ⟨_, den_filt.mpr ⟨rfl, fsc_of hFa hsa⟩, .inr haw'⟩, _,
      .inr (.inr (.inl ⟨hw'r, den_loc.mpr (sameLoc_trans (hrs.loc G hG w' w hrs') hlwr)⟩)),
      .inl (den_filt.mpr ⟨rfl, hsb⟩)⟩
  · exact .inr ⟨a, den_filt.mpr ⟨rfl, fsc_of hFa hsa⟩, b, .inl hhb,
      den_filt.mpr ⟨rfl, fsc_of hFb hsb⟩⟩

/-- **Happens-before between cut points is a partial-SC path, races or not.** -/
theorem psc_of_hb_cut_rule (hrs : RsOk rs) (hst : RsRule rs) (hG : G.Wf)
    (hsync : G.LockModes ord gate) {a b : Eid} (ha : G.Cut ord a) (hb : G.Cut ord b)
    (h : (RC11.hb rs).den G a b) : a = b ∨ Rel.plus ((RC11.psc rs).den G) a b :=
  psc_of_hb_cut hrs hG hsync (fun _ _ h ha hb => sw_cut_psc_rule hrs hst hG hsync h ha hb) ha hb h

theorem hbPscCut_trans (hrs : RsOk rs) (hst : RsRule rs) (hG : G.Wf)
    (hsync : G.LockModes ord gate) {a b c : Eid} (h1 : RC11.hbPscCut ord rs G a b)
    (h2 : RC11.hbPscCut ord rs G b c) : RC11.hbPscCut ord rs G a c := by
  rcases h1 with hab | ⟨s, t, cs, ct, hs, hst', ht⟩ <;>
    rcases h2 with hbc | ⟨s', t', cs', ct', hs', hst'', ht'⟩
  · exact .inl (Relation.TransGen.trans hab hbc)
  · exact .inr ⟨s', t', cs', ct', .inr (plus_star hab (hs'.imp Eq.symm id)), hst'', ht'⟩
  · exact .inr ⟨s, t, cs, ct, hs, hst', .inr (star_plus ht hbc)⟩
  · have hts : t = s' ∨ (RC11.hb rs).den G t s' := star_trans ht (hs'.imp Eq.symm id)
    have hts' : t = s' ∨ Rel.plus ((RC11.psc rs).den G) t s' :=
      hts.elim .inl (psc_of_hb_cut_rule hrs hst hG hsync ct cs')
    exact .inr ⟨s, t', cs, ct', hs, (plus_star hst' hts').trans hst'', ht'⟩

/-- **The order is irreflexive on a coherence-only consistent graph of the fragment of locks** (an
RC11-consistent one among them, `Coh.of_rc11`), races or not, ordered or not. -/
theorem hbPscCut_irrefl {src : Sourceless} (hrs : RsOk rs) (hst : RsRule rs) (hG : G.Wf)
    (hsync : G.LockModes ord gate) (hc : (Coh.cat rs).cons src G) (a : Eid) :
    ¬ RC11.hbPscCut ord rs G a a := by
  have hpsc : Acyclic ((RC11.psc rs).den G) :=
    hc.2.2 (.acyclic (RC11.psc rs)) (by simp [Coh.cat, RC11.cohAxs])
  rintro (h | ⟨s, t, cs, ct, hs, hst', ht⟩)
  · exact hb_irrefl_coh hrs.back hG hc a h
  · have hts : t = s ∨ (RC11.hb rs).den G t s := star_trans ht (hs.imp Eq.symm id)
    exact hpsc s (plus_star hst' (hts.elim .inl (psc_of_hb_cut_rule hrs hst hG hsync ct cs)))

omit [ScLaws Md] in
/-- The events `RC11.hbPscCut` relates. -/
theorem hbPscCut_mem (hrs : RsOk rs) (hG : G.Wf) {a b : Eid}
    (h : RC11.hbPscCut ord rs G a b) : G.mem a ∧ G.mem b := by
  have hbm : ∀ {x y}, (RC11.hb rs).den G x y → G.mem x ∧ G.mem y := fun hxy => by
    have hp := hb_porf hrs.back hxy
    exact ⟨(mem_of_porf hG (transGen_head hp).choose_spec).1,
      (mem_of_porf hG (transGen_last hp).choose_spec).2⟩
  rcases h with h | ⟨s, t, cs, ct, hs, hst, ht⟩
  · exact hbm h
  · refine ⟨?_, ?_⟩
    · rcases hs with rfl | hs
      · exact mem_of_has cs.1
      · exact (hbm hs).1
    · rcases ht with rfl | ht
      · exact mem_of_has ct.1
      · exact (hbm ht).2

end Psc

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-- **The general fragment of locks survives a change of the values reads return.** -/
theorem Graph.LockModes.of_same {G G' : Graph Md X V O} {ord : X → Bool} {gate : Eid → Prop}
    (h : G.LockModes ord gate) (hs : G.SameButRval G') : G'.LockModes ord gate where
  sync e l' hl' hsy := by
    obtain ⟨l, hl, hsy'⟩ := (hs.has_iff (Lab.rvalBlind_md _) e).mp ⟨l', hl', hsy⟩
    refine (h.sync e l hl hsy').imp (fun hsc => ?_) fun ⟨x, hx, ho⟩ =>
      ⟨x, (hs.loc_eq e).trans hx, ho⟩
    obtain ⟨l'', hl'', hsc'⟩ := (hs.has_iff (Lab.rvalBlind_md _) e).mpr ⟨l, hl, hsc⟩
    rw [hl'] at hl''; cases hl''; exact hsc'
  gate e hg := by
    obtain ⟨hR, hW, x, hx, ho⟩ := h.gate e hg
    exact ⟨(hs.isR_iff e).mpr hR, fun h' => hW ((hs.isW_iff e).mp h'),
      x, (hs.loc_eq e).trans hx, ho⟩

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-! ## The setting of the SC revaluation, for locks -/

section Rule
variable [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} {ord : X → Bool}
  {ok : Lab Md X V O → Prop} {G : Graph Md X V O}

/-- **The setting of the SC revaluation exists** for a graph of the general fragment of locks whose
atomic accesses to ordered locations are ordered (`Graph.OrdFreeAtomic`), that coherence-only
accepts under the race rule (RC11 among them), with the reads that are not gate reads kept; plain
accesses at ordered locations may race, and the rule judges them: `l` extends the revaluation's
happens-before and its partial SC order between cut points. Reads-from between two atomic
accesses off the ordered locations whose modes are apart is happens-before, since otherwise the
read races apart with its source and the rule gives it none. -/
theorem RvCtx.exists_lock {gate : Eid → Prop} {cons : Graph Md X V O → Prop}
    (hcons : ∀ G', cons G' → (Coh.cat rs).cons src G') (hrs : RsOk rs) (hst : RsRule rs)
    (hG : G.Wf) (hsync : G.LockModes ord gate) (hord : G.OrdFreeAtomic rs ord gate)
    (h : G.RaceValOk cons ((RC11.hb rs).den G) ok) :
    ∃ G' l, RvCtx rs src (fun e => ¬ gate e) G G' l ∧ cons G' := by
  obtain ⟨hok, G', hW', hrev, hcc⟩ := h
  have hc := hcons G' hcc
  have hsame := SameButRval.of_revalAt hrev
  have hs' : G'.LockModes ord gate := hsync.of_same hsame
  have hac : Acyclic (RC11.hbPscCut ord rs G') := fun a ha => by
    have : ∀ x y, Relation.TransGen (RC11.hbPscCut ord rs G') x y →
        RC11.hbPscCut ord rs G' x y := by
      intro x y hxy
      induction hxy with
      | single h1 => exact h1
      | tail _ h2 ih => exact hbPscCut_trans hrs hst hW' hs' ih h2
    exact hbPscCut_irrefl hrs hst hW' hs' hc a (this a a ha)
  obtain ⟨l, hl⟩ := exists_lin G' _ hac fun a b h => hbPscCut_mem hrs hW' h
  have hrf : ∀ r w, G.rf r = some w → G'.rf r = some w := fun r w hw => by
    by_cases hr : G.RacyRead ((RC11.hb rs).den G) r
    · rw [(hok r hr).1] at hw; cases hw
    · rw [hrev.2.1 r hr]; exact hw
  have hhb : ∀ a b, (RC11.hb rs).den G a b → (RC11.hb rs).den G' a b :=
    RE.den_mono hsame hrf _ (RE.rfOnly_hb hst.rfOnly)
  have hcoh : ∀ a b, (RC11.hb rs).den G' a b → (eco : RE Md X V O).den G' b a → False :=
    fun a b h1 h2 => Coh.irrefl_hb_eco hc a ⟨b, h1, .inr h2⟩
  have hbl : ∀ {x y}, (RC11.hb rs).den G' x y → Before l x y := fun h => hl.ext _ _ (.inl h)
  have hcut : ∀ {e}, G.IsAtomic e → ¬ G.OrdAcc ord e → G'.Cut ord e ∧ G'.IsSc e :=
    fun ha ho => by
      have hsc := (hsame.has_iff (Lab.rvalBlind_md _) _).mpr (hsync.isSc_of_atomic ha ho)
      exact ⟨⟨hsc, fun ⟨x, hx, hox⟩ => ho ⟨x, (hsame.loc_eq _).symm.trans hx, hox⟩⟩, hsc⟩
  refine ⟨G', l, ⟨hrs, hst, hG, fun r hr => (hok r hr).1, hW', hrev, hc, hl.nodup, hl.mem_iff,
    fun a b h => hbl h, fun e he => hsync.keep_of_isW he, fun a b ka kb ha hb hab => ?_,
    fun r w kr hrf' hw hr => ?_⟩, hcc⟩
  · -- SC-before between atomic events
    rcases hab with h | ⟨c, ⟨h1, -⟩, d, h2, ⟨h3, -⟩⟩ | ⟨h, -⟩ | h | h
    · exact hbl (RC11.po_sub_hb rs _ _ (den_po ▸ h))
    · exact hbl (((RC11.po_sub_hb rs _ _ (den_po ▸ h1)).trans h2).trans
        (RC11.po_sub_hb rs _ _ (den_po ▸ h3)))
    · exact hbl h
    all_goals
      have hf : a ≠ b ∧ G'.sameLoc a b ∧ G'.isW b ∧ (eco : RE Md X V O).den G' a b ∧
          (RC11.scb rs).den G' a b := by
        first
          | exact ⟨fun e => hW'.co_irrefl a (e ▸ h), (hW'.co_dom a b h).2.2, (hW'.co_dom a b h).2.1,
              .single (.inr (.inl h)), .inr (.inr (.inr (.inl h)))⟩
          | exact ⟨(frAll_facts hW' h).1, (frAll_facts hW' h).2.1, (frAll_facts hW' h).2.2,
              .single (.inr (.inr h)), .inr (.inr (.inr (.inr h)))⟩
      obtain ⟨hne, hl', hw', heco, hscb⟩ := hf
      have hlG : G.sameLoc a b := (hsame.sameLoc_iff a b).mp hl'
      by_cases ho : G.OrdAcc ord a
      · rcases hord a b hne hlG (.inr ((hsame.isW_iff b).mp hw')) ho ka kb ha hb with hab | hba
        · exact hbl (hhb a b hab)
        · exact (hcoh b a (hhb b a hba) heco).elim
      · have hob : ¬ G.OrdAcc ord b := fun h => ho (h.of_sameLoc (sameLoc_symm hlG))
        obtain ⟨ca, sa⟩ := hcut ha ho
        obtain ⟨cb, sb⟩ := hcut hb hob
        exact hl.ext a b (.inr ⟨a, b, ca, cb, .inl rfl, .single (psc_of_scb sa sb hscb), .inl rfl⟩)
  · -- reads-from between atomic events
    obtain ⟨hR, hW, hlrw⟩ := hG.rf_dom r w hrf'
    by_cases ho : G.OrdAcc ord r
    · have hne : w ≠ r := by
        rintro rfl
        exact Coh.rf_irrefl hW' hc w (hrf w w hrf')
      rcases hord w r hne (sameLoc_symm hlrw) (.inl hW) (ho.of_sameLoc hlrw)
        (hsync.keep_of_isW hW) kr hw hr with h' | h'
      · exact h'
      · exact (hcoh r w (hhb r w h') (.single (.inl (hrf r w hrf')))).elim
    · have how : ¬ G.OrdAcc ord w := fun h => ho (h.of_sameLoc (sameLoc_symm hlrw))
      have hRa := G.has_and hR hr
      obtain ⟨lw, hlw, hp⟩ := G.has_and hW hw
      have hsw := hsync.isSc_of_atomic hw how
      have hsr := hsync.isSc_of_atomic hr ho
      obtain ⟨lr, hlr, -⟩ := id hRa
      cases hap : lw.apart lr
      · exact .single (.inr (sw_of_rs (let ⟨l, hl, hs⟩ := hsw;
            ⟨l, hl, Lab.md_mono (fun m => ScLaws.sc_rel m) l hs⟩)
          (hrs.refl G w lw hlw hp) (RE.rfS_of hrf' hlw hlr hap) hRa (let ⟨l, hl, hs⟩ := hsr;
            ⟨l, hl, Lab.md_mono (fun m => ScLaws.sc_acq m) l hs⟩)))
      · -- apart modes: unordered, the read would race apart with its source and have none
        have hne : w ≠ r := by
          rintro rfl
          exact Coh.rf_irrefl hW' hc w (hrf w w hrf')
        have hrw : ¬ (RC11.hb rs).den G r w := fun h' =>
          hcoh r w (hhb r w h') (.single (.inl (hrf r w hrf')))
        refine Classical.byContradiction fun hwr => ?_
        have hrr : G.RacyRead ((RC11.hb rs).den G) r :=
          ⟨hR, w, r, .inr (maySee_of_unordered (hb := (RC11.hb rs).den G)
            (fun _ _ _ h1 h2 => Relation.TransGen.trans h1 h2) hW hlrw hrw hwr), .inl rfl,
            .inr ⟨hne, sameLoc_symm hlrw, .inl hW, ⟨lw, lr, hlw, hlr, hap⟩, hwr, hrw⟩⟩
        rw [(hok r hrr).1] at hrf'; cases hrf'

omit [ScLaws Md] in
/-- **The SC revaluation is SC on the kept events but for the causal axiom**: values, sourceless
reads, `po ∪ com` acyclic between kept events, update atomicity (`RvCtx.before_ord` on kept events;
an update and the writes it reads before are kept). Not the causal axiom: a racing read before an
unordered spawn may have to read a write of the spawned thread (docs: graphs and models, "The
causal order"); the tests in `FVM.Tests.Memory.Binding.DRF.Cau` show it. -/
theorem RvCtx.scRev_scOnO {keep : Eid → Prop} {G' : Graph Md X V O} {l : List Eid}
    {d : X → V → V} (h : RvCtx rs src keep G G' l)
    (hsrc : src = .anyValue ∨ ∀ r, G.RacyRead ((RC11.hb rs).den G) r →
      ∃ w, G.isW w ∧ G.sameLoc r w ∧ (RC11.hb rs).den G w r) :
    (G.scRev (G.RacyRead ((RC11.hb rs).den G)) l d).ScOnO src keep := by
  have hnd := h.nodup
  refine ⟨h.scRev_valOk, h.scRev_src hsrc, fun a ha => ?_, ?_⟩
  · exact before_irrefl hnd (before_of_transGen hnd
      (fun _ _ ⟨ka, kb, hab⟩ => h.before_ord ka kb hab) ha)
  · rintro a ⟨c, hc, e, hfr, hco⟩
    obtain ⟨rfl, -⟩ := den_filt.mp hc
    exact before_asymm hnd (h.before_ord (h.kW _ hco.2.1) (h.kW e hco.1) (.inr (.inr (.inr hfr))))
      hco.2.2.2

end Rule

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

section Rule
variable [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} {ord : X → Bool}
  {ok : Lab Md X V O → Prop} {G : Graph Md X V O}

/-- **Under the race rule, a graph of the fragment of locks whose atomic accesses to ordered
locations are ordered, that coherence-only accepts, is SC on the events that are not gate reads
but for the causal axiom once its coherence order is re-chosen, and keeps the axiom**: its racing
reads read from the last write before them in an order extending happens-before and the partial
SC order between cut points (`RvCtx.scRev_scOnO`); the graph has the axiom of its coherence-only
revaluation, its racing reads naming no source (`Graph.RevalAt.causalAx`). -/
theorem Graph.RaceValOk.scOn_setCo_lock {gate : Eid → Prop} (hrs : RsOk rs) (hst : RsRule rs)
    (hG : G.Wf) (hsync : G.LockModes ord gate) (hord : G.OrdFreeAtomic rs ord gate)
    (h : G.RaceValOk ((Coh.cat rs).cons src) ((RC11.hb rs).den G) ok)
    (hsrc : src = .anyValue ∨ ∀ r, G.RacyRead ((RC11.hb rs).den G) r →
      ∃ w, G.isW w ∧ G.sameLoc r w ∧ (RC11.hb rs).den G w r) :
    ∃ c : Rel, (G.setCo c).Wf ∧ (G.setCo c).RaceValOk (fun H => H.ScOnO src (fun e => ¬ gate e))
      ((RC11.hb rs).den (G.setCo c)) ok ∧ (Cat.causalAx : Ax Md X V O).holds (G.setCo c) := by
  obtain ⟨G', l, hctx, -⟩ := RvCtx.exists_lock (fun _ h => h) hrs hst hG hsync hord h
  refine ⟨_, hctx.setCo_wf (d := fun _ v => v), ?_, ?_⟩
  · rw [hb_setCo hst.rfOnly]
    exact ⟨h.1, _, hctx.scRev_wf, RvCtx.setCo_revalAt, hctx.scRev_scOnO hsrc⟩
  · obtain ⟨hS, _, -, hrev, hcons⟩ := h
    have hca : (Cat.causalAx : Ax Md X V O).holds G := RevalAt.causalAx hrev
      (fun r hr => (hS r hr).1) (hcons.2.2 _ (by simp [Coh.cat]))
    exact hca

end Rule

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

section Rule
variable [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} {ord : X → Bool}
  {ok : Lab Md X V O → Prop} {G : Graph Md X V O}

/-! ## The hypothesis with gate reads -/

/-- **The executions of a program under the race rule that are SC but at their gate reads are
race-free**: every well-formed graph with the labels of one of its runs (`P`) that SC accepts
under the rule on the events that are not gate reads of that run (`gate`, a function of the
run's labels) but for the causal axiom, which the graph keeps, races measured with RC11's
happens-before over `rs` and gate reads included. The axiom is asked of the execution, whose
racing reads take no write, as in `ScRuleFree`. -/
def ScRuleGateFree (P : (Eid → Option (Lab Md X V O)) → Prop)
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop) (src : Sourceless) (rs : RE Md X V O)
    (ok : Lab Md X V O → Prop) : Prop :=
  ∀ H : Graph Md X V O, P H.lab → H.Wf →
    H.RaceValOk (fun H' => H'.ScOnO src (fun e => ¬ gate H.lab e)) ((RC11.hb rs).den H) ok →
      (Cat.causalAx : Ax Md X V O).holds H → H.RaceFree rs

omit [ModeClass Md] [ScLaws Md] [DecidableEq X] in
/-- With no gate read, SC on the kept events is SC. -/
theorem scOn_true_iff {H : Graph Md X V O} :
    H.ScOn src (fun e => ¬ (fun (_ : Eid) => False) e) ↔ (SC.cat : Cat Md X V O).cons src H :=
  ⟨fun h => h.cons fun _ h => h, fun h => ⟨h.1, h.2.1,
    Acyclic.mono (fun _ _ h => h.2.2) (h.2.2 (.acyclic SC.ord) (by simp [SC.cat, SC.ord])),
    h.2.2 (.irrefl _) (by simp [SC.cat]), h.2.2 Cat.causalAx (by simp [SC.cat])⟩⟩

end Rule

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

section Rule
variable [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless} {ord : X → Bool}
  {ok : Lab Md X V O → Prop} {G : Graph Md X V O}

/-! ## Over memories that start at initial values -/

/-- **The same with initial values**: coherence-only over memories that start at `init`
(`Coh.splitInit`, RC11's `RC11.splitInit` among them); a racing read with no write before it reads
the initial value. -/
theorem Graph.RaceValOk.scOnInit_setCo_lock {gate : Eid → Prop} {init : X → V} (hrs : RsOk rs)
    (hst : RsRule rs) (hG : G.Wf) (hsync : G.LockModes ord gate)
    (hord : G.OrdFreeAtomic rs ord gate)
    (h : G.RaceValOk (Coh.splitInit init rs).cons ((RC11.hb rs).den G) ok) :
    ∃ c : Rel, (G.setCo c).Wf ∧ (G.setCo c).RaceValOk
      (fun H => H.ScOnO .anyValue (fun e => ¬ gate e) ∧ H.InitVal init)
      ((RC11.hb rs).den (G.setCo c)) ok ∧ (Cat.causalAx : Ax Md X V O).holds (G.setCo c) := by
  obtain ⟨G', l, hctx, hc⟩ := RvCtx.exists_lock (src := .anyValue) (fun _ h => h.1.1) hrs hst hG
    hsync hord h
  refine ⟨_, hctx.setCo_wf (d := fun x _ => init x), ?_, ?_⟩
  · rw [hb_setCo hst.rfOnly]
    exact ⟨h.1, _, hctx.scRev_wf, RvCtx.setCo_revalAt, hctx.scRev_scOnO (.inl rfl),
      hctx.scRev_initVal (fun _ _ => rfl) hc.1.2⟩
  · obtain ⟨hS, _, -, hrev, hcons⟩ := h
    have hca : (Cat.causalAx : Ax Md X V O).holds G := RevalAt.causalAx hrev
      (fun r hr => (hS r hr).1) (hcons.1.1.2.2 _ (by simp [Coh.cat]))
    exact hca

end Rule

end FVM.Concurrency
