import FVM.Libraries.Memory.Binding.UpdNone
import FVM.Libraries.Memory.Binding.DRF.GraphJ
import FVM.Libraries.Memory.Binding.DRF.Lock

/-!
# DRF-SC on one graph with every source joint

Under update atomicity with every source joint (`Coh.catJ grp pos rs JointRel.any`,
`FVM.Libraries.Memory.WeakModels.Extension.JointUpd`), an update that reads a write is atomic
towards it, and only an update that reads no write is read in two parts. With the rule for such
updates (`Graph.UpdNoneOk`, `FVM.Libraries.Memory.Binding.UpdNone`), one-graph DRF-SC reaches plain
SC (`SC.cat`), with no convexity hypothesis (`sc_of_cohAny`), where `sc_of_cohJA`
(`FVM.Libraries.Memory.Binding.DRF.GraphJ`) reaches SC through updates read in two parts and needs
accesses convex in program order.

* **Lemma 1** (`Graph.UpdNoneOk.not_co`, `Graph.UpdNoneOk.not_co_lock`): in a consistent graph
  (`Coh.catJ` with any reading) whose synchronising events are SC (`Graph.ScModes`), or in the
  fragment of locks whose ordered locations' atomic accesses are ordered (`Graph.LockModes`,
  `Graph.OrdFreeAtomic`), the rule makes every update that reads no write and does not race
  **first in coherence**. No race freedom is needed: the update's coherence-immediate predecessor
  `p` is a write it may see (no write to its location happens before an update that reads no
  write, and the update does not happen before a write coherence-before it), so as the update does
  not race, `p` and the update are atomic and not apart; both are then SC (or at an ordered
  location, where the order contradicts the update reading no write), so `p` releases, the update
  acquires, and reading `p` synchronises: `p` happens before the update in the graph where it
  reads `p`, which the rule forbids.
* **Lemma 2** (`Coh.cons_of_catJ_any`): coherence-only with every source joint, where every update
  that reads no write is first in coherence, is coherence-only (`Coh.cat`). Such an update's
  from-reads are then coherence edges, so every communication edge is a step of `RC11.comK`
  (`com_comK_any`), extended coherence and the SC order are inside their joint forms, and an update
  that reads no write is on no cycle of extended coherence: the only edges into it are from-reads
  of reads that read no write and are no updates, which no edge enters.
* **DRF-SC** (`sc_of_cohAny`, `sc_of_rc11Any`): a consistent graph with every source joint, whose
  synchronising events are SC, with no race of either kind and under the rule, is SC-consistent
  (Lemma 1, Lemma 2, `sc_of_coh_raceFreeA`); and with locks (`drf_sc_lockAny`, through
  `drf_sc_lockA`).

`FVM.Tests.Memory.Binding.DRF.GraphAny`: the lost update of two SC updates that read no
write is accepted by coherence-only with every source joint and rejected by the rule; two relaxed
updates that read no write stay accepted; and the graph that shows `sc_of_cohJA` needs convexity
is rejected by the rule.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

namespace Graph

/-- **A graph with no race of either kind has no racing read.** -/
theorem RaceFreeA.not_racyRead {hb : Rel} (h : ∀ a b, ¬ G.RaceA hb a b) (r : Eid) :
    ¬ G.RacyRead hb r :=
  fun ⟨_, a, b, _, _, hr⟩ => h a b hr

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-! ## Lemma 1: updates that read no write are first in coherence -/

section Lemma1
variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O} {src : Sourceless}

/-- **No write to its location happens before an update that reads no write**, in a consistent
graph: the update's from-read of it would close a cycle of happens-before and extended coherence
through updates read in two parts. -/
theorem not_hb_upd_none (hrs : rs.Back) (hG : G.Wf) (hc : (Coh.catJ grp pos rs J).cons src G)
    {u : Eid} (hu : G.has Lab.isU u) (hnone : G.rf u = none) {w : Eid} (hw : G.isW w)
    (hl : G.sameLoc u w) : ¬ (RC11.hb rs).den G w u := by
  by_cases hwu : w = u
  · subst hwu; exact hb_irrefl_cohJ hrs hG hc w
  have huR : G.isR u := by
    obtain ⟨l, hl, hU⟩ := hu
    exact ⟨l, hl, by cases l <;> simp_all [Lab.isU, Lab.isR]⟩
  have hfr : (frU J).den G u w := .inr ⟨u, den_filt.mpr ⟨rfl, hu⟩, Ne.symm hwu, hnone, huR, hw, hl⟩
  exact not_hb_of_ecoJ hc (.inr (.inl ⟨w, hfr, .inl (den_id.mpr ⟨rfl, mem_of_isW hw⟩)⟩))

/-- **An update does not happen before a write coherence-before it**, in a consistent graph. -/
theorem not_hb_co (hc : (Coh.catJ grp pos rs J).cons src G) {p u : Eid} (hp : G.co p u) :
    ¬ (RC11.hb rs).den G u p :=
  not_hb_of_ecoJ hc (.inl (.single (.inr (.inl hp))))

/-- **The coherence-immediate predecessor of an update that reads no write and does not race is
atomic and not apart from it**, in a consistent graph: the update may see it, and the two are not
ordered by happens-before. -/
theorem atomic_of_not_racy (hrs : rs.Back) (hG : G.Wf) (hc : (Coh.catJ grp pos rs J).cons src G)
    {u p : Eid} (hu : G.has Lab.isU u) (hnone : G.rf u = none)
    (hnr : ¬ G.RacyRead ((RC11.hb rs).den G) u) (hp : G.co p u) :
    G.IsAtomic u ∧ G.IsAtomic p ∧ ¬ G.Apart p u := by
  obtain ⟨hpW, huW, hl⟩ := hG.co_dom p u hp
  have huR : G.isR u := by
    obtain ⟨l, hl, hU⟩ := hu
    exact ⟨l, hl, by cases l <;> simp_all [Lab.isU, Lab.isR]⟩
  have hne : p ≠ u := fun e => hG.co_irrefl p (e ▸ hp)
  have hnot : ∀ w, G.isW w → G.sameLoc u w → ¬ (RC11.hb rs).den G w u :=
    fun w hw hlw => not_hb_upd_none hrs hG hc hu hnone hw hlw
  have hup := not_hb_co hc hp
  have hpu := hnot p hpW (sameLoc_symm hl)
  have hmay : G.MaySee ((RC11.hb rs).den G) u p :=
    ⟨hpW, sameLoc_symm hl, hup, fun w hw hlw _ => hnot w hw hlw⟩
  have hat : G.IsAtomic p ∧ G.IsAtomic u := Classical.byContradiction fun hat =>
    hnr ⟨huR, p, u, .inr hmay, .inl rfl, .inl ⟨hne, hl, .inl hpW, hat, hpu, hup⟩⟩
  refine ⟨hat.2, hat.1, fun hap => hnr ⟨huR, p, u, .inr hmay, .inl rfl,
    .inr ⟨hne, hl, .inl hpW, hap, hpu, hup⟩⟩⟩

end Lemma1

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

section Lemma1
variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O} {src : Sourceless}

omit [DecidableEq X] in
/-- **A releasing predecessor read by an acquiring update synchronises with it** in the graph where
the update reads it, which the rule forbids: the predecessor would happen before the update. -/
theorem Graph.UpdNoneOk.not_sync (hrs : RsOk rs) (hG : G.Wf)
    (hok : G.UpdNoneOk (RC11.hb rs).den (racyOf (RC11.hb rs).den)) {u p : Eid}
    (hu : G.has Lab.isU u) (hnone : G.rf u = none) (hnr : ¬ G.RacyRead ((RC11.hb rs).den G) u)
    (hp : G.CoImm p u) (hrel : G.has (Lab.md ModeClass.rel) p)
    (hacq : G.has (Lab.md ModeClass.acq) u) (huA : G.IsAtomic u) (hpA : G.IsAtomic p)
    (hap : ¬ G.Apart p u) : False := by
  obtain ⟨hpW, -, hl⟩ := hG.co_dom p u hp.1
  have hne : p ≠ u := fun e => hG.co_irrefl p (e ▸ hp.1)
  have hun : G.UpdNone (racyOf (RC11.hb rs).den G) u := ⟨hu, hnone, hnr⟩
  have hrf := readPred_rf_of hG hun hp
  obtain ⟨lp, hlp, hrelp⟩ := hrel
  obtain ⟨lu, hlu, hacqu⟩ := hacq
  obtain ⟨lp', hlp', hpA⟩ := hpA
  obtain ⟨lu', hlu', huA⟩ := huA
  rw [hlp] at hlp'; cases hlp'
  rw [hlu] at hlu'; cases hlu'
  obtain ⟨lp'', hlp'', hpW⟩ := hpW
  rw [hlp] at hlp''; cases hlp''
  have huR : lu.isR = true := by
    obtain ⟨l, hl', hU⟩ := hu
    rw [hlu] at hl'; cases hl'
    cases lu <;> simp_all [Lab.isU, Lab.isR]
  have hnap : lp.apart lu = false := by
    cases h : lp.apart lu
    · rfl
    · exact absurd ⟨lp, lu, hlp, hlu, h⟩ hap
  have hsw : (RC11.sw rs).den (G.readPred (racyOf (RC11.hb rs).den G)) p u :=
    RC11.sw_of_rf (hrs.refl _ p lp hlp (by simp [hpW, hpA])) hlp hrelp hlu (by simp [huR, huA])
      hacqu hrf hnap
  exact hok u p hun hp p hne ⟨lp, hlp, hpW⟩ hl (.single (.inr hsw))

/-- **Lemma 1: under the rule, an update that reads no write and does not race is first in
coherence**, in a consistent graph whose synchronising events are SC. No race freedom is needed:
its coherence-immediate predecessor is atomic and not apart from it (`atomic_of_not_racy`), so
both are SC, and reading it synchronises (`UpdNoneOk.not_sync`). -/
theorem Graph.UpdNoneOk.not_co [ScLaws Md] (hrs : RsOk rs) (hG : G.Wf)
    (hc : (Coh.catJ grp pos rs J).cons src G) (hsync : G.ScModes)
    (hok : G.UpdNoneOk (RC11.hb rs).den (racyOf (RC11.hb rs).den)) {u : Eid}
    (hu : G.has Lab.isU u) (hnone : G.rf u = none) (hnr : ¬ G.RacyRead ((RC11.hb rs).den G) u)
    (w : Eid) : ¬ G.co w u := fun hw => by
  obtain ⟨p, hp⟩ := exists_coImm hG hw
  obtain ⟨huA, hpA, hap⟩ := atomic_of_not_racy hrs.back hG hc hu hnone hnr hp.1
  obtain ⟨lu, hlu, hus⟩ := hsync.isSc_of_atomic huA
  obtain ⟨lp, hlp, hps⟩ := hsync.isSc_of_atomic hpA
  exact hok.not_sync hrs hG hu hnone hnr hp ⟨lp, hlp, Lab.md_mono ScLaws.sc_rel lp hps⟩
    ⟨lu, hlu, Lab.md_mono ScLaws.sc_acq lu hus⟩ huA hpA hap

/-- **Lemma 1 with locks**: under the rule, an update that reads no write and does not race is
first in coherence, in a consistent graph of the general fragment of locks whose ordered locations'
atomic accesses are ordered. At an ordered location the order puts the predecessor and the update
in happens-before, which coherence forbids both ways; elsewhere both are SC (`UpdNoneOk.not_co`). -/
theorem Graph.UpdNoneOk.not_co_lock [ScLaws Md] {ord : X → Bool} {gate : Eid → Prop} (hrs : RsOk rs)
    (hG : G.Wf) (hc : (Coh.catJ grp pos rs J).cons src G) (hsync : G.LockModes ord gate)
    (hord : G.OrdFreeAtomic rs ord gate)
    (hok : G.UpdNoneOk (RC11.hb rs).den (racyOf (RC11.hb rs).den)) {u : Eid}
    (hu : G.has Lab.isU u) (hnone : G.rf u = none) (hnr : ¬ G.RacyRead ((RC11.hb rs).den G) u)
    (w : Eid) : ¬ G.co w u := fun hw => by
  obtain ⟨p, hp⟩ := exists_coImm hG hw
  obtain ⟨huA, hpA, hap⟩ := atomic_of_not_racy hrs.back hG hc hu hnone hnr hp.1
  obtain ⟨hpW, huW, hl⟩ := hG.co_dom p u hp.1
  have hne : p ≠ u := fun e => hG.co_irrefl p (e ▸ hp.1)
  have hngate : ∀ e, G.isW e → ¬ gate e := fun e he hg => (hsync.gate e hg).2.1 he
  by_cases ho : G.OrdAcc ord u
  · rcases hord p u hne hl (.inl hpW) (ho.of_sameLoc (sameLoc_symm hl)) (hngate p hpW)
      (hngate u huW) hpA huA with h | h
    · exact not_hb_upd_none hrs.back hG hc hu hnone hpW (sameLoc_symm hl) h
    · exact not_hb_co hc hp.1 h
  · have hsc : ∀ e, G.IsAtomic e → ¬ G.OrdAcc ord e → G.IsSc e := fun e he hoe => by
      obtain ⟨l, hl, hA⟩ := he
      exact ⟨l, hl, (hsync.sync e l hl (Lab.md_mono (fun m hm => by
        simp [ModeClass.syncs, hm]) l hA)).resolve_right hoe⟩
    obtain ⟨lu, hlu, hus⟩ := hsc u huA ho
    obtain ⟨lp, hlp, hps⟩ := hsc p hpA fun hop => ho (hop.of_sameLoc hl)
    exact hok.not_sync hrs hG hu hnone hnr hp ⟨lp, hlp, Lab.md_mono ScLaws.sc_rel lp hps⟩
      ⟨lu, hlu, Lab.md_mono ScLaws.sc_acq lu hus⟩ huA hpA hap

end Lemma1

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-! ## Lemma 2: every source joint, sourceless updates first, is coherence-only -/

section Lemma2
variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {src : Sourceless}

omit [DecidableEq X] [DecidableEq γ] in
/-- With every source joint no update is read in two parts after a source. -/
theorem updN_any {a b : Eid} : ¬ (updN (JointRel.any : JointRel Md X V O)).den G a b := by
  intro h
  obtain ⟨-, -, m, -, hm⟩ := h
  obtain ⟨-, la, lb, -, -, hs⟩ := hm
  simp at hs

omit [DecidableEq X] [DecidableEq γ] in
/-- **Where every update that reads no write is first in coherence, a from-read is kept whole or
is a coherence edge**, with every source joint: the from-read of such an update is a coherence
edge out of it. -/
theorem frAll_any (hW : G.Wf) (hfirst : ∀ u, G.has Lab.isU u → G.rf u = none → ∀ w, ¬ G.co w u)
    {a b : Eid} (h : (frAll : RE Md X V O).den G a b) :
    (frK JointRel.any).den G a b ∨ G.co a b := by
  rcases h with h | h
  · obtain ⟨-, s, hs, -⟩ := id h
    rcases kinds (J := JointRel.any) hW hs with hk | hk | hk
    · exact .inl (.inl ⟨a, .inl hk, h⟩)
    · exact .inl (.inl ⟨a, .inr hk, h⟩)
    · exact absurd hk updN_any
  · obtain ⟨hne, hnone, ⟨l, hl, hR⟩, hbW, hab⟩ := id h
    cases hU : l.isU
    · exact .inl (.inr ⟨a, den_nonU hl hU, h⟩)
    · have haW : G.isW a := ⟨l, hl, by cases l <;> simp_all [Lab.isU, Lab.isW]⟩
      rcases hW.co_total a b haW hbW hab hne with hco | hco
      · exact .inr hco
      · exact absurd hco (hfirst a ⟨l, hl, hU⟩ hnone b)

omit [DecidableEq X] [DecidableEq γ] in
/-- **Every communication edge is a step of `comK`**, with every source joint, where every update
that reads no write is first in coherence. -/
theorem com_comK_any (hW : G.Wf)
    (hfirst : ∀ u, G.has Lab.isU u → G.rf u = none → ∀ w, ¬ G.co w u) {a b : Eid}
    (h : (com : RE Md X V O).den G a b) : (RC11.comK JointRel.any).den G a b := by
  rcases h with h | h | h
  · rcases rf_kinds (J := JointRel.any) hW h with h | ⟨_, -, hk⟩
    · exact .inl h
    · exact absurd hk updN_any
  · exact .inr (.inl h)
  · rcases frAll_any hW hfirst h with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)

omit [DecidableEq X] [DecidableEq γ] in
/-- So extended coherence is a path of `comK`. -/
theorem eco_comK_any (hW : G.Wf)
    (hfirst : ∀ u, G.has Lab.isU u → G.rf u = none → ∀ w, ¬ G.co w u) {a b : Eid}
    (h : (eco : RE Md X V O).den G a b) : (plus (RC11.comK JointRel.any)).den G a b :=
  transGen_mono (fun _ _ => com_comK_any hW hfirst) h

omit [DecidableEq X] [DecidableEq γ] in
/-- **No step of `comK` enters a read that reads no write and is not a write.** -/
theorem not_comK_into (hW : G.Wf) {x y : Eid} (hnone : G.rf x = none) (hxW : ¬ G.isW x) :
    ¬ (RC11.comK JointRel.any).den G y x := by
  rintro (h | h | h | ⟨m, ⟨n, -, hk⟩, -⟩)
  · rw [rfK_sub h] at hnone; cases hnone
  · exact hxW (hW.co_dom y x h).2.1
  · rcases frK_sub h with ⟨-, s, -, hco⟩ | ⟨-, -, -, hw, -⟩
    · exact hxW (hW.co_dom s x hco).2.1
    · exact hxW hw
  · exact updN_any hk

omit [DecidableEq X] [DecidableEq γ] in
/-- **A step of `comK` into an update first in coherence that reads no write comes from a read
that reads no write and is not a write**: from-reads of reads that read no write are the only
edges into it. -/
theorem comK_into_upd {u x : Eid} (hnone : G.rf u = none) (hco : ∀ w, ¬ G.co w u)
    (h : (RC11.comK JointRel.any).den G x u) : G.rf x = none ∧ ¬ G.isW x := by
  rcases h with h | h | (⟨m, hm, ⟨-, s, -, hs⟩⟩ | ⟨m, hm, hfn⟩) | ⟨m, ⟨n, -, hk⟩, -⟩
  · rw [rfK_sub h] at hnone; cases hnone
  · exact absurd h (hco x)
  · exact absurd hs (hco s)
  · obtain ⟨rfl, l, hl, hU⟩ := den_filt.mp hm
    obtain ⟨-, hxn, ⟨l', hl', hR⟩, -⟩ := hfn
    rw [hl] at hl'; cases hl'
    refine ⟨hxn, fun ⟨l', hl', hW'⟩ => ?_⟩
    rw [hl] at hl'; cases hl'
    cases l <;> simp_all [Lab.isU, Lab.isW, Lab.isR]
  · exact absurd hk updN_any

omit [DecidableEq X] [DecidableEq γ] in
/-- **An update first in coherence that reads no write is on no cycle of `comK`.** -/
theorem not_comK_cycle (hW : G.Wf) {u : Eid} (huW : G.isW u) (hnone : G.rf u = none)
    (hco : ∀ w, ¬ G.co w u) (h : (plus (RC11.comK JointRel.any)).den G u u) : False := by
  cases h with
  | single h => exact (comK_into_upd hnone hco h).2 huW
  | tail h1 h2 =>
    obtain ⟨hxn, hxW⟩ := comK_into_upd hnone hco h2
    cases h1 with
    | single h => exact not_comK_into hW hxn hxW h
    | tail _ h => exact not_comK_into hW hxn hxW h

/-- **The SC-before order is inside its joint form**, with every source joint, where every update
that reads no write is first in coherence. -/
theorem scb_scbJ_any (hW : G.Wf)
    (hfirst : ∀ u, G.has Lab.isU u → G.rf u = none → ∀ w, ¬ G.co w u) {a b : Eid}
    (h : (RC11.scb rs).den G a b) : (RC11.scbJ grp pos rs JointRel.any).den G a b := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · rcases frAll_any hW hfirst h with h | h
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inl h)))

/-- **The partial SC order is inside its joint form**, likewise. -/
theorem psc_pscJ_any (hW : G.Wf)
    (hfirst : ∀ u, G.has Lab.isU u → G.rf u = none → ∀ w, ¬ G.co w u) {a b : Eid}
    (h : (RC11.psc rs).den G a b) : (RC11.pscJ grp pos rs JointRel.any).den G a b := by
  rcases h with ⟨m, hs, n, h, he⟩ | ⟨f, hf, m, h, hf'⟩
  · exact .inl ⟨m, hs, n, scb_scbJ_any hW hfirst h, he⟩
  · refine .inr (.inr ⟨f, hf, m, ?_, hf'⟩)
    rcases h with h | ⟨p, h1, q, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨p, h1, q, .inl (eco_comK_any hW hfirst h2), h3⟩

open FVM.Memory.WeakModels.Coh in
/-- **Lemma 2: coherence-only with every source joint, where every update that reads no write is
first in coherence, is coherence-only.** Such an update's from-reads are coherence edges
(`frAll_any`), so extended coherence is a path of `comK` and the SC order is inside its joint form
(`eco_comK_any`, `psc_pscJ_any`); an update with a source is read whole, and one that reads no
write is on no cycle (`not_comK_cycle`) and has no write coherence-before it. -/
theorem Coh.cons_of_catJ_any (hW : G.Wf)
    (hc : (Coh.catJ grp pos rs JointRel.any).cons src G)
    (hfirst : ∀ u, G.has Lab.isU u → G.rf u = none → ∀ w, ¬ G.co w u) :
    (Coh.cat rs).cons src G := by
  have hax : ∀ ax ∈ RC11.cohAxsJ grp pos rs JointRel.any, ax.holds G := fun ax hm =>
    hc.2.2 ax (List.mem_append_left _ hm)
  refine ⟨hc.1, hc.2.1, fun ax hm => ?_⟩
  simp only [Coh.cat, RC11.cohAxs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · intro a ⟨m, h1, h2⟩
    refine hax (.irrefl (seq (RC11.hb rs) (opt (RC11.ecoJ JointRel.any)))) (by simp [RC11.cohAxsJ])
      a ⟨m, h1, ?_⟩
    rcases h2 with h2 | h2
    · exact .inl h2
    · exact .inr (.inl (eco_comK_any hW hfirst h2))
  · intro a ⟨m, h1, h2⟩
    obtain ⟨rfl, l, hl, hU⟩ := den_filt.mp h1
    have hpl := eco_comK_any hW hfirst h2
    cases hs : G.rf a with
    | some s =>
      obtain ⟨-, ⟨ls, hls, -⟩, -⟩ := hW.rf_dom a s hs
      exact hax (.irrefl (seq (updJ JointRel.any) (RC11.ecoJ JointRel.any)))
        (by simp [RC11.cohAxsJ]) a
        ⟨a, den_updJ_of hs hl hU ⟨ls, l, hls, hl, rfl⟩, .inl hpl⟩
    | none =>
      exact not_comK_cycle hW ⟨l, hl, by cases l <;> simp_all [Lab.isU, Lab.isW]⟩ hs
        (hfirst a ⟨l, hl, hU⟩ hs) hpl
  · rintro a ⟨m, h1, n, h2, h3⟩
    obtain ⟨hma, l, hl, hU⟩ := den_filt.mp h1
    subst hma
    rcases h2 with h2 | h2
    · obtain ⟨-, s, hs, -⟩ := id h2
      obtain ⟨-, ⟨ls, hls, -⟩, -⟩ := hW.rf_dom a s hs
      exact hax (.irrefl (atomicityJ JointRel.any)) (by simp [RC11.cohAxsJ]) a
        ⟨a, den_updJ_of hs hl hU ⟨ls, l, hls, hl, rfl⟩, n, h2, h3⟩
    · exact hfirst a ⟨l, hl, hU⟩ h2.2.1 n h3
  · exact fun a ha => hax (.acyclic (RC11.pscJ grp pos rs JointRel.any)) (by simp [RC11.cohAxsJ])
      a (transGen_mono (fun _ _ => psc_pscJ_any hW hfirst) ha)
  · exact hc.2.2 Cat.causalAx (by simp [Coh.catJ])

end Lemma2

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

/-! ## DRF-SC -/

section Drf
variable [ScLaws Md] [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ}
  {pos : Md → Nat} {src : Sourceless}

/-- **Under the rule, with no race of either kind, every update that reads no write is first in
coherence** (Lemma 1, `UpdNoneOk.not_co`). -/
theorem Graph.UpdNoneOk.first {J : JointRel Md X V O} (hrs : RsOk rs) (hG : G.Wf)
    (hc : (Coh.catJ grp pos rs J).cons src G) (hsync : G.ScModes) (hfree : G.RaceFreeA rs)
    (hok : G.UpdNoneOk (RC11.hb rs).den (racyOf (RC11.hb rs).den)) :
    ∀ u, G.has Lab.isU u → G.rf u = none → ∀ w, ¬ G.co w u :=
  fun _ hu hn => hok.not_co hrs hG hc hsync hu hn (RaceFreeA.not_racyRead hfree _)

end Drf

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md] {G : Graph Md X V O} {rs : RE Md X V O}

section Drf
variable [ScLaws Md] [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ}
  {pos : Md → Nat} {src : Sourceless}

/-- **Where the theorem applies, the rule is "every update that reads no write is first in
coherence"** (`UpdNoneOk.first`, `UpdNoneOk.of_first`): with SC synchronisation and no race of
either kind, it is C++'s update atomicity for updates that read no write. -/
theorem updNoneOk_iff_first {J : JointRel Md X V O} (hrs : RsOk rs) (hG : G.Wf)
    (hc : (Coh.catJ grp pos rs J).cons src G) (hsync : G.ScModes) (hfree : G.RaceFreeA rs) :
    G.UpdNoneOk (RC11.hb rs).den (racyOf (RC11.hb rs).den) ↔
      ∀ u, G.has Lab.isU u → G.rf u = none → ∀ w, ¬ G.co w u :=
  ⟨UpdNoneOk.first hrs hG hc hsync hfree, UpdNoneOk.of_first⟩

/-- **DRF-SC on one graph with every source joint**: a graph consistent under coherence-only with
every source joint, whose synchronising events are SC, with no race of either kind, and under the
rule for updates that read no write, is SC-consistent, with every update atomic. No convexity
hypothesis: Lemma 1 puts every update that reads no write first in coherence, Lemma 2 makes the
graph coherence-only consistent, and `sc_of_coh_raceFreeA` concludes. -/
theorem sc_of_cohAny (hrs : RsOk rs) (hG : G.Wf)
    (hc : (Coh.catJ grp pos rs JointRel.any).cons src G) (hsync : G.ScModes)
    (hfree : G.RaceFreeA rs) (hok : G.UpdNoneOk (RC11.hb rs).den (racyOf (RC11.hb rs).den)) :
    (SC.cat : Cat Md X V O).cons src G :=
  sc_of_coh_raceFreeA hrs hG
    (Coh.cons_of_catJ_any hG hc (UpdNoneOk.first hrs hG hc hsync hfree hok)) hsync hfree

/-- **And from RC11 with every source joint** (`sc_of_cohAny`, `Coh.cons_of_rc11J`). -/
theorem sc_of_rc11Any (hrs : RsOk rs) (hG : G.Wf)
    (hc : (RC11.catJ grp pos rs JointRel.any).cons src G) (hsync : G.ScModes)
    (hfree : G.RaceFreeA rs) (hok : G.UpdNoneOk (RC11.hb rs).den (racyOf (RC11.hb rs).den)) :
    (SC.cat : Cat Md X V O).cons src G :=
  sc_of_cohAny hrs hG (Coh.cons_of_rc11J hc) hsync hfree hok

/-- **DRF-SC with locks on one graph with every source joint**: a graph consistent under
coherence-only with every source joint, in the general fragment of locks whose ordered locations
are ordered, with no race of either kind, and under the rule, is SC-consistent once its gate reads
are removed (Lemma 1 with locks, Lemma 2, `drf_sc_lockA`). -/
theorem drf_sc_lockAny {ord : X → Bool} {gate : Eid → Prop} (hrs : RsLock rs) (hG : G.Wf)
    (hc : (Coh.catJ grp pos rs JointRel.any).cons src G) (hsync : G.LockModes ord gate)
    (hord : G.OrdFree rs ord gate) (hfree : G.RaceFreeA rs)
    (hok : G.UpdNoneOk (RC11.hb rs).den (racyOf (RC11.hb rs).den)) :
    G.ScOn src (fun e => ¬ gate e) :=
  drf_sc_lockA hrs hG
    (Coh.cons_of_catJ_any hG hc fun _ hu hn => hok.not_co_lock hrs.toRsOk hG hc hsync hord.atomic
      hu hn (RaceFreeA.not_racyRead hfree _))
    hsync hord hfree.raceFree hfree.rfApartFree

end Drf

end FVM.Memory.Binding
