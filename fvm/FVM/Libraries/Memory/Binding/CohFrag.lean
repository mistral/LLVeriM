import FVM.Libraries.Memory.WeakModels.Extension.JointUpd
import FVM.Libraries.Memory.Binding.DRF.Binding

/-!
# The coincidence fragment under the race rule

The race rule (`Graph.RaceValOk`, `FVM.Libraries.Memory.Binding.RaceVal`) judges a graph `G` through
a graph `G'` that the model accepts: `G` with each racing read given some value and some source,
everything else unchanged (`Graph.RevalAt`). The coincidence fragment of coherence-only and RC11
(`Graph.CohFrag`, `FVM.Libraries.Memory.WeakModels.CohFrag`) is a condition on the reads-from edges
of `G'` outside happens-before. What the rule tells about them:

* **Revaluation only adds happens-before** (`Graph.RevalAt.hb_sub`): a racing read of `G` names no
  source, so `G'` has the sources of `G` and more, with the same labels up to the values reads
  return; RC11's happens-before over a release sequence that reads neither coherence nor values
  (`RE.RfOnly`, both of RC11's) only grows (`RE.den_mono`).
* **A reads-from edge of `G'` outside happens-before into a read that does not race joins two
  atomic accesses whose modes are not apart** (`Graph.RevalAt.rf_atomic`), when `G'` is coherent
  (`irrefl (hb ; e?)` for a coherence order `e` that contains communication) and no event of it
  reads from itself: the source is a write the read may see (`Graph.SameButRval.maySee_src`), so
  the two would race otherwise. Coherence-only gives it over `eco` (`RevalAt.rf_atomic_coh`), and
  through updates read in two parts over `RC11.ecoJ` only (`RevalAt.rf_atomicJ`): a graph both
  `J` models accept may have a cycle of `hb ; eco`.
* **The reads-from edges into a racing read are the revaluation's choice**, inside happens-before
  or not: the rule constrains a racing read only through its label. So `G'` is in the fragment
  when the edges of the second item satisfy the fragment's condition and so do the racing reads'
  chosen sources (`Graph.RevalAt.cohFrag`).
* **Where every atomic write releases and every atomic read acquires** (`Graph.RelAcq`), the edges
  of the second item synchronise (`Graph.RelAcq.hb_of_rf`), for a release sequence that starts at
  every atomic write: only the racing reads' chosen sources can leave happens-before
  (`Graph.RevalAt.cohFrag_relAcq`, `…_coh`, `…J`).

**The rule over RC11 is the rule over coherence-only with an acyclic revaluation**
(`Graph.raceValOk_iff_acyclic`, `Graph.raceValOk_rc11_iff`, `Graph.raceValOk_rc11J_iff`), and an
accepted revaluation in the fragment carries a log from the one to the other
(`Graph.RaceValOk.rc11_of_frag`, `Graph.RaceValOk.rc11J_of_frag`). So, for a binding, **the
rule over RC11 and the rule over coherence-only agree on every log with an acyclic accepted
revaluation** (`Graph.AcyclicReval`, `Binding.AcyclicReval`), **or one in the fragment**
(`Binding.raceVal_wcons_iff_of_acyclic`,
`Binding.raceVal_wcons_iff_of_frag`; the exact relation, `Binding.raceVal_wcons_iff_acyclic`).

**They do not agree on every log**, even where every atomic write releases and every atomic read
acquires: such a revaluation need not exist (`GRmwS`, a log the rule over coherence-only accepts and
the rule over RC11 rejects). So that condition on the modes alone does not give the agreement. On
paper, the two rules then differ on what a program reports as well, not only on its logs: with the
update values pinned by the program's own guards, `GRmwS` reaches UB under coherence-only and in no
RC11 run (CE-B1; its graphs are checked in `FVM.Tests.Memory.Binding.CohRC11.B1`,
`FVM.Tests.Memory.Binding.CohRC11.B1Enum`, `FVM.Tests.Memory.Binding.CohRC11.B1Keys`, the step from
the program's runs to them is not formalised). For coherence-only and RC11 through updates read in
two parts, on memories that start at `init`, without tearing among joint sources, over `rs20` or
`rs11`, the agreement holds on a log with no `po ∪ rf` cycle, whose racing reads are all plain reads
(not atomic, not sequentially consistent, no update), where no sequentially consistent fence happens
before a racing read, and whose joint reading classifies the updates off the racing reads alike
(`JointRel.UpdLocal`: always per event; per access when no racing read is an access mate of an
update): Theorem B (`Graph.RaceValOk.acyclicReval_of_plainRaces`,
`Binding.raceVal_wcons_iff_of_plainRaces`, `FVM.Libraries.Memory.Binding.PlainRaces`). The racing
reads' sources are the revaluation's, and coherence and update atomicity can force one past its read
(`FVM.Tests.Memory.WeakModels.Extension.JointUpd`):
* a revaluation may choose a cycle where another does not: in plain load buffering both reads race,
  coherence-only accepts the revaluation with the cycle, and the one where both read the initial
  writes is acyclic (`FVM.Tests.Memory.WeakModels.CohFrag`, `GLBna`, `GLBna0`);
* with every update atomic among its sources (the models without joint sources): two
  acquire-release updates, each coherence-after the other thread's later plain write, have only
  cyclic revaluations under coherence-only (`GRmw`);
* through updates read in two parts too (`Coh.catJ`, per event and per access, `GRmwS`): with a
  release write of its own thread before each update and coherence-before the plain write, the
  update cannot read the initial value (the release write happens before it), cannot read the
  release write (a joint source, with the plain write between them in coherence), and cannot read
  itself; reading the plain write, in two parts, is accepted and closes the cycle. Without the
  release writes, reading the initial value is a way out (`GRmw0`).
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

namespace Graph

variable {G G' : Graph Md X V O}

/-- **Two modes are apart in `G'` exactly when they are in `G`**: apartness reads modes, not the
values reads return. -/
theorem SameButRval.apart_iff (h : G.SameButRval G') (a b : Eid) :
    G'.Apart a b ↔ G.Apart a b := by
  have lab' : ∀ {e l}, G.lab e = some l →
      ∃ l', G'.lab e = some l' ∧ (l' = l ∨ ∃ v, l' = l.setRval v) := fun {e l} he => by
    rcases h e with h | ⟨v, h⟩
    · exact ⟨l, by rw [h, he], .inl rfl⟩
    · exact ⟨l.setRval v, by rw [h, he]; rfl, .inr ⟨v, rfl⟩⟩
  constructor
  · rintro ⟨la, lb, ha, hb, hab⟩
    obtain ⟨la0, ha0, hla⟩ := h.lab_of ha
    obtain ⟨lb0, hb0, hlb⟩ := h.lab_of hb
    refine ⟨la0, lb0, ha0, hb0, ?_⟩
    rcases hla with rfl | ⟨v, rfl⟩ <;> rcases hlb with rfl | ⟨w, rfl⟩
    · exact hab
    · rwa [(Lab.apart_setRval _ _ w).2] at hab
    · rwa [(Lab.apart_setRval _ _ v).1] at hab
    · rwa [(Lab.apart_setRval _ _ v).1, (Lab.apart_setRval _ _ w).2] at hab
  · rintro ⟨la, lb, ha, hb, hab⟩
    obtain ⟨la', ha', hla⟩ := lab' ha
    obtain ⟨lb', hb', hlb⟩ := lab' hb
    refine ⟨la', lb', ha', hb', ?_⟩
    rcases hla with rfl | ⟨v, rfl⟩ <;> rcases hlb with rfl | ⟨w, rfl⟩
    · exact hab
    · rw [(Lab.apart_setRval _ _ w).2]; exact hab
    · rw [(Lab.apart_setRval _ _ v).1]; exact hab
    · rw [(Lab.apart_setRval _ _ v).1, (Lab.apart_setRval _ _ w).2]; exact hab

section Reval
variable {S : Eid → Prop}

omit [ModeClass Md] in
/-- **The revaluation keeps the sources of `G`**, when the revalued reads name none in `G`. -/
theorem RevalAt.rf_ext (h : G.RevalAt S G') (hS : ∀ r, S r → G.rf r = none) {r w : Eid}
    (hrf : G.rf r = some w) : G'.rf r = some w := by
  by_cases hr : S r
  · rw [hS r hr] at hrf; cases hrf
  · rw [h.2.1 r hr]; exact hrf

/-- **Revaluation only adds happens-before**, RC11's over a release sequence that reads neither
coherence nor values, when the revalued reads name no source in `G`. -/
theorem RevalAt.hb_sub {rs : RE Md X V O} (hrs : rs.RfOnly) (h : G.RevalAt S G')
    (hS : ∀ r, S r → G.rf r = none) :
    Rel.Sub ((RC11.hb rs).den G) ((RC11.hb rs).den G') :=
  RE.den_mono (SameButRval.of_revalAt h) (fun _ _ => h.rf_ext hS) _ (RE.rfOnly_hb hrs)

end Reval

omit [ModeClass Md] in
/-- **A read's source is a write it may see**, in `G` under `hb`, when a graph `G'` with the same
labels up to the values reads return, that keeps the source, is coherent under a happens-before
`hbE` containing `hb`, for any coherence order `e` that contains communication (`com`): a write
between the source and the read in `hb`, or the read before its source, would be a cycle of
`hbE ; e` in `G'`. Extended coherence (`eco`) is one such `e`, and so is extended coherence
through updates read in two parts (`RC11.ecoJ`, by `RC11.com_sub_ecoJ`), the coherence of
`Coh.catJ`. -/
theorem SameButRval.maySee_src {hb : Rel} {hbE e : RE Md X V O} (hsame : G.SameButRval G')
    (hW' : G'.Wf) (hsub : Rel.Sub hb (hbE.den G'))
    (hcom : Rel.Sub ((RE.com : RE Md X V O).den G') (e.den G'))
    (hirr : Irrefl ((seq hbE (opt e)).den G')) {r w : Eid} (hrf : G'.rf r = some w) :
    G.MaySee hb r w := by
  obtain ⟨hr', hw', hl'⟩ := hW'.rf_dom r w hrf
  have hmem : ∀ {a}, G'.mem a → ¬ hbE.den G' a a := fun hm ha =>
    hirr _ ⟨_, ha, .inl (den_id.mpr ⟨rfl, hm⟩)⟩
  refine ⟨(hsame.isW_iff w).mp hw', (hsame.sameLoc_iff r w).mp hl',
    fun h1 => hirr r ⟨w, hsub _ _ h1, .inr (hcom _ _ (.inl hrf))⟩, fun w' hw2 hl2 h1 h2 => ?_⟩
  have hw2' := (hsame.isW_iff w').mpr hw2
  have hl2' := (hsame.sameLoc_iff r w').mpr hl2
  have hne : w ≠ w' := by rintro rfl; exact hmem (mem_of_has hw') (hsub _ _ h1)
  have hrw : r ≠ w' := by rintro rfl; exact hmem (mem_of_has hr') (hsub _ _ h2)
  rcases hW'.co_total w w' hw' hw2' (sameLoc_trans (sameLoc_symm hl') hl2') hne with hco | hco
  · exact hirr w' ⟨r, hsub _ _ h2, .inr (hcom _ _ (.inr (.inr (.inl ⟨hrw, w, hrf, hco⟩))))⟩
  · exact hirr w ⟨w', hsub _ _ h1, .inr (hcom _ _ (.inr (.inl hco)))⟩

/-- **Under the race rule, a reads-from edge of the judged graph outside happens-before into a read
that does not race joins two atomic accesses whose modes are not apart**: for a revaluation `G'`
of the racing reads of `G` under `hb` that is coherent under a happens-before `hbE` containing
`hb`, for a coherence order `e` containing communication, and in which no event reads from
itself. The source is a write the read may see (`SameButRval.maySee_src`); outside
happens-before, a plain end or apart modes would make the two race, and the read a racing read.
For coherence-only, `RevalAt.rf_atomic_coh` and, through updates read in two parts,
`RevalAt.rf_atomicJ`. -/
theorem RevalAt.rf_atomic {hb : Rel} {hbE e : RE Md X V O} (hW' : G'.Wf)
    (h : G.RevalAt (G.RacyRead hb) G') (hsub : Rel.Sub hb (hbE.den G'))
    (hcom : Rel.Sub ((RE.com : RE Md X V O).den G') (e.den G'))
    (hirr : Irrefl ((seq hbE (opt e)).den G')) (hself : Irrefl ((RE.rf : RE Md X V O).den G'))
    {w r : Eid} (hrf : G'.rf r = some w) (hr : ¬ G.RacyRead hb r) (hn : ¬ hbE.den G' w r) :
    G'.IsAtomic w ∧ G'.IsAtomic r ∧ ¬ G'.Apart w r := by
  have hsame := SameButRval.of_revalAt h
  have hsee := hsame.maySee_src hW' hsub hcom hirr hrf
  obtain ⟨hr', hw', hl'⟩ := hW'.rf_dom r w hrf
  have hR := (hsame.isR_iff r).mp hr'
  have hl := (hsame.sameLoc_iff r w).mp hl'
  have hnwr : ¬ hb w r := fun h1 => hn (hsub _ _ h1)
  have hne : r ≠ w := by rintro rfl; exact hself r hrf
  have hat : G.IsAtomic r ∧ G.IsAtomic w := Classical.byContradiction fun hat =>
    hr ⟨hR, r, w, .inl rfl, .inr hsee, .inl ⟨hne, hl, .inr hsee.1, hat, hsee.2.2.1, hnwr⟩⟩
  refine ⟨(hsame.isAtomic_iff w).mpr hat.2, (hsame.isAtomic_iff r).mpr hat.1, fun hap => ?_⟩
  exact hr ⟨hR, w, r, .inr hsee, .inl rfl,
    .inr ⟨Ne.symm hne, sameLoc_symm hl, .inl hsee.1, (hsame.apart_iff w r).mp hap, hnwr,
      hsee.2.2.1⟩⟩

/-- **The judged graph is in the coincidence fragment** when, among its reads-from edges outside
happens-before, those between two atomic accesses whose modes are not apart into a read that does
not race, and those into a racing read (the revaluation's choice), have nothing read from their
read on (`RevalAt.rf_atomic` covers every other edge). -/
theorem RevalAt.cohFrag {hb : Rel} {hbE e : RE Md X V O} (hW' : G'.Wf)
    (h : G.RevalAt (G.RacyRead hb) G') (hsub : Rel.Sub hb (hbE.den G'))
    (hcom : Rel.Sub ((RE.com : RE Md X V O).den G') (e.den G'))
    (hirr : Irrefl ((seq hbE (opt e)).den G')) (hself : Irrefl ((RE.rf : RE Md X V O).den G'))
    (hat : ∀ w r, G'.rf r = some w → ¬ G.RacyRead hb r → G'.IsAtomic w → G'.IsAtomic r →
      ¬ G'.Apart w r → ¬ hbE.den G' w r → G'.UnreadFrom r)
    (hracy : ∀ w r, G'.rf r = some w → G.RacyRead hb r → ¬ hbE.den G' w r → G'.UnreadFrom r) :
    G'.CohFrag hbE := by
  intro w r hrf hn
  by_cases hr : G.RacyRead hb r
  · exact hracy w r hrf hr hn
  · obtain ⟨h1, h2, h3⟩ := h.rf_atomic hW' hsub hcom hirr hself hrf hr hn
    exact hat w r hrf hr h1 h2 h3 hn

/-! ## Releasing writes and acquiring reads -/

/-- **Every atomic write releases and every atomic read acquires** (an update both). -/
def RelAcq (G : Graph Md X V O) : Prop :=
  ∀ e l, G.lab e = some l → l.md ModeClass.atomic = true →
    (l.isW = true → l.md ModeClass.rel = true) ∧ (l.isR = true → l.md ModeClass.acq = true)

/-- **Where every atomic write releases and every atomic read acquires, a reads-from edge between
two atomic accesses whose modes are not apart synchronises**, for a release sequence that starts at
every atomic write. -/
theorem RelAcq.hb_of_rf {rs : RE Md X V O} (hk : G.RelAcq) (hW : G.Wf)
    (hrefl : ∀ w l, G.lab w = some l → (l.isW && l.md ModeClass.atomic) = true → rs.den G w w)
    {w r : Eid} (hrf : G.rf r = some w) (haw : G.IsAtomic w) (har : G.IsAtomic r)
    (hap : ¬ G.Apart w r) : (RC11.hb rs).den G w r := by
  obtain ⟨⟨lr, hlr, hR⟩, ⟨lw, hlw, hW'⟩, -⟩ := hW.rf_dom r w hrf
  obtain ⟨lw', hlw', haw⟩ := haw
  obtain ⟨lr', hlr', har⟩ := har
  rw [hlw] at hlw'; cases hlw'
  rw [hlr] at hlr'; cases hlr'
  have hap' : lw.apart lr = false := by
    cases hb : lw.apart lr
    · rfl
    · exact absurd ⟨lw, lr, hlw, hlr, hb⟩ hap
  exact .single (.inr (RC11.sw_of_rf (hrefl w lw hlw (by simp [hW', haw])) hlw
    ((hk w lw hlw haw).1 hW') hlr (by simp [hR, har]) ((hk r lr hlr har).2 hR) hrf hap'))

/-- **Under the race rule, where every atomic write of the judged graph releases and every atomic
read acquires, it is in the coincidence fragment over RC11's happens-before when the racing reads'
chosen sources are**: every other reads-from edge is in happens-before (`RevalAt.rf_atomic`,
`RelAcq.hb_of_rf`). -/
theorem RevalAt.cohFrag_relAcq {hb : Rel} {rs e : RE Md X V O} (hW' : G'.Wf)
    (h : G.RevalAt (G.RacyRead hb) G') (hsub : Rel.Sub hb ((RC11.hb rs).den G'))
    (hcom : Rel.Sub ((RE.com : RE Md X V O).den G') (e.den G'))
    (hirr : Irrefl ((seq (RC11.hb rs) (opt e)).den G'))
    (hself : Irrefl ((RE.rf : RE Md X V O).den G'))
    (hrefl : ∀ w l, G'.lab w = some l → (l.isW && l.md ModeClass.atomic) = true → rs.den G' w w)
    (hk : G'.RelAcq)
    (hracy : ∀ w r, G'.rf r = some w → G.RacyRead hb r → ¬ (RC11.hb rs).den G' w r →
      G'.UnreadFrom r) :
    G'.CohFrag (RC11.hb rs) :=
  h.cohFrag hW' hsub hcom hirr hself
    (fun _ _ hrf _ h1 h2 h3 hn => absurd (hk.hb_of_rf hW' hrefl hrf h1 h2 h3) hn) hracy

/-! ### For coherence-only, through updates read in two parts or not

The coherence the models give: `irrefl (hb ; eco?)` for `Coh.cat`, `irrefl (hb ; ecoJ?)` for
`Coh.catJ`, whose extended coherence through updates read in two parts contains communication
(`RC11.com_sub_ecoJ`) but is not extended coherence: a graph both `J` models accept may have a
cycle of `hb ; eco`. -/

section CohModels
variable [DecidableEq X] {hb : Rel} {rs : RE Md X V O} {src : Sourceless}

/-- `RevalAt.rf_atomic` for a revaluation coherence-only accepts. -/
theorem RevalAt.rf_atomic_coh (hW' : G'.Wf) (h : G.RevalAt (G.RacyRead hb) G')
    (hsub : Rel.Sub hb ((RC11.hb rs).den G')) (hc : (Coh.cat rs).cons src G') {w r : Eid}
    (hrf : G'.rf r = some w) (hr : ¬ G.RacyRead hb r) (hn : ¬ (RC11.hb rs).den G' w r) :
    G'.IsAtomic w ∧ G'.IsAtomic r ∧ ¬ G'.Apart w r :=
  h.rf_atomic (e := RE.eco) hW' hsub (fun _ _ h => .single h) (Coh.irrefl_hb_eco hc)
    (Coh.rf_irrefl hW' hc) hrf hr hn

/-- `RevalAt.cohFrag_relAcq` for a revaluation coherence-only accepts. -/
theorem RevalAt.cohFrag_relAcq_coh (hW' : G'.Wf) (h : G.RevalAt (G.RacyRead hb) G')
    (hsub : Rel.Sub hb ((RC11.hb rs).den G')) (hc : (Coh.cat rs).cons src G')
    (hrefl : ∀ w l, G'.lab w = some l → (l.isW && l.md ModeClass.atomic) = true → rs.den G' w w)
    (hk : G'.RelAcq)
    (hracy : ∀ w r, G'.rf r = some w → G.RacyRead hb r → ¬ (RC11.hb rs).den G' w r →
      G'.UnreadFrom r) :
    G'.CohFrag (RC11.hb rs) :=
  h.cohFrag_relAcq (e := RE.eco) hW' hsub (fun _ _ h => .single h) (Coh.irrefl_hb_eco hc)
    (Coh.rf_irrefl hW' hc) hrefl hk hracy

section Joint
variable {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O}

/-- `RevalAt.rf_atomic` for a revaluation coherence-only accepts through updates read in two
parts: its coherence is over `RC11.ecoJ`, which contains communication. -/
theorem RevalAt.rf_atomicJ (hW' : G'.Wf) (h : G.RevalAt (G.RacyRead hb) G')
    (hsub : Rel.Sub hb ((RC11.hb rs).den G')) (hc : (Coh.catJ grp pos rs J).cons src G')
    {w r : Eid} (hrf : G'.rf r = some w) (hr : ¬ G.RacyRead hb r)
    (hn : ¬ (RC11.hb rs).den G' w r) : G'.IsAtomic w ∧ G'.IsAtomic r ∧ ¬ G'.Apart w r :=
  h.rf_atomic hW' hsub (fun _ _ h => RC11.com_sub_ecoJ hW' h) (Coh.irrefl_hb_ecoJ hc)
    (Coh.rf_irreflJ hc) hrf hr hn

/-- `RevalAt.cohFrag_relAcq` for a revaluation coherence-only accepts through updates read in two
parts. -/
theorem RevalAt.cohFrag_relAcqJ (hW' : G'.Wf) (h : G.RevalAt (G.RacyRead hb) G')
    (hsub : Rel.Sub hb ((RC11.hb rs).den G')) (hc : (Coh.catJ grp pos rs J).cons src G')
    (hrefl : ∀ w l, G'.lab w = some l → (l.isW && l.md ModeClass.atomic) = true → rs.den G' w w)
    (hk : G'.RelAcq)
    (hracy : ∀ w r, G'.rf r = some w → G.RacyRead hb r → ¬ (RC11.hb rs).den G' w r →
      G'.UnreadFrom r) :
    G'.CohFrag (RC11.hb rs) :=
  h.cohFrag_relAcq hW' hsub (fun _ _ h => RC11.com_sub_ecoJ hW' h) (Coh.irrefl_hb_ecoJ hc)
    (Coh.rf_irreflJ hc) hrefl hk hracy

end Joint

end CohModels

/-! ## The rule over RC11 and over coherence-only -/

section Rule
variable {hb : Rel} {ok : Lab Md X V O → Prop}

/-- **The graph has an acyclic accepted revaluation**: a well-formed revaluation of its reads that
race under `hb` (`Graph.RevalAt`), accepted by `cons`, with `po ∪ rf` acyclic. The hypothesis under
which the rule over a model and the rule over that model plus no-thin-air agree on a log
(`Binding.raceVal_wcons_iff_of_acyclic`); a revaluation in the coincidence fragment gives one
(`Binding.raceVal_wcons_iff_of_frag`). Not every log the rule over coherence-only accepts has one
(`FVM.Tests.Memory.WeakModels.Extension.JointUpd`, `GRmwS`). -/
def AcyclicReval (G : Graph Md X V O) (cons : Graph Md X V O → Prop) (hb : Rel) : Prop :=
  ∃ G', G'.Wf ∧ G.RevalAt (G.RacyRead hb) G' ∧ cons G' ∧
    Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G')

/-- **The race rule over a model that is another plus no-thin-air is the rule over the other with
an acyclic revaluation.** -/
theorem raceValOk_iff_acyclic {c₁ c₂ : Graph Md X V O → Prop}
    (h : ∀ G', c₁ G' ↔ c₂ G' ∧ Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G')) :
    G.RaceValOk c₁ hb ok ↔ (∀ r, G.RacyRead hb r → G.rf r = none ∧ ∃ l, G.lab r = some l ∧ ok l) ∧
      ∃ G', G'.Wf ∧ G.RevalAt (G.RacyRead hb) G' ∧ c₂ G' ∧
        Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G') :=
  ⟨fun ⟨h1, G', hW, hr, hc⟩ => ⟨h1, G', hW, hr, (h G').mp hc⟩,
    fun ⟨h1, G', hW, hr, hc, ha⟩ => ⟨h1, G', hW, hr, (h G').mpr ⟨hc, ha⟩⟩⟩

variable [DecidableEq X] {rs : RE Md X V O} {src : Sourceless}

/-- **The race rule over RC11 is the rule over coherence-only with an acyclic revaluation**
(`Coh.rc11_iff`). -/
theorem raceValOk_rc11_iff :
    G.RaceValOk ((RC11.cat rs).cons src) hb ok ↔
      (∀ r, G.RacyRead hb r → G.rf r = none ∧ ∃ l, G.lab r = some l ∧ ok l) ∧
      ∃ G', G'.Wf ∧ G.RevalAt (G.RacyRead hb) G' ∧ (Coh.cat rs).cons src G' ∧
        Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G') :=
  raceValOk_iff_acyclic fun _ => Coh.rc11_iff

/-- **An accepted revaluation in the coincidence fragment carries the rule from coherence-only to
RC11** (`Coh.rc11_of_frag`): it is RC11-consistent. -/
theorem RaceValOk.rc11_of_frag
    (h1 : ∀ r, G.RacyRead hb r → G.rf r = none ∧ ∃ l, G.lab r = some l ∧ ok l)
    (hW' : G'.Wf) (hrv : G.RevalAt (G.RacyRead hb) G') (hc : (Coh.cat rs).cons src G')
    (hf : G'.CohFrag (RC11.hb rs)) : G.RaceValOk ((RC11.cat rs).cons src) hb ok :=
  ⟨h1, G', hW', hrv, Coh.rc11_of_frag hW' hc hf⟩

section Joint
variable {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O}

/-- **The same through updates read in two parts** (`Coh.rc11J_iff`). -/
theorem raceValOk_rc11J_iff :
    G.RaceValOk ((RC11.catJ grp pos rs J).cons src) hb ok ↔
      (∀ r, G.RacyRead hb r → G.rf r = none ∧ ∃ l, G.lab r = some l ∧ ok l) ∧
      ∃ G', G'.Wf ∧ G.RevalAt (G.RacyRead hb) G' ∧ (Coh.catJ grp pos rs J).cons src G' ∧
        Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G') :=
  raceValOk_iff_acyclic fun _ => Coh.rc11J_iff

/-- **The same through updates read in two parts** (`Coh.rc11J_of_frag`). -/
theorem RaceValOk.rc11J_of_frag
    (h1 : ∀ r, G.RacyRead hb r → G.rf r = none ∧ ∃ l, G.lab r = some l ∧ ok l)
    (hW' : G'.Wf) (hrv : G.RevalAt (G.RacyRead hb) G')
    (hc : (Coh.catJ grp pos rs J).cons src G') (hf : G'.CohFrag (RC11.hb rs)) :
    G.RaceValOk ((RC11.catJ grp pos rs J).cons src) hb ok :=
  ⟨h1, G', hW', hrv, Coh.rc11J_of_frag hW' hc hf⟩

end Joint

end Rule

end Graph

/-! ## The two models, as split models

What the binding-level statements below ask of a pair of split models: the one is the other plus
no-thin-air (`hR`), and a consistent graph of the other in the fragment is acyclic (`hporf`).
Coherence-only and RC11 through updates read in two parts, on memories that start at `init`, have
both (`Coh.splitInitJ_rc11_iff`, `Coh.splitInitJ_porf_of_frag`), and no tearing keeps them
(`SplitModel.withNoTearJ_cons_iff`, `SplitModel.withNoTearC_cons_iff`). -/

section Models
variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O} {rs : RE Md X V O} {init : X → V} {G : Graph Md X V O}

omit [DecidableEq X] [DecidableEq γ] in
/-- **No tearing among joint sources is a conjunct of consistency.** -/
theorem SplitModel.withNoTearJ_cons_iff {γ' : Type} {grp' : Md → Option γ'} {pos' : Md → Nat}
    {untorn : Md → Bool} {s : SplitModel Md X V O} :
    (s.withNoTearJ grp' pos' untorn).cons G ↔ s.cons G ∧ G.NoTearJ grp' pos' untorn :=
  ⟨fun ⟨⟨hp, hn⟩, hf⟩ => ⟨⟨hp, hf⟩, hn⟩, fun ⟨⟨hp, hf⟩, hn⟩ => ⟨⟨hp, hn⟩, hf⟩⟩

omit [DecidableEq X] [DecidableEq γ] in
/-- **No tearing in coherence is a conjunct of consistency.** -/
theorem SplitModel.withNoTearC_cons_iff {γ' : Type} {grp' : Md → Option γ'} {pos' : Md → Nat}
    {untorn : Md → Bool} {s : SplitModel Md X V O} :
    (s.withNoTearC grp' pos' untorn).cons G ↔ s.cons G ∧ G.NoTearC grp' pos' untorn :=
  ⟨fun ⟨⟨hp, hn⟩, hf⟩ => ⟨⟨hp, hf⟩, hn⟩, fun ⟨⟨hp, hf⟩, hn⟩ => ⟨⟨hp, hn⟩, hf⟩⟩

end Models

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

section Models
variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O} {rs : RE Md X V O} {init : X → V} {G : Graph Md X V O}

open FVM.Memory.WeakModels.Coh in
/-- **RC11 through updates read in two parts, on memories that start at `init`, is coherence-only
through them plus no-thin-air** (`Coh.rc11J_iff`). -/
theorem Coh.splitInitJ_rc11_iff :
    (RC11.splitInitJ grp pos init rs J).cons G ↔
      (Coh.splitInitJ grp pos init rs J).cons G ∧
        Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G) := by
  constructor
  · rintro ⟨⟨hc, hi⟩, hf⟩
    obtain ⟨hc', ha⟩ := Coh.rc11J_iff.mp hc
    exact ⟨⟨⟨hc', hi⟩, hf⟩, ha⟩
  · rintro ⟨⟨⟨hc, hi⟩, hf⟩, ha⟩
    exact ⟨⟨Coh.rc11J_iff.mpr ⟨hc, ha⟩, hi⟩, hf⟩

open FVM.Memory.WeakModels.Coh in
/-- **A graph coherence-only accepts through updates read in two parts, in the fragment, is
acyclic** (`Coh.porf_acyclic_of_fragJ`). -/
theorem Coh.splitInitJ_porf_of_frag (hW : G.Wf) (hc : (Coh.splitInitJ grp pos init rs J).cons G)
    (hf : G.CohFrag (RC11.hb rs)) : Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G) :=
  Coh.porf_acyclic_of_fragJ hW hc.1.1 hf

end Models

/-! ## Step 7's Core half: the judgement per log

Under the race rule a binding judges a log through a revaluation of its graph, chosen
existentially (`Graph.RaceValOk`). For a pair of models one of which is the other plus
no-thin-air, the rule over the stronger one accepts a log exactly when the rule over the weaker
accepts it through an acyclic revaluation (`Binding.raceVal_wcons_iff_acyclic`). So **the two
judgements agree on every log with an acyclic accepted revaluation** (`Binding.AcyclicReval`, over
`Graph.AcyclicReval`; `Binding.raceVal_wcons_iff_of_acyclic`), **or one in the coincidence
fragment**
(`Binding.raceVal_wcons_iff_of_frag`). On some logs they do not: no acyclic accepted revaluation
need exist, even where every atomic write releases and every atomic read acquires
(`FVM.Tests.Memory.WeakModels.Extension.JointUpd`, `GRmw`, `GRmwS`). -/

namespace Binding
variable {Q : Type → Type} {Err E : Type} [DecidableEq X] (b : Binding Q Err E Md X V O)
  {rs : RE Md X V O} {ok : Lab Md X V O → Prop} {sR sC : SplitModel Md X V O}

/-- **The log's graph has an acyclic revaluation `sm` accepts** (`Graph.AcyclicReval`), its racing
reads measured with RC11's happens-before over `rs`: the per-log hypothesis of the agreement of the
rule over `sm` and over `sm` plus no-thin-air (`raceVal_wcons_iff_of_acyclic`). The graph of a log
does not read the binding's model, so the hypothesis is the same whichever of the two `b` has. -/
def AcyclicReval (sm : SplitModel Md X V O) (rs : RE Md X V O)
    (L : List (Ev E (Access X V b.AMd))) : Prop :=
  (b.graph L).AcyclicReval sm.cons ((RC11.hb rs).den (b.graph L))

/-- **The rule over a model that is another plus no-thin-air accepts a log exactly when the rule
over the other accepts it through an acyclic revaluation.** The binding is `b` with either model;
the graph of a log does not read the model. -/
theorem raceVal_wcons_iff_acyclic
    (hR : ∀ G, sR.cons G ↔ sC.cons G ∧ Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G))
    {L : List (Ev E (Access X V b.AMd))} :
    (({ b with model := sR } : Binding Q Err E Md X V O).raceVal rs ok).WCons L ↔
      (({ b with model := sC } : Binding Q Err E Md X V O).raceVal rs ok).WCons L ∧
        b.AcyclicReval sC rs L := by
  rw [raceVal_wcons, raceVal_wcons]
  show (b.graph L).Wf ∧ (b.graph L).RaceValOk sR.cons _ ok ↔
    ((b.graph L).Wf ∧ (b.graph L).RaceValOk sC.cons _ ok) ∧ _
  rw [Graph.raceValOk_iff_acyclic hR]
  constructor
  · rintro ⟨hW, h1, G', hW', hr, hc, ha⟩
    exact ⟨⟨hW, h1, G', hW', hr, hc⟩, G', hW', hr, hc, ha⟩
  · rintro ⟨⟨hW, h1, -⟩, G', hW', hr, hc, ha⟩
    exact ⟨hW, h1, G', hW', hr, hc, ha⟩

/-- **On a log with an acyclic accepted revaluation the two judgements agree.** -/
theorem raceVal_wcons_iff_of_acyclic
    (hR : ∀ G, sR.cons G ↔ sC.cons G ∧ Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G))
    {L : List (Ev E (Access X V b.AMd))} (h : b.AcyclicReval sC rs L) :
    (({ b with model := sR } : Binding Q Err E Md X V O).raceVal rs ok).WCons L ↔
      (({ b with model := sC } : Binding Q Err E Md X V O).raceVal rs ok).WCons L := by
  rw [raceVal_wcons_iff_acyclic b hR]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩

/-- **On a log with an accepted revaluation in the coincidence fragment the two judgements
agree**, for a weaker model whose consistent graphs in the fragment are acyclic (`hporf`; for
coherence-only through updates read in two parts, `Coh.splitInitJ_porf_of_frag`). -/
theorem raceVal_wcons_iff_of_frag
    (hR : ∀ G, sR.cons G ↔ sC.cons G ∧ Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G))
    (hporf : ∀ G : Graph Md X V O, G.Wf → sC.cons G → G.CohFrag (RC11.hb rs) →
      Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G))
    {L : List (Ev E (Access X V b.AMd))}
    (h : ∃ G', G'.Wf ∧
      (b.graph L).RevalAt ((b.graph L).RacyRead ((RC11.hb rs).den (b.graph L))) G' ∧
      sC.cons G' ∧ G'.CohFrag (RC11.hb rs)) :
    (({ b with model := sR } : Binding Q Err E Md X V O).raceVal rs ok).WCons L ↔
      (({ b with model := sC } : Binding Q Err E Md X V O).raceVal rs ok).WCons L :=
  let ⟨G', hW', hr, hc, hf⟩ := h
  raceVal_wcons_iff_of_acyclic b hR ⟨G', hW', hr, hc, hporf G' hW' hc hf⟩

end Binding

end FVM.Memory.Binding
