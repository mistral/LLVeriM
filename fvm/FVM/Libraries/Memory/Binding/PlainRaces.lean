import FVM.Libraries.Memory.Binding.CohFrag

/-!
# Theorem B: an acyclic log whose racing reads are plain has an acyclic accepted revaluation

The race rule (`Graph.RaceValOk`, `FVM.Libraries.Memory.Binding.RaceVal`) judges a graph `G` through
a revaluation `G'` of its racing reads that the model accepts. Over coherence-only some logs have
only cyclic accepted revaluations, and there the rules over coherence-only and over RC11 differ
(`GRmwS`, `FVM.Libraries.Memory.Binding.CohFrag`). **Theorem B**
(`Graph.RaceValOk.acyclicReval_of_plainRaces`): a log the rule over coherence-only (through updates
read in two parts, `Coh.catJ`, on memories that start at `init`, with no tearing among joint
sources) accepts has an acyclic accepted revaluation (`Graph.AcyclicReval`) when its graph meets
(`Graph.PlainRaces`)

* (H1) no `po ∪ rf` cycle;
* (H2) every racing read is a plain read: not atomic, not sequentially consistent, no update
  (`Graph.RacyPlain`);
* (H3) no sequentially consistent fence happens before a racing read (`Graph.RacyNoScFence`);

and the joint reading classifies the updates off the racing reads alike in every revaluation
(`JointRel.UpdLocal`: always per event, `JointRel.updLocal_event`; per access when no racing read
is an access mate of an update, `JointRel.updLocal_acc`). So on such a log the two rules agree
(`Binding.raceVal_wcons_iff_of_plainRaces`). The conditions read labels, reads-from and RC11's
happens-before, never coherence. Where every atomic write releases and every atomic read acquires
(`Graph.RelAcq`), (H1) follows from an accepted revaluation (`…_of_relAcq`); with no atomic read,
no update and no sequentially consistent fence at all (P0, `Graph.NoAtomicReads`,
`Graph.NoScFence`), (H1)–(H3) follow (`Graph.PlainRaces.of_noAtomicReads`, `…_of_noAtomicReads`),
in an instance whose sequentially consistent modes are atomic.

**The construction** (`Graph.plainReval`): each racing read `r` reads the coherence-latest write
below it (`Graph.lowerSrc`), or no write (the initial value) when there is none. The writes below
`r` (`Graph.Lower`) are the writes to its location from which a path off the racing reads
(`Graph.OffReach`: steps of `comK` between events off them, then possibly reads-from into an
update read in two parts) reaches an event that happens before `r`; they are read off `G` alone.
The proof:

* **Lemma R** (`RC11.comK_fwd`): steps of `comK` from a write run forward in coherence, in a graph
  with update atomicity among joint sources and no update with a joint source on an `ecoJ` cycle.
* **(HB)** happens-before is the same in every revaluation at plain reads that name no source in
  `G` (`RevalAt.hb_eq`): RC11's reads reads-from only into atomic reads and updates.
* **The shortcut** (`Graph.comK_shortcut`): a racing read inside a `comK` path is entered by
  reads-from and left by a from-read, one coherence step from its source; steps between events off
  the racing reads are the same in every revaluation (`RevalAt.comK_iff`). So extended coherence
  out of an event off them in the construction is the accepted revaluation's
  (`RevalAt.ecoJ_transfer`), given (α).
* **(α)** the accepted revaluation reads a racing read at or after every write below it
  (`PlainCtx.lower_src`); **(M)** the coherence-latest write below it happens before it or is the
  source of an event that does (`PlainCtx.coMax_anchor`, by Lemma R).
* The axioms of the construction (`PlainCtx.coherence_plainReval`, `updJ_ecoJ_plainReval`,
  `atomicity_plainReval`, `psc_plainReval` under (H3), `rf_irrefl_plainReval`; well formed, values,
  initial values, no tearing) and `po ∪ rf` acyclic from (H1) and (M)
  (`PlainCtx.porf_plainReval`).

Where else coherence-only and RC11 coincide is `FVM.Libraries.Memory.Binding.CohFrag`'s (docs:
bindings, "Where coherence-only and RC11 agree"). Which hypotheses are needed: (H1) is (`GLB`,
`FVM.Tests.Memory.WeakModels.Extension.JointUpd`), and so is (H2)'s no-update part (`GRmwS`,
`GRmwSa`, CE-B1, `FVM.Tests.Memory.Binding.CohRC11`). The construction needs (H3) (`GSBf0`, `GSBf1`,
`FVM.Tests.Memory.Binding.CohRC11.ALit`: the sourceless choice is rejected), but on those logs an
acyclic accepted revaluation still exists: whether the theorem needs (H3) is open. The positive
case, plain load buffering, is `FVM.Tests.Memory.Binding.PlainRaces`.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-! ## Steps of extended coherence run forward in coherence -/

namespace RC11

open FVM.Memory.WeakModels.RC11
variable {G : Graph Md X V O} {J : JointRel Md X V O}

omit [ModeClass Md] in
/-- An event that reads and writes is an update. -/
theorem isU_of_isR_isW {l : Lab Md X V O} (hR : l.isR = true) (hW : l.isW = true) :
    l.isU = true := by
  cases l <;> simp_all [Lab.isR, Lab.isW, Lab.isU]

omit [ModeClass Md] in
/-- An update writes. -/
theorem isW_of_isU {l : Lab Md X V O} (hU : l.isU = true) : l.isW = true := by
  cases l <;> simp_all [Lab.isW, Lab.isU]

omit [ModeClass Md] in
/-- An event that reads and is no update does not write. -/
theorem not_isW_of_nonU {e : Eid} (hR : G.isR e) (h : (nonU : RE Md X V O).den G e e) :
    ¬ G.isW e := by
  obtain ⟨l, hl, hr⟩ := hR
  obtain ⟨-, l', hl', hu⟩ := den_filt.mp h
  rintro ⟨l'', hl'', hw⟩
  cases hl.symm.trans hl'
  cases hl.symm.trans hl''
  simp [isU_of_isR_isW hr hw] at hu

/-- An update with a joint source writes. -/
theorem isW_of_updJ {e : Eid} (h : (updJ J).den G e e) : G.isW e := by
  obtain ⟨-, l, hl, hu⟩ := den_filt.mp h.1
  exact ⟨l, hl, isW_of_isU hu⟩

/-- **One step of `comK` keeps coherence's direction.** From an event at or forward of the write
`x` (a write at or coherence-after `x`, or a read whose source is), a step of `comK` reaches a
write coherence-after `x`, or a read whose source is at or after it. -/
theorem comK_step_fwd (hW : G.Wf) (hrf : Irrefl ((rf : RE Md X V O).den G))
    (hat : Irrefl ((atomicityJ J).den G))
    (hue : Irrefl ((seq (updJ J) (ecoJ J) : RE Md X V O).den G)) {x e e' : Eid}
    (hwe : G.isW e → e = x ∨ G.co x e)
    (hre : ¬ G.isW e → ∃ z, G.rf e = some z ∧ (z = x ∨ G.co x z))
    (h : (comK J).den G e e') :
    (G.isW e' → G.co x e') ∧ (¬ G.isW e' → ∃ z, G.rf e' = some z ∧ (z = x ∨ G.co x z)) := by
  have htr : ∀ {a b : Eid}, (a = x ∨ G.co x a) → G.co a b → G.co x b := fun ha hab =>
    ha.elim (fun h => h ▸ hab) (fun h => hW.co_trans _ _ _ h hab)
  rcases h with ⟨m, hrfm, hk⟩ | hco | (⟨m, hk, hfr⟩ | ⟨m, hk, hfn⟩) | ⟨u, ⟨m, hrfm, hn⟩, hfu⟩
  · -- reads-from into an event read whole
    have hem : e' = m := by
      rcases hk with hk | hk
      · exact ((den_filt.mp hk).1).symm
      · exact ((den_filt.mp hk.1).1).symm
    subst hem
    have hrf' : G.rf e' = some e := hrfm
    obtain ⟨hR', hWe, hloc⟩ := hW.rf_dom _ _ hrf'
    have hx := hwe hWe
    refine ⟨fun hW' => ?_, fun _ => ⟨e, hrf', hx⟩⟩
    rcases hk with hk | hk
    · exact absurd hW' (not_isW_of_nonU hR' hk)
    · have hne : e ≠ e' := by
        rintro rfl; exact hrf e hrf'
      rcases hW.co_total e e' hWe hW' (sameLoc_symm hloc) hne with hc | hc
      · exact htr hx hc
      · exact absurd ⟨e', hk, .inl (.tail (.single (.inr (.inl hc))) (.inl ⟨e', hrf', .inr hk⟩))⟩
          (hue e')
  · -- coherence
    have hWe := (hW.co_dom _ _ hco).1
    exact ⟨fun _ => htr (hwe hWe) hco, fun h => absurd (hW.co_dom _ _ hco).2.1 h⟩
  · -- from-reads kept whole, of an event with a source
    obtain ⟨rfl, -⟩ : m = e ∧ True := by
      rcases hk with hk | hk
      · exact ⟨((den_filt.mp hk).1).symm, trivial⟩
      · exact ⟨((den_filt.mp hk.1).1).symm, trivial⟩
    obtain ⟨hne, w0, hw0, hco⟩ := hfr
    have hWe' := (hW.co_dom _ _ hco).2.1
    refine ⟨fun _ => ?_, fun h => absurd hWe' h⟩
    obtain ⟨hR, -, hloc⟩ := hW.rf_dom _ _ hw0
    rcases hk with hk | hk
    · obtain ⟨z, hz, hx⟩ := hre (not_isW_of_nonU hR hk)
      cases hz.symm.trans hw0
      exact htr hx hco
    · have hWm := isW_of_updJ hk
      have hloc' : G.sameLoc m e' := sameLoc_trans hloc (hW.co_dom _ _ hco).2.2
      rcases hW.co_total m e' hWm hWe' hloc' hne with hc | hc
      · exact htr (hwe hWm) hc
      · exact absurd ⟨m, hk, e', ⟨hne, w0, hw0, hco⟩, hc⟩ (hat m)
  · -- from-reads of a sourceless event that is no update
    obtain ⟨rfl, -⟩ := den_filt.mp hk
    obtain ⟨-, hnone, hR, -, -⟩ := hfn
    obtain ⟨z, hz, -⟩ := hre (not_isW_of_nonU hR hk)
    simp [hnone] at hz
  · -- reads-from into an update read in two parts, then its from-reads
    obtain ⟨rfl, -⟩ := den_filt.mp hn.1
    have hrf' : G.rf m = some e := hrfm
    have hWe := (hW.rf_dom _ _ hrf').2.1
    rcases hfu with ⟨m', hn', hfr⟩ | ⟨m', hu', hfn⟩
    · obtain ⟨rfl, -⟩ := den_filt.mp hn'.1
      obtain ⟨-, w0, hw0, hco⟩ := hfr
      cases hrf'.symm.trans hw0
      exact ⟨fun _ => htr (hwe hWe) hco, fun h => absurd (hW.co_dom _ _ hco).2.1 h⟩
    · obtain ⟨rfl, -⟩ := den_filt.mp hu'
      obtain ⟨-, hnone, -⟩ := hfn
      simp [hrf'] at hnone

/-- **Lemma R: steps of extended coherence that pass no update read in two parts from its write
part to its read part run forward in coherence.** In a well-formed graph where no event reads
from itself, update atomicity among joint sources holds and no update with a joint source is on a
cycle of `ecoJ`, a path of `comK` from a write `x` reaches a write coherence-after `x`, or a read
whose source is `x` or coherence-after it. -/
theorem comK_fwd (hW : G.Wf) (hrf : Irrefl ((rf : RE Md X V O).den G))
    (hat : Irrefl ((atomicityJ J).den G))
    (hue : Irrefl ((seq (updJ J) (ecoJ J) : RE Md X V O).den G)) {x y : Eid} (hx : G.isW x)
    (h : (plus (comK J)).den G x y) :
    (G.isW y → G.co x y) ∧ (¬ G.isW y → ∃ z, G.rf y = some z ∧ (z = x ∨ G.co x z)) := by
  induction h with
  | single h => exact comK_step_fwd hW hrf hat hue (fun _ => .inl rfl) (fun h => absurd hx h) h
  | tail _ h ih => exact comK_step_fwd hW hrf hat hue (fun hw => .inr (ih.1 hw)) ih.2 h

/-- **Lemma R, reflexive form**: along `comK*` from a write `x`, every write reached is `x` or
coherence-after it, and every other event reached reads from `x` or a write coherence-after it. -/
theorem comK_star_fwd (hW : G.Wf) (hrf : Irrefl ((rf : RE Md X V O).den G))
    (hat : Irrefl ((atomicityJ J).den G))
    (hue : Irrefl ((seq (updJ J) (ecoJ J) : RE Md X V O).den G)) {x y : Eid} (hx : G.isW x)
    (h : (star (comK J)).den G x y) :
    (G.isW y → y = x ∨ G.co x y) ∧ (¬ G.isW y → ∃ z, G.rf y = some z ∧ (z = x ∨ G.co x z)) := by
  rcases h with h | h
  · obtain ⟨rfl, -⟩ := den_id.mp h
    exact ⟨fun _ => .inl rfl, fun h => absurd hx h⟩
  · have := comK_fwd hW hrf hat hue hx h
    exact ⟨fun hw => .inr (this.1 hw), this.2⟩

end RC11

namespace Coh
open FVM.Memory.WeakModels.Coh
variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O} {G : Graph Md X V O} {rs : RE Md X V O} {src : Sourceless}

/-- Update atomicity among joint sources, from a graph coherence-only accepts. -/
theorem irrefl_atomicityJ (hc : (catJ grp pos rs J).cons src G) :
    Irrefl ((RE.atomicityJ J : RE Md X V O).den G) :=
  hc.2.2 (.irrefl _) (by simp [catJ, RC11.cohAxsJ])

/-- No update with a joint source on a cycle of `ecoJ`, from a graph coherence-only accepts. -/
theorem irrefl_updJ_ecoJ (hc : (catJ grp pos rs J).cons src G) :
    Irrefl ((seq (updJ J) (RC11.ecoJ J) : RE Md X V O).den G) :=
  hc.2.2 (.irrefl _) (by simp [catJ, RC11.cohAxsJ])

/-- **Lemma R in a graph coherence-only accepts** (`RC11.comK_fwd`). -/
theorem comK_fwd (hW : G.Wf) (hc : (catJ grp pos rs J).cons src G) {x y : Eid}
    (hx : G.isW x) (h : (plus (RC11.comK J)).den G x y) :
    (G.isW y → G.co x y) ∧ (¬ G.isW y → ∃ z, G.rf y = some z ∧ (z = x ∨ G.co x z)) :=
  RC11.comK_fwd hW (rf_irreflJ hc) (irrefl_atomicityJ hc) (irrefl_updJ_ecoJ hc) hx h

/-- **Lemma R in a graph coherence-only accepts**, reflexive form (`RC11.comK_star_fwd`). -/
theorem comK_star_fwd (hW : G.Wf) (hc : (catJ grp pos rs J).cons src G) {x y : Eid}
    (hx : G.isW x) (h : (star (RC11.comK J)).den G x y) :
    (G.isW y → y = x ∨ G.co x y) ∧ (¬ G.isW y → ∃ z, G.rf y = some z ∧ (z = x ∨ G.co x z)) :=
  RC11.comK_star_fwd hW (rf_irreflJ hc) (irrefl_atomicityJ hc) (irrefl_updJ_ecoJ hc) hx h

end Coh

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-! ## Revaluations agree on the steps off the revalued reads -/

/-- **The joint reading classifies the updates off `S` alike in every revaluation of `G` at `S`**:
an update outside `S` has a joint source, or is read in two parts, in a revaluation exactly when it
does in `G`. The per-event reading has it at every `S` (`JointRel.updLocal_event`). -/
def JointRel.UpdLocal (J : JointRel Md X V O) (G : Graph Md X V O) (S : Eid → Prop) : Prop :=
  ∀ G₁ : Graph Md X V O, G.RevalAt S G₁ → ∀ u, ¬ S u →
    ((updJ J).den G₁ u u ↔ (updJ J).den G u u) ∧ ((updN J).den G₁ u u ↔ (updN J).den G u u)

namespace Graph

variable {G G₁ : Graph Md X V O} {S : Eid → Prop} {J : JointRel Md X V O}

section Transfer

omit [ModeClass Md] in
theorem RevalAt.same (h : G.RevalAt S G₁) : G.SameButRval G₁ := SameButRval.of_revalAt h

omit [ModeClass Md] in
theorem RevalAt.rf_off (h : G.RevalAt S G₁) {e : Eid} (he : ¬ S e) : G₁.rf e = G.rf e :=
  h.2.1 e he

omit [ModeClass Md] in
theorem RevalAt.fr_iff (h : G.RevalAt S G₁) {a b : Eid} (ha : ¬ S a) : G₁.fr a b ↔ G.fr a b := by
  simp only [Graph.fr, h.rf_off ha, h.1]

omit [ModeClass Md] in
theorem RevalAt.frNone_iff (h : G.RevalAt S G₁) {a b : Eid} (ha : ¬ S a) :
    G₁.frNone a b ↔ G.frNone a b := by
  simp only [Graph.frNone, h.rf_off ha, h.same.isR_iff, h.same.isW_iff, h.same.sameLoc_iff]

omit [ModeClass Md] in
theorem RevalAt.filt_iff (h : G.RevalAt S G₁) {p : Lab Md X V O → Bool} (hp : Lab.RvalBlind p)
    {a b : Eid} : (filt p).den G₁ a b ↔ (filt p).den G a b := by
  rw [den_filt, den_filt, h.same.has_iff hp]

omit [ModeClass Md] in
theorem nonU_eq {a b : Eid} (h : (nonU : RE Md X V O).den G a b) : a = b := (den_filt.mp h).1

theorem updJ_eq {a b : Eid} (h : (updJ J).den G a b) : a = b := (den_filt.mp h.1).1

theorem updN_eq {a b : Eid} (h : (updN J).den G a b) : a = b := (den_filt.mp h.1).1

theorem RevalAt.updJ_iff (hJ : J.UpdLocal G S) (h : G.RevalAt S G₁) {a b : Eid} (ha : ¬ S a) :
    (updJ J).den G₁ a b ↔ (updJ J).den G a b := by
  constructor
  · intro hu; obtain rfl := updJ_eq hu; exact ((hJ G₁ h a ha).1).mp hu
  · intro hu; obtain rfl := updJ_eq hu; exact ((hJ G₁ h a ha).1).mpr hu

theorem RevalAt.updN_iff (hJ : J.UpdLocal G S) (h : G.RevalAt S G₁) {a b : Eid} (ha : ¬ S a) :
    (updN J).den G₁ a b ↔ (updN J).den G a b := by
  constructor
  · intro hu; obtain rfl := updN_eq hu; exact ((hJ G₁ h a ha).2).mp hu
  · intro hu; obtain rfl := updN_eq hu; exact ((hJ G₁ h a ha).2).mpr hu

omit [ModeClass Md] in
theorem rvalBlind_nonU : Lab.RvalBlind (fun l : Lab Md X V O => !l.isU) := fun l v => by
  simp only [Lab.rvalBlind_isU l v]

theorem RevalAt.kept_iff (hJ : J.UpdLocal G S) (h : G.RevalAt S G₁) {a b : Eid} (ha : ¬ S a) :
    (union nonU (updJ J)).den G₁ a b ↔ (union nonU (updJ J)).den G a b :=
  or_congr (h.filt_iff rvalBlind_nonU) (h.updJ_iff hJ ha)

theorem RevalAt.rfK_iff (hJ : J.UpdLocal G S) (h : G.RevalAt S G₁) {a b : Eid} (hb : ¬ S b) :
    (rfK J).den G₁ a b ↔ (rfK J).den G a b := by
  constructor
  · rintro ⟨m, hrf, hk⟩
    have hm : m = b := by rcases hk with hk | hk; exact nonU_eq hk; exact updJ_eq hk
    subst hm
    exact ⟨m, (h.rf_off hb).symm.trans hrf, (h.kept_iff hJ hb).mp hk⟩
  · rintro ⟨m, hrf, hk⟩
    have hm : m = b := by rcases hk with hk | hk; exact nonU_eq hk; exact updJ_eq hk
    subst hm
    exact ⟨m, (h.rf_off hb).trans hrf, (h.kept_iff hJ hb).mpr hk⟩

theorem RevalAt.frK_iff (hJ : J.UpdLocal G S) (h : G.RevalAt S G₁) {a b : Eid} (ha : ¬ S a) :
    (frK J).den G₁ a b ↔ (frK J).den G a b := by
  constructor
  · rintro (⟨m, hk, hfr⟩ | ⟨m, hk, hfn⟩)
    · have hm : a = m := by rcases hk with hk | hk; exact nonU_eq hk; exact updJ_eq hk
      subst hm
      exact .inl ⟨a, (h.kept_iff hJ ha).mp hk, (h.fr_iff ha).mp hfr⟩
    · obtain rfl := nonU_eq hk
      exact .inr ⟨a, (h.filt_iff rvalBlind_nonU).mp hk, (h.frNone_iff ha).mp hfn⟩
  · rintro (⟨m, hk, hfr⟩ | ⟨m, hk, hfn⟩)
    · have hm : a = m := by rcases hk with hk | hk; exact nonU_eq hk; exact updJ_eq hk
      subst hm
      exact .inl ⟨a, (h.kept_iff hJ ha).mpr hk, (h.fr_iff ha).mpr hfr⟩
    · obtain rfl := nonU_eq hk
      exact .inr ⟨a, (h.filt_iff rvalBlind_nonU).mpr hk, (h.frNone_iff ha).mpr hfn⟩

theorem RevalAt.rfU_iff (hJ : J.UpdLocal G S) (h : G.RevalAt S G₁) {a b : Eid} (hb : ¬ S b) :
    (rfU J).den G₁ a b ↔ (rfU J).den G a b := by
  constructor
  · rintro ⟨m, hrf, hk⟩
    obtain rfl := updN_eq hk
    exact ⟨m, (h.rf_off hb).symm.trans hrf, (h.updN_iff hJ hb).mp hk⟩
  · rintro ⟨m, hrf, hk⟩
    obtain rfl := updN_eq hk
    exact ⟨m, (h.rf_off hb).trans hrf, (h.updN_iff hJ hb).mpr hk⟩

theorem RevalAt.frU_iff (hJ : J.UpdLocal G S) (h : G.RevalAt S G₁) {a b : Eid} (ha : ¬ S a) :
    (frU J).den G₁ a b ↔ (frU J).den G a b := by
  constructor
  · rintro (⟨m, hk, hfr⟩ | ⟨m, hk, hfn⟩)
    · obtain rfl := updN_eq hk
      exact .inl ⟨a, (h.updN_iff hJ ha).mp hk, (h.fr_iff ha).mp hfr⟩
    · obtain rfl := (den_filt.mp hk).1
      exact .inr ⟨a, (h.filt_iff Lab.rvalBlind_isU).mp hk, (h.frNone_iff ha).mp hfn⟩
  · rintro (⟨m, hk, hfr⟩ | ⟨m, hk, hfn⟩)
    · obtain rfl := updN_eq hk
      exact .inl ⟨a, (h.updN_iff hJ ha).mpr hk, (h.fr_iff ha).mpr hfr⟩
    · obtain rfl := (den_filt.mp hk).1
      exact .inr ⟨a, (h.filt_iff Lab.rvalBlind_isU).mpr hk, (h.frNone_iff ha).mpr hfn⟩

omit [ModeClass Md] in
/-- An update of a revaluation is outside the revalued set, when no event of the set is an update
in `G`. -/
theorem RevalAt.not_S_of_isU (h : G.RevalAt S G₁) (hSU : ∀ r, S r → ¬ G.has Lab.isU r)
    {u : Eid} (hu : G₁.has Lab.isU u) : ¬ S u :=
  fun hs => hSU u hs ((h.same.has_iff Lab.rvalBlind_isU u).mp hu)

/-- **A step of `comK` between events outside `S` is the same in a revaluation at `S` and in
`G`**, when no event of `S` is an update and the reading classifies the updates off `S` alike. -/
theorem RevalAt.comK_iff (hJ : J.UpdLocal G S) (h : G.RevalAt S G₁)
    (hSU : ∀ r, S r → ¬ G.has Lab.isU r) {a b : Eid} (ha : ¬ S a) (hb : ¬ S b) :
    (RC11.comK J).den G₁ a b ↔ (RC11.comK J).den G a b := by
  have hS0 : ∀ {u : Eid} {G₂ : Graph Md X V O}, G.RevalAt S G₂ → (updN J).den G₂ u u → ¬ S u :=
    fun {u} {G₂} h₂ hu => h₂.not_S_of_isU hSU (by
      obtain ⟨-, l, hl, hU⟩ := den_filt.mp hu.1; exact ⟨l, hl, hU⟩)
  constructor
  · rintro (hk | hco | hk | ⟨u, hu, hf⟩)
    · exact .inl ((h.rfK_iff hJ hb).mp hk)
    · exact .inr (.inl (show G.co a b from h.1 ▸ (hco : G₁.co a b)))
    · exact .inr (.inr (.inl ((h.frK_iff hJ ha).mp hk)))
    · have hu' : ¬ S u := by obtain ⟨m, -, hn⟩ := hu; obtain rfl := updN_eq hn; exact hS0 h hn
      exact .inr (.inr (.inr ⟨u, (h.rfU_iff hJ hu').mp hu, (h.frU_iff hJ hu').mp hf⟩))
  · rintro (hk | hco | hk | ⟨u, hu, hf⟩)
    · exact .inl ((h.rfK_iff hJ hb).mpr hk)
    · exact .inr (.inl (show G₁.co a b from h.1 ▸ (hco : G.co a b)))
    · exact .inr (.inr (.inl ((h.frK_iff hJ ha).mpr hk)))
    · have hu' : ¬ S u := by
        obtain ⟨m, -, hn⟩ := hu; obtain rfl := updN_eq hn; exact hS0 (RevalAt.refl G S) hn
      exact .inr (.inr (.inr ⟨u, (h.rfU_iff hJ hu').mpr hu, (h.frU_iff hJ hu').mpr hf⟩))

end Transfer

/-! ## Racing reads leave paths of extended coherence by a coherence step -/

section Shortcut

/-- **A step of `comK` between two events outside `S`.** -/
def comKOff (G₁ : Graph Md X V O) (J : JointRel Md X V O) (S : Eid → Prop) : Rel :=
  fun a b => (RC11.comK J).den G₁ a b ∧ ¬ S a ∧ ¬ S b

/-- A step of `comK` into an event that does not write is reads-from. -/
theorem comK_into_nonW (hW : G₁.Wf) {a b : Eid} (h : (RC11.comK J).den G₁ a b)
    (hb : ¬ G₁.isW b) : G₁.rf b = some a := by
  rcases h with ⟨m, hrf, hk⟩ | hco | (⟨m, -, hfr⟩ | ⟨m, -, hfn⟩) | ⟨u, -, hfu⟩
  · have hm : m = b := by rcases hk with hk | hk; exact nonU_eq hk; exact updJ_eq hk
    subst hm; exact hrf
  · exact absurd (hW.co_dom _ _ hco).2.1 hb
  · obtain ⟨-, w0, -, hco⟩ := hfr; exact absurd (hW.co_dom _ _ hco).2.1 hb
  · exact absurd hfn.2.2.2.1 hb
  · rcases hfu with ⟨m, -, hfr⟩ | ⟨m, -, hfn⟩
    · obtain ⟨-, w0, -, hco⟩ := hfr; exact absurd (hW.co_dom _ _ hco).2.1 hb
    · exact absurd hfn.2.2.2.1 hb

/-- A step of `comK` out of an event that does not write is one of its from-reads. -/
theorem comK_from_nonW (hW : G₁.Wf) {a b : Eid} (h : (RC11.comK J).den G₁ a b)
    (ha : ¬ G₁.isW a) : G₁.fr a b ∨ G₁.frNone a b := by
  rcases h with ⟨m, hrf, -⟩ | hco | (⟨m, hk, hfr⟩ | ⟨m, hk, hfn⟩) | ⟨u, ⟨m, hrf, -⟩, -⟩
  · exact absurd (hW.rf_dom _ _ hrf).2.1 ha
  · exact absurd (hW.co_dom _ _ hco).1 ha
  · have hm : a = m := by rcases hk with hk | hk; exact nonU_eq hk; exact updJ_eq hk
    subst hm; exact .inl hfr
  · obtain rfl := nonU_eq hk; exact .inr hfn
  · exact absurd (hW.rf_dom _ _ hrf).2.1 ha

omit [ModeClass Md] in
/-- The target of a from-read writes. -/
theorem isW_of_frAll (hW : G₁.Wf) {a b : Eid} (h : G₁.fr a b ∨ G₁.frNone a b) : G₁.isW b := by
  rcases h with ⟨-, w0, -, hco⟩ | hfn
  · exact (hW.co_dom _ _ hco).2.1
  · exact hfn.2.2.2.1

/-- **The shortcut.** A path of `comK` from an event outside `S`, in a graph where no event of `S`
writes, is a path of steps between events outside `S` up to its end: a racing read inside the
path is entered by reads-from and left by one of its from-reads, a coherence step from its source.
At an end in `S`, the path is such a path to the end's source. -/
theorem comK_shortcut (hW : G₁.Wf) (hSW : ∀ r, S r → ¬ G₁.isW r) {a b : Eid} (ha : ¬ S a)
    (h : (plus (RC11.comK J)).den G₁ a b) :
    (¬ S b → Relation.TransGen (G₁.comKOff J S) a b) ∧
      (S b → ∃ m, (m = a ∨ Relation.TransGen (G₁.comKOff J S) a m) ∧ G₁.rf b = some m) := by
  have hWS : ∀ {e}, G₁.isW e → ¬ S e := fun he hs => hSW _ hs he
  induction h with
  | single hab =>
    refine ⟨fun hb => .single ⟨hab, ha, hb⟩, fun hb => ⟨a, .inl rfl, ?_⟩⟩
    exact comK_into_nonW hW hab (hSW _ hb)
  | @tail c b _ hcb ih =>
    by_cases hc : S c
    · obtain ⟨m, hm, hrf⟩ := ih.2 hc
      rcases comK_from_nonW hW hcb (hSW _ hc) with ⟨-, w0, hw0, hco⟩ | hfn
      · cases hrf.symm.trans hw0
        have hb : ¬ S b := hWS (hW.co_dom _ _ hco).2.1
        have hm' : ¬ S m := hWS (hW.rf_dom _ _ hrf).2.1
        have hs : G₁.comKOff J S m b := ⟨.inr (.inl hco), hm', hb⟩
        exact ⟨fun _ => hm.elim (fun h => h ▸ .single hs) (fun h => .tail h hs),
          fun hs => absurd hs hb⟩
      · rw [hfn.2.1] at hrf; cases hrf
    · refine ⟨fun hb => .tail (ih.1 hc) ⟨hcb, hc, hb⟩, fun hb => ⟨c, .inr (ih.1 hc),
        comK_into_nonW hW hcb (hSW _ hb)⟩⟩

end Shortcut

/-! ## Extended coherence out of an event off the revalued reads -/

section EcoTransfer

variable {G₂ : Graph Md X V O}

omit [ModeClass Md] in
theorem transGen_of_star_tail {r : Rel} {a b c : Eid} (h : a = b ∨ Relation.TransGen r a b)
    (hbc : r b c) : Relation.TransGen r a c :=
  h.elim (fun h => h ▸ .single hbc) (fun h => .tail h hbc)

omit [ModeClass Md] in
/-- An event of `S`, a plain read of `G`, is no update in a revaluation. -/
theorem RevalAt.not_isU (h : G.RevalAt S G₁) (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r)
    {r : Eid} (hr : S r) : ¬ G₁.has Lab.isU r := by
  intro hu
  obtain ⟨l, hl, hp⟩ := hSP r hr
  obtain ⟨l', hl', hu'⟩ := (h.same.has_iff Lab.rvalBlind_isU r).mp hu
  cases hl.symm.trans hl'
  simp [hu'] at hp

omit [ModeClass Md] in
/-- An event of `S` does not write in a revaluation. -/
theorem RevalAt.not_isW (h : G.RevalAt S G₁) (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r)
    {r : Eid} (hr : S r) : ¬ G₁.isW r := by
  intro hw
  obtain ⟨l, hl, hp⟩ := hSP r hr
  obtain ⟨l', hl', hw'⟩ := (h.same.isW_iff r).mp hw
  cases hl.symm.trans hl'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  simp [RC11.isU_of_isR_isW hp.1 hw'] at hp

omit [ModeClass Md] in
/-- An event of `S` is no update, as a filter of a revaluation. -/
theorem RevalAt.nonU_of (h : G.RevalAt S G₁) (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r)
    {r : Eid} (hr : S r) : (nonU : RE Md X V O).den G₁ r r := by
  obtain ⟨l, hl, hp⟩ := hSP r hr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  exact (h.filt_iff rvalBlind_nonU).mpr (den_nonU hl hp.2)

theorem RevalAt.comKOff_iff (hJ : J.UpdLocal G S) (h : G.RevalAt S G₁)
    (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r) {a b : Eid} :
    G₁.comKOff J S a b ↔ G.comKOff J S a b :=
  ⟨fun ⟨hs, ha, hb⟩ => ⟨(h.comK_iff hJ (fun _ hr => (RevalAt.refl G S).not_isU hSP hr) ha hb).mp hs,
      ha, hb⟩,
    fun ⟨hs, ha, hb⟩ => ⟨(h.comK_iff hJ (fun _ hr => (RevalAt.refl G S).not_isU hSP hr) ha hb).mpr
      hs, ha, hb⟩⟩

theorem RevalAt.comKOff_plus (hJ : J.UpdLocal G S) (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂)
    (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r) {a b : Eid}
    (h : Relation.TransGen (G₁.comKOff J S) a b) : Relation.TransGen (G₂.comKOff J S) a b :=
  transGen_mono (fun _ _ hs => (h₂.comKOff_iff hJ hSP).mpr ((h₁.comKOff_iff hJ hSP).mp hs)) h

theorem comKOff_plus_comK {a b : Eid} (h : Relation.TransGen (G₁.comKOff J S) a b) :
    (plus (RC11.comK J)).den G₁ a b :=
  transGen_mono (fun _ _ hs => hs.1) h

/-- **A path of `comK` from an event outside `S` in one revaluation is one in another**, when the
first one's sources of the events of `S` are at or coherence-before the second one's. -/
theorem RevalAt.comK_plus_transfer (hJ : J.UpdLocal G S) (h₁ : G.RevalAt S G₁)
    (h₂ : G.RevalAt S G₂) (hW₁ : G₁.Wf) (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r)
    (hα : ∀ r m, S r → G₁.rf r = some m → ∃ s, G₂.rf r = some s ∧ (s = m ∨ G.co m s))
    {x y : Eid} (hx : ¬ S x) (h : (plus (RC11.comK J)).den G₁ x y) :
    (plus (RC11.comK J)).den G₂ x y := by
  have hsc := comK_shortcut hW₁ (fun r hr => h₁.not_isW hSP hr) hx h
  by_cases hy : S y
  · obtain ⟨m, hm, hrf⟩ := hsc.2 hy
    obtain ⟨s, hs, hms⟩ := hα y m hy hrf
    have hm₂' : x = m ∨ Relation.TransGen ((RC11.comK J).den G₂) x m := by
      rcases hm with rfl | hm
      · exact .inl rfl
      · exact .inr (comKOff_plus_comK (h₁.comKOff_plus hJ h₂ hSP hm))
    have hrfK : (rfK J).den G₂ s y := ⟨y, hs, .inl (h₂.nonU_of hSP hy)⟩
    rcases hms with rfl | hco
    · exact transGen_of_star_tail hm₂' (.inl hrfK)
    · have hco₂ : (RC11.comK J).den G₂ m s := .inr (.inl (show G₂.co m s from h₂.1 ▸ hco))
      exact .tail (transGen_of_star_tail hm₂' hco₂) (.inl hrfK)
  · exact comKOff_plus_comK (h₁.comKOff_plus hJ h₂ hSP (hsc.1 hy))

/-- `comK*` likewise. -/
theorem RevalAt.comK_star_transfer (hJ : J.UpdLocal G S) (h₁ : G.RevalAt S G₁)
    (h₂ : G.RevalAt S G₂) (hW₁ : G₁.Wf) (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r)
    (hα : ∀ r m, S r → G₁.rf r = some m → ∃ s, G₂.rf r = some s ∧ (s = m ∨ G.co m s))
    {x y : Eid} (hx : ¬ S x) (h : (star (RC11.comK J)).den G₁ x y) :
    (star (RC11.comK J)).den G₂ x y := by
  rcases h with h | h
  · obtain ⟨rfl, hm⟩ := den_id.mp h
    exact .inl (den_id.mpr ⟨rfl, (h₂.same.mem_iff x).mpr ((h₁.same.mem_iff x).mp hm)⟩)
  · exact .inr (h₁.comK_plus_transfer hJ h₂ hW₁ hSP hα hx h)

omit [ModeClass Md] in
theorem RevalAt.isU_not_S {G₃ : Graph Md X V O} (h : G.RevalAt S G₃)
    (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r) {u : Eid} (hu : G₃.has Lab.isU u) :
    ¬ S u := fun hs => h.not_isU hSP hs hu

theorem RevalAt.frU_transfer (hJ : J.UpdLocal G S) (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂)
    (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r) {a b : Eid}
    (h : (frU J).den G₁ a b) : (frU J).den G₂ a b := by
  have ha : ¬ S a := by
    rcases h with ⟨m, hk, -⟩ | ⟨m, hk, -⟩
    · obtain rfl := updN_eq hk
      obtain ⟨-, l, hl, hU⟩ := den_filt.mp hk.1
      exact h₁.isU_not_S hSP ⟨l, hl, hU⟩
    · obtain ⟨rfl, hU⟩ := den_filt.mp hk
      exact h₁.isU_not_S hSP hU
  exact (h₂.frU_iff hJ ha).mpr ((h₁.frU_iff hJ ha).mp h)

theorem RevalAt.rfU_transfer (hJ : J.UpdLocal G S) (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂)
    (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r) {a b : Eid}
    (h : (rfU J).den G₁ a b) : (rfU J).den G₂ a b := by
  have hb : ¬ S b := by
    obtain ⟨m, -, hk⟩ := h
    obtain rfl := updN_eq hk
    obtain ⟨-, l, hl, hU⟩ := den_filt.mp hk.1
    exact h₁.isU_not_S hSP ⟨l, hl, hU⟩
  exact (h₂.rfU_iff hJ hb).mpr ((h₁.rfU_iff hJ hb).mp h)

theorem frU_isW (hW : G₁.Wf) {a b : Eid} (h : (frU J).den G₁ a b) : G₁.isW b := by
  rcases h with ⟨m, -, hfr⟩ | ⟨m, -, hfn⟩
  · exact isW_of_frAll hW (.inl hfr)
  · exact isW_of_frAll hW (.inr hfn)

/-- **Extended coherence out of an event outside `S` in one revaluation is extended coherence in
another**, when the first one's sources of the events of `S` are at or coherence-before the
second one's (the shortcut, `comK_shortcut`). -/
theorem RevalAt.ecoJ_transfer (hJ : J.UpdLocal G S) (h₁ : G.RevalAt S G₁)
    (h₂ : G.RevalAt S G₂) (hW₁ : G₁.Wf) (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r)
    (hα : ∀ r m, S r → G₁.rf r = some m → ∃ s, G₂.rf r = some s ∧ (s = m ∨ G.co m s))
    {x y : Eid} (hx : ¬ S x) (h : (RC11.ecoJ J).den G₁ x y) : (RC11.ecoJ J).den G₂ x y := by
  have hzS : ∀ {a b : Eid}, (frU J).den G₁ a b → ¬ S b := fun hf hs =>
    h₁.not_isW hSP hs (frU_isW hW₁ hf)
  rcases h with h | ⟨z, hf, hs⟩ | ⟨z, hs, hr⟩ | ⟨z, hf, w, hs, hr⟩
  · exact .inl (h₁.comK_plus_transfer hJ h₂ hW₁ hSP hα hx h)
  · exact .inr (.inl ⟨z, h₁.frU_transfer hJ h₂ hSP hf,
      h₁.comK_star_transfer hJ h₂ hW₁ hSP hα (hzS hf) hs⟩)
  · exact .inr (.inr (.inl ⟨z, h₁.comK_star_transfer hJ h₂ hW₁ hSP hα hx hs,
      h₁.rfU_transfer hJ h₂ hSP hr⟩))
  · exact .inr (.inr (.inr ⟨z, h₁.frU_transfer hJ h₂ hSP hf, w,
      h₁.comK_star_transfer hJ h₂ hW₁ hSP hα (hzS hf) hs, h₁.rfU_transfer hJ h₂ hSP hr⟩))

end EcoTransfer

/-! ## Happens-before is the same in every revaluation at plain reads -/

section HB

variable [DecidableEq X] {rs : RE Md X V O}

omit [ModeClass Md] [DecidableEq X] in
theorem _root_.FVM.Concurrency.Lab.setRval_inv (l : Lab Md X V O) (v : V) :
    ∃ v', (l.setRval v).setRval v' = l := by
  cases l with
  | rd m x v0 => exact ⟨v0, rfl⟩
  | upd m x v0 w => exact ⟨v0, rfl⟩
  | _ => exact ⟨v, rfl⟩

omit [ModeClass Md] [DecidableEq X] in
/-- **Same labels up to the values reads return is symmetric.** -/
theorem SameButRval.symm (h : G.SameButRval G₁) : G₁.SameButRval G := by
  intro e
  rcases h e with h | ⟨v, h⟩
  · exact .inl h.symm
  · cases hG : G.lab e with
    | none => left; rw [h, hG]; rfl
    | some l =>
      obtain ⟨v', hv'⟩ := Lab.setRval_inv l v
      right; exact ⟨v', by rw [h, hG]; simp [hv']⟩

omit [DecidableEq X] in
theorem RevalAt.rfS_guard (h : G.RevalAt S G₁) {w r : Eid} (hr : ¬ S r)
    (hs : (rfS : RE Md X V O).den G₁ w r) :
    (rfS : RE Md X V O).den { G₁ with rf := G.rf } w r :=
  ⟨show G.rf r = some w by rw [← h.rf_off hr]; exact hs.1, hs.2⟩

omit [DecidableEq X] in
theorem RevalAt.updChain_guard (h : G.RevalAt S G₁) (hSU : ∀ r, S r → ¬ G.has Lab.isU r)
    {a b : Eid} (hc : (star (seq rfS (filt Lab.isU)) : RE Md X V O).den G₁ a b) :
    (star (seq rfS (filt Lab.isU)) : RE Md X V O).den { G₁ with rf := G.rf } a b := by
  have step : ∀ {x y : Eid}, (seq rfS (filt Lab.isU) : RE Md X V O).den G₁ x y →
      (seq rfS (filt Lab.isU) : RE Md X V O).den { G₁ with rf := G.rf } x y := by
    rintro x y ⟨u, hs, hf⟩
    obtain ⟨rfl, hU⟩ := den_filt.mp hf
    exact ⟨u, h.rfS_guard (h.not_S_of_isU hSU hU) hs, hf⟩
  rcases hc with hc | hc
  · exact .inl hc
  · exact .inr (transGen_mono (fun _ _ => step) hc)

/-- **Synchronises-with of a revaluation at plain reads uses only the sources of `G`**: its
reads-from edges enter atomic reads and updates (`RC11.sw`, `rs20`, `rs11`), none of which is
revalued. -/
theorem RevalAt.sw_guard (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11) (h : G.RevalAt S G₁)
    (hSA : ∀ r, S r → G.has (fun l => !l.md ModeClass.atomic && !l.isU) r) {a b : Eid}
    (hsw : (RC11.sw rs).den G₁ a b) : (RC11.sw rs).den { G₁ with rf := G.rf } a b := by
  have hSU : ∀ r, S r → ¬ G.has Lab.isU r := fun r hr ⟨l, hl, hu⟩ => by
    obtain ⟨l', hl', hp⟩ := hSA r hr
    cases hl.symm.trans hl'
    simp [hu] at hp
  obtain ⟨c1, hA, c2, hB, c3, hrs', c4, hrfS, c5, hC, hDE⟩ := hsw
  obtain ⟨rfl, hat⟩ := den_filt.mp hC
  have hc4 : ¬ S c4 := by
    intro hs
    have hat' : G.has (Lab.md ModeClass.atomic) c4 := (h.same.has_iff (Lab.rvalBlind_md _) c4).mp
      (by obtain ⟨l, hl, hp⟩ := hat; exact ⟨l, hl, by simp only [Bool.and_eq_true] at hp; exact
          hp.2⟩)
    obtain ⟨l, hl, hp⟩ := hSA c4 hs
    obtain ⟨l', hl', hp'⟩ := hat'
    cases hl.symm.trans hl'
    simp [hp'] at hp
  refine ⟨c1, hA, c2, hB, c3, ?_, c4, h.rfS_guard hc4 hrfS, c4, hC, hDE⟩
  rcases hrs with rfl | rfl
  · obtain ⟨d, hf, hch⟩ := hrs'
    exact ⟨d, hf, h.updChain_guard hSU hch⟩
  · obtain ⟨d1, hf1, d2, hopt, d3, hf2, hch⟩ := hrs'
    exact ⟨d1, hf1, d2, hopt, d3, hf2, h.updChain_guard hSU hch⟩

/-- **(HB) Happens-before of a revaluation at plain reads is `G`'s**, inside it: RC11's over
either release sequence reads reads-from only into atomic reads and updates. -/
theorem RevalAt.hb_sub_back (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11) (h : G.RevalAt S G₁)
    (hSA : ∀ r, S r → G.has (fun l => !l.md ModeClass.atomic && !l.isU) r) :
    Rel.Sub ((RC11.hb rs).den G₁) ((RC11.hb rs).den G) := by
  intro a b hab
  have hH : (RC11.hb rs).den { G₁ with rf := G.rf } a b :=
    transGen_mono (fun _ _ hs => hs.elim (fun hp => .inl hp) fun hs => .inr (h.sw_guard hrs hSA hs))
      hab
  have hrsO : rs.RfOnly := by rcases hrs with rfl | rfl; exact rfOnly_rs20; exact rfOnly_rs11
  exact RE.den_mono (G := { G₁ with rf := G.rf }) (G' := G) (SameButRval.symm h.same)
    (fun _ _ h => h) _ (rfOnly_hb hrsO) a b hH

/-- **(HB) Happens-before is the same in `G` and in a revaluation at plain reads** that name no
source in `G`. -/
theorem RevalAt.hb_eq (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11) (h : G.RevalAt S G₁)
    (hSA : ∀ r, S r → G.has (fun l => !l.md ModeClass.atomic && !l.isU) r)
    (hS : ∀ r, S r → G.rf r = none) {a b : Eid} :
    (RC11.hb rs).den G₁ a b ↔ (RC11.hb rs).den G a b := by
  have hrsO : rs.RfOnly := by rcases hrs with rfl | rfl; exact rfOnly_rs20; exact rfOnly_rs11
  exact ⟨fun hab => h.hb_sub_back hrs hSA a b hab, fun hab => h.hb_sub hrsO hS a b hab⟩

end HB

/-! ## The writes a racing read must read at or after -/

section Lower

omit [ModeClass Md] in
/-- The first step of a path. -/
theorem transGen_head' {r : Rel} {a b : Eid} (h : Relation.TransGen r a b) :
    r a b ∨ ∃ c, r a c ∧ Relation.TransGen r c b := by
  induction h with
  | single h => exact .inl h
  | tail _ hcb ih =>
    rcases ih with h | ⟨c, h1, h2⟩
    · exact .inr ⟨_, h, .single hcb⟩
    · exact .inr ⟨c, h1, .tail h2 hcb⟩

omit [ModeClass Md] in
theorem transGen_cons {r : Rel} {a b c : Eid} (h1 : r a b) (h2 : Relation.TransGen r b c) :
    Relation.TransGen r a c :=
  (Relation.TransGen.single h1).trans h2

omit [ModeClass Md] in
theorem star_trans' {r : Rel} {a b c : Eid} (h1 : a = b ∨ Relation.TransGen r a b)
    (h2 : b = c ∨ Relation.TransGen r b c) : a = c ∨ Relation.TransGen r a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact .inr h1
    · exact .inr (h1.trans h2)

/-- **`x` reaches `a` off `S`**: by steps of `comK` between events outside `S`, then possibly
reads-from into an update read in two parts. -/
def OffReach (G : Graph Md X V O) (J : JointRel Md X V O) (S : Eid → Prop) (x a : Eid) : Prop :=
  (x = a ∨ Relation.TransGen (G.comKOff J S) x a) ∨
    ∃ z, (x = z ∨ Relation.TransGen (G.comKOff J S) x z) ∧ (rfU J).den G z a

theorem OffReach.cons {x y a : Eid} (h : x = y ∨ Relation.TransGen (G.comKOff J S) x y)
    (h' : G.OffReach J S y a) : G.OffReach J S x a := by
  rcases h' with h' | ⟨z, hz, hr⟩
  · exact .inl (star_trans' h h')
  · exact .inr ⟨z, star_trans' h hz, hr⟩

/-- **The writes below the racing read `r`** under `hb`: the writes to `r`'s location from which a
path off `S` reaches an event that happens before `r`. A revaluation coherence accepts reads `r`
from one of them or a write coherence-after it (`RevalAt.lower_src`). -/
def Lower (G : Graph Md X V O) (J : JointRel Md X V O) (S : Eid → Prop) (hb : Rel)
    (r x : Eid) : Prop :=
  G.isW x ∧ G.sameLoc x r ∧ ∃ a, G.OffReach J S x a ∧ hb a r

/-- `m` is the coherence-latest of the events `P` holds of. -/
def IsCoMax (G : Graph Md X V O) (P : Eid → Prop) (m : Eid) : Prop :=
  P m ∧ ∀ x, P x → x = m ∨ G.co x m

omit [ModeClass Md] in
/-- **A coherence-latest one exists** among writes to one location of a well-formed graph, when
there is one. -/
theorem exists_coMax {P : Eid → Prop} (hW : G₁.Wf) (r : Eid)
    (hP : ∀ x, P x → G₁.isW x ∧ G₁.sameLoc x r) (hne : ∃ x, P x) : ∃ m, G₁.IsCoMax P m := by
  classical
  have key : ∀ l : List Eid, (∃ x ∈ l, P x) → ∃ m, P m ∧ ∀ x ∈ l, P x → x = m ∨ G₁.co x m := by
    intro l
    induction l with
    | nil => rintro ⟨x, hx, -⟩; cases hx
    | cons y l ih =>
      intro hex
      by_cases hl : ∃ x ∈ l, P x
      · obtain ⟨m, hm, hmax⟩ := ih hl
        by_cases hy : P y
        · by_cases hym : y = m
          · subst hym
            refine ⟨y, hm, fun x hx hpx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact .inl rfl
            · exact hmax x hx hpx
          · have hyl := hP y hy
            have hml := hP m hm
            rcases hW.co_total y m hyl.1 hml.1 (sameLoc_trans hyl.2 (sameLoc_symm hml.2)) hym
              with hc | hc
            · refine ⟨m, hm, fun x hx hpx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact .inr hc
              · exact hmax x hx hpx
            · refine ⟨y, hy, fun x hx hpx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact .inl rfl
              · rcases hmax x hx hpx with rfl | hxm
                · exact .inr hc
                · exact .inr (hW.co_trans _ _ _ hxm hc)
        · refine ⟨m, hm, fun x hx hpx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hpx hy
          · exact hmax x hx hpx
      · obtain ⟨x, hx, hpx⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨x, hpx, fun z hz hpz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact .inl rfl
          · exact absurd ⟨z, hz, hpz⟩ hl
        · exact absurd ⟨x, hx, hpx⟩ hl
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm, hmax⟩ := key G₁.events ⟨x, (mem_events x).mpr (mem_of_isW (hP x hx).1), hx⟩
  exact ⟨m, hm, fun z hz => hmax z ((mem_events z).mpr (mem_of_isW (hP z hz).1)) hz⟩

end Lower

/-! ## The construction's setting -/

section Ctx

/-- A step of `comK` stays at one location. -/
theorem comK_sameLoc (hW : G₁.Wf) {a b : Eid} (h : (RC11.comK J).den G₁ a b) :
    G₁.sameLoc a b := by
  have hfr : ∀ {c d : Eid}, G₁.fr c d → G₁.sameLoc c d := fun ⟨_, w0, hw0, hco⟩ =>
    sameLoc_trans (hW.rf_dom _ _ hw0).2.2 (hW.co_dom _ _ hco).2.2
  rcases h with ⟨m, hrf, hk⟩ | hco | (⟨m, hk, hf⟩ | ⟨m, hk, hfn⟩) | ⟨u, ⟨m, hrf, hn⟩, hfu⟩
  · have hm : m = b := by rcases hk with hk | hk; exact nonU_eq hk; exact updJ_eq hk
    subst hm; exact sameLoc_symm (hW.rf_dom _ _ hrf).2.2
  · exact (hW.co_dom _ _ hco).2.2
  · have hm : a = m := by rcases hk with hk | hk; exact nonU_eq hk; exact updJ_eq hk
    subst hm; exact hfr hf
  · obtain rfl := nonU_eq hk; exact hfn.2.2.2.2
  · obtain rfl := updN_eq hn
    have h1 : G₁.sameLoc a m := sameLoc_symm (hW.rf_dom _ _ hrf).2.2
    rcases hfu with ⟨m', hn', hf⟩ | ⟨m', hu', hfn⟩
    · obtain rfl := updN_eq hn'; exact sameLoc_trans h1 (hfr hf)
    · obtain rfl := (den_filt.mp hu').1; exact sameLoc_trans h1 hfn.2.2.2.2

theorem comK_plus_sameLoc (hW : G₁.Wf) {a b : Eid} (h : (plus (RC11.comK J)).den G₁ a b) :
    G₁.sameLoc a b := by
  induction h with
  | single h => exact comK_sameLoc hW h
  | tail _ h ih => exact sameLoc_trans ih (comK_sameLoc hW h)

theorem comKOff_plus_end {a b : Eid} (h : Relation.TransGen (G₁.comKOff J S) a b) : ¬ S b := by
  induction h with
  | single h => exact h.2.2
  | tail _ h _ => exact h.2.2

variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {rs : RE Md X V O} {G' : Graph Md X V O}

/-- **The setting of the construction**: `G'` is a well-formed revaluation of `G` at `S` that
coherence-only through updates read in two parts accepts; the events of `S` are plain reads (not
atomic, not sequentially consistent, no update) with no source in `G`; the release sequence is one
of RC11's; the reading classifies the updates off `S` alike in every revaluation. -/
structure PlainCtx (grp : Md → Option γ) (pos : Md → Nat) (rs : RE Md X V O)
    (J : JointRel Md X V O) (G G' : Graph Md X V O) (S : Eid → Prop) : Prop where
  /-- the release sequence is one of RC11's -/
  hrs : rs = RC11.rs20 ∨ rs = RC11.rs11
  /-- the reading classifies the updates off `S` alike in every revaluation -/
  hJ : J.UpdLocal G S
  /-- the events of `S` are plain reads: not atomic, not sequentially consistent, no update -/
  plain : ∀ r, S r →
    G.has (fun l => l.isR && !l.md ModeClass.atomic && !l.md ModeClass.sc && !l.isU) r
  /-- the events of `S` have no source in `G` -/
  nosrc : ∀ r, S r → G.rf r = none
  /-- the revaluation is well formed -/
  wf' : G'.Wf
  /-- `G'` is a revaluation of `G` at `S` -/
  reval : G.RevalAt S G'
  /-- coherence-only through updates read in two parts accepts the revaluation -/
  cons' : (Coh.catJ grp pos rs J).cons .anyValue G'

namespace PlainCtx

variable (hs : PlainCtx grp pos rs J G G' S)
include hs

theorem plainRead : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r := fun r hr => by
  obtain ⟨l, hl, hp⟩ := hs.plain r hr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  exact ⟨l, hl, by simp [hp.1.1.1, hp.2]⟩

theorem plainNonAtomic : ∀ r, S r → G.has (fun l => !l.md ModeClass.atomic && !l.isU) r :=
    fun r hr => by
  obtain ⟨l, hl, hp⟩ := hs.plain r hr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  exact ⟨l, hl, by simp [hp.1.1.2, hp.2]⟩

theorem notUpd : ∀ r, S r → ¬ G.has Lab.isU r :=
  fun _ hr => (RevalAt.refl G S).not_isU hs.plainRead hr

theorem rfOnly : rs.RfOnly := by rcases hs.hrs with rfl | rfl; exact rfOnly_rs20; exact rfOnly_rs11

/-- Happens-before of a revaluation at `S` is `G`'s. -/
theorem hb_iff {G₁ : Graph Md X V O} (h₁ : G.RevalAt S G₁) {a b : Eid} :
    (RC11.hb rs).den G₁ a b ↔ (RC11.hb rs).den G a b :=
  h₁.hb_eq hs.hrs hs.plainNonAtomic hs.nosrc

theorem co_irrefl {x : Eid} (h : G.co x x) : False := by
  rw [← hs.reval.1] at h; exact hs.wf'.co_irrefl x h

theorem co_trans {x y z : Eid} (h1 : G.co x y) (h2 : G.co y z) : G.co x z := by
  rw [← hs.reval.1] at h1 h2 ⊢; exact hs.wf'.co_trans _ _ _ h1 h2

theorem irrefl_accepted : Irrefl ((seq (RC11.hb rs) (opt (RC11.ecoJ J)) : RE Md X V O).den G') :=
  Coh.irrefl_hb_ecoJ hs.cons'

theorem comKOff_accepted {a b : Eid} (h : Relation.TransGen (G.comKOff J S) a b) :
    (plus (RC11.comK J)).den G' a b :=
  comKOff_plus_comK ((RevalAt.refl G S).comKOff_plus hs.hJ hs.reval hs.plainRead h)

/-- **(α) A revaluation coherence accepts reads a racing read at or after every write below it.** -/
theorem lower_src {r x : Eid} (hr : S r) (hx : G.Lower J S ((RC11.hb rs).den G) r x) :
    ∃ s, G'.rf r = some s ∧ (s = x ∨ G.co x s) := by
  obtain ⟨hWx, hloc, a, hreach, hba⟩ := hx
  have hWx' : G'.isW x := (hs.reval.same.isW_iff x).mpr hWx
  have hr' : ¬ G'.isW r := hs.reval.not_isW hs.plainRead hr
  have hrx : r ≠ x := fun h => hr' (h ▸ hWx')
  have hnu : (nonU : RE Md X V O).den G' r r := hs.reval.nonU_of hs.plainRead hr
  have hloc' : G'.sameLoc r x := (hs.reval.same.sameLoc_iff r x).mpr (sameLoc_symm hloc)
  have key : ¬ (frK J).den G' r x := by
    intro hfk
    have hstep : (RC11.comK J).den G' r x := .inr (.inr (.inl hfk))
    have heco : (RC11.ecoJ J).den G' r a := by
      rcases hreach with (rfl | hp) | ⟨z, hz, hrfU⟩
      · exact .inl (.single hstep)
      · exact .inl (transGen_cons hstep (hs.comKOff_accepted hp))
      · have hrfU' := (RevalAt.refl G S).rfU_transfer hs.hJ hs.reval hs.plainRead hrfU
        rcases hz with rfl | hz
        · exact .inr (.inr (.inl ⟨x, .inr (.single hstep), hrfU'⟩))
        · exact .inr (.inr (.inl ⟨z, .inr (transGen_cons hstep (hs.comKOff_accepted hz)),
            hrfU'⟩))
    have hba' : (RC11.hb rs).den G' a r :=
      hs.reval.hb_sub hs.rfOnly hs.nosrc a r hba
    exact hs.irrefl_accepted a ⟨r, hba', .inr heco⟩
  have hR' : G'.isR r := (hs.reval.same.isR_iff r).mpr (by
    obtain ⟨l, hl, hp⟩ := hs.plainRead r hr
    simp only [Bool.and_eq_true] at hp
    exact ⟨l, hl, hp.1⟩)
  cases hrf : G'.rf r with
  | none => exact absurd (.inr ⟨r, hnu, hrx, hrf, hR', hWx', hloc'⟩) key
  | some s =>
    obtain ⟨-, hWs, hls⟩ := hs.wf'.rf_dom r s hrf
    by_cases hxs : x = s
    · exact ⟨s, rfl, .inl hxs.symm⟩
    · rcases hs.wf'.co_total x s hWx' hWs (sameLoc_trans (sameLoc_symm hloc') hls) hxs with
        hc | hc
      · exact ⟨s, rfl, .inr (show G.co x s from hs.reval.1 ▸ hc)⟩
      · exact absurd (.inl ⟨r, .inl hnu, hrx, s, hrf, hc⟩) key

/-- **(M) The coherence-latest write below a racing read is anchored**: it happens before the read,
or is the source in `G` of an event off `S` that does (Lemma R). -/
theorem coMax_anchor {r m : Eid} (hm : G.IsCoMax (G.Lower J S ((RC11.hb rs).den G) r) m) :
    (RC11.hb rs).den G m r ∨ ∃ a, ¬ S a ∧ G.rf a = some m ∧ (RC11.hb rs).den G a r := by
  obtain ⟨⟨hWm, hlocm, a, hreach, hba⟩, hmax⟩ := hm
  have hWm' : G'.isW m := (hs.reval.same.isW_iff m).mpr hWm
  have hco : ∀ {x y : Eid}, G'.co x y → G.co x y := fun h => hs.reval.1 ▸ h
  have hirr : ∀ {z : Eid}, G.co m z → G.Lower J S ((RC11.hb rs).den G) r z → False :=
    fun hmz hz => by
      rcases hmax _ hz with rfl | hzm
      · exact hs.co_irrefl hmz
      · exact hs.co_irrefl (hs.co_trans hmz hzm)
  have locG : ∀ {x y : Eid}, G'.sameLoc x y → G.sameLoc x y := fun h =>
    (hs.reval.same.sameLoc_iff _ _).mp h
  rcases hreach with (rfl | hp) | ⟨z, hz, hrfU⟩
  · exact .inl hba
  · have hp' := hs.comKOff_accepted hp
    have hfwd := Coh.comK_fwd hs.wf' hs.cons' hWm' hp'
    have hma : G.sameLoc m a := locG (comK_plus_sameLoc hs.wf' hp')
    have hSa : ¬ S a := comKOff_plus_end hp
    by_cases hWa : G'.isW a
    · exact absurd (hirr (hco (hfwd.1 hWa)) ⟨(hs.reval.same.isW_iff a).mp hWa,
        sameLoc_trans (sameLoc_symm hma) hlocm, a, .inl (.inl rfl), hba⟩) id
    · obtain ⟨z, hz, hmz⟩ := hfwd.2 hWa
      have hzG : G.rf a = some z := (hs.reval.rf_off hSa).symm.trans hz
      obtain ⟨hRa', hWz', hlaz⟩ := hs.wf'.rf_dom a z hz
      have hWz : G.isW z := (hs.reval.same.isW_iff z).mp hWz'
      have hnu : (nonU : RE Md X V O).den G a a := by
        obtain ⟨l, hl, hR⟩ := (hs.reval.same.isR_iff a).mp hRa'
        refine den_nonU hl ?_
        cases hu : l.isU
        · rfl
        · exact absurd ((hs.reval.same.isW_iff a).mpr ⟨l, hl, RC11.isW_of_isU hu⟩) hWa
      have hSz : ¬ S z := fun h => (RevalAt.refl G S).not_isW hs.plainRead h hWz
      have hz_low : G.Lower J S ((RC11.hb rs).den G) r z :=
        ⟨hWz, sameLoc_trans (sameLoc_trans (sameLoc_symm (locG hlaz)) (sameLoc_symm hma)) hlocm,
          a, .inl (.inr (.single ⟨.inl ⟨a, hzG, .inl hnu⟩, hSz, hSa⟩)), hba⟩
      rcases hmz with rfl | hmz
      · exact .inr ⟨a, hSa, hzG, hba⟩
      · exact absurd (hirr (hco hmz) hz_low) id
  · obtain ⟨a', hrfa, hn⟩ := hrfU
    have ha' : a' = a := updN_eq hn
    rw [ha'] at hrfa hn
    have hSa : ¬ S a := (RevalAt.refl G S).isU_not_S hs.plainRead (by
      obtain ⟨-, l, hl, hU⟩ := den_filt.mp hn.1; exact ⟨l, hl, hU⟩)
    rcases hz with rfl | hz
    · exact .inr ⟨a, hSa, hrfa, hba⟩
    · have hp' := hs.comKOff_accepted hz
      have hza : G.rfE z a := hrfa
      have hza' : G'.rf a = some z := (hs.reval.rf_off hSa).trans hrfa
      have hWz' : G'.isW z := (hs.wf'.rf_dom a z hza').2.1
      have hmz := (Coh.comK_fwd hs.wf' hs.cons' hWm' hp').1 hWz'
      have hmzl : G.sameLoc m z := locG (comK_plus_sameLoc hs.wf' hp')
      exact absurd (hirr (hco hmz) ⟨(hs.reval.same.isW_iff z).mp hWz',
        sameLoc_trans (sameLoc_symm hmzl) hlocm, a, .inr ⟨z, .inl rfl, ⟨a, hrfa, hn⟩⟩, hba⟩) id

end PlainCtx

end Ctx

/-! ## The construction: each racing read reads the coherence-latest write below it -/

section Build

variable {G₂ : Graph Md X V O}

omit [ModeClass Md] in
theorem RevalAt.isW_iff₂ (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂) (e : Eid) :
    G₁.isW e ↔ G₂.isW e :=
  (h₁.same.isW_iff e).trans (h₂.same.isW_iff e).symm

omit [ModeClass Md] in
theorem RevalAt.isR_iff₂ (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂) (e : Eid) :
    G₁.isR e ↔ G₂.isR e :=
  (h₁.same.isR_iff e).trans (h₂.same.isR_iff e).symm

omit [ModeClass Md] in
theorem RevalAt.sameLoc_iff₂ (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂) (a b : Eid) :
    G₁.sameLoc a b ↔ G₂.sameLoc a b :=
  (h₁.same.sameLoc_iff a b).trans (h₂.same.sameLoc_iff a b).symm

omit [ModeClass Md] in
/-- **A revaluation is well formed** when another one is and its own sources are. -/
theorem RevalAt.wf_of (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂) (hW₁ : G₁.Wf)
    (hrf : ∀ r w, G₂.rf r = some w → G₂.isR r ∧ G₂.isW w ∧ G₂.sameLoc r w) : G₂.Wf := by
  have hco : G₂.co = G₁.co := h₂.1.trans h₁.1.symm
  refine ⟨hrf, fun a b hab => ?_, fun a h => hW₁.co_irrefl a (hco ▸ h),
    fun a b c h1 h2 => hco ▸ hW₁.co_trans a b c (hco ▸ h1) (hco ▸ h2), fun a b ha hb hl hne => ?_⟩
  · obtain ⟨ha, hb, hl⟩ := hW₁.co_dom a b (hco ▸ hab)
    exact ⟨(h₁.isW_iff₂ h₂ a).mp ha, (h₁.isW_iff₂ h₂ b).mp hb, (h₁.sameLoc_iff₂ h₂ a b).mp hl⟩
  · rcases hW₁.co_total a b ((h₁.isW_iff₂ h₂ a).mpr ha) ((h₁.isW_iff₂ h₂ b).mpr hb)
      ((h₁.sameLoc_iff₂ h₂ a b).mpr hl) hne with h | h
    · exact .inl (hco ▸ h)
    · exact .inr (hco ▸ h)

omit [ModeClass Md] in
/-- The label of a revalued read: it reads the value its source writes, or the initial value of its
location when it has none. -/
def relabSrc (G : Graph Md X V O) (init : X → V) (src : Option Eid) (l : Lab Md X V O) :
    Lab Md X V O :=
  match src with
  | some m => match (G.lab m).bind Lab.wval? with
    | some v => l.setRval v
    | none => l
  | none => match l.loc? with
    | some x => l.setRval (init x)
    | none => l

omit [ModeClass Md] in
theorem relabSrc_cases (init : X → V) (src : Option Eid) (l : Lab Md X V O) :
    relabSrc G init src l = l ∨ ∃ v, relabSrc G init src l = l.setRval v := by
  unfold relabSrc
  split
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

open Classical in
/-- **`G` revalued at `S` with the sources `src`**: each event of `S` reads from `src`, or from no
write when it names none, the value it then reads (`relabSrc`); everything else is `G`'s. -/
noncomputable def revalWith (G : Graph Md X V O) (S : Eid → Prop) (src : Eid → Option Eid)
    (init : X → V) : Graph Md X V O where
  thr := G.thr.mapIdx fun t ls => ls.mapIdx fun i l =>
    if S ⟨t, i⟩ then relabSrc G init (src ⟨t, i⟩) l else l
  rf e := if S e then src e else G.rf e
  co := G.co

variable {src : Eid → Option Eid} {init : X → V}

open Classical in
omit [ModeClass Md] in
theorem revalWith_lab (e : Eid) : (G.revalWith S src init).lab e =
    (G.lab e).map (fun l => if S e then relabSrc G init (src e) l else l) := by
  obtain ⟨t, i⟩ := e
  simp only [Graph.lab, revalWith, List.getElem?_mapIdx]
  cases G.thr[t]? <;> simp [List.getElem?_mapIdx]

omit [ModeClass Md] in
theorem revalWith_lab_off {e : Eid} (he : ¬ S e) : (G.revalWith S src init).lab e = G.lab e := by
  rw [revalWith_lab]; simp [he]

omit [ModeClass Md] in
theorem revalWith_lab_S {e : Eid} (he : S e) :
    (G.revalWith S src init).lab e = (G.lab e).map (relabSrc G init (src e)) := by
  rw [revalWith_lab]; simp [he]

omit [ModeClass Md] in
theorem revalWith_rf_off {e : Eid} (he : ¬ S e) : (G.revalWith S src init).rf e = G.rf e := by
  simp [revalWith, he]

omit [ModeClass Md] in
theorem revalWith_rf_S {e : Eid} (he : S e) : (G.revalWith S src init).rf e = src e := by
  simp [revalWith, he]

omit [ModeClass Md] in
/-- **It is a revaluation of `G` at `S`.** -/
theorem revalAt_revalWith : G.RevalAt S (G.revalWith S src init) := by
  refine ⟨rfl, fun e he => revalWith_rf_off he, fun e => ?_⟩
  by_cases he : S e
  · rw [revalWith_lab_S he]
    cases hG : G.lab e with
    | none => exact .inl rfl
    | some l =>
      rcases relabSrc_cases (G := G) init (src e) l with h | ⟨v, h⟩
      · exact .inl (by simp [h])
      · exact .inr ⟨he, v, by simp [h]⟩
  · exact .inl (revalWith_lab_off he)

open Classical in
/-- **The coherence-latest write below each racing read** (`Graph.Lower`), if there is one. -/
noncomputable def lowerSrc (G : Graph Md X V O) (J : JointRel Md X V O) (S : Eid → Prop)
    (hb : Rel) (r : Eid) : Option Eid :=
  if h : ∃ m, G.IsCoMax (G.Lower J S hb r) m then some h.choose else none

theorem lowerSrc_some {hb : Rel} {r m : Eid} (h : G.lowerSrc J S hb r = some m) :
    G.IsCoMax (G.Lower J S hb r) m := by
  unfold lowerSrc at h
  split at h
  · rename_i hex; cases h; exact hex.choose_spec
  · cases h

theorem lowerSrc_none {hb : Rel} {r : Eid} (h : G.lowerSrc J S hb r = none) :
    ¬ ∃ m, G.IsCoMax (G.Lower J S hb r) m := by
  unfold lowerSrc at h
  split at h
  · cases h
  · assumption

end Build

/-! ## The constructed revaluation: well formed, values, initial values, no tearing -/

section Built

variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {rs : RE Md X V O} {G' : Graph Md X V O} {init : X → V}

/-- **The constructed revaluation**: each event of `S` reads the coherence-latest write below it
(`lowerSrc`), or the initial value when there is none (`revalWith`). -/
noncomputable def plainReval (G : Graph Md X V O) (J : JointRel Md X V O) (S : Eid → Prop)
    (rs : RE Md X V O) (init : X → V) : Graph Md X V O :=
  G.revalWith S (G.lowerSrc J S ((RC11.hb rs).den G)) init

omit [ModeClass Md] [DecidableEq X] in
theorem RevalAt.lab_off (h : G.RevalAt S G₁) {e : Eid} (he : ¬ S e) : G₁.lab e = G.lab e := by
  rcases h.2.2 e with h | ⟨hs, -⟩
  · exact h
  · exact absurd hs he

omit [ModeClass Md] [DecidableEq X] in
theorem isW_wval {l : Lab Md X V O} (h : l.isW = true) : ∃ v, l.wval? = some v := by
  cases l <;> simp_all [Lab.isW, Lab.wval?]

omit [DecidableEq X] [DecidableEq γ] in
theorem plainReval_revalAt : G.RevalAt S (G.plainReval J S rs init) := revalAt_revalWith

omit [DecidableEq X] [DecidableEq γ] in
theorem plainReval_src_some {r m : Eid} (hr : S r) (h : (G.plainReval J S rs init).rf r = some m) :
    G.IsCoMax (G.Lower J S ((RC11.hb rs).den G) r) m :=
  lowerSrc_some ((revalWith_rf_S hr).symm.trans h)

namespace PlainCtx

variable (hs : PlainCtx grp pos rs J G G' S)
include hs

theorem src_none {r : Eid} (hr : S r) (h : (G.plainReval J S rs init).rf r = Option.none)
    (x : Eid) : ¬ G.Lower J S ((RC11.hb rs).den G) r x := fun hx => by
  obtain ⟨m, hm, hmax⟩ := exists_coMax (P := G.Lower J S ((RC11.hb rs).den G) r) hs.wf' r
    (fun z hz => ⟨(hs.reval.same.isW_iff z).mpr hz.1,
      (hs.reval.same.sameLoc_iff z r).mpr hz.2.1⟩) ⟨x, hx⟩
  exact lowerSrc_none ((revalWith_rf_S hr).symm.trans h)
    ⟨m, hm, fun z hz => (hmax z hz).imp_right fun h => hs.reval.1 ▸ h⟩

/-- (α) for the constructed revaluation and the accepted one. -/
theorem lower_src_plainReval : ∀ r m, S r → (G.plainReval J S rs init).rf r = some m →
    ∃ s, G'.rf r = some s ∧ (s = m ∨ G.co m s) := fun _ _ hr h =>
  hs.lower_src hr (plainReval_src_some hr h).1

theorem not_isW_of_S {r : Eid} (hr : S r) : ¬ G.isW r := (RevalAt.refl G S).not_isW hs.plainRead hr

/-- **The constructed revaluation is well formed.** -/
theorem wf_plainReval : (G.plainReval J S rs init).Wf := by
  refine RevalAt.wf_of hs.reval plainReval_revalAt hs.wf' fun r w hrw => ?_
  have h2 : G.RevalAt S (G.plainReval J S rs init) := plainReval_revalAt
  by_cases hr : S r
  · obtain ⟨hW, hl, -⟩ := (plainReval_src_some hr hrw).1
    obtain ⟨l, hlr, hp⟩ := hs.plainRead r hr
    simp only [Bool.and_eq_true] at hp
    exact ⟨(h2.same.isR_iff r).mpr ⟨l, hlr, hp.1⟩, (h2.same.isW_iff w).mpr hW,
      (h2.same.sameLoc_iff r w).mpr (sameLoc_symm hl)⟩
  · have hrf' : G'.rf r = some w := (hs.reval.rf_off hr).trans ((revalWith_rf_off hr).symm.trans
      hrw)
    obtain ⟨h1, h3, h4⟩ := hs.wf'.rf_dom r w hrf'
    exact ⟨(hs.reval.isR_iff₂ h2 r).mp h1, (hs.reval.isW_iff₂ h2 w).mp h3,
      (hs.reval.sameLoc_iff₂ h2 r w).mp h4⟩

/-- **Its reads read the values their sources write.** -/
theorem valOk_plainReval : (G.plainReval J S rs init).ValOk := by
  intro r w hrw
  rw [plainReval_revalAt.same.bind_wval w]
  by_cases hr : S r
  · obtain ⟨hW, -, -⟩ := (plainReval_src_some hr hrw).1
    obtain ⟨lw, hlw, hw⟩ := hW
    obtain ⟨v, hv⟩ := isW_wval hw
    obtain ⟨l, hl, hp⟩ := hs.plainRead r hr
    simp only [Bool.and_eq_true] at hp
    have hsrc : G.lowerSrc J S ((RC11.hb rs).den G) r = some w :=
      (revalWith_rf_S hr).symm.trans hrw
    show ((G.revalWith S _ init).lab r).bind Lab.rval? = _
    rw [revalWith_lab_S hr, hl, hsrc, hlw]
    simp [relabSrc, hlw, hv, Lab.rval_setRval hp.1]
  · have hrf' : G'.rf r = some w :=
      (hs.reval.rf_off hr).trans ((revalWith_rf_off hr).symm.trans hrw)
    show ((G.revalWith S _ init).lab r).bind Lab.rval? = _
    rw [revalWith_lab_off hr, ← hs.reval.lab_off hr, ← hs.reval.same.bind_wval w]
    exact hs.cons'.1 r w hrf'

/-- **Its sourceless reads read the initial value**, when the accepted revaluation's do. -/
theorem initVal_plainReval (hi : G'.InitVal init) : (G.plainReval J S rs init).InitVal init := by
  intro r x v hrn hloc hv
  by_cases hr : S r
  · obtain ⟨l, hl, hp⟩ := hs.plainRead r hr
    simp only [Bool.and_eq_true] at hp
    obtain ⟨x', -, hx', -⟩ := Lab.read_cases hp.1
    have hsrc : G.lowerSrc J S ((RC11.hb rs).den G) r = none :=
      (revalWith_rf_S hr).symm.trans hrn
    have hlab : (G.plainReval J S rs init).lab r = some (l.setRval (init x')) := by
      show (G.revalWith S _ init).lab r = _
      rw [revalWith_lab_S hr, hl, hsrc]
      simp [relabSrc, hx']
    have hloc' : (G.plainReval J S rs init).loc? r = some x' := by
      simp only [Graph.loc?, hlab, Option.bind_some]
      exact (Lab.rvalBlind_loc l (init x')).trans hx'
    rw [hlab] at hv
    rw [hloc'] at hloc
    cases hloc
    simp only [Option.bind_some, Lab.rval_setRval hp.1] at hv
    exact (Option.some.inj hv).symm
  · have hrn' : G'.rf r = none := (hs.reval.rf_off hr).trans ((revalWith_rf_off hr).symm.trans hrn)
    have hlab : (G.plainReval J S rs init).lab r = G'.lab r :=
      (revalWith_lab_off hr).trans (hs.reval.lab_off hr).symm
    have hl : (G.plainReval J S rs init).loc? r = G'.loc? r := by
      simp only [Graph.loc?, hlab]
    exact hi r x v hrn' (hl ▸ hloc) (hlab ▸ hv)

/-- **No tearing among joint sources**, when the accepted revaluation has it: the events of `S`
belong to no untorn access (they are not atomic, and the untorn modes are, `hu`), and off `S` the
labels and sources are the accepted revaluation's. -/
theorem noTear_plainReval (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true)
    (hn : G'.NoTearJ grp pos) :
    (G.plainReval J S rs init).NoTearJ grp pos := by
  have hoff : ∀ {e}, ¬ S e → (G.plainReval J S rs init).lab e = G'.lab e := fun he =>
    (revalWith_lab_off he).trans (hs.reval.lab_off he).symm
  have hA : ∀ {r a}, (G.plainReval J S rs init).aacc grp pos r = some a →
      ¬ S r ∧ G'.aacc grp pos r = some a := by
    intro r a h
    by_cases hr : S r
    · exfalso
      obtain ⟨l, hl, hp⟩ := hs.plain r hr
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      have hlab : (G.plainReval J S rs init).lab r = some (relabSrc G init
          (G.lowerSrc J S ((RC11.hb rs).den G) r) l) := by
        show (G.revalWith S _ init).lab r = _
        rw [revalWith_lab_S hr, hl]; rfl
      have hun : l.md ModeClass.untorn = false :=
        Bool.eq_false_iff.mpr fun hx => by simp [Lab.md_mono hu l hx] at hp
      simp only [Graph.aacc, hlab, Option.bind_some, Lab.aacc, Lab.agrp] at h
      rcases relabSrc_cases (G := G) init (G.lowerSrc J S ((RC11.hb rs).den G) r) l with
        he | ⟨v, he⟩ <;> rw [he] at h
      · simp [hun] at h
      · simp [Lab.rvalBlind_md _ l v, hun] at h
    · refine ⟨hr, ?_⟩
      simp only [Graph.aacc, hoff hr] at h ⊢; exact h
  have hJs : ∀ {r h}, ¬ S r → (G.plainReval J S rs init).jsrc grp pos r = some h →
      G'.jsrc grp pos r = some h := by
    intro r h hr hj
    simp only [Graph.jsrc, Option.bind_eq_some_iff] at hj ⊢
    obtain ⟨w, hw, l, hl, lw, hlw, hg⟩ := hj
    have hWw : ¬ S w := fun hs' => (plainReval_revalAt.not_isW hs.plainRead hs')
      (hs.wf_plainReval.rf_dom r w hw).2.1
    refine ⟨w, ?_, l, (hoff hr) ▸ hl, lw, (hoff hWw) ▸ hlw, hg⟩
    exact (hs.reval.rf_off hr).trans ((revalWith_rf_off hr).symm.trans hw)
  intro r r' a h h' ha ha' hj hj'
  obtain ⟨hr, ha⟩ := hA ha
  obtain ⟨hr', ha'⟩ := hA ha'
  exact hn r r' a h h' ha ha' (hJs hr hj) (hJs hr' hj')

end PlainCtx

end Built

/-! ## The constructed revaluation: coherence-only's axioms, and `po ∪ rf` -/

section Axioms

variable {G₁ : Graph Md X V O}

/-- **Extended coherence out of an event of `S`** starts with one of its from-reads to a write
`y`, then reaches its end off `S` from `y`, or reaches the source of its end in `S`. -/
theorem RevalAt.ecoJ_out (hJ : J.UpdLocal G S) (h₁ : G.RevalAt S G₁) (hW₁ : G₁.Wf)
    (hSP : ∀ r, S r → G.has (fun l => l.isR && !l.isU) r) {r a : Eid} (hr : S r)
    (h : (RC11.ecoJ J).den G₁ r a) :
    ∃ y, (G₁.fr r y ∨ G₁.frNone r y) ∧ ((¬ S a ∧ G.OffReach J S y a) ∨
      (S a ∧ ∃ x, (y = x ∨ Relation.TransGen (G.comKOff J S) y x) ∧ G₁.rf a = some x)) := by
  have hrW : ¬ G₁.isW r := h₁.not_isW hSP hr
  have hSW : ∀ e, S e → ¬ G₁.isW e := fun e he => h₁.not_isW hSP he
  have conv : ∀ {c b : Eid}, Relation.TransGen (G₁.comKOff J S) c b →
      Relation.TransGen (G.comKOff J S) c b := fun h => h₁.comKOff_plus hJ (RevalAt.refl G S) hSP h
  have noU : ∀ {z : Eid}, (frU J).den G₁ r z → False := by
    rintro z (⟨m, hk, -⟩ | ⟨m, hk, -⟩)
    · obtain rfl := updN_eq hk
      obtain ⟨-, l, hl, hU⟩ := den_filt.mp hk.1
      exact h₁.not_isU hSP hr ⟨l, hl, hU⟩
    · obtain ⟨rfl, hU⟩ := den_filt.mp hk
      exact h₁.not_isU hSP hr hU
  have step : ∀ {c : Eid}, (RC11.comK J).den G₁ r c → (G₁.fr r c ∨ G₁.frNone r c) ∧ ¬ S c :=
    fun hc => let hf := comK_from_nonW hW₁ hc hrW
      ⟨hf, fun hs => hSW _ hs (isW_of_frAll hW₁ hf)⟩
  have tail : ∀ {c b : Eid}, ¬ S c → (c = b ∨ (plus (RC11.comK J)).den G₁ c b) →
      ((¬ S b ∧ (c = b ∨ Relation.TransGen (G.comKOff J S) c b)) ∨
        (S b ∧ ∃ x, (c = x ∨ Relation.TransGen (G.comKOff J S) c x) ∧ G₁.rf b = some x)) := by
    rintro c b hc (rfl | hp)
    · exact .inl ⟨hc, .inl rfl⟩
    · have hsc := comK_shortcut hW₁ hSW hc hp
      by_cases hb : S b
      · obtain ⟨x, hx, hrf⟩ := hsc.2 hb
        exact .inr ⟨hb, x, hx.elim (fun h => .inl h.symm) (fun h => .inr (conv h)), hrf⟩
      · exact .inl ⟨hb, .inr (conv (hsc.1 hb))⟩
  have split : ∀ {b : Eid}, (plus (RC11.comK J)).den G₁ r b →
      ∃ c, (G₁.fr r c ∨ G₁.frNone r c) ∧ ¬ S c ∧ (c = b ∨ (plus (RC11.comK J)).den G₁ c b) := by
    intro b hp
    rcases transGen_head' hp with h1 | ⟨c, h1, h2⟩
    · exact ⟨b, (step h1).1, (step h1).2, .inl rfl⟩
    · exact ⟨c, (step h1).1, (step h1).2, .inr h2⟩
  rcases h with hp | ⟨z, hf, -⟩ | ⟨z, hst, hrU⟩ | ⟨z, hf, -⟩
  · obtain ⟨c, hfc, hc, hcb⟩ := split hp
    refine ⟨c, hfc, ?_⟩
    rcases tail hc hcb with ⟨hb, hpath⟩ | hb
    · exact .inl ⟨hb, .inl hpath⟩
    · exact .inr hb
  · exact absurd hf (fun h => noU h)
  · rcases hst with hid | hp
    · obtain ⟨rfl, -⟩ := den_id.mp hid
      obtain ⟨m, hrf, -⟩ := hrU
      exact absurd (hW₁.rf_dom _ _ hrf).2.1 hrW
    · obtain ⟨c, hfc, hc, hcz⟩ := split hp
      have hz : ¬ S z := by
        obtain ⟨m, hrf, -⟩ := hrU
        exact fun hs => hSW _ hs (hW₁.rf_dom _ _ hrf).2.1
      have hrU' := h₁.rfU_transfer hJ (RevalAt.refl G S) hSP hrU
      have ha : ¬ S a := by
        obtain ⟨m, -, hn⟩ := hrU
        obtain rfl := updN_eq hn
        obtain ⟨-, l, hl, hU⟩ := den_filt.mp hn.1
        exact h₁.isU_not_S hSP ⟨l, hl, hU⟩
      refine ⟨c, hfc, .inl ⟨ha, .inr ⟨z, ?_, hrU'⟩⟩⟩
      rcases tail hc hcz with ⟨-, hpath⟩ | ⟨hs, -⟩
      · exact hpath
      · exact absurd hs hz
  · exact absurd hf (fun h => noU h)

omit [ModeClass Md] in
theorem den_porf_eq : (RE.union RE.po RE.rf : RE Md X V O).den G = G.porf := by
  show Rel.union (RE.po.den G) G.rfE = Rel.union G.po G.rfE
  rw [den_po]

variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {rs : RE Md X V O} {G' : Graph Md X V O} {init : X → V}

namespace PlainCtx

variable (hs : PlainCtx grp pos rs J G G' S)
include hs

theorem rs_back : rs.Back := by
  rcases hs.hrs with rfl | rfl; exact rs20_ok.back; exact rs11_ok.back

/-- Happens-before is irreflexive, `po ∪ rf` being acyclic. -/
theorem hb_irrefl (hporf : Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G)) {a : Eid}
    (h : (RC11.hb rs).den G a a) : False :=
  hporf a (den_porf_eq (G := G) ▸ hb_porf hs.rs_back h)

/-- **No event of the constructed revaluation reads from itself.** -/
theorem rf_irrefl_plainReval : Irrefl ((RE.rf : RE Md X V O).den (G.plainReval J S rs init)) := by
  intro r hr
  by_cases hS : S r
  · exact hs.not_isW_of_S hS (plainReval_src_some hS hr).1.1
  · exact Coh.rf_irreflJ hs.cons' r
      ((hs.reval.rf_off hS).trans ((revalWith_rf_off hS).symm.trans hr))

theorem updJ_not_S {u : Eid} (hu : (updJ J).den (G.plainReval J S rs init) u u) : ¬ S u :=
  plainReval_revalAt.isU_not_S hs.plainRead (by
    obtain ⟨-, l, hl, hU⟩ := den_filt.mp hu.1; exact ⟨l, hl, hU⟩)

theorem updJ_accepted {u : Eid} (hu : (updJ J).den (G.plainReval J S rs init) u u) :
    (updJ J).den G' u u :=
  (hs.reval.updJ_iff hs.hJ (hs.updJ_not_S hu)).mpr
    ((plainReval_revalAt.updJ_iff hs.hJ (hs.updJ_not_S hu)).mp hu)

/-- **Update atomicity among joint sources.** -/
theorem atomicity_plainReval : Irrefl ((atomicityJ J).den (G.plainReval J S rs init)) := by
  rintro u ⟨u', hu, w, hfr, hco⟩
  have he : u = u' := updJ_eq hu
  subst he
  have hSu := hs.updJ_not_S hu
  have hfr' : G'.fr u w :=
    (hs.reval.fr_iff hSu).mpr ((plainReval_revalAt.fr_iff hSu).mp hfr)
  have hco' : G'.co w u := by rw [hs.reval.1]; exact hco
  exact Coh.irrefl_atomicityJ hs.cons' u ⟨u, hs.updJ_accepted hu, w, hfr', hco'⟩

/-- **No update with a joint source on a cycle of extended coherence.** -/
theorem updJ_ecoJ_plainReval :
    Irrefl ((seq (updJ J) (RC11.ecoJ J)).den (G.plainReval J S rs init)) := by
  rintro u ⟨u', hu, he⟩
  have hh : u = u' := updJ_eq hu
  subst hh
  have he' := plainReval_revalAt.ecoJ_transfer hs.hJ hs.reval hs.wf_plainReval hs.plainRead
      hs.lower_src_plainReval
    (hs.updJ_not_S hu) he
  exact Coh.irrefl_updJ_ecoJ hs.cons' u ⟨u, hs.updJ_accepted hu, he'⟩

/-- **Coherence**: `irrefl (hb ; ecoJ?)`. Off `S` a path is the accepted revaluation's
(`ecoJ_transfer`); out of a racing read `r` it starts with a from-read to a write below `r`, which
is at or before `r`'s source, the coherence-latest write below it. -/
theorem coherence_plainReval (hporf : Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G)) :
    Irrefl ((seq (RC11.hb rs) (opt (RC11.ecoJ J))).den (G.plainReval J S rs init)) := by
  have h2 : G.RevalAt S (G.plainReval J S rs init) := plainReval_revalAt
  rintro a ⟨b, hab, hopt⟩
  have habG : (RC11.hb rs).den G a b := (hs.hb_iff h2).mp hab
  rcases hopt with hid | heco
  · obtain ⟨rfl, -⟩ := den_id.mp hid
    exact hs.hb_irrefl hporf habG
  · by_cases hb : S b
    · obtain ⟨y, hfy, hcase⟩ := h2.ecoJ_out hs.hJ hs.wf_plainReval hs.plainRead hb heco
      have hWy : G.isW y := (h2.same.isW_iff y).mp (isW_of_frAll hs.wf_plainReval hfy)
      have hly : G.sameLoc y b := by
        refine (h2.same.sameLoc_iff y b).mp (sameLoc_symm ?_)
        rcases hfy with ⟨-, w0, hw0, hco⟩ | hfn
        · exact sameLoc_trans (hs.wf_plainReval.rf_dom _ _ hw0).2.2 (hs.wf_plainReval.co_dom _ _
            hco).2.2
        · exact hfn.2.2.2.2
      have hlow : G.Lower J S ((RC11.hb rs).den G) b y := by
        refine ⟨hWy, hly, ?_⟩
        rcases hcase with ⟨-, hreach⟩ | ⟨ha, x, hx, hrfx⟩
        · exact ⟨a, hreach, habG⟩
        · obtain ⟨-, -, a₀, hreach₀, hb₀⟩ := (plainReval_src_some ha hrfx).1
          exact ⟨a₀, OffReach.cons hx hreach₀, Relation.TransGen.trans hb₀ habG⟩
      rcases hfy with ⟨-, m, hm, hco⟩ | hfn
      · obtain ⟨-, hmax⟩ := plainReval_src_some hb hm
        rcases hmax y hlow with rfl | hym
        · exact hs.co_irrefl hco
        · exact hs.co_irrefl (hs.co_trans hco hym)
      · exact hs.src_none hb hfn.2.1 y hlow
    · have heco' := h2.ecoJ_transfer hs.hJ hs.reval hs.wf_plainReval hs.plainRead
        hs.lower_src_plainReval hb heco
      exact hs.irrefl_accepted a ⟨b, hs.reval.hb_sub hs.rfOnly hs.nosrc a b habG, .inr heco'⟩

/-- **Every `po ∪ rf` edge of the constructed revaluation is a `po ∪ rf` path of `G`**: a chosen
source through (M) (`coMax_anchor`) and `hb ⊆ (po ∪ rf)⁺`. -/
theorem porf_sub_plainReval :
    Rel.Sub ((RE.union RE.po RE.rf : RE Md X V O).den (G.plainReval J S rs init))
      (Relation.TransGen G.porf) := by
  have h2 : G.RevalAt S (G.plainReval J S rs init) := plainReval_revalAt
  rintro a b (hpo | hrf)
  · rw [den_po, h2.same.po_eq] at hpo
    exact .single (.inl hpo)
  · by_cases hb : S b
    · rcases hs.coMax_anchor (plainReval_src_some hb hrf) with hab | ⟨c, -, hc, hcb⟩
      · exact hb_porf hs.rs_back hab
      · exact transGen_cons (.inr hc) (hb_porf hs.rs_back hcb)
    · exact .single (.inr ((revalWith_rf_off hb).symm.trans hrf))

/-- **(H1) carries over** (`porf_sub_plainReval`). -/
theorem porf_plainReval (hporf : Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G)) :
    Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den (G.plainReval J S rs init)) := by
  intro a ha
  exact hporf a (den_porf_eq (G := G) ▸ transGen_flatten (transGen_mono hs.porf_sub_plainReval ha))

/-- **The causal axiom carries over**: the revaluation's causal edges are `G'`'s (a read starts and
ends none, `SameButRval.cau_iff`), and each of its `po ∪ rf` edges is a `po ∪ rf` path of `G`
(`porf_sub_plainReval`), so of `G'`, whose sources are `G`'s and more; `G'` keeps the axiom. -/
theorem causal_plainReval : (Cat.causalAx : Ax Md X V O).holds (G.plainReval J S rs init) := by
  have h2 : G.RevalAt S (G.plainReval J S rs init) := plainReval_revalAt
  have hcau : ∀ a b, (G.plainReval J S rs init).cau a b → G'.cau a b := fun a b h =>
    ((SameButRval.of_revalAt hs.reval).cau_iff a b).mpr
      (((SameButRval.of_revalAt h2).cau_iff a b).mp h)
  have hporf : ∀ a b, G.porf a b → G'.porf a b := by
    rintro a b (hpo | hrf)
    · exact .inl ((SameButRval.of_revalAt hs.reval).po_eq ▸ hpo)
    · refine .inr ?_
      by_cases hb : S b
      · have hn := hs.nosrc b hb
        change G.rf b = some a at hrf
        rw [hn] at hrf; cases hrf
      · change G'.rf b = some a
        rw [hs.reval.2.1 b hb]; exact hrf
  have hstep : ∀ a b, (G.plainReval J S rs init).porfc a b → Relation.TransGen G'.porfc a b := by
    rintro a b (h | h)
    · exact transGen_mono (fun x y h => .inl (hporf x y h))
        (hs.porf_sub_plainReval a b (den_porf_eq ▸ h))
    · exact .single (.inr (hcau a b h))
  have hc' : (Cat.causalAx : Ax Md X V O).holds G' := hs.cons'.2.2 Cat.causalAx (by simp [Coh.catJ])
  refine causalAx_iff.mpr fun a b hab hba => causalAx_iff.mp hc' a b (hcau a b hab) ?_
  rcases hba with rfl | hba
  · exact .inl rfl
  · exact .inr (transGen_flatten (transGen_mono hstep hba))

end PlainCtx

end Axioms

/-! ## The constructed revaluation: the SC order under (H3) -/

section Psc

variable {G₁ G₂ : Graph Md X V O}

omit [ModeClass Md] in
/-- A static relation blind to the values read, between graphs with the same labels up to them. -/
theorem stat_of_same {s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool}
    (h : G.SameButRval G₁) (hs : StatBlind s) {a b : Eid} (hab : (stat s).den G₁ a b) :
    (stat s).den G a b := by
  obtain ⟨la, lb, ha, hb, hst⟩ := hab
  obtain ⟨la0, ha0, hla⟩ := h.lab_of ha
  obtain ⟨lb0, hb0, hlb⟩ := h.lab_of hb
  refine ⟨la0, lb0, ha0, hb0, ?_⟩
  rcases hla with rfl | ⟨v, rfl⟩ <;> rcases hlb with rfl | ⟨w, rfl⟩
  · exact hst
  · rwa [(hs _ _ _ _ w).2] at hst
  · rwa [(hs _ _ _ _ v).1] at hst
  · rwa [(hs _ _ _ _ v).1, (hs _ _ _ _ w).2] at hst

omit [ModeClass Md] in
theorem RevalAt.stat₂ {s : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool}
    (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂) (hs : StatBlind s) {a b : Eid}
    (hab : (stat s).den G₁ a b) : (stat s).den G₂ a b :=
  stat_of_same (SameButRval.symm h₂.same) hs (stat_of_same h₁.same hs hab)

omit [ModeClass Md] in
theorem RevalAt.po₂ (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂) {a b : Eid}
    (hab : (RE.po : RE Md X V O).den G₁ a b) : (RE.po : RE Md X V O).den G₂ a b := by
  rw [den_po, h₁.same.po_eq] at hab; rw [den_po, h₂.same.po_eq]; exact hab

omit [ModeClass Md] in
theorem RevalAt.filt₂ (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂) {p : Lab Md X V O → Bool}
    (hp : Lab.RvalBlind p) {a b : Eid} (hab : (filt p).den G₁ a b) : (filt p).den G₂ a b :=
  (h₂.filt_iff hp).mpr ((h₁.filt_iff hp).mp hab)

omit [ModeClass Md] in
theorem mode?_setRval (l : Lab Md X V O) (v : V) : (l.setRval v).mode? = l.mode? := by
  cases l <;> rfl

omit [ModeClass Md] in
theorem statBlind_nloc [DecidableEq X] :
    StatBlind (fun _ la _ lb => !locB la lb : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool) :=
  fun _ la _ lb v => by
    refine ⟨?_, ?_⟩ <;> simp only [locB, Lab.rvalBlind_loc _ v]

omit [ModeClass Md] in
theorem statBlind_notSameAcc [DecidableEq X] {γ : Type} [DecidableEq γ] (grp : Md → Option γ)
    (pos : Md → Nat) : StatBlind (fun a la b lb => !sameAccB grp pos a la b lb :
      Eid → Lab Md X V O → Eid → Lab Md X V O → Bool) :=
  fun a la b lb v => by
    refine ⟨?_, ?_⟩ <;> simp only [sameAccB, locB, Lab.rvalBlind_loc _ v, mode?_setRval]

variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {rs : RE Md X V O} {G' : Graph Md X V O} {init : X → V}

omit [ModeClass Md] in
theorem RevalAt.loc₂ (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂) {a b : Eid}
    (hab : (loc : RE Md X V O).den G₁ a b) : (loc : RE Md X V O).den G₂ a b :=
  h₁.stat₂ h₂ rfOnly_loc hab

omit [ModeClass Md] in
theorem RevalAt.pol₂ (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂) {a b : Eid}
    (hab : (RC11.pol : RE Md X V O).den G₁ a b) : (RC11.pol : RE Md X V O).den G₂ a b :=
  ⟨h₁.po₂ h₂ hab.1, h₁.stat₂ h₂ statBlind_nloc hab.2⟩

omit [ModeClass Md] in
theorem RevalAt.poR₂ (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂) {a b : Eid}
    (hab : (poR grp pos : RE Md X V O).den G₁ a b) : (poR grp pos : RE Md X V O).den G₂ a b :=
  ⟨h₁.po₂ h₂ hab.1, h₁.stat₂ h₂ (statBlind_notSameAcc grp pos) hab.2⟩

omit [DecidableEq X] in
theorem rvalBlind_fsc : Lab.RvalBlind (fun l : Lab Md X V O => l.isF && l.md ModeClass.sc) :=
  Lab.rvalBlind_isF.and (Lab.rvalBlind_md _)

namespace PlainCtx

variable (hs : PlainCtx grp pos rs J G G' S)
include hs

theorem hb_accepted {a b : Eid} (h : (RC11.hb rs).den (G.plainReval J S rs init) a b) :
    (RC11.hb rs).den G' a b :=
  hs.reval.hb_sub hs.rfOnly hs.nosrc a b ((hs.hb_iff plainReval_revalAt).mp h)

theorem optHb_accepted {a b : Eid} (h : (opt (RC11.hb rs)).den (G.plainReval J S rs init) a b) :
    (opt (RC11.hb rs)).den G' a b := by
  rcases h with h | h
  · obtain ⟨rfl, hm⟩ := den_id.mp h
    exact .inl (den_id.mpr ⟨rfl, (hs.reval.same.mem_iff a).mpr
      ((plainReval_revalAt.same.mem_iff a).mp hm)⟩)
  · exact .inr (hs.hb_accepted h)

theorem esc_accepted {a b : Eid} (h : (RC11.esc : RE Md X V O).den (G.plainReval J S rs init) a b) :
    (RC11.esc : RE Md X V O).den G' a b :=
  plainReval_revalAt.filt₂ hs.reval (Lab.rvalBlind_md _) h

theorem fsc_accepted {a b : Eid} (h : (RC11.fsc : RE Md X V O).den (G.plainReval J S rs init) a b) :
    (RC11.fsc : RE Md X V O).den G' a b :=
  plainReval_revalAt.filt₂ hs.reval rvalBlind_fsc h

theorem frU_accepted {a b : Eid} (h : (frU J).den (G.plainReval J S rs init) a b) :
    (frU J).den G' a b :=
  plainReval_revalAt.frU_transfer hs.hJ hs.reval hs.plainRead h

/-- An SC event is outside `S`. -/
theorem esc_not_S {a b : Eid} (h : (RC11.esc : RE Md X V O).den (G.plainReval J S rs init) a b) :
    ¬ S b := by
  intro hb
  obtain ⟨rfl, hsc⟩ := den_filt.mp h
  obtain ⟨l, hl, hp⟩ := (plainReval_revalAt.same.has_iff (Lab.rvalBlind_md _) a).mp hsc
  obtain ⟨l', hl', hp'⟩ := hs.plain a hb
  cases hl.symm.trans hl'
  simp [hp] at hp'

/-- An event an SC fence happens before, or the fence itself, is outside `S` (H3). -/
theorem fscHb_not_S (hfsc : ∀ f r, S r → G.has (fun l => l.isF && l.md ModeClass.sc) f →
      ¬ (RC11.hb rs).den G f r) {a f c : Eid}
    (hf : (RC11.fsc : RE Md X V O).den (G.plainReval J S rs init) a f)
    (h : (opt (RC11.hb rs)).den (G.plainReval J S rs init) f c) : ¬ S c := by
  obtain ⟨rfl, hF⟩ := den_filt.mp hf
  have hF' : G.has (fun l => l.isF && l.md ModeClass.sc) a :=
    (plainReval_revalAt.same.has_iff rvalBlind_fsc a).mp hF
  intro hc
  rcases h with h | h
  · obtain ⟨rfl, -⟩ := den_id.mp h
    obtain ⟨l, hl, hp⟩ := hF'
    obtain ⟨l', hl', hp'⟩ := hs.plainRead a hc
    cases hl.symm.trans hl'
    cases l <;> simp_all [Lab.isF, Lab.isR]
  · exact hfsc a c hc hF' ((hs.hb_iff plainReval_revalAt).mp h)

/-- **SC-before steps out of an event off `S` are the accepted revaluation's.** -/
theorem scbJ_accepted {a b : Eid} (ha : ¬ S a)
    (h : (RC11.scbJ grp pos rs J).den (G.plainReval J S rs init) a b) :
    (RC11.scbJ grp pos rs J).den G' a b := by
  have h2 : G.RevalAt S (G.plainReval J S rs init) := plainReval_revalAt
  rcases h with hpo | ⟨c, hp1, d, hh, hp2⟩ | ⟨hh, hl⟩ | hco | hfk | ⟨c, hX, d, he, hfu⟩
  · exact .inl (h2.po₂ hs.reval hpo)
  · exact .inr (.inl ⟨c, h2.pol₂ hs.reval hp1, d, hs.hb_accepted hh, h2.pol₂ hs.reval hp2⟩)
  · exact .inr (.inr (.inl ⟨hs.hb_accepted hh, h2.loc₂ hs.reval hl⟩))
  · exact .inr (.inr (.inr (.inl (show G'.co a b by rw [hs.reval.1]; exact hco))))
  · exact .inr (.inr (.inr (.inr (.inl ((hs.reval.frK_iff hs.hJ ha).mpr
      ((h2.frK_iff hs.hJ ha).mp hfk))))))
  · refine .inr (.inr (.inr (.inr (.inr ⟨c, ?_, d, hs.esc_accepted he, hs.frU_accepted hfu⟩))))
    rcases hX with hX | ⟨e, hp1, f, hh, hp2⟩ | ⟨hh, hl⟩
    · exact .inl (h2.poR₂ hs.reval hX)
    · exact .inr (.inl ⟨e, h2.pol₂ hs.reval hp1, f, hs.hb_accepted hh, h2.pol₂ hs.reval hp2⟩)
    · exact .inr (.inr ⟨hs.hb_accepted hh, h2.loc₂ hs.reval hl⟩)

theorem pscTail_accepted {a b : Eid}
    (h : (union RC11.esc (seq (opt (RC11.hb rs)) RC11.fsc) : RE Md X V O).den
      (G.plainReval J S rs init) a b) :
    (union RC11.esc (seq (opt (RC11.hb rs)) RC11.fsc) : RE Md X V O).den G' a b := by
  rcases h with h | ⟨c, h1, h2⟩
  · exact .inl (hs.esc_accepted h)
  · exact .inr ⟨c, hs.optHb_accepted h1, hs.fsc_accepted h2⟩

/-- **The SC order under (H3)**: every edge of the constructed revaluation's `pscJ` is one of the
accepted revaluation's, so it is acyclic. -/
theorem psc_plainReval (hfsc : ∀ f r, S r → G.has (fun l => l.isF && l.md ModeClass.sc) f →
      ¬ (RC11.hb rs).den G f r) :
    Acyclic ((RC11.pscJ grp pos rs J).den (G.plainReval J S rs init)) := by
  have h2 : G.RevalAt S (G.plainReval J S rs init) := plainReval_revalAt
  have hac : Acyclic ((RC11.pscJ grp pos rs J).den G') :=
    hs.cons'.2.2 (.acyclic _) (by simp [Coh.catJ, RC11.cohAxsJ])
  refine Acyclic.mono (fun a b h => ?_) hac
  rcases h with ⟨c, hA, d, hsc, hB⟩ | ⟨f, hf, c, hh, d, hfu, hB⟩ | ⟨f, hf, c, hX, hf'⟩
  · have hc : ¬ S c := by
      rcases hA with he | ⟨f, hf, ho⟩
      · exact hs.esc_not_S he
      · exact hs.fscHb_not_S hfsc hf ho
    refine .inl ⟨c, ?_, d, hs.scbJ_accepted hc hsc, hs.pscTail_accepted hB⟩
    rcases hA with he | ⟨f, hf, ho⟩
    · exact .inl (hs.esc_accepted he)
    · exact .inr ⟨f, hs.fsc_accepted hf, hs.optHb_accepted ho⟩
  · exact .inr (.inl ⟨f, hs.fsc_accepted hf, c, hs.hb_accepted hh, d, hs.frU_accepted hfu,
      hs.pscTail_accepted hB⟩)
  · refine .inr (.inr ⟨f, hs.fsc_accepted hf, c, ?_, hs.fsc_accepted hf'⟩)
    rcases hX with hh | ⟨x, hh1, y, he, hh2⟩
    · exact .inl (hs.hb_accepted hh)
    · have hx : ¬ S x := hs.fscHb_not_S hfsc hf (.inr hh1)
      exact .inr ⟨x, hs.hb_accepted hh1, y,
        h2.ecoJ_transfer hs.hJ hs.reval hs.wf_plainReval hs.plainRead hs.lower_src_plainReval hx he,
            hs.hb_accepted hh2⟩

end PlainCtx

end Psc

/-! ## Theorem B -/

section TheoremB

variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {rs : RE Md X V O} {G' : Graph Md X V O} {init : X → V} {ok : Lab Md X V O → Prop}

/-- **(H2) Every racing read under `hb` is a plain read**: not atomic, not sequentially consistent,
no update. The sequentially consistent clause follows from the atomic one where sequentially
consistent modes are atomic (`ModeClass` does not require it); a racing read in `psc` is outside
what the construction handles (`PlainCtx.psc_plainReval`). -/
def RacyPlain (G : Graph Md X V O) (hb : Rel) : Prop :=
  ∀ r, G.RacyRead hb r →
    G.has (fun l => !l.md ModeClass.atomic && !l.md ModeClass.sc && !l.isU) r

/-- **(H3) No sequentially consistent fence happens before a racing read** under `hb`. -/
def RacyNoScFence (G : Graph Md X V O) (hb : Rel) : Prop :=
  ∀ f r, G.RacyRead hb r → G.has (fun l => l.isF && l.md ModeClass.sc) f → ¬ hb f r

/-- **Theorem B's condition on a graph**: (H1) no `po ∪ rf` cycle, (H2) its racing reads under
`hb` are plain reads, (H3) no sequentially consistent fence happens before one. It reads labels,
reads-from and `hb` only, never coherence. -/
structure PlainRaces (G : Graph Md X V O) (hb : Rel) : Prop where
  /-- (H1) -/
  porf : Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G)
  /-- (H2) -/
  plain : G.RacyPlain hb
  /-- (H3) -/
  noFsc : G.RacyNoScFence hb

namespace PlainCtx

/-- **The construction is an acyclic revaluation that coherence-only, on memories that start at
`init`, with no tearing among joint sources, accepts**, under (H1) and (H3), when the accepted one's
sourceless reads read `init` and it does not tear, the untorn modes being atomic (`hu`). -/
theorem accepted (hs : PlainCtx grp pos rs J G G' S)
    (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true)
    (hporf : Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G))
    (hfsc : ∀ f r, S r → G.has (fun l => l.isF && l.md ModeClass.sc) f →
      ¬ (RC11.hb rs).den G f r)
    (hi : G'.InitVal init) (hn : G'.NoTearJ grp pos) :
    (G.plainReval J S rs init).Wf ∧ G.RevalAt S (G.plainReval J S rs init) ∧
      ((Coh.splitInitJ grp pos init rs J).withNoTearJ grp pos).cons (G.plainReval J S rs init) ∧
      Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den (G.plainReval J S rs init)) := by
  refine ⟨hs.wf_plainReval, plainReval_revalAt, SplitModel.withNoTearJ_cons_iff.mpr
    ⟨⟨⟨⟨hs.valOk_plainReval, trivial, fun ax hm => ?_⟩, hs.initVal_plainReval hi⟩, trivial⟩,
        hs.noTear_plainReval hu hn⟩,
    hs.porf_plainReval hporf⟩
  simp only [Coh.catJ, RC11.cohAxsJ, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs.coherence_plainReval hporf
  · exact hs.updJ_ecoJ_plainReval
  · exact hs.atomicity_plainReval
  · exact hs.psc_plainReval hfsc
  · exact hs.rf_irrefl_plainReval
  · exact hs.causal_plainReval

/-- Happens-before of the accepted revaluation is irreflexive. -/
theorem hb_irrefl_accepted (hs : PlainCtx grp pos rs J G G' S) {a : Eid}
    (h : (RC11.hb rs).den G' a a) : False :=
  hs.irrefl_accepted a ⟨a, h, .inl (den_id.mpr ⟨rfl, (mem_of_porf hs.wf'
    (transGen_head (hb_porf hs.rs_back h)).choose_spec).1⟩)⟩

/-- **(H1) from `po ∪ rf ⊆ hb`**: every reads-from edge of `G` in happens-before makes `G`
acyclic. -/
theorem porf_of_rf_hb (hs : PlainCtx grp pos rs J G G' S)
    (hrf : ∀ a b, G.rf b = some a → (RC11.hb rs).den G a b) :
    Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G) := by
  intro a ha
  have hsub : Rel.Sub ((RE.union RE.po RE.rf : RE Md X V O).den G) ((RC11.hb rs).den G) := by
    rintro x y (hpo | hr)
    · exact RC11.po_sub_hb rs x y (den_po ▸ hpo)
    · exact hrf x y hr
  have hh : (RC11.hb rs).den G a a := transGen_flatten (transGen_mono hsub ha)
  exact hs.hb_irrefl_accepted ((hs.hb_iff hs.reval).mpr hh)

end PlainCtx

omit [DecidableEq X] [DecidableEq γ] in
theorem plain_of_racyPlain {hb : Rel} (h : G.RacyPlain hb) (r : Eid) (hr : G.RacyRead hb r) :
    G.has (fun l => l.isR && !l.md ModeClass.atomic && !l.md ModeClass.sc && !l.isU) r := by
  obtain ⟨l, hl, hR⟩ := hr.1
  obtain ⟨l', hl', hp⟩ := h r hr
  cases hl.symm.trans hl'
  refine ⟨l, hl, ?_⟩
  simp only [hR, Bool.true_and]
  simpa only [Bool.and_assoc] using hp

/-- The setting from an accepted revaluation of the racing reads. -/
theorem plainCtx_of (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11)
    (hJ : J.UpdLocal G (G.RacyRead ((RC11.hb rs).den G)))
    (h2 : G.RacyPlain ((RC11.hb rs).den G))
    (h1 : ∀ r, G.RacyRead ((RC11.hb rs).den G) r → G.rf r = none)
    (hW' : G'.Wf) (hrv : G.RevalAt (G.RacyRead ((RC11.hb rs).den G)) G')
    (hc : (Coh.catJ grp pos rs J).cons .anyValue G') :
    PlainCtx grp pos rs J G G' (G.RacyRead ((RC11.hb rs).den G)) :=
  ⟨hrs, hJ, plain_of_racyPlain h2, h1, hW', hrv, hc⟩

/-- **Theorem B.** A graph the rule over coherence-only (through updates read in two parts, on
memories that start at `init`, with no tearing among joint sources) accepts, with no `po ∪ rf` cycle
(H1), whose racing reads are plain reads (H2) and where no sequentially consistent fence happens
before a racing read (H3), has an acyclic accepted revaluation, when the reading classifies the
updates off the racing reads alike in every revaluation (`JointRel.UpdLocal`) and the language's
untorn modes are atomic (`hu`, FVM's default, by `rfl` at a mode type that keeps it): no tearing
then leaves the plain racing reads alone. Each racing read reads the coherence-latest write below it
(`Graph.Lower`), or the initial value when there is none (`plainReval`). -/
theorem RaceValOk.acyclicReval_of_plainRaces (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11)
    (hJ : J.UpdLocal G (G.RacyRead ((RC11.hb rs).den G)))
    (hB : G.PlainRaces ((RC11.hb rs).den G))
    (h : G.RaceValOk ((Coh.splitInitJ grp pos init rs J).withNoTearJ grp pos).cons
      ((RC11.hb rs).den G) ok)
    (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true :=
      by exact fun _ h => h) :
    G.AcyclicReval ((Coh.splitInitJ grp pos init rs J).withNoTearJ grp pos).cons
      ((RC11.hb rs).den G) := by
  obtain ⟨h1, G', hW', hrv, hc⟩ := h
  obtain ⟨⟨⟨hcat, hinit⟩, -⟩, hnt⟩ := SplitModel.withNoTearJ_cons_iff.mp hc
  have hs := plainCtx_of hrs hJ hB.plain (fun r hr => (h1 r hr).1) hW' hrv hcat
  obtain ⟨hW2, hrv2, hc2, ha2⟩ := hs.accepted hu hB.porf hB.noFsc hinit hnt
  exact ⟨_, hW2, hrv2, hc2, ha2⟩

omit [DecidableEq X] [DecidableEq γ] in
/-- A graph's labels up to the values reads return keep every atomic write releasing and every
atomic read acquiring. -/
theorem RelAcq.of_same (h : G.SameButRval G₁) (hk : G.RelAcq) : G₁.RelAcq := by
  intro e l hl hat
  obtain ⟨l0, hl0, hl'⟩ := h.lab_of hl
  rcases hl' with rfl | ⟨v, rfl⟩
  · exact hk e l hl0 hat
  · rw [Lab.rvalBlind_md] at hat
    simp only [Lab.rvalBlind_isW _ v, Lab.rvalBlind_isR _ v, Lab.rvalBlind_md _ _ v]
    exact hk e l0 hl0 hat

/-- **The K1 form**: where every atomic write releases and every atomic read acquires, (H1) follows
from an accepted revaluation (`RevalAt.rf_atomicJ`, `RelAcq.hb_of_rf`), so (H2) and (H3)
suffice. -/
theorem RaceValOk.acyclicReval_of_relAcq (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11)
    (hJ : J.UpdLocal G (G.RacyRead ((RC11.hb rs).den G))) (hk : G.RelAcq)
    (h2 : G.RacyPlain ((RC11.hb rs).den G)) (h3 : G.RacyNoScFence ((RC11.hb rs).den G))
    (h : G.RaceValOk ((Coh.splitInitJ grp pos init rs J).withNoTearJ grp pos).cons
      ((RC11.hb rs).den G) ok)
    (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true :=
      by exact fun _ h => h) :
    G.AcyclicReval ((Coh.splitInitJ grp pos init rs J).withNoTearJ grp pos).cons
      ((RC11.hb rs).den G) := by
  refine h.acyclicReval_of_plainRaces hrs hJ ⟨?_, h2, h3⟩ hu
  obtain ⟨h1, G', hW', hrv, hc⟩ := h
  obtain ⟨⟨⟨hcat, -⟩, -⟩, -⟩ := SplitModel.withNoTearJ_cons_iff.mp hc
  have hs := plainCtx_of hrs hJ h2 (fun r hr => (h1 r hr).1) hW' hrv hcat
  have hk' : G'.RelAcq := RelAcq.of_same hrv.same hk
  refine hs.porf_of_rf_hb fun a b hab => ?_
  have hb : ¬ G.RacyRead ((RC11.hb rs).den G) b := fun hr => by
    rw [(h1 b hr).1] at hab; cases hab
  have hab' : G'.rf b = some a := (hrv.rf_off hb).trans hab
  refine (hs.hb_iff hrv).mp ?_
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨haw, har, hap⟩ := hrv.rf_atomicJ hW' (hrv.hb_sub hs.rfOnly hs.nosrc) hcat hab' hb hn
  refine hn (RelAcq.hb_of_rf hk' hW' (fun w l hl hw => ?_) hab' haw har hap)
  rcases hrs with rfl | rfl
  · exact RC11.rs20_refl hl hw
  · exact RC11.rs11_refl hl hw

/-! ## The label-only corollary (P0) -/

/-- **No read event is atomic or an update.** -/
def NoAtomicReads (G : Graph Md X V O) : Prop :=
  ∀ e l, G.lab e = some l → l.isR = true → l.md ModeClass.atomic = false ∧ l.isU = false

/-- **No sequentially consistent fence.** -/
def NoScFence (G : Graph Md X V O) : Prop :=
  ∀ e l, G.lab e = some l → l.isF = true → l.md ModeClass.sc = false

omit [ModeClass Md] [DecidableEq X] [DecidableEq γ] in
theorem md_of_md {p q : Md → Bool} (hpq : ∀ m, p m = true → q m = true) {l : Lab Md X V O}
    (h : l.md p = true) : l.md q = true := by
  unfold Lab.md at h ⊢
  cases hm : l.mode? with
  | none => simp [hm] at h
  | some m => simp only [hm, Option.map_some, Option.getD_some] at h ⊢; exact hpq m h

/-- **P0 gives (H1)-(H3)**, from an accepted revaluation, in an instance whose sequentially
consistent modes are atomic: a reads-from edge outside happens-before into a read that does not
race joins two atomic accesses (`RevalAt.rf_atomicJ`), and no read is atomic. -/
theorem PlainRaces.of_noAtomicReads (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11)
    (hsc : ∀ m : Md, ModeClass.sc m = true → ModeClass.atomic m = true)
    (hn : G.NoAtomicReads) (hf : G.NoScFence)
    (h : G.RaceValOk ((Coh.splitInitJ grp pos init rs J).withNoTearJ grp pos).cons
      ((RC11.hb rs).den G) ok) :
    G.PlainRaces ((RC11.hb rs).den G) := by
  have h2 : G.RacyPlain ((RC11.hb rs).den G) := fun r hr => by
    obtain ⟨l, hl, hR⟩ := hr.1
    obtain ⟨ha, hu⟩ := hn r l hl hR
    have hs : l.md ModeClass.sc = false := by
      cases hsl : l.md ModeClass.sc
      · rfl
      · simp [md_of_md hsc hsl] at ha
    exact ⟨l, hl, by simp [ha, hs, hu]⟩
  have h3 : G.RacyNoScFence ((RC11.hb rs).den G) := fun f r _ ⟨l, hl, hp⟩ => by
    simp only [Bool.and_eq_true] at hp
    simp [hf f l hl hp.1] at hp
  refine ⟨?_, h2, h3⟩
  obtain ⟨h1, G', hW', hrv, hc⟩ := h
  obtain ⟨⟨⟨hcat, -⟩, -⟩, -⟩ := SplitModel.withNoTearJ_cons_iff.mp hc
  have hS := plain_of_racyPlain h2
  have hSA : ∀ r, G.RacyRead ((RC11.hb rs).den G) r →
      G.has (fun l => !l.md ModeClass.atomic && !l.isU) r := fun r hr => by
    obtain ⟨l, hl, hp⟩ := hS r hr
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨l, hl, by simp [hp.1.1.2, hp.2]⟩
  have hrsO : rs.RfOnly := by rcases hrs with rfl | rfl; exact rfOnly_rs20; exact rfOnly_rs11
  have hBack : rs.Back := by rcases hrs with rfl | rfl; exact rs20_ok.back; exact rs11_ok.back
  have hnone : ∀ r, G.RacyRead ((RC11.hb rs).den G) r → G.rf r = none := fun r hr => (h1 r hr).1
  intro a ha
  have hsub : Rel.Sub ((RE.union RE.po RE.rf : RE Md X V O).den G) ((RC11.hb rs).den G) := by
    rintro x y (hpo | hxy)
    · exact RC11.po_sub_hb rs x y (den_po ▸ hpo)
    · have hxy : G.rf y = some x := hxy
      have hy : ¬ G.RacyRead ((RC11.hb rs).den G) y := fun hr => by
        rw [hnone y hr] at hxy; cases hxy
      have hxy' : G'.rf y = some x := (hrv.rf_off hy).trans hxy
      refine (hrv.hb_eq hrs hSA hnone).mp ?_
      refine Classical.byContradiction fun hn' => ?_
      obtain ⟨-, har, -⟩ := hrv.rf_atomicJ hW' (hrv.hb_sub hrsO hnone) hcat hxy' hy hn'
      obtain ⟨l, hl, hat⟩ := (hrv.same.isAtomic_iff y).mp har
      obtain ⟨l', hl', hR'⟩ := (hrv.same.isR_iff y).mp (hW'.rf_dom y x hxy').1
      cases hl.symm.trans hl'
      simp [(hn y l hl hR').1] at hat
  have hh : (RC11.hb rs).den G a a := transGen_flatten (transGen_mono hsub ha)
  have hh' : (RC11.hb rs).den G' a a := hrv.hb_sub hrsO hnone a a hh
  exact Coh.irrefl_hb_ecoJ hcat a ⟨a, hh', .inl (den_id.mpr ⟨rfl, (mem_of_porf hW'
    (transGen_head (hb_porf hBack hh')).choose_spec).1⟩)⟩

/-- **Theorem B under P0**: no atomic read, no update and no sequentially consistent fence
suffice. -/
theorem RaceValOk.acyclicReval_of_noAtomicReads (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11)
    (hsc : ∀ m : Md, ModeClass.sc m = true → ModeClass.atomic m = true)
    (hJ : J.UpdLocal G (G.RacyRead ((RC11.hb rs).den G)))
    (hn : G.NoAtomicReads) (hf : G.NoScFence)
    (h : G.RaceValOk ((Coh.splitInitJ grp pos init rs J).withNoTearJ grp pos).cons
      ((RC11.hb rs).den G) ok)
    (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true :=
      by exact fun _ h => h) :
    G.AcyclicReval ((Coh.splitInitJ grp pos init rs J).withNoTearJ grp pos).cons
      ((RC11.hb rs).den G) :=
  h.acyclicReval_of_plainRaces hrs hJ (PlainRaces.of_noAtomicReads hrs hsc hn hf h) hu

end TheoremB

/-! ## Theorem B with no tearing in coherence

The same statements over coherence-only with no tearing in coherence (`Graph.NoTearC`) in place of
no tearing among joint sources: the construction keeps the accepted revaluation's coherence and,
off the racing reads, its labels and sources, so it keeps `NoTearC` too
(`PlainCtx.noTearC_plainReval`). -/

section TheoremBC

variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {rs : RE Md X V O} {G' : Graph Md X V O} {init : X → V} {ok : Lab Md X V O → Prop}

namespace PlainCtx

variable (hs : PlainCtx grp pos rs J G G' S)
include hs

/-- **No tearing in coherence**, when the accepted revaluation has it: the events of `S` belong to
no untorn access (they are not atomic, and the untorn modes are, `hu`) and write nothing, and off
`S` the labels, sources and coherence are the accepted revaluation's. -/
theorem noTearC_plainReval (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true)
    (hn : G'.NoTearC grp pos) :
    (G.plainReval J S rs init).NoTearC grp pos := by
  have hoff : ∀ {e}, ¬ S e → (G.plainReval J S rs init).lab e = G'.lab e := fun he =>
    (revalWith_lab_off he).trans (hs.reval.lab_off he).symm
  have hacc : ∀ {e} (u : Md → Bool), ¬ S e →
      (G.plainReval J S rs init).aacc grp pos e u = G'.aacc grp pos e u := fun u he => by
    simp only [Graph.aacc, hoff he]
  have hA : ∀ {r a}, (G.plainReval J S rs init).aacc grp pos r = some a → ¬ S r := by
    intro r a h hr
    obtain ⟨l, hl, hp⟩ := hs.plain r hr
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    have hlab : (G.plainReval J S rs init).lab r = some (relabSrc G init
        (G.lowerSrc J S ((RC11.hb rs).den G) r) l) := by
      show (G.revalWith S _ init).lab r = _
      rw [revalWith_lab_S hr, hl]; rfl
    have hun : l.md ModeClass.untorn = false :=
      Bool.eq_false_iff.mpr fun hx => by simp [Lab.md_mono hu l hx] at hp
    simp only [Graph.aacc, hlab, Option.bind_some, Lab.aacc, Lab.agrp] at h
    rcases relabSrc_cases (G := G) init (G.lowerSrc J S ((RC11.hb rs).den G) r) l with
      he | ⟨v, he⟩ <;> rw [he] at h
    · simp [hun] at h
    · simp [Lab.rvalBlind_md _ l v, hun] at h
  have hW : ∀ {w}, (G.plainReval J S rs init).isW w → ¬ S w :=
    fun h hs' => (plainReval_revalAt.not_isW hs.plainRead hs') h
  have hrf : ∀ {r s}, ¬ S r → (G.plainReval J S rs init).rf r = some s → G'.rf r = some s :=
    fun hr h => (hs.reval.rf_off hr).trans ((revalWith_rf_off hr).symm.trans h)
  intro r r' a s s' w hr hr' hsr hsr' hWw hl hww hsome hco
  have hrS := hA hr
  have hrS' := hA hr'
  have hs'S : ¬ S s' := hW (hs.wf_plainReval.rf_dom r' s' hsr').2.1
  have hwS : ¬ S w := hW hWw
  refine hn r r' a s s' w ((hacc _ hrS).symm.trans hr) ((hacc _ hrS').symm.trans hr')
    (hrf hrS hsr) (hrf hrS' hsr') ?_ ?_ ?_ ?_ ?_
  · obtain ⟨l, hl', hp⟩ := hWw
    exact ⟨l, (hoff hwS).symm.trans hl', hp⟩
  · obtain ⟨x, hx, hx'⟩ := hl
    exact ⟨x, by simpa only [Graph.loc?, hoff hwS] using hx,
      by simpa only [Graph.loc?, hoff hrS] using hx'⟩
  · rw [← hacc _ hwS, ← hacc _ hs'S]; exact hww
  · rw [← hacc _ hs'S]; exact hsome
  · rw [hs.reval.1]; rw [plainReval_revalAt.1] at hco; exact hco

/-- **The construction is an acyclic revaluation that coherence-only, on memories that start at
`init`, with no tearing in coherence, accepts** (as `PlainCtx.accepted`). -/
theorem accepted_noTearC
    (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true)
    (hporf : Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G))
    (hfsc : ∀ f r, S r → G.has (fun l => l.isF && l.md ModeClass.sc) f →
      ¬ (RC11.hb rs).den G f r)
    (hi : G'.InitVal init) (hn : G'.NoTearC grp pos) :
    (G.plainReval J S rs init).Wf ∧ G.RevalAt S (G.plainReval J S rs init) ∧
      ((Coh.splitInitJ grp pos init rs J).withNoTearC grp pos).cons (G.plainReval J S rs init) ∧
      Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den (G.plainReval J S rs init)) := by
  refine ⟨hs.wf_plainReval, plainReval_revalAt, SplitModel.withNoTearC_cons_iff.mpr
    ⟨⟨⟨⟨hs.valOk_plainReval, trivial, fun ax hm => ?_⟩, hs.initVal_plainReval hi⟩, trivial⟩,
        hs.noTearC_plainReval hu hn⟩,
    hs.porf_plainReval hporf⟩
  simp only [Coh.catJ, RC11.cohAxsJ, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs.coherence_plainReval hporf
  · exact hs.updJ_ecoJ_plainReval
  · exact hs.atomicity_plainReval
  · exact hs.psc_plainReval hfsc
  · exact hs.rf_irrefl_plainReval
  · exact hs.causal_plainReval

end PlainCtx

/-- **Theorem B with no tearing in coherence.** A graph the rule over coherence-only (through
updates read in two parts, on memories that start at `init`, with no tearing in coherence) accepts,
meeting (H1)–(H3), has an acyclic accepted revaluation, when the reading classifies the updates off
the racing reads alike in every revaluation (`JointRel.UpdLocal`; for every source joint,
`JointRel.updLocal_any`) and the language's untorn modes are atomic (`hu`, as for
`RaceValOk.acyclicReval_of_plainRaces`). -/
theorem RaceValOk.acyclicReval_of_plainRaces_noTearC (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11)
    (hJ : J.UpdLocal G (G.RacyRead ((RC11.hb rs).den G)))
    (hB : G.PlainRaces ((RC11.hb rs).den G))
    (h : G.RaceValOk ((Coh.splitInitJ grp pos init rs J).withNoTearC grp pos).cons
      ((RC11.hb rs).den G) ok)
    (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true :=
      by exact fun _ h => h) :
    G.AcyclicReval ((Coh.splitInitJ grp pos init rs J).withNoTearC grp pos).cons
      ((RC11.hb rs).den G) := by
  obtain ⟨h1, G', hW', hrv, hc⟩ := h
  obtain ⟨⟨⟨hcat, hinit⟩, -⟩, hnt⟩ := SplitModel.withNoTearC_cons_iff.mp hc
  have hs := plainCtx_of hrs hJ hB.plain (fun r hr => (h1 r hr).1) hW' hrv hcat
  obtain ⟨hW2, hrv2, hc2, ha2⟩ := hs.accepted_noTearC hu hB.porf hB.noFsc hinit hnt
  exact ⟨_, hW2, hrv2, hc2, ha2⟩

/-- **The K1 form with no tearing in coherence** (as `RaceValOk.acyclicReval_of_relAcq`): where
every atomic write releases and every atomic read acquires, (H2) and (H3) suffice. -/
theorem RaceValOk.acyclicReval_of_relAcq_noTearC (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11)
    (hJ : J.UpdLocal G (G.RacyRead ((RC11.hb rs).den G))) (hk : G.RelAcq)
    (h2 : G.RacyPlain ((RC11.hb rs).den G)) (h3 : G.RacyNoScFence ((RC11.hb rs).den G))
    (h : G.RaceValOk ((Coh.splitInitJ grp pos init rs J).withNoTearC grp pos).cons
      ((RC11.hb rs).den G) ok)
    (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true :=
      by exact fun _ h => h) :
    G.AcyclicReval ((Coh.splitInitJ grp pos init rs J).withNoTearC grp pos).cons
      ((RC11.hb rs).den G) := by
  refine h.acyclicReval_of_plainRaces_noTearC hrs hJ ⟨?_, h2, h3⟩ hu
  obtain ⟨h1, G', hW', hrv, hc⟩ := h
  obtain ⟨⟨⟨hcat, -⟩, -⟩, -⟩ := SplitModel.withNoTearC_cons_iff.mp hc
  have hs := plainCtx_of hrs hJ h2 (fun r hr => (h1 r hr).1) hW' hrv hcat
  have hk' : G'.RelAcq := RelAcq.of_same hrv.same hk
  refine hs.porf_of_rf_hb fun a b hab => ?_
  have hb : ¬ G.RacyRead ((RC11.hb rs).den G) b := fun hr => by
    rw [(h1 b hr).1] at hab; cases hab
  have hab' : G'.rf b = some a := (hrv.rf_off hb).trans hab
  refine (hs.hb_iff hrv).mp ?_
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨haw, har, hap⟩ := hrv.rf_atomicJ hW' (hrv.hb_sub hs.rfOnly hs.nosrc) hcat hab' hb hn
  refine hn (RelAcq.hb_of_rf hk' hW' (fun w l hl hw => ?_) hab' haw har hap)
  rcases hrs with rfl | rfl
  · exact RC11.rs20_refl hl hw
  · exact RC11.rs11_refl hl hw

/-- **P0 gives (H1)–(H3) with no tearing in coherence** (as `PlainRaces.of_noAtomicReads`). -/
theorem PlainRaces.of_noAtomicReads_noTearC (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11)
    (hsc : ∀ m : Md, ModeClass.sc m = true → ModeClass.atomic m = true)
    (hn : G.NoAtomicReads) (hf : G.NoScFence)
    (h : G.RaceValOk ((Coh.splitInitJ grp pos init rs J).withNoTearC grp pos).cons
      ((RC11.hb rs).den G) ok) :
    G.PlainRaces ((RC11.hb rs).den G) := by
  have h2 : G.RacyPlain ((RC11.hb rs).den G) := fun r hr => by
    obtain ⟨l, hl, hR⟩ := hr.1
    obtain ⟨ha, hu⟩ := hn r l hl hR
    have hs : l.md ModeClass.sc = false := by
      cases hsl : l.md ModeClass.sc
      · rfl
      · simp [md_of_md hsc hsl] at ha
    exact ⟨l, hl, by simp [ha, hs, hu]⟩
  have h3 : G.RacyNoScFence ((RC11.hb rs).den G) := fun f r _ ⟨l, hl, hp⟩ => by
    simp only [Bool.and_eq_true] at hp
    simp [hf f l hl hp.1] at hp
  refine ⟨?_, h2, h3⟩
  obtain ⟨h1, G', hW', hrv, hc⟩ := h
  obtain ⟨⟨⟨hcat, -⟩, -⟩, -⟩ := SplitModel.withNoTearC_cons_iff.mp hc
  have hS := plain_of_racyPlain h2
  have hSA : ∀ r, G.RacyRead ((RC11.hb rs).den G) r →
      G.has (fun l => !l.md ModeClass.atomic && !l.isU) r := fun r hr => by
    obtain ⟨l, hl, hp⟩ := hS r hr
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨l, hl, by simp [hp.1.1.2, hp.2]⟩
  have hrsO : rs.RfOnly := by rcases hrs with rfl | rfl; exact rfOnly_rs20; exact rfOnly_rs11
  have hBack : rs.Back := by rcases hrs with rfl | rfl; exact rs20_ok.back; exact rs11_ok.back
  have hnone : ∀ r, G.RacyRead ((RC11.hb rs).den G) r → G.rf r = none := fun r hr => (h1 r hr).1
  intro a ha
  have hsub : Rel.Sub ((RE.union RE.po RE.rf : RE Md X V O).den G) ((RC11.hb rs).den G) := by
    rintro x y (hpo | hxy)
    · exact RC11.po_sub_hb rs x y (den_po ▸ hpo)
    · have hxy : G.rf y = some x := hxy
      have hy : ¬ G.RacyRead ((RC11.hb rs).den G) y := fun hr => by
        rw [hnone y hr] at hxy; cases hxy
      have hxy' : G'.rf y = some x := (hrv.rf_off hy).trans hxy
      refine (hrv.hb_eq hrs hSA hnone).mp ?_
      refine Classical.byContradiction fun hn' => ?_
      obtain ⟨-, har, -⟩ := hrv.rf_atomicJ hW' (hrv.hb_sub hrsO hnone) hcat hxy' hy hn'
      obtain ⟨l, hl, hat⟩ := (hrv.same.isAtomic_iff y).mp har
      obtain ⟨l', hl', hR'⟩ := (hrv.same.isR_iff y).mp (hW'.rf_dom y x hxy').1
      cases hl.symm.trans hl'
      simp [(hn y l hl hR').1] at hat
  have hh : (RC11.hb rs).den G a a := transGen_flatten (transGen_mono hsub ha)
  have hh' : (RC11.hb rs).den G' a a := hrv.hb_sub hrsO hnone a a hh
  exact Coh.irrefl_hb_ecoJ hcat a ⟨a, hh', .inl (den_id.mpr ⟨rfl, (mem_of_porf hW'
    (transGen_head (hb_porf hBack hh')).choose_spec).1⟩)⟩

/-- **Theorem B under P0 with no tearing in coherence.** -/
theorem RaceValOk.acyclicReval_of_noAtomicReads_noTearC (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11)
    (hsc : ∀ m : Md, ModeClass.sc m = true → ModeClass.atomic m = true)
    (hJ : J.UpdLocal G (G.RacyRead ((RC11.hb rs).den G)))
    (hn : G.NoAtomicReads) (hf : G.NoScFence)
    (h : G.RaceValOk ((Coh.splitInitJ grp pos init rs J).withNoTearC grp pos).cons
      ((RC11.hb rs).den G) ok)
    (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true :=
      by exact fun _ h => h) :
    G.AcyclicReval ((Coh.splitInitJ grp pos init rs J).withNoTearC grp pos).cons
      ((RC11.hb rs).den G) :=
  h.acyclicReval_of_plainRaces_noTearC hrs hJ (PlainRaces.of_noAtomicReads_noTearC hrs hsc hn hf h)
    hu

end TheoremBC

/-! ## The per-event reading classifies updates off `S` alike -/

section Event

omit [ModeClass Md] in
theorem RevalAt.id_iff (h : G.RevalAt S G₁) {a b : Eid} :
    (RE.id : RE Md X V O).den G₁ a b ↔ (RE.id : RE Md X V O).den G a b := by
  rw [den_id, den_id, h.same.mem_iff]

theorem statBlind_jointSrc :
    StatBlind (fun _ lw _ l => Lab.jointSrc lw l :
      Eid → Lab Md X V O → Eid → Lab Md X V O → Bool) :=
  fun _ lw _ l v => by
    refine ⟨?_, ?_⟩ <;>
      simp only [Lab.jointSrc, (Lab.apart_setRval _ _ v).1, (Lab.apart_setRval _ _ v).2,
        Lab.rvalBlind_md _ _ v]

theorem statBlind_notJointSrc :
    StatBlind (fun _ lw _ l => !Lab.jointSrc lw l :
      Eid → Lab Md X V O → Eid → Lab Md X V O → Bool) :=
  fun a lw b l v => by
    obtain ⟨h1, h2⟩ := statBlind_jointSrc a lw b l v
    exact ⟨by simp only [h1], by simp only [h2]⟩

omit [ModeClass Md] in
/-- The update test through a static reading blind to the values read is the same in a
revaluation and in `G`, off `S`. -/
theorem RevalAt.upd_stat_iff (h : G.RevalAt S G₁) {u : Eid} (hu : ¬ S u)
    {t : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool} (ht : StatBlind t) :
    (inter (filt Lab.isU) (inter RE.id (seq (inv (inter RE.rf (stat t))) (inter RE.rf (stat t)))) :
        RE Md X V O).den G₁ u u ↔
      (inter (filt Lab.isU)
        (inter RE.id (seq (inv (inter RE.rf (stat t))) (inter RE.rf (stat t)))) :
        RE Md X V O).den G u u := by
  have hR : ∀ m, ((RE.rf : RE Md X V O).den G₁ m u ∧ (stat t).den G₁ m u ↔
      (RE.rf : RE Md X V O).den G m u ∧ (stat t).den G m u) := fun m => by
    have hrf : (RE.rf : RE Md X V O).den G₁ m u ↔ (RE.rf : RE Md X V O).den G m u := by
      show G₁.rf u = some m ↔ G.rf u = some m
      rw [h.rf_off hu]
    exact and_congr hrf ⟨stat_of_same h.same ht, stat_of_same (SameButRval.symm h.same) ht⟩
  show _ ∧ _ ∧ (∃ m, _ ∧ _) ↔ _ ∧ _ ∧ (∃ m, _ ∧ _)
  rw [h.filt_iff Lab.rvalBlind_isU, h.id_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun m => and_congr (hR m) (hR m)))

/-- A reading whose joint and two-part relations are static, blind to the values read, classifies
an update off `S` alike in every revaluation at `S`. -/
theorem _root_.FVM.Concurrency.JointRel.updLocal_of_stat {J : JointRel Md X V O}
    {s s' : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool} (hrel : J.rel = stat s)
    (hsplit : J.split = stat s') (hs : StatBlind s) (hs' : StatBlind s') : J.UpdLocal G S := by
  intro G₁ h u hu
  refine ⟨?_, ?_⟩
  · show (inter (filt Lab.isU)
        (inter RE.id (seq (inv (inter RE.rf J.rel)) (inter RE.rf J.rel)))).den G₁ u u ↔
      (inter (filt Lab.isU)
        (inter RE.id (seq (inv (inter RE.rf J.rel)) (inter RE.rf J.rel)))).den G u u
    rw [hrel]; exact h.upd_stat_iff hu hs
  · show (inter (filt Lab.isU)
        (inter RE.id (seq (inv (inter RE.rf J.split)) (inter RE.rf J.split)))).den G₁ u u ↔
      (inter (filt Lab.isU)
        (inter RE.id (seq (inv (inter RE.rf J.split)) (inter RE.rf J.split)))).den G u u
    rw [hsplit]; exact h.upd_stat_iff hu hs'

/-- **The per-event reading classifies the updates off any `S` alike in every revaluation.** -/
theorem _root_.FVM.Concurrency.JointRel.updLocal_event :
    (JointRel.event : JointRel Md X V O).UpdLocal G S :=
  JointRel.updLocal_of_stat rfl rfl statBlind_jointSrc statBlind_notJointSrc

/-- **Every source joint classifies the updates off any `S` alike in every revaluation**: its
relations are static and constant. -/
theorem _root_.FVM.Concurrency.JointRel.updLocal_any :
    (JointRel.any : JointRel Md X V O).UpdLocal G S :=
  JointRel.updLocal_of_stat rfl rfl (fun _ _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

end Event

/-! ## The per-access reading classifies updates off `S` alike, when no event of `S` is an access
mate of an update -/

section Acc

variable {γ : Type} [DecidableEq γ] (grp : Md → Option γ) (pos : Md → Nat) (lst : Md → Bool)

/-- **No event of `S` is an access mate of an update** (`RE.accB`): the condition under which the
per-access reading classifies the updates off `S` alike in every revaluation
(`JointRel.updLocal_acc`). It holds when `G` has no update. -/
def UpdMatesOff (G : Graph Md X V O) (S : Eid → Prop) : Prop :=
  ∀ u r lu lr, G.lab u = some lu → lu.isU = true → G.lab r = some lr →
    RE.accB grp pos r lr u lu = true → ¬ S r

variable {grp pos lst}

omit [ModeClass Md] in
theorem updMatesOff_of_noUpd (h : ∀ e l, G.lab e = some l → l.isU = false) :
    G.UpdMatesOff grp pos S := fun u _ lu _ hu hU => by simp [h u lu hu] at hU

omit [ModeClass Md] in
theorem accB_symm (a : Eid) (la : Lab Md X V O) (b : Eid) (lb : Lab Md X V O) :
    RE.accB grp pos a la b lb = RE.accB grp pos b lb a la := by
  unfold RE.accB
  cases la.mode?.bind grp <;> cases lb.mode?.bind grp <;> simp only
  · exact decide_eq_decide.mpr eq_comm
  · exact decide_eq_decide.mpr ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3.symm⟩⟩

omit [ModeClass Md] in
theorem accB_refl (a : Eid) (la : Lab Md X V O) : RE.accB grp pos a la a la = true := by
  unfold RE.accB
  cases la.mode?.bind grp <;> simp

omit [ModeClass Md] in
/-- The next event of an access is an access mate of every access mate of the event before. -/
theorem accB_next {a b c : Eid} {la lb lc : Lab Md X V O} (hn : RE.nextB grp pos a la b lb = true)
    (h : RE.accB grp pos a la c lc = true) : RE.accB grp pos b lb c lc = true := by
  unfold RE.nextB at hn
  cases hm : la.mode? with
  | none => simp [hm] at hn
  | some m =>
    cases hm' : lb.mode? with
    | none => simp [hm, hm'] at hn
    | some m' =>
      simp only [hm, hm', decide_eq_true_eq] at hn
      obtain ⟨hg, hgg, ht, hi, hp⟩ := hn
      obtain ⟨g, hg'⟩ := Option.isSome_iff_exists.mp hg
      unfold RE.accB at h ⊢
      simp only [hm, hm', Option.bind_some, Option.map_some, Option.getD_some, hg'] at h ⊢
      rw [← hgg, hg']
      cases hc : lc.mode?.bind grp with
      | none => simp [hc] at h
      | some g' =>
        simp only [hc, decide_eq_true_eq] at h ⊢
        obtain ⟨h1, h2, h3⟩ := h
        refine ⟨h1, ht ▸ h2, ?_⟩
        rw [hi, hp]; push_cast; omega

omit [ModeClass Md] in
theorem statBlind_accB : StatBlind (RE.accB grp pos : Eid → Lab Md X V O → Eid → Lab Md X V O →
    Bool) := fun _ _ _ _ v => by
  refine ⟨?_, ?_⟩ <;> simp only [RE.accB, mode?_setRval]

omit [ModeClass Md] in
theorem statBlind_nextB : StatBlind (RE.nextB grp pos : Eid → Lab Md X V O → Eid →
    Lab Md X V O → Bool) := fun _ _ _ _ v => by
  refine ⟨?_, ?_⟩ <;> simp only [RE.nextB, mode?_setRval]

omit [ModeClass Md] in
theorem statBlind_accFirst : StatBlind (fun a la b lb => RE.accB grp pos a la b lb &&
    RE.firstB grp pos lb : Eid → Lab Md X V O → Eid → Lab Md X V O → Bool) :=
  fun _ _ _ _ v => by
  refine ⟨?_, ?_⟩ <;> simp only [RE.accB, RE.firstB, mode?_setRval]

omit [ModeClass Md] [DecidableEq γ] in
theorem rvalBlind_lastB : Lab.RvalBlind (RE.lastB grp lst : Lab Md X V O → Bool) := fun l v => by
  simp only [RE.lastB, mode?_setRval]

theorem RevalAt.rfJ_iff (h : G.RevalAt S G₁) {w a : Eid} (ha : ¬ S a) :
    (RE.rfJ : RE Md X V O).den G₁ w a ↔ (RE.rfJ : RE Md X V O).den G w a := by
  show G₁.rf a = some w ∧ _ ↔ G.rf a = some w ∧ _
  rw [h.rf_off ha]
  exact and_congr Iff.rfl ⟨stat_of_same h.same statBlind_jointSrc,
    stat_of_same (SameButRval.symm h.same) statBlind_jointSrc⟩

theorem RevalAt.nextJ_iff (h : G.RevalAt S G₁) {a b : Eid} (ha : ¬ S a) (hb : ¬ S b) :
    (RE.nextJ grp pos : RE Md X V O).den G₁ a b ↔ (RE.nextJ grp pos : RE Md X V O).den G a b := by
  have hn : ∀ {x y : Eid}, (stat (RE.nextB grp pos) : RE Md X V O).den G₁ x y ↔
      (stat (RE.nextB grp pos) : RE Md X V O).den G x y :=
    ⟨stat_of_same h.same statBlind_nextB, stat_of_same (SameButRval.symm h.same) statBlind_nextB⟩
  show _ ∧ (∃ w, _ ∧ ∃ w', _ ∧ _) ↔ _ ∧ (∃ w, _ ∧ ∃ w', _ ∧ _)
  exact and_congr hn (exists_congr fun w => and_congr (h.rfJ_iff ha)
    (exists_congr fun w' => and_congr hn (h.rfJ_iff hb)))

omit [ModeClass Md] in
theorem nextB_of_den {a b : Eid} (h : (stat (RE.nextB grp pos) : RE Md X V O).den G a b) :
    ∃ la lb, G.lab a = some la ∧ G.lab b = some lb ∧ RE.nextB grp pos a la b lb = true := h

/-- **A chain of `nextJ` through access mates of `u` is the same in a revaluation and in `G`**,
when no access mate of `u` is in `S`. -/
theorem RevalAt.nextJ_chain {G₂ : Graph Md X V O} (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂)
    {u : Eid} {lu : Lab Md X V O}
    (hmate : ∀ c lc, G.lab c = some lc → RE.accB grp pos c lc u lu = true → ¬ S c)
    {a b : Eid} (ha : ∃ la, G.lab a = some la ∧ RE.accB grp pos a la u lu = true)
    (h : Relation.TransGen ((RE.nextJ grp pos : RE Md X V O).den G₁) a b) :
    Relation.TransGen ((RE.nextJ grp pos : RE Md X V O).den G₂) a b ∧
      ∃ lb, G.lab b = some lb ∧ RE.accB grp pos b lb u lu = true := by
  have step : ∀ {c d : Eid}, (∃ lc, G.lab c = some lc ∧ RE.accB grp pos c lc u lu = true) →
      (RE.nextJ grp pos : RE Md X V O).den G₁ c d →
      (RE.nextJ grp pos : RE Md X V O).den G₂ c d ∧
        ∃ ld, G.lab d = some ld ∧ RE.accB grp pos d ld u lu = true := by
    intro c d ⟨lc, hlc, hac⟩ hcd
    obtain ⟨lc', ld, hlc', hld, hn⟩ := nextB_of_den (stat_of_same h₁.same statBlind_nextB hcd.1)
    cases hlc.symm.trans hlc'
    have had : RE.accB grp pos d ld u lu = true := accB_next hn hac
    have hc : ¬ S c := hmate c lc hlc hac
    have hd : ¬ S d := hmate d ld hld had
    exact ⟨(h₂.nextJ_iff hc hd).mpr ((h₁.nextJ_iff hc hd).mp hcd), ld, hld, had⟩
  induction h with
  | single hcd => exact (step ha hcd).imp .single id
  | tail _ hcd ih =>
    obtain ⟨hp, hb⟩ := ih
    exact (step hb hcd).imp (fun h => .tail hp h) id

/-- **The whole-access test of an update is the same in two revaluations**, when no access mate of
it is in `S`. -/
theorem RevalAt.wholeAcc_of {G₂ : Graph Md X V O} (h₁ : G.RevalAt S G₁) (h₂ : G.RevalAt S G₂)
    {u : Eid} {lu : Lab Md X V O} (hlu : G.lab u = some lu)
    (hmate : ∀ c lc, G.lab c = some lc → RE.accB grp pos c lc u lu = true → ¬ S c)
    (h : (RE.wholeAcc grp pos lst : RE Md X V O).den G₁ u u) :
    (RE.wholeAcc grp pos lst : RE Md X V O).den G₂ u u := by
  have hstar : ∀ {a b : Eid}, (∃ la, G.lab a = some la ∧ RE.accB grp pos a la u lu = true) →
      (star (RE.nextJ grp pos) : RE Md X V O).den G₁ a b →
      (star (RE.nextJ grp pos) : RE Md X V O).den G₂ a b ∧
        ∃ lb, G.lab b = some lb ∧ RE.accB grp pos b lb u lu = true := by
    intro a b ha hab
    rcases hab with hid | hp
    · obtain ⟨rfl, hm⟩ := den_id.mp hid
      exact ⟨.inl (den_id.mpr ⟨rfl, (h₂.same.mem_iff a).mpr ((h₁.same.mem_iff a).mp hm)⟩), ha⟩
    · exact (h₁.nextJ_chain h₂ hmate ha hp).imp .inr id
  obtain ⟨⟨hid1, f, hf, hfu⟩, ⟨hid2, l, hul, l', hl, hlu'⟩⟩ := h
  have hfG := stat_of_same h₁.same statBlind_accFirst hf
  obtain ⟨lu0, lf, hlu0, hlf, hfb⟩ := hfG
  cases hlu.symm.trans hlu0
  simp only [Bool.and_eq_true] at hfb
  have hfa : ∃ lf', G.lab f = some lf' ∧ RE.accB grp pos f lf' u lu = true :=
    ⟨lf, hlf, (accB_symm _ _ _ _).trans hfb.1⟩
  obtain ⟨hfu', -⟩ := hstar hfa hfu
  obtain ⟨hul', -⟩ := hstar ⟨lu, hlu, accB_refl _ _⟩ hul
  have hid1' := (h₂.id_iff).mpr ((h₁.id_iff).mp hid1)
  have hid2' := (h₂.id_iff).mpr ((h₁.id_iff).mp hid2)
  obtain ⟨rfl, -⟩ := den_filt.mp hl
  refine ⟨⟨hid1', f, stat_of_same (SameButRval.symm h₂.same) statBlind_accFirst
      (stat_of_same h₁.same statBlind_accFirst hf), hfu'⟩,
    ⟨hid2', l, hul', l, h₁.filt₂ h₂ rvalBlind_lastB hl, ?_⟩⟩
  exact stat_of_same (SameButRval.symm h₂.same) statBlind_accB
    (stat_of_same h₁.same statBlind_accB hlu')

/-- **The per-access reading classifies the updates off `S` alike in every revaluation**, when no
event of `S` is an access mate of an update. -/
theorem _root_.FVM.Concurrency.JointRel.updLocal_acc (hS : G.UpdMatesOff grp pos S) :
    (JointRel.acc grp pos lst : JointRel Md X V O).UpdLocal G S := by
  intro G₁ h u hu
  have hR : ∀ {G₂ G₃ : Graph Md X V O}, G.RevalAt S G₂ → G.RevalAt S G₃ →
      G₂.has Lab.isU u → ∀ m, (JointRel.acc grp pos lst : JointRel Md X V O).rel.den G₂ m u →
        (JointRel.acc grp pos lst : JointRel Md X V O).rel.den G₃ m u := by
    intro G₂ G₃ h₂ h₃ hU m ⟨c, hrj, hw⟩
    obtain ⟨hcu, -⟩ := den_id.mp hw.1.1
    rw [hcu] at hrj hw
    obtain ⟨lu, hlu, hU'⟩ := (h₂.same.has_iff Lab.rvalBlind_isU u).mp hU
    exact ⟨u, (h₃.rfJ_iff hu).mpr ((h₂.rfJ_iff hu).mp hrj),
      h₂.wholeAcc_of h₃ hlu (fun r lr hlr hm => hS u r lu lr hlu hU' hlr hm) hw⟩
  have hU2 : ∀ {G₂ : Graph Md X V O}, (filt Lab.isU : RE Md X V O).den G₂ u u → G₂.has Lab.isU u :=
    fun h => (den_filt.mp h).2
  refine ⟨⟨fun hj => ?_, fun hj => ?_⟩, ?_⟩
  · obtain ⟨hf, hid, m, ⟨hrf1, hr1⟩, ⟨hrf2, hr2⟩⟩ := hj
    refine ⟨(h.filt_iff Lab.rvalBlind_isU).mp hf, h.id_iff.mp hid, m,
      ⟨?_, hR h (RevalAt.refl G S) (hU2 hf) m hr1⟩, ⟨?_, hR h (RevalAt.refl G S) (hU2 hf) m hr2⟩⟩
    · show G.rf u = some m; rw [← h.rf_off hu]; exact hrf1
    · show G.rf u = some m; rw [← h.rf_off hu]; exact hrf2
  · obtain ⟨hf, hid, m, ⟨hrf1, hr1⟩, ⟨hrf2, hr2⟩⟩ := hj
    refine ⟨(h.filt_iff Lab.rvalBlind_isU).mpr hf, h.id_iff.mpr hid, m,
      ⟨?_, hR (RevalAt.refl G S) h (hU2 hf) m hr1⟩, ⟨?_, hR (RevalAt.refl G S) h (hU2 hf) m hr2⟩⟩
    · show G₁.rf u = some m; rw [h.rf_off hu]; exact hrf1
    · show G₁.rf u = some m; rw [h.rf_off hu]; exact hrf2
  · exact h.upd_stat_iff hu (t := fun _ _ _ _ => true) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

end Acc

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

/-! ## The binding form -/

section Models
variable [DecidableEq X] {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat}
  {J : JointRel Md X V O} {rs : RE Md X V O} {init : X → V}

open FVM.Memory.WeakModels.Coh in
/-- **RC11 through updates read in two parts, on memories that start at `init`, with no tearing
among joint sources, is coherence-only's with them plus no-thin-air.** -/
theorem Coh.splitInitJ_noTear_rc11_iff {G : Graph Md X V O} :
    ((RC11.splitInitJ grp pos init rs J).withNoTearJ grp pos).cons G ↔
      ((Coh.splitInitJ grp pos init rs J).withNoTearJ grp pos).cons G ∧
        Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G) := by
  constructor
  · intro h
    obtain ⟨hc, hn⟩ := SplitModel.withNoTearJ_cons_iff.mp h
    obtain ⟨hc', ha⟩ := Coh.splitInitJ_rc11_iff.mp hc
    exact ⟨SplitModel.withNoTearJ_cons_iff.mpr ⟨hc', hn⟩, ha⟩
  · rintro ⟨h, ha⟩
    obtain ⟨hc, hn⟩ := SplitModel.withNoTearJ_cons_iff.mp h
    exact SplitModel.withNoTearJ_cons_iff.mpr ⟨Coh.splitInitJ_rc11_iff.mpr ⟨hc, ha⟩, hn⟩

open FVM.Memory.WeakModels.Coh in
/-- **RC11 through updates read in two parts, on memories that start at `init`, with no tearing in
coherence, is coherence-only's with them plus no-thin-air.** -/
theorem Coh.splitInitJ_noTearC_rc11_iff {G : Graph Md X V O} :
    ((RC11.splitInitJ grp pos init rs J).withNoTearC grp pos).cons G ↔
      ((Coh.splitInitJ grp pos init rs J).withNoTearC grp pos).cons G ∧
        Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G) := by
  constructor
  · intro h
    obtain ⟨hc, hn⟩ := SplitModel.withNoTearC_cons_iff.mp h
    obtain ⟨hc', ha⟩ := Coh.splitInitJ_rc11_iff.mp hc
    exact ⟨SplitModel.withNoTearC_cons_iff.mpr ⟨hc', hn⟩, ha⟩
  · rintro ⟨h, ha⟩
    obtain ⟨hc, hn⟩ := SplitModel.withNoTearC_cons_iff.mp h
    exact SplitModel.withNoTearC_cons_iff.mpr ⟨Coh.splitInitJ_rc11_iff.mpr ⟨hc, ha⟩, hn⟩

end Models

namespace Binding
variable {Q : Type → Type} {Err E : Type} [DecidableEq X] (b : Binding Q Err E Md X V O)
  {γ : Type} [DecidableEq γ] {grp : Md → Option γ} {pos : Md → Nat} {J : JointRel Md X V O}
  {rs : RE Md X V O} {init : X → V} {ok : Lab Md X V O → Prop}

/-- **Theorem B, binding form**: on a log whose graph meets (H1)–(H3), and whose joint reading
classifies the updates off the racing reads alike (`JointRel.UpdLocal`; always per event, per
access when no racing read is an access mate of an update), the rules over RC11 and over
coherence-only (through updates read in two parts, on memories that start at `init`, with no
tearing among joint sources) agree. -/
theorem raceVal_wcons_iff_of_plainRaces (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11)
    {L : List (Ev E (Access X V b.AMd))}
    (hJ : J.UpdLocal (b.graph L) ((b.graph L).RacyRead ((RC11.hb rs).den (b.graph L))))
    (hB : (b.graph L).PlainRaces ((RC11.hb rs).den (b.graph L)))
    (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true :=
      by exact fun _ h => h) :
    (({ b with model := (RC11.splitInitJ grp pos init rs J).withNoTearJ grp pos } :
        Binding Q Err E Md X V O).raceVal rs ok).WCons L ↔
      (({ b with model := (Coh.splitInitJ grp pos init rs J).withNoTearJ grp pos } :
        Binding Q Err E Md X V O).raceVal rs ok).WCons L := by
  rw [raceVal_wcons_iff_acyclic b (fun _ => Coh.splitInitJ_noTear_rc11_iff)]
  refine ⟨And.left, fun hc => ⟨hc, ?_⟩⟩
  exact (raceVal_wcons.mp hc).2.acyclicReval_of_plainRaces hrs hJ hB hu

/-- **Theorem B, binding form, with no tearing in coherence**: on a log whose graph meets (H1)–(H3)
and whose joint reading classifies the updates off the racing reads alike, the rules over RC11 and
over coherence-only (through updates read in two parts, on memories that start at `init`, with no
tearing in coherence) agree. -/
theorem raceVal_wcons_iff_of_plainRaces_noTearC (hrs : rs = RC11.rs20 ∨ rs = RC11.rs11)
    {L : List (Ev E (Access X V b.AMd))}
    (hJ : J.UpdLocal (b.graph L) ((b.graph L).RacyRead ((RC11.hb rs).den (b.graph L))))
    (hB : (b.graph L).PlainRaces ((RC11.hb rs).den (b.graph L)))
    (hu : ∀ m : Md, ModeClass.untorn m = true → ModeClass.atomic m = true :=
      by exact fun _ h => h) :
    (({ b with model := (RC11.splitInitJ grp pos init rs J).withNoTearC grp pos } :
        Binding Q Err E Md X V O).raceVal rs ok).WCons L ↔
      (({ b with model := (Coh.splitInitJ grp pos init rs J).withNoTearC grp pos } :
        Binding Q Err E Md X V O).raceVal rs ok).WCons L := by
  rw [raceVal_wcons_iff_acyclic b (fun _ => Coh.splitInitJ_noTearC_rc11_iff)]
  refine ⟨And.left, fun hc => ⟨hc, ?_⟩⟩
  exact (raceVal_wcons.mp hc).2.acyclicReval_of_plainRaces_noTearC hrs hJ hB hu

end Binding

end FVM.Memory.Binding
