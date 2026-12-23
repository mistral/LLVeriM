import FVM.Libraries.Memory.Binding.DRF.LockRv

/-!
# The hypothesis of DRF-SC with gate reads, from the plain SC hypothesis by erasure

`ScRuleGateFree` (`FVM.Libraries.Memory.Binding.DRF.LockRv`) asks race-freedom of the program's
executions under the race rule that are SC but at their gate reads. **It follows from the plain
hypothesis of the program without its gate reads** (`ScRuleFree`, over the label functions `PE` of
the erased program, SC but for the causal axiom, which the execution keeps,
`scRuleGateFree_of_erased`), under three conditions:

* **Erasure** (`hP`): removing the gate reads of an execution of the program, its events renamed
  (`Graph.Erased`), leaves an execution of the erased program (`PE`), as in `drf_sc_lock_prog`.
* **Gate reads add no happens-before between kept events** (`Graph.HbErased`): happens-before
  between two kept events is happens-before between their names in the erasure. One direction is
  that the erasure adds none (it has no program order the graph lacks, and the graph's sources); the
  other is that no happens-before path between kept events needs a gate read. A gate read can carry
  happens-before: an acquire gate read reading a release sequence synchronises with its head, and
  its thread's later events follow. The condition is asked of every well-formed graph with the
  program's labels, consistent or not, so a lock whose failed attempts acquire does not meet it: in
  such a graph a failed attempt may read another thread's release while the retry after it reads no
  write, and the failed attempt's synchronisation then has no counterpart in the erasure. A gate
  read that does not acquire, with no acquire fence after it in its thread, carries no
  happens-before. A `trylock` that fails is no gate read (its thread goes on), so it needs no such
  condition.
* **Gate reads race with nothing** (`hgr`): a race of a gate read has no counterpart in the
  erasure. A lock word discharges it when its only plain write is its initialisation,
  happens-before every attempt (`Graph.OrdUpd`).

**The proof** builds, from the revaluation `H'` that the rule gives the execution `H` (SC on its
kept events but for the causal axiom, which `H` keeps), the revaluation `E'` of its erasure `E`
(`Graph.Erased.reval`: the erasure's events with `H'`'s labels and sources): `H'` erased to `E'`
(`Graph.Erased.reval_erased`) is SC but for the axiom (`Graph.ScOnO.erased`), `E` keeps `H`'s axiom
(`Graph.Erased.causalAx`), and `E'` revalues `E` at the names of `H`'s racing reads
(`Graph.Erased.reval_revalAt`), which are `E`'s racing reads (`Graph.Erased.racyRead_iff`, from
`Graph.HbErased`). So `E` is an SC execution under the rule of the erased program, race-free by the
plain hypothesis; a race of `H` between kept events is one of `E` (`Graph.Erased.race_iff`), and a
gate read races with nothing.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

namespace Graph

/-- A revaluation at `S` is one at any larger set. -/
theorem RevalAt.mono {G G' : Graph Md X V O} {S T : Eid → Prop} (h : G.RevalAt S G')
    (hST : ∀ e, S e → T e) : G.RevalAt T G' :=
  ⟨h.1, fun e he => h.2.1 e fun hs => he (hST e hs),
    fun e => (h.2.2 e).imp_right fun ⟨hs, hv⟩ => ⟨hST e hs, hv⟩⟩

variable {G E : Graph Md X V O} {keep : Eid → Prop} {f : Eid → Eid}

namespace Erased

/-- **The kept event of `G` behind an event of the erasure.** -/
noncomputable def back (he : G.Erased keep E f) (e' : Eid) : Eid :=
  open Classical in if h : E.mem e' then (he.onto e' h).choose else e'

theorem back_spec (he : G.Erased keep E f) {e' : Eid} (h : E.mem e') :
    keep (he.back e') ∧ G.mem (he.back e') ∧ f (he.back e') = e' := by
  classical
  unfold back; rw [dite_eq_left h]; exact (he.onto e' h).choose_spec

theorem mem_f (he : G.Erased keep E f) {e : Eid} (ke : keep e) (me : G.mem e) : E.mem (f e) := by
  unfold Graph.mem; rw [he.lab e ke]; exact me

theorem back_f (he : G.Erased keep E f) {e : Eid} (ke : keep e) (me : G.mem e) :
    he.back (f e) = e := by
  obtain ⟨k, m, h⟩ := he.back_spec (he.mem_f ke me)
  exact he.inj _ _ k ke m me h

/-- **The erasure with the labels and sources of `G'`**: each event of the erasure gets the label
and the source (renamed) of the event of `G'` behind it; coherence is the erasure's. -/
noncomputable def reval (he : G.Erased keep E f) (G' : Graph Md X V O) : Graph Md X V O where
  thr := E.thr.mapIdx fun t ls => ls.mapIdx fun i l => (G'.lab (he.back ⟨t, i⟩)).getD l
  rf e' := open Classical in if E.mem e' then (G'.rf (he.back e')).map f else none
  co := E.co

theorem reval_lab (he : G.Erased keep E f) (G' : Graph Md X V O) (e' : Eid) :
    (he.reval G').lab e' = (E.lab e').map fun l => (G'.lab (he.back e')).getD l := by
  obtain ⟨t, i⟩ := e'
  simp only [Graph.lab, reval, List.getElem?_mapIdx]
  cases E.thr[t]? with
  | none => rfl
  | some ls => simp only [Option.map_some, Option.bind_some, List.getElem?_mapIdx]

section Reval
variable (he : G.Erased keep E f) {G' : Graph Md X V O} {S : Eid → Prop}
  (hrev : G.RevalAt S G')
include he hrev

theorem reval_lab_f {e : Eid} (ke : keep e) (me : G.mem e) :
    (he.reval G').lab (f e) = G'.lab e := by
  rw [reval_lab, he.back_f ke me, he.lab e ke]
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp me
  rw [hl]
  rcases hrev.2.2 e with h | ⟨-, v, h⟩ <;> rw [h, hl] <;> rfl

/-- **The revaluation of the erasure revalues it at the names of `S`'s kept events.** -/
theorem reval_revalAt (hW : E.Wf) :
    E.RevalAt (fun e' => ∃ e, keep e ∧ G.mem e ∧ S e ∧ f e = e') (he.reval G') := by
  classical
  refine ⟨rfl, fun e' hs => ?_, fun e' => ?_⟩
  · show (if E.mem e' then _ else none) = _
    by_cases hm : E.mem e'
    · rw [ite_eq_left hm]
      obtain ⟨k, m, hfe⟩ := he.back_spec hm
      have hnS : ¬ S (he.back e') := fun h => hs ⟨_, k, m, h, hfe⟩
      rw [hrev.2.1 _ hnS, ← he.rf _ k, hfe]
    · rw [ite_eq_right hm]
      cases h : E.rf e' with
      | none => rfl
      | some w => exact absurd (mem_of_has (hW.rf_dom e' w h).1) hm
  · by_cases hm : E.mem e'
    · obtain ⟨k, m, hfe⟩ := he.back_spec hm
      rw [← hfe, he.reval_lab_f hrev k m, he.lab _ k]
      rcases hrev.2.2 (he.back e') with h | ⟨hs, v, h⟩
      · exact .inl h
      · exact .inr ⟨⟨_, k, m, hs, rfl⟩, v, h⟩
    · left
      rw [reval_lab]
      have : E.lab e' = none := by unfold Graph.mem at hm; simpa using hm
      rw [this]; rfl

/-- **`G'` erased is the revaluation of the erasure.** -/
theorem reval_erased (hW : E.Wf) (hW' : G'.Wf) : G'.Erased keep (he.reval G') f := by
  classical
  have hsame := SameButRval.of_revalAt hrev
  have hsameE := SameButRval.of_revalAt (he.reval_revalAt hrev hW)
  refine ⟨fun e' hm' => ?_, fun a b ka kb ma mb hab => ?_, fun e ke => ?_, fun r kr => ?_,
    fun a b ka kb h => ?_, fun a b ka kb h => ?_, fun a b ka kb h => ?_⟩
  · obtain ⟨e, k, m, rfl⟩ := he.onto e' ((hsameE.mem_iff e').mp hm')
    exact ⟨e, k, (hsame.mem_iff e).mpr m, rfl⟩
  · exact he.inj a b ka kb ((hsame.mem_iff a).mp ma) ((hsame.mem_iff b).mp mb) hab
  · by_cases me : G.mem e
    · exact he.reval_lab_f hrev ke me
    · have h1 : G.lab e = none := by unfold Graph.mem at me; simpa using me
      have h2 : G'.lab e = none := by
        rcases hrev.2.2 e with h | ⟨-, v, h⟩ <;> rw [h, h1]; rfl
      rw [reval_lab, he.lab e ke, h1, h2]; rfl
  · show (if E.mem (f r) then _ else none) = _
    by_cases me : G.mem r
    · rw [ite_eq_left (he.mem_f kr me), he.back_f kr me]
    · have hE : ¬ E.mem (f r) := by unfold Graph.mem; rw [he.lab r kr]; exact me
      rw [ite_eq_right hE]
      cases h : G'.rf r with
      | none => rfl
      | some w => exact absurd ((hsame.mem_iff r).mp (mem_of_has (hW'.rf_dom r w h).1)) me
  · rw [hsame.po_eq]; rw [hsameE.po_eq] at h; exact he.po a b ka kb h
  · rw [hrev.1]; exact he.co a b ka kb h
  · rw [hsame.cau_eq]; rw [hsameE.cau_eq] at h; exact he.cau a b ka kb h

end Reval

/-! ## Races of the erasure -/

section Race
variable [ModeClass Md] (he : G.Erased keep E f) {hbG hbE : Rel}
  (hhb : ∀ a b, keep a → keep b → G.mem a → G.mem b → (hbG a b ↔ hbE (f a) (f b)))
include he

omit [ModeClass Md] in
theorem loc_f {e : Eid} (ke : keep e) : E.loc? (f e) = G.loc? e := by
  simp only [Graph.loc?, he.lab e ke]

omit [ModeClass Md] in
theorem sameLoc_f {a b : Eid} (ka : keep a) (kb : keep b) :
    E.sameLoc (f a) (f b) ↔ G.sameLoc a b := by
  simp only [Graph.sameLoc, he.loc_f ka, he.loc_f kb]

include hhb in
/-- **A race between kept events is a race between their names.** -/
theorem race_iff {a b : Eid} (ka : keep a) (kb : keep b) (ma : G.mem a) (mb : G.mem b) :
    E.Race hbE (f a) (f b) ↔ G.Race hbG a b := by
  unfold Graph.Race
  rw [he.sameLoc_f ka kb, Graph.IsAtomic, Graph.IsAtomic, Graph.isW, Graph.isW, he.has ka,
    he.has kb, he.has ka, he.has kb, ← hhb a b ka kb ma mb, ← hhb b a kb ka mb ma]
  exact and_congr ⟨fun h e => h (e ▸ rfl), fun h e => h (he.inj a b ka kb ma mb e)⟩ Iff.rfl

include hhb in
/-- **An apart race between kept events is an apart race between their names.** -/
theorem apartRace_iff {a b : Eid} (ka : keep a) (kb : keep b) (ma : G.mem a) (mb : G.mem b) :
    E.ApartRace hbE (f a) (f b) ↔ G.ApartRace hbG a b := by
  unfold Graph.ApartRace Graph.Apart
  rw [he.sameLoc_f ka kb, Graph.isW, Graph.isW, he.has ka, he.has kb, he.lab a ka, he.lab b kb,
    ← hhb a b ka kb ma mb, ← hhb b a kb ka mb ma]
  exact and_congr ⟨fun h e => h (e ▸ rfl), fun h e => h (he.inj a b ka kb ma mb e)⟩ Iff.rfl

variable (hkW : ∀ e, G.isW e → keep e)
include hhb hkW

omit [ModeClass Md] hhb hkW in
/-- A write of the erasure is the name of a kept write. -/
theorem write_f {w' : Eid} (hw : E.isW w') : ∃ w, keep w ∧ G.mem w ∧ G.isW w ∧ f w = w' := by
  obtain ⟨w, kw, mw, rfl⟩ := he.onto w' (mem_of_has hw)
  exact ⟨w, kw, mw, (he.has kw).mp hw, rfl⟩

omit [ModeClass Md] in
/-- **A kept read may see a write in the erasure iff it may in the graph.** -/
theorem maySee_f {r w : Eid} (kr : keep r) (kw : keep w) (mr : G.mem r) (mw : G.mem w) :
    E.MaySee hbE (f r) (f w) ↔ G.MaySee hbG r w := by
  unfold Graph.MaySee
  rw [Graph.isW, he.has kw, he.sameLoc_f kr kw, ← hhb r w kr kw mr mw]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h w' hw' hl h1 h2 => ?_,
    fun h w'' hw'' hl h1 h2 => ?_⟩))
  · have k' := hkW w' hw'
    have m' := mem_of_has hw'
    exact h (f w') ((he.has k').mpr hw') ((he.sameLoc_f kr k').mpr hl)
      ((hhb w w' kw k' mw m').mp h1) ((hhb w' r k' kr m' mr).mp h2)
  · obtain ⟨w', k', m', hW', rfl⟩ := he.write_f hw''
    exact h w' hW' ((he.sameLoc_f kr k').mp hl) ((hhb w w' kw k' mw m').mpr h1)
      ((hhb w' r k' kr m' mr).mpr h2)

/-- **A kept read races in the erasure iff it races in the graph**: the accesses it may see are
writes, which are kept. -/
theorem racyRead_iff {r : Eid} (kr : keep r) (mr : G.mem r) :
    E.RacyRead hbE (f r) ↔ G.RacyRead hbG r := by
  have side : ∀ {a'}, (a' = f r ∨ E.MaySee hbE (f r) a') →
      ∃ a, keep a ∧ G.mem a ∧ f a = a' ∧ (a = r ∨ G.MaySee hbG r a) := by
    rintro a' (rfl | hs)
    · exact ⟨r, kr, mr, rfl, .inl rfl⟩
    · obtain ⟨a, ka, ma, -, rfl⟩ := he.write_f hs.1
      exact ⟨a, ka, ma, rfl, .inr ((he.maySee_f hhb hkW kr ka mr ma).mp hs)⟩
  have side' : ∀ {a}, (a = r ∨ G.MaySee hbG r a) →
      keep a ∧ G.mem a ∧ (f a = f r ∨ E.MaySee hbE (f r) (f a)) := by
    rintro a (rfl | hs)
    · exact ⟨kr, mr, .inl rfl⟩
    · have ka := hkW a hs.1
      have ma := mem_of_has hs.1
      exact ⟨ka, ma, .inr ((he.maySee_f hhb hkW kr ka mr ma).mpr hs)⟩
  constructor
  · rintro ⟨hR, a', b', ha, hb, hrace⟩
    obtain ⟨a, ka, ma, rfl, ha'⟩ := side ha
    obtain ⟨b, kb, mb, rfl, hb'⟩ := side hb
    exact ⟨(he.has kr).mp hR, a, b, ha', hb',
      hrace.imp (he.race_iff hhb ka kb ma mb).mp (he.apartRace_iff hhb ka kb ma mb).mp⟩
  · rintro ⟨hR, a, b, ha, hb, hrace⟩
    obtain ⟨ka, ma, ha'⟩ := side' ha
    obtain ⟨kb, mb, hb'⟩ := side' hb
    exact ⟨(he.has kr).mpr hR, f a, f b, ha', hb',
      hrace.imp (he.race_iff hhb ka kb ma mb).mpr (he.apartRace_iff hhb ka kb ma mb).mpr⟩

end Race

end Erased

/-- **Happens-before between kept events is happens-before between their names in the erasure**:
gate reads add none between kept events, and the erasure adds none. -/
def HbErased [ModeClass Md] [DecidableEq X] (rs : RE Md X V O) (keep : Eid → Prop)
    (G E : Graph Md X V O) (f : Eid → Eid) : Prop :=
  ∀ a b, keep a → keep b → G.mem a → G.mem b →
    ((RC11.hb rs).den G a b ↔ (RC11.hb rs).den E (f a) (f b))

end Graph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type}

/-! ## The hypothesis with gate reads from the plain one -/

section Main
variable [ModeClass Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless}
  {ok : Lab Md X V O → Prop}

/-- **The hypothesis of DRF-SC with gate reads follows from the plain SC hypothesis of the program
without its gate reads**: if removing the gate reads of every well-formed graph with the program's
labels, consistent or not, its events renamed, leaves an execution of the erased program (`PE`) with
the same happens-before between kept events (`Graph.HbErased`), gate reads write nothing and race
with nothing, and the SC executions of the erased program under the rule are race-free, then the
executions of the program under the rule that are SC but at their gate reads are race-free. -/
theorem scRuleGateFree_of_erased (P PE : (Eid → Option (Lab Md X V O)) → Prop)
    (gate : (Eid → Option (Lab Md X V O)) → Eid → Prop)
    (hP : ∀ H : Graph Md X V O, P H.lab → H.Wf → ∃ (E : Graph Md X V O) (f : Eid → Eid),
      PE E.lab ∧ E.Wf ∧ H.Erased (fun e => ¬ gate H.lab e) E f ∧
        H.HbErased rs (fun e => ¬ gate H.lab e) E f)
    (hgw : ∀ H : Graph Md X V O, P H.lab → ∀ e, gate H.lab e → ¬ H.isW e)
    (hgr : ∀ H : Graph Md X V O, P H.lab → H.Wf → ∀ g b, gate H.lab g →
      ¬ H.Race ((RC11.hb rs).den H) g b)
    (hsc : ScRuleFree PE (fun E => E.ScOnO src fun _ => True) rs ok) :
    ScRuleGateFree P gate src rs ok := by
  intro H hPH hW hok hca
  obtain ⟨E, f, hPE, hWE, he, hhb⟩ := hP H hPH hW
  obtain ⟨hrr, H', hW', hrev, hon⟩ := hok
  have hkW : ∀ e, H.isW e → ¬ gate H.lab e := fun e hw hg => hgw H hPH e hg hw
  have hsame := SameButRval.of_revalAt hrev
  have hrevE := he.reval_revalAt hrev hWE
  have hsameE := SameButRval.of_revalAt hrevE
  -- the revaluation of the erasure is well formed
  have hWE' : (he.reval H').Wf := by
    have he' := he.reval_erased hrev hWE hW'
    refine ⟨fun r' w' hrw => ?_, fun a b hab => ?_, fun a hab => hWE.co_irrefl a hab,
      fun a b c h1 h2 => hWE.co_trans a b c h1 h2, fun a b ha hb hab hne => ?_⟩
    · have hr' : (he.reval H').mem r' := Classical.byContradiction fun hm => by
        have : (he.reval H').rf r' = none := by
          show (if E.mem r' then _ else none) = none
          exact ite_eq_right fun h => hm ((hsameE.mem_iff r').mpr h)
        rw [this] at hrw; cases hrw
      obtain ⟨r, kr, -, rfl⟩ := he'.onto r' hr'
      rw [he'.rf r kr] at hrw
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hrw
      obtain ⟨hR, hWw, hl⟩ := hW'.rf_dom r w hw
      have kw := hkW w ((hsame.isW_iff w).mp hWw)
      exact ⟨(he'.has kr).mpr hR, (he'.has kw).mpr hWw, (he'.sameLoc_f kr kw).mpr hl⟩
    · rw [hsameE.isW_iff, hsameE.isW_iff, hsameE.sameLoc_iff]; exact hWE.co_dom a b hab
    · rw [hsameE.isW_iff] at ha hb; rw [hsameE.sameLoc_iff] at hab
      exact hWE.co_total a b ha hb hab hne
  -- the erasure is an SC execution of the erased program under the rule
  have hfreeE : E.RaceFree rs := by
    refine hsc E hPE hWE ⟨fun r' hr' => ?_, he.reval H', hWE', hrevE.mono ?_, ?_⟩
      (Erased.causalAx hW hWE hkW he hca)
    · obtain ⟨r, kr, mr, rfl⟩ := he.onto r' (mem_of_has hr'.1)
      have hr := (he.racyRead_iff hhb hkW kr mr).mp hr'
      obtain ⟨hn, l, hl, hok⟩ := hrr r hr
      exact ⟨by rw [he.rf r kr, hn]; rfl, l, by rw [he.lab r kr]; exact hl, hok⟩
    · rintro e' ⟨e, ke, me, hs, rfl⟩
      exact (he.racyRead_iff hhb hkW ke me).mpr hs
    · exact ScOnO.erased hon hW' hWE' (fun e hw => hkW e ((hsame.isW_iff e).mp hw))
        (he.reval_erased hrev hWE hW')
  -- a race of the execution is a gate read's, or one of the erasure
  rintro ⟨a, b, hrace⟩
  by_cases ga : gate H.lab a
  · exact hgr H hPH hW a b ga hrace
  by_cases gb : gate H.lab b
  · exact hgr H hPH hW b a gb hrace.symm
  obtain ⟨x, hxa, hxb⟩ := hrace.2.1
  exact hfreeE ⟨f a, f b, (he.race_iff hhb ga gb (mem_of_loc? hxa) (mem_of_loc? hxb)).mpr hrace⟩

end Main

end FVM.Memory.Binding
