import FVM.Libraries.Memory.Binding.DRF.Rvwmo
import FVM.Libraries.Memory.WeakModels.Tso

/-!
# DRF-SC for TSO, through the prefix route

TSO (`FVM.Memory.WeakModels.Tso`) meets the prefix route's laws (`PrefixLaws`;
`FVM.Libraries.Memory.Binding.DRF.Prefix`) under RVWMO's DRF measure (`RaceRule.rvwmo`,
`Rvwmo.drfHb = (po ∪ [RL] ; rfe ; [AQ])⁺`, two accesses acting together when both are sequentially
consistent), on graphs with acyclic program order whose modes are in TSO's fragment
(`Graph.TsoModes`), with the accesses that do not acquire as the plain ones (`Tso.prefixLaws`). So a
program whose plain last reads are receptive and whose SC graphs are race-free under that measure
has only SC graphs under TSO (`Tso.drf_sc`): the route gives the race witness, and graph-level
DRF-SC comes from RVWMO's, since every graph TSO accepts RVWMO accepts (`Tso.graphDrfSc`).

**The fragment** (`Graph.TsoModes`): an acquiring access is sequentially consistent, and a
sequentially consistent read acquires and write releases. The first part keeps the route's last
case empty, two last accesses that are not plain racing each other: two sequentially consistent
accesses act together. The second makes reads-from between two such accesses synchronisation, so
that reads-from is in the measure in a race-free graph (`Tso.rf_sub`). x86's locked instructions,
updates marked sequentially consistent, acquiring and releasing, are in it, and so are plain
loads and stores.

**What TSO adds to RVWMO's theorem.** RVWMO's lift needs a race witness that the prefix route cannot
give, since RVWMO allows load buffering. TSO forbids `po ∪ rf` cycles on graphs with acyclic program
order (`FVM.Memory.WeakModels.Tso.acyclic_porf`), and its coherence orders `eco` after the measure
(`Tso.coh`): with an internal reads-from folded into program order, a cycle of the measure and
`eco` is one of TSO's main axiom.
-/

namespace FVM.Concurrency

variable {Md X V O : Type}

namespace Graph

variable [ModeClass Md]

/-- **The fragment of TSO's DRF-SC**: an acquiring access is sequentially consistent, and a
sequentially consistent read acquires and write releases (`FVM.Memory.Binding.Tso.prefixLaws`). -/
def TsoModes (G : Graph Md X V O) : Prop :=
  ∀ e l, G.lab e = some l → l.isMem = true →
    (l.md ModeClass.acq = true → l.md ModeClass.sc = true) ∧
    (l.md ModeClass.sc = true → (l.isR = true → l.md ModeClass.acq = true) ∧
      (l.isW = true → l.md ModeClass.rel = true))

/-- A prefix of a graph of the fragment is in it. -/
theorem TsoModes.restrict {G : Graph Md X V O} (h : G.TsoModes) (n : Nat → Nat) :
    (G.restrict n).TsoModes :=
  fun e l hl hm => h e l (lab_of_restrict hl).2 hm

end Graph

/-- A read given another value is a memory access as the read is. -/
theorem Lab.Recv.isMem {l l' : Lab Md X V O} {v : V} (h : l.Recv l' v) : l'.isMem = l.isMem := by
  cases l <;> cases l' <;> simp_all [Lab.Recv, Lab.isMem, Lab.isR, Lab.isW]

end FVM.Concurrency

namespace FVM.Memory.Binding.Tso

open FVM.Concurrency FVM.Memory.WeakModels FVM.Memory.Binding.Rvwmo
open Graph RE

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] {G : Graph Md X V O}

omit [DecidableEq X] in
/-- **RVWMO's measure is a `po ∪ rf` path.** -/
theorem drfHb_porf {a b : Eid} (h : (drfHb : RE Md X V O).den G a b) :
    Relation.TransGen G.porf a b := by
  refine transGen_mono (fun x y h => ?_) h
  rcases h with h | ⟨c, h1, d, ⟨hrf, -⟩, h3⟩
  · rw [den_po] at h; exact .inl h
  · obtain ⟨rfl, -⟩ := den_filt.mp h1
    obtain ⟨rfl, -⟩ := den_filt.mp h3
    exact .inr hrf

/-- An access, then a write of its thread in program order: an edge of TSO's main relation
(`[M] ; po ; [W]`). -/
theorem main_of_po_write {a b : Eid} (ha : G.has Lab.isMem a) (hb : G.isW b) (h : G.po a b) :
    (WeakModels.Tso.main : RE Md X V O).den G a b :=
  .inr (.inr (.inr (.inr (.inr ⟨a, den_filt.mpr ⟨rfl, ha⟩, b, by rw [den_po]; exact h,
    den_filt.mpr ⟨rfl, hb⟩⟩))))

omit [ModeClass Md] [DecidableEq X] in
/-- `eco` joins events at one location. -/
theorem sameLoc_of_eco (hG : G.Wf) {a b : Eid}
    (h : Relation.TransGen ((com : RE Md X V O).den G) a b) : G.sameLoc a b := by
  induction h with
  | single h => exact (Graph.com_conflict hG h).1
  | tail _ h ih => exact sameLoc_trans ih (Graph.com_conflict hG h).1

/-- **An `eco` path is a path of TSO's main relation, but for a last reads-from edge inside a
thread**, under coherence: reads-from between threads, coherence and from-reads are edges of the
main relation, and an internal reads-from edge followed by another edge folds into coherence. -/
theorem eco_main (hG : G.Wf) (hcoh : Acyclic ((Rvwmo.coh : RE Md X V O).den G)) {b a : Eid}
    (h : Relation.TransGen ((com : RE Md X V O).den G) b a) :
    Relation.TransGen ((WeakModels.Tso.main : RE Md X V O).den G) b a ∨
      ∃ w, (b = w ∨ Relation.TransGen ((WeakModels.Tso.main : RE Md X V O).den G) b w) ∧
        G.rf a = some w ∧ w.tid = a.tid := by
  -- a write with a pending internal source is reached in the main relation
  have resolve : ∀ {x w}, (b = w ∨ Relation.TransGen ((WeakModels.Tso.main : RE Md X V O).den G)
      b w) → G.rf x = some w → G.isW x →
      Relation.TransGen ((WeakModels.Tso.main : RE Md X V O).den G) b x := by
    intro x w hbw hrf hWx
    obtain ⟨-, hWw, hl⟩ := hG.rf_dom x w hrf
    have hne : w ≠ x := by
      rintro rfl; exact hcoh w (.single (.inr (.inl hrf)))
    have hco : G.co w x := by
      rcases hG.co_total w x hWw hWx (sameLoc_symm hl) hne with h | h
      · exact h
      · exact absurd (.tail (.single (.inr (.inr (.inl h)))) (.inr (.inl hrf))) (hcoh x)
    rcases hbw with rfl | hbw
    · exact .single (.inl hco)
    · exact .tail hbw (.inl hco)
  -- one step from a reached event
  have step : ∀ {x y}, (b = x ∨ Relation.TransGen ((WeakModels.Tso.main : RE Md X V O).den G) b x) →
      (com : RE Md X V O).den G x y →
      Relation.TransGen ((WeakModels.Tso.main : RE Md X V O).den G) b y ∨
        ∃ w, (b = w ∨ Relation.TransGen ((WeakModels.Tso.main : RE Md X V O).den G) b w) ∧
          G.rf y = some w ∧ w.tid = y.tid := by
    intro x y hbx hxy
    have edge : (WeakModels.Tso.main : RE Md X V O).den G x y →
        Relation.TransGen ((WeakModels.Tso.main : RE Md X V O).den G) b y := fun hm =>
      hbx.elim (fun h => h ▸ .single hm) (fun h => .tail h hm)
    rcases hxy with hrf | hco | hfr
    · by_cases ht : x.tid = y.tid
      · exact .inr ⟨x, hbx, hrf, ht⟩
      · obtain ⟨-, ⟨lx, hlx, -⟩, -⟩ := hG.rf_dom y x hrf
        obtain ⟨ly, hly⟩ : ∃ ly, G.lab y = some ly :=
          Option.isSome_iff_exists.mp (mem_of_rf hG hrf).1
        exact .inl (edge (.inr (.inl ⟨hrf, lx, ly, hlx, hly, by simpa using ht⟩)))
    · exact .inl (edge (.inl hco))
    · exact .inl (edge (.inr (.inr (.inl hfr))))
  induction h with
  | single hxy => exact step (.inl rfl) hxy
  | tail _ hxy ih =>
    rcases ih with ih | ⟨w, hbw, hrf, ht⟩
    · exact step (.inr ih) hxy
    · rcases hxy with hrf' | hco | hfr
      · exact step (.inr (resolve hbw hrf (hG.rf_dom _ _ hrf').2.1)) (.inl hrf')
      · exact step (.inr (resolve hbw hrf (hG.co_dom _ _ hco).1)) (.inr (.inl hco))
      · rcases hfr with ⟨-, w0, hrf0, hco⟩ | ⟨-, hnone, -⟩
        · rw [hrf] at hrf0; cases hrf0
          refine .inl ?_
          rcases hbw with rfl | hbw
          · exact .single (.inl hco)
          · exact .tail hbw (.inl hco)
        · rw [hrf] at hnone; cases hnone

/-- **TSO orders `eco` after RVWMO's measure**: `hb ; eco?` is irreflexive on a well-formed graph
TSO accepts whose program order is acyclic. A path of the measure is program order, or leaves its
first event towards a releasing access and comes back from an acquiring one (`drfHb_cases`); an
`eco` path back is a path of the main relation, but for a last internal reads-from edge
(`eco_main`), whose write program order puts before that releasing access. -/
theorem coh {src : Sourceless} (hG : G.Wf) (hpo : Acyclic G.po)
    (hc : (WeakModels.Tso.cat : Cat Md X V O).cons src G) :
    Irrefl (Rel.seq ((drfHb : RE Md X V O).den G) ((opt eco : RE Md X V O).den G)) := by
  have hcoh : Acyclic ((Rvwmo.coh : RE Md X V O).den G) :=
    hc.2.2 (.acyclic Rvwmo.coh) (by simp [WeakModels.Tso.cat])
  have hmain : Acyclic ((WeakModels.Tso.main : RE Md X V O).den G) :=
    hc.2.2 (.acyclic WeakModels.Tso.main) (by simp [WeakModels.Tso.cat])
  have hrv := WeakModels.Tso.cons_rvwmo hc
  intro a ⟨b, hab, hba⟩
  rcases hba with hba | hba
  · obtain ⟨rfl, -⟩ := den_id.mp hba
    exact drfHb_irrefl hpo (hrv.2.2 (.acyclic Rvwmo.main) (by simp [Rvwmo.cat])) _ hab
  have hl : G.sameLoc b a := sameLoc_of_eco hG hba
  obtain ⟨x, hxb, hxa⟩ := hl
  have hma : G.has Lab.isMem a := Graph.isMem_of_loc hxa
  have hmb : G.has Lab.isMem b := Graph.isMem_of_loc hxb
  rcases drfHb_cases hab with h | ⟨r, q, h1, hr, hrq, hq, h2⟩
  · exact hcoh a (Relation.TransGen.trans (.single (.inl ⟨by rw [den_po]; exact h,
      den_loc.mpr ⟨x, hxa, hxb⟩⟩)) (transGen_mono (fun _ _ h => .inr h) hba))
  have hrb : Relation.TransGen ((WeakModels.Tso.main : RE Md X V O).den G) r b := by
    have hrq' := transGen_mono (fun _ _ h => WeakModels.Tso.main_sub h) hrq
    rcases h2 with rfl | h2
    · exact hrq'
    · exact .tail hrq' (WeakModels.Tso.main_sub (main_of_acq_po hq h2 hmb))
  have hmr : G.has Lab.isMem r := has_isMem hr
  rcases eco_main hG hcoh hba with h | ⟨w, hbw, hrf, ht⟩
  · rcases h1 with rfl | h1
    · exact hmain _ (hrb.trans h)
    · exact hmain a (Relation.TransGen.trans
        (.single (WeakModels.Tso.main_sub (main_of_po_rel hma h1 hr))) (hrb.trans h))
  · have hwa : G.po w a := WeakModels.Tso.po_of_rf_int hG hcoh hrf ht
    have hmw : G.has Lab.isMem w := WeakModels.Tso.isMem_of_isW (hG.rf_dom a w hrf).2.1
    have hwr : G.po w r := h1.elim (fun h => h ▸ hwa) (fun h => .trans hwa h)
    have e1 := WeakModels.Tso.main_sub (main_of_po_rel hmw hwr hr)
    rcases hbw with rfl | hbw
    · exact hmain _ (Relation.TransGen.trans (.single e1) hrb)
    · exact hmain _ (Relation.TransGen.trans (.single e1) (hrb.trans hbw))

/-- **In a race-free graph of the fragment, reads-from is in RVWMO's measure**: within a thread it
is program order (`FVM.Memory.WeakModels.Tso.po_of_rf_int`); between two sequentially consistent
accesses it is synchronisation, since the write releases and the read acquires; between any other
two, race freedom orders them, and the measure cannot order them backwards, a `po ∪ rf` path
(`drfHb_porf`) that TSO forbids (`FVM.Memory.WeakModels.Tso.acyclic_porf`). -/
theorem rf_sub {src : Sourceless} (hG : G.Wf) (hpo : Acyclic G.po)
    (hc : (WeakModels.Tso.cat : Cat Md X V O).cons src G) (hm : G.TsoModes)
    (hfree : ∀ a b, ¬ G.RaceR (RaceRule.rvwmo : RaceRule Md X V O) a b) {w rd : Eid}
    (hrf : G.rf rd = some w) : (drfHb : RE Md X V O).den G w rd := by
  have hcoh : Acyclic ((Rvwmo.coh : RE Md X V O).den G) :=
    hc.2.2 (.acyclic Rvwmo.coh) (by simp [WeakModels.Tso.cat])
  have hporf := acyclic_porf_iff.mpr (WeakModels.Tso.acyclic_porf hG hc hpo)
  obtain ⟨hr, hw, hl⟩ := hG.rf_dom rd w hrf
  by_cases ht : w.tid = rd.tid
  · exact .single (.inl (by rw [den_po]; exact WeakModels.Tso.po_of_rf_int hG hcoh hrf ht))
  obtain ⟨lw, hlw, hW⟩ := hw
  obtain ⟨lr, hlr, hR⟩ := hr
  have hmw : lw.isMem = true := by simp [Lab.isMem, hW]
  have hmr : lr.isMem = true := by simp [Lab.isMem, hR]
  by_cases hsc : lw.md ModeClass.sc = true ∧ lr.md ModeClass.sc = true
  · have hrel := ((hm w lw hlw hmw).2 hsc.1).2 hW
    have hacq := ((hm rd lr hlr hmr).2 hsc.2).1 hR
    exact .single (.inr ⟨w, den_filt.mpr ⟨rfl, lw, hlw, by simp [hmw, hrel]⟩, rd,
      ⟨hrf, lw, lr, hlw, hlr, by simpa using ht⟩, den_filt.mpr ⟨rfl, lr, hlr, by simp [hmr, hacq]⟩⟩)
  have hne : w ≠ rd := fun h => ht (by rw [h])
  have hback : ¬ (drfHb : RE Md X V O).den G rd w :=
    fun h => hporf w (Relation.TransGen.trans (.single (.inr hrf)) (drfHb_porf h))
  refine Classical.byContradiction fun hn => hfree w rd
    ⟨hne, sameLoc_symm hl, .inl ⟨lw, hlw, hW⟩, ⟨lw, lr, hlw, hlr, ?_⟩, hn, hback⟩
  simp only [RaceRule.rvwmo, hmw, hmr, Bool.true_and]
  cases h1 : lw.md ModeClass.sc <;> cases h2 : lr.md ModeClass.sc <;> simp_all

/-- **TSO meets the prefix route's laws** under RVWMO's DRF measure, on the graphs with acyclic
program order whose modes are in the fragment (`Graph.TsoModes`), with the accesses that do not
acquire as the plain ones. -/
theorem prefixLaws (src : Sourceless) :
    PrefixLaws (fun G : Graph Md X V O =>
        Acyclic G.po ∧ (WeakModels.Tso.cat : Cat Md X V O).cons src G ∧ G.TsoModes)
      RaceRule.rvwmo src (fun l => (l.isMem && l.md ModeClass.acq) = false) where
  valOk _ _ hc := ⟨hc.2.1.1, hc.2.1.2.1⟩
  restrict G n hG hn hc :=
    ⟨Acyclic.mono (fun a b h => by
        have := RE.den_restrict G n po a b (by rw [den_po]; exact h)
        rwa [den_po] at this) hc.1,
      (Cat.prefixClosed src _).restrict G n hG hn hc.2.1, hc.2.2.restrict n⟩
  porf G hG hc := WeakModels.Tso.acyclic_porf hG hc.2.1 hc.1
  exact := ⟨fun G n a b hab => den_restrict G n _ a b hab,
    fun G n hn a b ha hb hab => (RE.Back.plus (RE.Back.union RE.Back.po (RE.Back.seq
      (RE.Back.filt _) (RE.Back.seq (RE.Back.interStat RE.Back.rf _) (RE.Back.filt _))))).restrict
      G n hn a b ha hb hab⟩
  po_sub G a b h := .single (.inl (by rw [den_po]; exact h))
  trans G _ _ _ := Relation.TransGen.trans
  sink G G' e hs hpo := Leaves.sound hs (.plusS (.union hpo.po
    (.seqLS (leaves_filt _) (.seqS (.interL .rf (.stat (k := .any) trivial)) (leaves_filt _)))))
  into G a b l _ hl hpl _ hab := by
    have key : ∀ c, (RE.union RE.po sw : RE Md X V O).den G c b → G.po c b := by
      intro c h
      rcases h with h | ⟨d, -, d', -, h3⟩
      · rw [den_po] at h; exact h
      · obtain ⟨rfl, l0, h0, hA⟩ := den_filt.mp h3
        rw [hl] at h0; cases h0; exact absurd hA (by simp [hpl])
    cases hab with
    | single h => exact ⟨a, .inl rfl, key a h⟩
    | tail h1 h2 => exact ⟨_, .inr h1, key _ h2⟩
  recv l l' v hr := ⟨fun hpl => by rw [hr.isMem, hr.md]; exact hpl, fun t t' k => by
    simp [RaceRule.rvwmo, hr.isMem, hr.md]⟩
  rf_sub G hG hc hfree w rd hrf := rf_sub hG hc.1 hc.2.1 hc.2.2 hfree hrf
  coh G hG hc := coh hG hc.1 hc.2.1
  atom G _ hc := by
    have hcoh : Acyclic ((Rvwmo.coh : RE Md X V O).den G) :=
      hc.2.1.2.2 (.acyclic Rvwmo.coh) (by simp [WeakModels.Tso.cat])
    intro a ⟨c, hf, he⟩
    obtain ⟨rfl, -⟩ := den_filt.mp hf
    exact hcoh _ (transGen_mono (fun _ _ h => .inr h) he)
  sc G hG hc hr := Rvwmo.sc_of_raceFree hG (WeakModels.Tso.cons_rvwmo hc.2.1) hc.1
    fun a b hab => by
      obtain ⟨-, -, hna, hnb⟩ := hr a b hab
      obtain ⟨-, -, -, ⟨la, lb, hla, hlb, ht⟩, -⟩ := hab
      have ka : (la.isMem && la.md ModeClass.acq) = true := by simpa using hna la hla
      have kb : (lb.isMem && lb.md ModeClass.acq) = true := by simpa using hnb lb hlb
      rw [Bool.and_eq_true] at ka kb
      have sa := (hc.2.2 a la hla ka.1).1 ka.2
      have sb := (hc.2.2 b lb hlb kb.1).1 kb.2
      simp [RaceRule.rvwmo, ka.1, kb.1, sa, sb] at ht

/-- **Graph-level DRF-SC for TSO** under RVWMO's DRF measure (H1, `GraphDrfSc`), for the graphs with
acyclic program order: RVWMO's (`Rvwmo.graphDrfSc`), since every graph TSO accepts RVWMO accepts. -/
theorem graphDrfSc (src : Sourceless) :
    GraphDrfSc (fun G : Graph Md X V O =>
      Acyclic G.po ∧ (WeakModels.Tso.cat : Cat Md X V O).cons src G ∧ G.TsoModes)
      RaceRule.rvwmo src :=
  fun _ hG hc hfree => Rvwmo.sc_of_raceFree hG (WeakModels.Tso.cons_rvwmo hc.2.1) hc.1 hfree

/-- **DRF-SC for TSO** (docs: bindings, "How DRF-SC is proved"): a program whose plain last reads
are receptive and whose SC graphs are race-free under RVWMO's DRF measure has, among the graphs
TSO accepts with acyclic program order and modes in the fragment, only race-free SC graphs. The
lift (`GraphProg.drf_sc_of_witness`) of graph-level DRF-SC (`graphDrfSc`) and of the race witness
the prefix route gives (`prefixLaws`, `PrefixLaws.prefixWitness`). -/
theorem drf_sc {src : Sourceless} (P : GraphProg Md X V O)
    (hrcv : ∀ l, l.isR = true → (l.isMem && l.md ModeClass.acq) = false → P.rcv l)
    (hdrf : P.ScRaceFreeR RaceRule.rvwmo src) {G : Graph Md X V O} (hP : P.runs G.lab)
    (hG : G.Wf) (hpo : Acyclic G.po) (hc : (WeakModels.Tso.cat : Cat Md X V O).cons src G)
    (hm : G.TsoModes) :
    G.RaceFreeR RaceRule.rvwmo ∧ (SC.cat : Cat Md X V O).cons src G :=
  GraphProg.drf_sc_of_witness (graphDrfSc src)
    (GraphProg.raceWitness_of_prefix (prefixLaws src).prefixWitness P hrcv) hdrf hP hG ⟨hpo, hc, hm⟩

end FVM.Memory.Binding.Tso
