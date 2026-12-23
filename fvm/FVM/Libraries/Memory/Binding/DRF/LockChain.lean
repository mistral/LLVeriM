import FVM.Libraries.Memory.Binding.DRF.LockRule

/-!
# Locks built from updates, and locations written once, are ordered in every execution

**Locations written once** (`Graph.OrdOnce`, last section): a location written atomically once
after its initial value, by a releasing write, every atomic read of it that is not a gate read
reading from that write with acquire, or coming before it in program order. Its atomic accesses
are ordered in every well-formed graph (`Graph.OrdOnce.ordFreeAtomic`), consistent or not; its
plain accesses are judged as races. A block reused after its release is such a location in
`FVM.Tests.Memory.Binding.DRF.LockReuse`. Release/acquire store buffering through two flags
reads their initial values, so it is not written once (`sbRA_not_once`).

**At an ordered location whose accesses (gate reads aside) are atomic updates, after initialising
writes that happen before them, and whose updates read from a write before them in program order
or synchronise with it** (`Graph.OrdUpd`), every RC11-consistent graph is ordered
(`Graph.OrdUpd.ordFree_rc11`), and so is every graph RC11 accepts under the race rule
(`Graph.OrdUpd.ordFree_rule`). The order is then not a condition on the execution but a
consequence of the program's shape, as for a mutex: its word is written by a plain initialisation
and then only by updates, each successful take (an acquiring compare-and-exchange) reads the
release that freed the lock, and each unlock (a releasing exchange) reads its own take.

**The proof** (`Graph.OrdUpd.co_hb`): the writes to the location form a coherence chain, each
link of which is happens-before.
* An initialising write is coherence-first: a write coherence-before it would follow it in
  happens-before, against coherence (`irrefl (hb ; eco?)`).
* An update reads from the write just before it in coherence (update atomicity), and that
  reads-from edge is program order or synchronisation (the condition `rf`), so happens-before.
* So by induction on the number of writes coherence-before a write, a write coherence-before
  another happens before it; and two accesses to the location, both writes, are ordered by
  coherence.
Gate reads are neither on the chain nor ordered by it: they are exempt from the order.

**What the argument needs of coherence** is collected in `Graph.UpdCoh`: RC11's coherence and
update atomicity at the location's updates. An RC11-consistent graph has it; a graph under the
race rule has it from its revaluation, since no update of the location races (the only non-atomic
accesses are initialising writes, which happen before the others, and the graph has no apart race,
`Graph.ApartFree`), so their sources are the revaluation's.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open Graph RE

variable {Md X V O : Type} [ModeClass Md]

namespace Graph

/-- **The ordered locations are locks built from updates**: an access to an ordered location that
is not a gate read is an atomic update, or an initialising write, which happens before every other
such access to its location; and such an update reads from a write before it in program order, or
from an atomic releasing write as an acquiring read (`OrdRf`), so that its source happens before
it. -/
structure OrdUpd (rs : RE Md X V O) (ord : X → Bool) (gate : Eid → Prop) (G : Graph Md X V O) :
    Prop where
  /-- an atomic update, or an initialising write -/
  upd : ∀ e, G.OrdAcc ord e → ¬ gate e → (G.has Lab.isU e ∧ G.IsAtomic e) ∨
    (G.isW e ∧ ∀ e', e' ≠ e → G.sameLoc e e' → ¬ gate e' → (RC11.hb rs).den G e e')
  /-- `OrdRf`: an update reads from a write before it, or synchronises with its source -/
  rf : ∀ u w, G.OrdAcc ord u → ¬ gate u → G.has Lab.isU u → G.rf u = some w →
    G.po w u ∨ (G.has (fun l => l.isW && l.md ModeClass.atomic && l.md ModeClass.rel) w ∧
      G.has Lab.AcqR u)

/-- **What the chain argument needs of coherence**: happens-before against coherence is
irreflexive, no read reads from itself, and an update of an ordered location that is not a gate
read reads from the write just before it in coherence (update atomicity). -/
structure UpdCoh (rs : RE Md X V O) (ord : X → Bool) (gate : Eid → Prop) (G : Graph Md X V O) :
    Prop where
  /-- `irrefl (hb ; co)` -/
  hb_co : ∀ a b, (RC11.hb rs).den G a b → ¬ G.co b a
  /-- no read reads from itself -/
  rf_self : ∀ u, G.rf u ≠ some u
  /-- an update does not read from a write after it in coherence -/
  co_rf : ∀ u w, G.OrdAcc ord u → ¬ gate u → G.has Lab.isU u → G.co u w → G.rf u ≠ some w
  /-- no write comes between an update's source and the update -/
  fr_co : ∀ u w, G.OrdAcc ord u → ¬ gate u → G.has Lab.isU u → G.fr u w → ¬ G.co w u
  /-- a sourceless update comes before every write to its location -/
  frNone_co : ∀ u w, G.OrdAcc ord u → ¬ gate u → G.has Lab.isU u → G.frNone u w → ¬ G.co w u

/-- **No two atomic accesses to an ordered location, gate reads aside, have apart modes**: a
condition on the labels of the lock words only, which `NoApartAtomics` implies
(`NoApartAtomics.ordNap`). It is what the chain argument needs in the general fragment: an update
and its source then synchronise, and two updates of a lock word do not race apart. -/
def OrdNap (ord : X → Bool) (gate : Eid → Prop) (G : Graph Md X V O) : Prop :=
  ∀ a b, G.OrdAcc ord a → ¬ gate a → ¬ gate b → G.sameLoc a b → G.IsAtomic a → G.IsAtomic b →
    ¬ G.Apart a b

/-- With no two atomic accesses to one location apart, none at an ordered location. -/
theorem NoApartAtomics.ordNap {G : Graph Md X V O} {ord : X → Bool} {gate : Eid → Prop}
    (h : G.NoApartAtomics) : G.OrdNap ord gate := by
  rintro a b - - - hl ⟨la, hla, hA⟩ ⟨lb, hlb, hB⟩ ⟨la', lb', ha', hb', hap⟩
  rw [hla] at ha'; cases ha'; rw [hlb] at hb'; cases hb'
  rw [h.of_sameLoc hla hlb hl hA hB] at hap; exact Bool.false_ne_true hap

end Graph

omit [ModeClass Md] in
theorem Graph.has_isU_isR {G : Graph Md X V O} {e : Eid} (h : G.has Lab.isU e) :
    G.isR e ∧ G.isW e :=
  let ⟨l, hl, hU⟩ := h
  ⟨⟨l, hl, by cases l <;> simp_all [Lab.isU, Lab.isR]⟩,
    ⟨l, hl, by cases l <;> simp_all [Lab.isU, Lab.isW]⟩⟩

namespace Graph.OrdUpd
variable {G : Graph Md X V O} {rs : RE Md X V O} {ord : X → Bool} {gate : Eid → Prop}
  (h : G.OrdUpd rs ord gate)
include h

/-- An access to an ordered location that is not a gate read writes. -/
theorem isW {e : Eid} (ho : G.OrdAcc ord e) (hg : ¬ gate e) : G.isW e :=
  (h.upd e ho hg).elim (fun h => (has_isU_isR h.1).2) And.left

/-- **An update of an ordered location happens after its source**, in a well-formed graph of the
general fragment whose lock words have no two atomic accesses apart (`OrdNap`): the source and the
update, both atomic, synchronise. -/
theorem rf_hbA (hrs : RsOk rs) (hG : G.Wf) (hsync : G.LockModes ord gate)
    (hon : G.OrdNap ord gate) {u w : Eid} (hu : G.OrdAcc ord u) (hg : ¬ gate u)
    (hU : G.has Lab.isU u) (hrf : G.rf u = some w) : (RC11.hb rs).den G w u := by
  rcases h.rf u w hu hg hU hrf with hpo | ⟨⟨lw, hlw, hw⟩, ⟨lu, hlu, hu'⟩⟩
  · exact RC11.po_sub_hb rs _ _ hpo
  · simp only [Lab.AcqR, Bool.and_eq_true] at hw hu'
    obtain ⟨-, hW, hlu'⟩ := hG.rf_dom u w hrf
    have hap : lw.apart lu = false := by
      cases hap : lw.apart lu
      · rfl
      · exact absurd ⟨lw, lu, hlw, hlu, hap⟩ (hon w u (hu.of_sameLoc hlu') (hsync.keep_of_isW hW)
          hg (sameLoc_symm hlu') ⟨lw, hlw, hw.1.2⟩ ⟨lu, hlu, hu'.1.2⟩)
    exact .single (.inr (RC11.sw_of_rf (hrs.refl G w lw hlw (by simp [hw.1.1, hw.1.2])) hlw
      hw.2 hlu (by simp [hu'.1.1, hu'.1.2]) hu'.2 hrf hap))

/-- **Coherence between two writes to an ordered location is happens-before**, by induction on the
number of writes coherence-before the later one: an initialising write has none it does not
happen before; an update happens after its source, the write just before it. In the general
fragment, with no two atomic accesses of a lock word apart (`OrdNap`). -/
theorem co_hbA (hrs : RsOk rs) (hG : G.Wf) (hsync : G.LockModes ord gate)
    (hon : G.OrdNap ord gate) (hcoh : G.UpdCoh rs ord gate) :
    ∀ (k : Nat) (b : Eid),
      (G.events.countP fun w => @decide (G.co w b) (Classical.propDecidable _)) < k →
      G.OrdAcc ord b → ¬ gate b → ∀ a, ¬ gate a → G.co a b → (RC11.hb rs).den G a b := by
  intro k
  induction k with
  | zero => intro b hk; exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    intro b hk hob hgb a hga hco
    have hab : a ≠ b := fun e => hG.co_irrefl a (e ▸ hco)
    have hla : G.sameLoc a b := (hG.co_dom a b hco).2.2
    have hWa := (hG.co_dom a b hco).1
    rcases h.upd b hob hgb with ⟨hU, -⟩ | ⟨-, hinit⟩
    · -- `b` is an update: it reads from the write just before it
      obtain ⟨hRb, hWb⟩ := has_isU_isR hU
      cases hrf : G.rf b with
      | none =>
        exact absurd hco (hcoh.frNone_co b a hob hgb hU ⟨Ne.symm hab, hrf, hRb, hWa,
          sameLoc_symm hla⟩)
      | some s =>
        obtain ⟨-, hWs, hls⟩ := hG.rf_dom b s hrf
        have hsb : s ≠ b := by rintro rfl; exact hcoh.rf_self s hrf
        have hcos : G.co s b := by
          rcases hG.co_total s b hWs hWb (sameLoc_symm hls) hsb with h' | h'
          · exact h'
          · exact absurd hrf (hcoh.co_rf b s hob hgb hU h')
        have hos : G.OrdAcc ord s := hob.of_sameLoc hls
        have hgs : ¬ gate s := hsync.keep_of_isW hWs
        have hsb' := h.rf_hbA hrs hG hsync hon hob hgb hU hrf
        by_cases has : a = s
        · exact has ▸ hsb'
        · rcases hG.co_total a s hWa hWs (sameLoc_trans hla hls) has with h' | h'
          · have hlt : (G.events.countP fun w => @decide (G.co w s) (Classical.propDecidable _)) <
                (G.events.countP fun w => @decide (G.co w b) (Classical.propDecidable _)) :=
              countP_lt (fun w _ hw => by
                  simp only [decide_eq_true_eq] at hw ⊢; exact hG.co_trans _ _ _ hw hcos)
                ((mem_events s).mpr (mem_of_has hWs)) (by simp [hcos])
                (by simp [hG.co_irrefl s])
            exact (ih s (by omega) hos hgs a hga h').trans hsb'
          · exact absurd hco (hcoh.fr_co b a hob hgb hU ⟨Ne.symm hab, s, hrf, h'⟩)
    · -- `b` initialises: it happens before `a`, against coherence
      exact absurd hco (hcoh.hb_co b a (hinit a hab (sameLoc_symm hla) hga))

/-- **Coherence between two writes to an ordered location is happens-before** (`co_hbA`, with no
two atomic accesses to one location apart). -/
theorem co_hb (hrs : RsOk rs) (hG : G.Wf) (hsync : G.LockSync ord gate)
    (hcoh : G.UpdCoh rs ord gate) :
    ∀ (k : Nat) (b : Eid),
      (G.events.countP fun w => @decide (G.co w b) (Classical.propDecidable _)) < k →
      G.OrdAcc ord b → ¬ gate b → ∀ a, ¬ gate a → G.co a b → (RC11.hb rs).den G a b :=
  h.co_hbA hrs hG hsync.toLockModes hsync.nap.ordNap hcoh

/-- **Locks built from updates are ordered** in the general fragment, given RC11's coherence at
their updates and no two atomic accesses of a lock word apart. -/
theorem ordFreeA (hrs : RsOk rs) (hG : G.Wf) (hsync : G.LockModes ord gate)
    (hon : G.OrdNap ord gate) (hcoh : G.UpdCoh rs ord gate) : G.OrdFree rs ord gate := by
  intro a b hne hl _ ho ga gb
  have hob := ho.of_sameLoc hl
  have key := h.co_hbA hrs hG hsync hon hcoh
  rcases hG.co_total a b (h.isW ho ga) (h.isW hob gb) hl hne with h' | h'
  · exact .inl (key _ b (Nat.lt_succ_self _) hob gb a ga h')
  · exact .inr (key _ a (Nat.lt_succ_self _) ho ga b gb h')

/-- **Locks built from updates are ordered**, given RC11's coherence at their updates. -/
theorem ordFree (hrs : RsOk rs) (hG : G.Wf) (hsync : G.LockSync ord gate)
    (hcoh : G.UpdCoh rs ord gate) : G.OrdFree rs ord gate :=
  h.ordFreeA hrs hG hsync.toLockModes hsync.nap.ordNap hcoh

end Graph.OrdUpd

section Cons
variable [DecidableEq X] {G : Graph Md X V O} {rs : RE Md X V O} {src : Sourceless}
  {ord : X → Bool} {gate : Eid → Prop}

/-- **An RC11-consistent graph has the coherence the chain argument needs.** -/
theorem Graph.UpdCoh.of_rc11 (hc : (RC11.cat rs).cons src G) : G.UpdCoh rs ord gate := by
  have hirr := RC11.irrefl_hb_eco hc
  have hUeco : Irrefl ((seq (filt Lab.isU) eco : RE Md X V O).den G) :=
    hc.2.2 (.irrefl _) (by simp [RC11.cat, RC11.cohAxs])
  have hporf : Acyclic ((RE.union RE.po RE.rf : RE Md X V O).den G) :=
    hc.2.2 (.acyclic _) (by simp [RC11.cat])
  refine ⟨fun a b hab hba => hirr a ⟨b, hab, .inr (.single (.inr (.inl hba)))⟩,
    fun u hu => hporf u (.single (.inr hu)), fun u w _ _ hU hco hrf => ?_,
    fun u w _ _ hU hfr hco => ?_, fun u w _ _ hU hfr hco => ?_⟩
  · exact hUeco u ⟨u, den_filt.mpr ⟨rfl, hU⟩, Relation.TransGen.tail (.single (.inr (.inl hco)))
      (.inl hrf)⟩
  · exact hUeco u ⟨u, den_filt.mpr ⟨rfl, hU⟩, Relation.TransGen.tail
      (.single (.inr (.inr (.inl hfr)))) (.inr (.inl hco))⟩
  · exact hUeco u ⟨u, den_filt.mpr ⟨rfl, hU⟩, Relation.TransGen.tail
      (.single (.inr (.inr (.inr hfr)))) (.inr (.inl hco))⟩

/-- **Locks built from updates are ordered in every RC11-consistent graph of the general fragment**
whose lock words have no two atomic accesses apart. -/
theorem Graph.OrdUpd.ordFree_rc11A (h : G.OrdUpd rs ord gate) (hrs : RsOk rs) (hG : G.Wf)
    (hc : (RC11.cat rs).cons src G) (hsync : G.LockModes ord gate) (hon : G.OrdNap ord gate) :
    G.OrdFree rs ord gate :=
  h.ordFreeA hrs hG hsync hon (.of_rc11 hc)

/-- **Locks built from updates are ordered in every RC11-consistent graph.** -/
theorem Graph.OrdUpd.ordFree_rc11 (h : G.OrdUpd rs ord gate) (hrs : RsOk rs) (hG : G.Wf)
    (hc : (RC11.cat rs).cons src G) (hsync : G.LockSync ord gate) : G.OrdFree rs ord gate :=
  h.ordFree hrs hG hsync (.of_rc11 hc)

variable {ok : Lab Md X V O → Prop}

omit [DecidableEq X] in
/-- **No update of a lock built from updates races**: the accesses to its location that are not
gate reads are atomic, but for initialising writes, which happen before the others; a racing
read races among itself and writes it may see, none of them a gate read; and the graph has no
apart race (`hap`). -/
theorem Graph.OrdUpd.not_racyRead (h : G.OrdUpd rs ord gate) (hsync : G.LockSync ord gate)
    (hap : G.ApartFree ((RC11.hb rs).den G)) {u : Eid} (hu : G.OrdAcc ord u) (hg : ¬ gate u) :
    ¬ G.RacyRead ((RC11.hb rs).den G) u := by
  have hkind : ∀ e, (e = u ∨ G.MaySee ((RC11.hb rs).den G) u e) → G.OrdAcc ord e ∧ ¬ gate e := by
    rintro e (rfl | ⟨hW, hl, -⟩)
    · exact ⟨hu, hg⟩
    · exact ⟨hu.of_sameLoc hl, hsync.keep_of_isW hW⟩
  rintro ⟨-, a, b, ha, hb, ⟨hne, hl, -, hat, hab, hba⟩ | hapr⟩
  case inr => exact hap a b hapr
  obtain ⟨hoa, hga⟩ := hkind a ha
  obtain ⟨hob, hgb⟩ := hkind b hb
  rcases h.upd a hoa hga with ⟨-, hAa⟩ | ⟨-, hinit⟩
  · rcases h.upd b hob hgb with ⟨-, hAb⟩ | ⟨-, hinit⟩
    · exact hat ⟨hAa, hAb⟩
    · exact hba (hinit a hne (sameLoc_symm hl) hga)
  · exact hab (hinit b (Ne.symm hne) hl hgb)

omit [DecidableEq X] in
/-- **No update of a lock built from updates races, in the general fragment**: as
`not_racyRead`, an apart race among the lock word's accesses being ruled out by `OrdNap` (two
atomic accesses) or by the initialising write happening before the others. -/
theorem Graph.OrdUpd.not_racyReadA (h : G.OrdUpd rs ord gate) (hsync : G.LockModes ord gate)
    (hon : G.OrdNap ord gate) {u : Eid} (hu : G.OrdAcc ord u) (hg : ¬ gate u) :
    ¬ G.RacyRead ((RC11.hb rs).den G) u := by
  have hkind : ∀ e, (e = u ∨ G.MaySee ((RC11.hb rs).den G) u e) → G.OrdAcc ord e ∧ ¬ gate e := by
    rintro e (rfl | ⟨hW, hl, -⟩)
    · exact ⟨hu, hg⟩
    · exact ⟨hu.of_sameLoc hl, hsync.keep_of_isW hW⟩
  rintro ⟨-, a, b, ha, hb, hr⟩
  obtain ⟨hoa, hga⟩ := hkind a ha
  obtain ⟨hob, hgb⟩ := hkind b hb
  have hr' : G.RaceA ((RC11.hb rs).den G) a b := hr
  obtain ⟨hab, hba⟩ := hr'.not_hb
  rcases h.upd a hoa hga with ⟨-, hAa⟩ | ⟨-, hinit⟩
  · rcases h.upd b hob hgb with ⟨-, hAb⟩ | ⟨-, hinit⟩
    · rcases hr with ⟨-, -, -, hat, -, -⟩ | ⟨-, hl, -, hap, -, -⟩
      · exact hat ⟨hAa, hAb⟩
      · exact hon a b hoa hga hgb hl hAa hAb hap
    · exact hba (hinit a hr'.ne (sameLoc_symm hr'.sameLoc) hga)
  · exact hab (hinit b (Ne.symm hr'.ne) hr'.sameLoc hgb)

/-- **A graph RC11 accepts under the race rule has the coherence the chain argument needs**, from
its revaluation: no update of a lock built from updates races (with no apart race, `hap`), so it
keeps its source there. -/
theorem Graph.UpdCoh.of_rule (h : G.OrdUpd rs ord gate) (hrs : RsRule rs)
    (hsync : G.LockSync ord gate) (hap : G.ApartFree ((RC11.hb rs).den G))
    (hc : G.RaceValOk ((RC11.cat rs).cons src) ((RC11.hb rs).den G) ok) :
    G.UpdCoh rs ord gate := by
  obtain ⟨hnone, G', -, hrev, hc'⟩ := hc
  have hsame := SameButRval.of_revalAt hrev
  have hco : G'.co = G.co := hrev.1
  have hrf : ∀ r w, G.rf r = some w → G'.rf r = some w := fun r w hw => by
    by_cases hr : G.RacyRead ((RC11.hb rs).den G) r
    · rw [(hnone r hr).1] at hw; cases hw
    · rw [hrev.2.1 r hr]; exact hw
  have hrf' : ∀ u, G.OrdAcc ord u → ¬ gate u → G'.rf u = G.rf u := fun u hu hg =>
    hrev.2.1 u (h.not_racyRead hsync hap hu hg)
  have hhb : ∀ a b, (RC11.hb rs).den G a b → (RC11.hb rs).den G' a b :=
    RE.den_mono hsame hrf _ (RE.rfOnly_hb hrs.rfOnly)
  have hU' : ∀ {u}, G.has Lab.isU u → G'.has Lab.isU u := fun hU =>
    (hsame.has_iff Lab.rvalBlind_isU _).mpr hU
  have hfr : ∀ {u w}, G.fr u w → G'.fr u w := fun ⟨hne, w0, h1, h2⟩ =>
    ⟨hne, w0, hrf _ _ h1, hco ▸ h2⟩
  have hcoh : G'.UpdCoh rs ord gate := .of_rc11 hc'
  refine ⟨fun a b hab hba => hcoh.hb_co a b (hhb a b hab) (hco ▸ hba),
    fun u hu => hcoh.rf_self u (hrf _ _ hu), fun u w hu hg hU hcw hrw => ?_,
    fun u w hu hg hU hfr' hcw => ?_, fun u w hu hg hU hfr' hcw => ?_⟩
  · have hu' : G'.OrdAcc ord u := by
      obtain ⟨x, hx, ho⟩ := hu; exact ⟨x, (hsame.loc_eq u).trans hx, ho⟩
    exact hcoh.co_rf u w hu' hg (hU' hU) (hco ▸ hcw) (hrf _ _ hrw)
  · have hu' : G'.OrdAcc ord u := by
      obtain ⟨x, hx, ho⟩ := hu; exact ⟨x, (hsame.loc_eq u).trans hx, ho⟩
    exact hcoh.fr_co u w hu' hg (hU' hU) (hfr hfr') (hco ▸ hcw)
  · have hu' : G'.OrdAcc ord u := by
      obtain ⟨x, hx, ho⟩ := hu; exact ⟨x, (hsame.loc_eq u).trans hx, ho⟩
    obtain ⟨hne, hn, hR, hW, hl⟩ := hfr'
    exact hcoh.frNone_co u w hu' hg (hU' hU)
      ⟨hne, (hrf' u hu hg).trans hn, (hsame.isR_iff u).mpr hR, (hsame.isW_iff w).mpr hW,
        (hsame.sameLoc_iff u w).mpr hl⟩ (hco ▸ hcw)

/-- **The same in the general fragment**: no update of a lock built from updates races, its lock
word having no two atomic accesses apart (`OrdNap`, in place of `hap`). -/
theorem Graph.UpdCoh.of_ruleA (h : G.OrdUpd rs ord gate) (hrs : RsRule rs)
    (hsync : G.LockModes ord gate) (hon : G.OrdNap ord gate)
    (hc : G.RaceValOk ((RC11.cat rs).cons src) ((RC11.hb rs).den G) ok) :
    G.UpdCoh rs ord gate := by
  obtain ⟨hnone, G', -, hrev, hc'⟩ := hc
  have hsame := SameButRval.of_revalAt hrev
  have hco : G'.co = G.co := hrev.1
  have hrf : ∀ r w, G.rf r = some w → G'.rf r = some w := fun r w hw => by
    by_cases hr : G.RacyRead ((RC11.hb rs).den G) r
    · rw [(hnone r hr).1] at hw; cases hw
    · rw [hrev.2.1 r hr]; exact hw
  have hrf' : ∀ u, G.OrdAcc ord u → ¬ gate u → G'.rf u = G.rf u := fun u hu hg =>
    hrev.2.1 u (h.not_racyReadA hsync hon hu hg)
  have hhb : ∀ a b, (RC11.hb rs).den G a b → (RC11.hb rs).den G' a b :=
    RE.den_mono hsame hrf _ (RE.rfOnly_hb hrs.rfOnly)
  have hU' : ∀ {u}, G.has Lab.isU u → G'.has Lab.isU u := fun hU =>
    (hsame.has_iff Lab.rvalBlind_isU _).mpr hU
  have hfr : ∀ {u w}, G.fr u w → G'.fr u w := fun ⟨hne, w0, h1, h2⟩ =>
    ⟨hne, w0, hrf _ _ h1, hco ▸ h2⟩
  have hcoh : G'.UpdCoh rs ord gate := .of_rc11 hc'
  refine ⟨fun a b hab hba => hcoh.hb_co a b (hhb a b hab) (hco ▸ hba),
    fun u hu => hcoh.rf_self u (hrf _ _ hu), fun u w hu hg hU hcw hrw => ?_,
    fun u w hu hg hU hfr' hcw => ?_, fun u w hu hg hU hfr' hcw => ?_⟩
  · have hu' : G'.OrdAcc ord u := by
      obtain ⟨x, hx, ho⟩ := hu; exact ⟨x, (hsame.loc_eq u).trans hx, ho⟩
    exact hcoh.co_rf u w hu' hg (hU' hU) (hco ▸ hcw) (hrf _ _ hrw)
  · have hu' : G'.OrdAcc ord u := by
      obtain ⟨x, hx, ho⟩ := hu; exact ⟨x, (hsame.loc_eq u).trans hx, ho⟩
    exact hcoh.fr_co u w hu' hg (hU' hU) (hfr hfr') (hco ▸ hcw)
  · have hu' : G'.OrdAcc ord u := by
      obtain ⟨x, hx, ho⟩ := hu; exact ⟨x, (hsame.loc_eq u).trans hx, ho⟩
    obtain ⟨hne, hn, hR, hW, hl⟩ := hfr'
    exact hcoh.frNone_co u w hu' hg (hU' hU)
      ⟨hne, (hrf' u hu hg).trans hn, (hsame.isR_iff u).mpr hR, (hsame.isW_iff w).mpr hW,
        (hsame.sameLoc_iff u w).mpr hl⟩ (hco ▸ hcw)

/-- **Locks built from updates are ordered in every graph RC11 accepts under the race rule**,
under its own happens-before (the one that judges races), when it has no apart race. -/
theorem Graph.OrdUpd.ordFree_rule (h : G.OrdUpd rs ord gate) (hrs : RsOk rs) (hst : RsRule rs)
    (hG : G.Wf) (hsync : G.LockSync ord gate) (hap : G.ApartFree ((RC11.hb rs).den G))
    (hc : G.RaceValOk ((RC11.cat rs).cons src) ((RC11.hb rs).den G) ok) :
    G.OrdFree rs ord gate :=
  h.ordFree hrs hG hsync (.of_rule h hst hsync hap hc)

/-- **Locks built from updates are ordered in every graph RC11 accepts under the race rule, in the
general fragment**, when no two atomic accesses of a lock word are apart (`OrdNap`, a condition on
labels, in place of the execution's apart-freedom). -/
theorem Graph.OrdUpd.ordFree_ruleA (h : G.OrdUpd rs ord gate) (hrs : RsOk rs) (hst : RsRule rs)
    (hG : G.Wf) (hsync : G.LockModes ord gate) (hon : G.OrdNap ord gate)
    (hc : G.RaceValOk ((RC11.cat rs).cons src) ((RC11.hb rs).den G) ok) :
    G.OrdFree rs ord gate :=
  h.ordFreeA hrs hG hsync hon (.of_ruleA h hst hsync hon hc)

end Cons

/-! ## Locations written once after their initial value -/

namespace Graph

/-- **The ordered locations are written once after their initial value**, as a flag published by
one releasing write: two atomic writes to one ordered location are one, and an atomic access to an
ordered location that writes nothing and is not a gate read reads from an atomic write, before it
in program order or, as an acquiring read, from a releasing write; or it comes before the
location's atomic writes in program order (the writer reading the initial value first). Plain
accesses are free: an initialising write, or a plain read of the flag, is judged as a race like any
plain access. -/
structure OrdOnce (ord : X → Bool) (gate : Eid → Prop) (G : Graph Md X V O) : Prop where
  /-- two atomic writes to one ordered location are one -/
  once : ∀ a b, G.OrdAcc ord a → G.sameLoc a b → G.IsAtomic a → G.IsAtomic b → G.isW a →
    G.isW b → a = b
  /-- an atomic read of an ordered location, not a gate read and not a write, reads from an atomic
  write before it in program order, or synchronises with a releasing one; or it comes before the
  location's atomic writes in program order -/
  rf : ∀ r, G.OrdAcc ord r → ¬ gate r → G.IsAtomic r → ¬ G.isW r →
    (∃ w, G.rf r = some w ∧ G.IsAtomic w ∧ (G.po w r ∨
      (G.has (fun l => l.isW && l.md ModeClass.atomic && l.md ModeClass.rel) w ∧
        G.has Lab.AcqR r))) ∨
    ∀ w, G.sameLoc r w → G.IsAtomic w → G.isW w → G.po r w

namespace OrdOnce
variable {G : Graph Md X V O} {rs : RE Md X V O} {ord : X → Bool} {gate : Eid → Prop}
  (h : G.OrdOnce ord gate)
include h

/-- **The write to a location written once is ordered with its atomic reads**, in a well-formed
graph of the general fragment whose ordered locations have no two atomic accesses apart
(`OrdNap`): a read takes its value from the one atomic write, in program order or through
synchronisation, or comes before it in program order. -/
theorem ordered_of_read (hrs : RsOk rs) (hG : G.Wf) (hsync : G.LockModes ord gate)
    (hon : G.OrdNap ord gate) {w r : Eid} (hl : G.sameLoc w r) (hW : G.isW w) (hR : ¬ G.isW r)
    (ho : G.OrdAcc ord r) (kr : ¬ gate r) (hAw : G.IsAtomic w) (hAr : G.IsAtomic r) :
    (RC11.hb rs).den G w r ∨ (RC11.hb rs).den G r w := by
  rcases h.rf r ho kr hAr hR with ⟨w', hrf, hAw', hsrc⟩ | hbefore
  · refine .inl ?_
    obtain ⟨-, hW', hlr⟩ := hG.rf_dom r w' hrf
    have hw' : w' = w :=
      h.once w' w (ho.of_sameLoc hlr) (sameLoc_trans (sameLoc_symm hlr) (sameLoc_symm hl)) hAw' hAw
        hW' hW
    subst hw'
    rcases hsrc with hpo | ⟨⟨lw, hlw, hw⟩, ⟨lr, hlr', hr⟩⟩
    · exact RC11.po_sub_hb rs _ _ hpo
    · simp only [Lab.AcqR, Bool.and_eq_true] at hw hr
      have hap : lw.apart lr = false := by
        cases hap : lw.apart lr
        · rfl
        · exact absurd ⟨lw, lr, hlw, hlr', hap⟩ (hon w' r (ho.of_sameLoc hlr)
            (hsync.keep_of_isW hW') kr (sameLoc_symm hlr) ⟨lw, hlw, hw.1.2⟩ ⟨lr, hlr', hr.1.2⟩)
      exact .single (.inr (RC11.sw_of_rf (hrs.refl G w' lw hlw (by simp [hw.1.1, hw.1.2])) hlw
        hw.2 hlr' (by simp [hr.1.1, hr.1.2]) hr.2 hrf hap))
  · exact .inr (RC11.po_sub_hb rs _ _ (hbefore w (sameLoc_symm hl) hAw hW))

/-- **Locations written once are ordered** at their atomic accesses, in every well-formed graph of
the general fragment whose ordered locations have no two atomic accesses apart: two atomic writes
are one, and the write is ordered with each atomic read (`ordered_of_read`). No consistency is
asked: the order comes from the reads' sources and program order. -/
theorem ordFreeAtomic (hrs : RsOk rs) (hG : G.Wf) (hsync : G.LockModes ord gate)
    (hon : G.OrdNap ord gate) : G.OrdFreeAtomic rs ord gate := by
  intro a b hne hl hw ho ka kb hAa hAb
  have hob := ho.of_sameLoc hl
  rcases hw with hWa | hWb
  · by_cases hWb : G.isW b
    · exact absurd (h.once a b ho hl hAa hAb hWa hWb) hne
    · exact h.ordered_of_read hrs hG hsync hon hl hWa hWb hob kb hAa hAb
  · by_cases hWa : G.isW a
    · exact absurd (h.once a b ho hl hAa hAb hWa hWb) hne
    · exact (h.ordered_of_read hrs hG hsync hon (sameLoc_symm hl) hWb hWa ho ka hAb hAa).symm

end OrdOnce

end Graph

end FVM.Concurrency
