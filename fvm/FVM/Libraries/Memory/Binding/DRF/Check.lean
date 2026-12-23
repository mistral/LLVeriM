import FVM.Libraries.Concurrency.Model.Check
import FVM.Libraries.Memory.Binding.DRF.GraphJ

/-!
# Races and the DRF fragment, decided on finite graphs

Whether a finite graph has a race, and whether it is in the fragment of the DRF-SC theorem,
decided by evaluation over the rows of bits of the model checker (`FVM.Concurrency.Check`; docs:
graphs and models, "FVM.Libraries.Concurrency.Model.Check"). On a graph from lists (`Check.mkG`),
`decide` runs a check and a theorem of this module reads its verdict as the proposition, so a
language's tests prove the hypotheses of the DRF theorems on a litmus graph by evaluation.

* `racyB Gs G coB evs rs` decides whether the graph has a data race under RC11's happens-before
  with the release sequence `rs`: the rows of `RC11.hb rs` (`Check.ev`), then every pair of listed
  events. It is exact when the closures check (`racyB_iff`); on a graph from lists,
  `raceFree_of_check` and `racy_of_check` read the verdict off `racyChk`.
* `racyAB Gs G coB evs rs` decides whether the graph has a race of either kind (a data race or an
  apart race, `Graph.RaceA`) (`racyAB_iff`, `raceFreeA_of_check`, `racyA_of_check`).
* `scSyncB G evs` decides the fragment: every synchronising event is SC (`scB`) and no two atomic
  accesses to one location are apart (`napB`) (`scSyncB_iff`, `scSync_of_check`,
  `not_scSync_of_check`); `scB` alone decides the general fragment (`scModes_of_check`).
* `convexB grp pos G` decides that the accesses are convex in same-thread order. On a graph whose
  events all access a location (`locsB`), program order is same-thread order (`po_idx_of_loc`), so
  `accConvex_of_check` reads it as convexity in program order (`Graph.AccConvex`), the hypothesis
  of DRF-SC through updates read in two parts.
-/

namespace FVM.Memory.Binding.DRF

open FVM.Concurrency Graph FVM.Memory.WeakModels
open FVM.Concurrency.Check

variable {Md X V O : Type}

/-! ## Races -/

section Race
variable [ModeClass Md] (Gs G : Graph Md X V O) (coB : Eid → Eid → Bool) (evs : List Eid)

/-- the event is atomic, decided -/
def atomicB (e : Eid) : Bool := (G.lab e).any (Lab.md ModeClass.atomic)

/-- a race between the `i`-th and the `j`-th events, happens-before read off the rows `H` -/
def raceB [DecidableEq X] (H : List Nat) (i j : Nat) : Bool :=
  decide (evAt evs i ≠ evAt evs j) && sameLocB G (evAt evs i) (evAt evs j) &&
    (isWB G (evAt evs i) || isWB G (evAt evs j)) &&
    !(atomicB G (evAt evs i) && atomicB G (evAt evs j)) && !bget H i j && !bget H j i

/-- **A data race under RC11's happens-before with `rs`, decided.** -/
def racyB [DecidableEq X] (rs : RE Md X V O) : Bool :=
  anyBelow evs.length fun i => anyBelow evs.length fun j =>
    raceB G evs (ev Gs G coB evs (RC11.hb rs)) i j

/-- the two events' modes are apart, decided -/
def apartB (a b : Eid) : Bool :=
  match G.lab a, G.lab b with
  | some la, some lb => la.apart lb
  | _, _ => false

/-- a race of either kind (a data race or an apart race) between the `i`-th and the `j`-th events,
happens-before read off the rows `H` -/
def raceAB [DecidableEq X] (H : List Nat) (i j : Nat) : Bool :=
  decide (evAt evs i ≠ evAt evs j) && sameLocB G (evAt evs i) (evAt evs j) &&
    (isWB G (evAt evs i) || isWB G (evAt evs j)) &&
    (!(atomicB G (evAt evs i) && atomicB G (evAt evs j)) || apartB G (evAt evs i) (evAt evs j)) &&
    !bget H i j && !bget H j i

/-- **A race of either kind under RC11's happens-before with `rs`, decided.** -/
def racyAB [DecidableEq X] (rs : RE Md X V O) : Bool :=
  anyBelow evs.length fun i => anyBelow evs.length fun j =>
    raceAB G evs (ev Gs G coB evs (RC11.hb rs)) i j

variable {Gs G} {coB : Eid → Eid → Bool} {evs : List Eid}

/-- `atomicB` decides `Graph.IsAtomic`. -/
theorem atomicB_iff {e : Eid} : atomicB G e = true ↔ G.IsAtomic e := (has_iff _ _).symm

/-- **The race check is exact**, when the closures of happens-before check. -/
theorem racyB_iff [DecidableEq X] (hl : Gs.lab = G.lab) (hG : G.Wf)
    (hco : ∀ a b, coB a b = true ↔ G.co a b) (hevs : ∀ e, G.mem e → e ∈ evs) (rs : RE Md X V O)
    (hok : evOk Gs G coB evs (RC11.hb rs) = true) :
    racyB Gs G coB evs rs = true ↔ G.Racy ((RC11.hb rs).den G) := by
  have spec := ev_spec hl hG hco hevs (RC11.hb rs) hok
  unfold racyB raceB
  rw [anyBelow_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨j, hj, h⟩ := anyBelow_iff.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
      isWB_iff] at h
    obtain ⟨⟨⟨⟨⟨hne, hloc⟩, hw⟩, hna⟩, hij⟩, hji⟩ := h
    refine ⟨evAt evs i, evAt evs j, hne, sameLocB_iff.mp hloc, hw, fun ha => ?_, fun h => ?_,
      fun h => ?_⟩
    · simp [atomicB_iff.mpr ha.1, atomicB_iff.mpr ha.2] at hna
    · rw [← spec i j hi hj] at h; rw [h] at hij; cases hij
    · rw [← spec j i hj hi] at h; rw [h] at hji; cases hji
  · rintro ⟨a, b, hne, hloc, hw, hna, hab, hba⟩
    have ⟨ma, mb⟩ := Graph.RaceA.mem (G := G) (hb := (RC11.hb rs).den G)
      (.inl ⟨hne, hloc, hw, hna, hab, hba⟩)
    obtain ⟨i, hi, rfl⟩ := Check.exists_evAt (hevs _ ma)
    obtain ⟨j, hj, rfl⟩ := Check.exists_evAt (hevs _ mb)
    refine ⟨i, hi, anyBelow_iff.mpr ⟨j, hj, ?_⟩⟩
    have hij : bget (ev Gs G coB evs (RC11.hb rs)) i j = false := by
      cases h : bget (ev Gs G coB evs (RC11.hb rs)) i j
      · rfl
      · exact absurd ((spec i j hi hj).mp h) hab
    have hji : bget (ev Gs G coB evs (RC11.hb rs)) j i = false := by
      cases h : bget (ev Gs G coB evs (RC11.hb rs)) j i
      · rfl
      · exact absurd ((spec j i hj hi).mp h) hba
    have hna' : (atomicB G (evAt evs i) && atomicB G (evAt evs j)) = false := by
      cases h1 : atomicB G (evAt evs i) <;> cases h2 : atomicB G (evAt evs j) <;> try rfl
      exact absurd ⟨atomicB_iff.mp h1, atomicB_iff.mp h2⟩ hna
    have hw' : (isWB G (evAt evs i) || isWB G (evAt evs j)) = true := by
      rcases hw with h | h <;> simp [isWB_iff.mpr h]
    simp [hne, sameLocB_iff.mpr hloc, hw', hna', hij, hji]

/-- `apartB` decides `Graph.Apart`. -/
theorem apartB_iff {a b : Eid} : apartB G a b = true ↔ G.Apart a b := by
  unfold apartB Graph.Apart
  cases G.lab a <;> cases G.lab b <;> simp

/-- **The check of races of either kind is exact**, when the closures of happens-before check. -/
theorem racyAB_iff [DecidableEq X] (hl : Gs.lab = G.lab) (hG : G.Wf)
    (hco : ∀ a b, coB a b = true ↔ G.co a b) (hevs : ∀ e, G.mem e → e ∈ evs) (rs : RE Md X V O)
    (hok : evOk Gs G coB evs (RC11.hb rs) = true) :
    racyAB Gs G coB evs rs = true ↔ ¬ G.RaceFreeA rs := by
  have spec := ev_spec hl hG hco hevs (RC11.hb rs) hok
  unfold racyAB raceAB
  rw [anyBelow_iff]
  constructor
  · rintro ⟨i, hi, h⟩ hf
    obtain ⟨j, hj, h⟩ := anyBelow_iff.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
      isWB_iff] at h
    obtain ⟨⟨⟨⟨⟨hne, hloc⟩, hw⟩, hna⟩, hij⟩, hji⟩ := h
    have hab : ¬ (RC11.hb rs).den G (evAt evs i) (evAt evs j) := fun h => by
      rw [← spec i j hi hj] at h; rw [h] at hij; cases hij
    have hba : ¬ (RC11.hb rs).den G (evAt evs j) (evAt evs i) := fun h => by
      rw [← spec j i hj hi] at h; rw [h] at hji; cases hji
    rcases hna with hna | hap
    · exact hf _ _ (.inl ⟨hne, sameLocB_iff.mp hloc, hw, fun ha => by
        simp [atomicB_iff.mpr ha.1, atomicB_iff.mpr ha.2] at hna, hab, hba⟩)
    · exact hf _ _ (.inr ⟨hne, sameLocB_iff.mp hloc, hw, apartB_iff.mp hap, hab, hba⟩)
  · intro hr
    obtain ⟨a, b, hr⟩ := exists_raceA hr
    have ⟨ma, mb⟩ := hr.mem
    obtain ⟨hab, hba⟩ := hr.not_hb
    obtain ⟨i, hi, rfl⟩ := Check.exists_evAt (hevs _ ma)
    obtain ⟨j, hj, rfl⟩ := Check.exists_evAt (hevs _ mb)
    refine ⟨i, hi, anyBelow_iff.mpr ⟨j, hj, ?_⟩⟩
    have hij : bget (ev Gs G coB evs (RC11.hb rs)) i j = false := by
      cases h : bget (ev Gs G coB evs (RC11.hb rs)) i j
      · rfl
      · exact absurd ((spec i j hi hj).mp h) hab
    have hji : bget (ev Gs G coB evs (RC11.hb rs)) j i = false := by
      cases h : bget (ev Gs G coB evs (RC11.hb rs)) j i
      · rfl
      · exact absurd ((spec j i hj hi).mp h) hba
    have hw : G.isW (evAt evs i) ∨ G.isW (evAt evs j) := by
      rcases hr with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> exact h
    have hw' : (isWB G (evAt evs i) || isWB G (evAt evs j)) = true := by
      rcases hw with h | h <;> simp [isWB_iff.mpr h]
    rcases hr with ⟨hne, hloc, -, hna, -⟩ | ⟨hne, hloc, -, hap, -⟩
    · have hna' : (atomicB G (evAt evs i) && atomicB G (evAt evs j)) = false := by
        cases h1 : atomicB G (evAt evs i) <;> cases h2 : atomicB G (evAt evs j) <;> try rfl
        exact absurd ⟨atomicB_iff.mp h1, atomicB_iff.mp h2⟩ hna
      simp [hne, sameLocB_iff.mpr hloc, hw', hna', hij, hji]
    · simp [hne, sameLocB_iff.mpr hloc, hw', apartB_iff.mpr hap, hij, hji]

end Race

/-! ## Graphs from lists -/

section Lists
variable [ModeClass Md] [DecidableEq X] {thr : List (List (Lab Md X V O))}
  {rfL coL : List (Eid × Eid)}

/-- the race check of a graph from lists, with its closure check -/
abbrev racyChk (thr : List (List (Lab Md X V O))) (rfL coL : List (Eid × Eid))
    (rs : RE Md X V O) : Bool × Bool :=
  (evOk (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events (RC11.hb rs),
    racyB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events rs)

/-- A graph from lists has no race when the check says so. -/
theorem raceFree_of_check {rs : RE Md X V O} (hw : wfB thr rfL coL = true)
    (h : racyChk thr rfL coL rs = (true, false)) : (mkG thr rfL coL).RaceFree rs := by
  simp only [racyChk, Prod.mk.injEq] at h
  intro hr
  have := (racyB_iff rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL)) (fun e he => (mem_events e).mpr he)
    rs h.1).mpr hr
  rw [h.2] at this; cases this

/-- A graph from lists has a race when the check says so. -/
theorem racy_of_check {rs : RE Md X V O} (hw : wfB thr rfL coL = true)
    (h : racyChk thr rfL coL rs = (true, true)) : ¬ (mkG thr rfL coL).RaceFree rs := by
  simp only [racyChk, Prod.mk.injEq] at h
  exact fun hf => hf ((racyB_iff rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL))
    (fun e he => (mem_events e).mpr he) rs h.1).mp h.2)

/-- the check of races of either kind of a graph from lists, with its closure check -/
abbrev racyAChk (thr : List (List (Lab Md X V O))) (rfL coL : List (Eid × Eid))
    (rs : RE Md X V O) : Bool × Bool :=
  (evOk (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events (RC11.hb rs),
    racyAB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events rs)

/-- A graph from lists has no race of either kind when the check says so. -/
theorem raceFreeA_of_check {rs : RE Md X V O} (hw : wfB thr rfL coL = true)
    (h : racyAChk thr rfL coL rs = (true, false)) : (mkG thr rfL coL).RaceFreeA rs := by
  simp only [racyAChk, Prod.mk.injEq] at h
  refine Classical.byContradiction fun hr => ?_
  have := (racyAB_iff rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL))
    (fun e he => (mem_events e).mpr he) rs h.1).mpr hr
  rw [h.2] at this; cases this

/-- A graph from lists has a race of either kind when the check says so. -/
theorem racyA_of_check {rs : RE Md X V O} (hw : wfB thr rfL coL = true)
    (h : racyAChk thr rfL coL rs = (true, true)) : ¬ (mkG thr rfL coL).RaceFreeA rs := by
  simp only [racyAChk, Prod.mk.injEq] at h
  exact (racyAB_iff rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL))
    (fun e he => (mem_events e).mpr he) rs h.1).mp h.2

end Lists

/-! ## The fragment -/

section Sync
variable [ModeClass Md] [DecidableEq X] {G : Graph Md X V O} {evs : List Eid}

/-- every listed synchronising event is SC, decided -/
def scB (G : Graph Md X V O) (evs : List Eid) : Bool :=
  evs.all fun e => match G.lab e with
    | some l => !l.md ModeClass.syncs || l.md ModeClass.sc
    | none => true

/-- two labels are not atomic accesses to one location with apart modes, decided -/
def napPairB (la lb : Lab Md X V O) : Bool :=
  !(la.md ModeClass.atomic && lb.md ModeClass.atomic && la.loc?.isSome &&
    decide (la.loc? = lb.loc?)) || !la.apart lb

/-- no two listed atomic accesses to one location have apart modes, decided -/
def napB (G : Graph Md X V O) (evs : List Eid) : Bool :=
  evs.all fun a => evs.all fun b => match G.lab a, G.lab b with
    | some la, some lb => napPairB la lb
    | _, _ => true

/-- the fragment of the DRF-SC theorem, decided -/
def scSyncB (G : Graph Md X V O) (evs : List Eid) : Bool := scB G evs && napB G evs

omit [DecidableEq X] in
/-- `scB` decides that every synchronising event is SC, when every event is listed. -/
theorem scB_iff (hevs : ∀ e, G.mem e → e ∈ evs) : scB G evs = true ↔
    ∀ e l, G.lab e = some l → l.md ModeClass.syncs = true → l.md ModeClass.sc = true := by
  unfold scB
  rw [List.all_eq_true]
  constructor
  · intro h e l hl hs
    have := h e (hevs e (mem_of_lab hl))
    simp only [hl, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h1 | h1
    · rw [hs] at h1; cases h1
    · exact h1
  · intro h e _
    cases hl : G.lab e with
    | none => rfl
    | some l =>
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      cases hs : l.md ModeClass.syncs
      · exact .inl rfl
      · exact .inr (h e l hl hs)

/-- `napPairB` decides that two labels are not atomic accesses to one location with apart
modes. -/
theorem napPairB_iff {la lb : Lab Md X V O} : napPairB la lb = true ↔
    ∀ x, la.loc? = some x → lb.loc? = some x → la.md ModeClass.atomic = true →
      lb.md ModeClass.atomic = true → la.apart lb = false := by
  unfold napPairB
  constructor
  · intro h x hxa hxb hA hB
    simp only [hA, hB, hxa, hxb, Option.isSome_some, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_or, Bool.not_eq_true'] at h
    exact h
  · intro h
    cases hap : la.apart lb
    · simp
    · cases hA : la.md ModeClass.atomic <;> cases hB : lb.md ModeClass.atomic <;>
        simp only [Bool.false_and, Bool.and_false, Bool.not_false, Bool.true_or, Bool.true_and]
      cases hx : la.loc? with
      | none => simp
      | some x =>
        by_cases hy : lb.loc? = some x
        · rw [h x hx hy hA hB] at hap; cases hap
        · simp only [Option.isSome_some, Bool.true_and, Bool.not_true, Bool.or_false,
            Bool.not_eq_true', decide_eq_false_iff_not]
          exact fun e => hy e.symm

/-- `napB` decides `Graph.NoApartAtomics`, when every event is listed. -/
theorem napB_iff (hevs : ∀ e, G.mem e → e ∈ evs) : napB G evs = true ↔ G.NoApartAtomics := by
  unfold napB NoApartAtomics
  simp only [List.all_eq_true]
  constructor
  · intro h a b la lb x ha hb
    have := h a (hevs a (mem_of_lab ha)) b (hevs b (mem_of_lab hb))
    simp only [ha, hb] at this
    exact napPairB_iff.mp this x
  · intro h a _ b _
    cases ha : G.lab a with
    | none => rfl
    | some la =>
      cases hb : G.lab b with
      | none => rfl
      | some lb => exact napPairB_iff.mpr fun x => h a b la lb x ha hb

/-- **The fragment's check is exact**: `scSyncB` decides `Graph.ScSync`, when every event is
listed. -/
theorem scSyncB_iff (hevs : ∀ e, G.mem e → e ∈ evs) : scSyncB G evs = true ↔ G.ScSync := by
  unfold scSyncB
  rw [Bool.and_eq_true, scB_iff hevs, napB_iff hevs]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.sc, h.nap⟩⟩

/-- A graph from lists is in the fragment of the DRF-SC theorem when the check says so. -/
theorem scSync_of_check {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)}
    (h : scSyncB (mkG thr rfL coL) (mkG thr rfL coL).events = true) : (mkG thr rfL coL).ScSync :=
  (scSyncB_iff fun e he => (mem_events e).mpr he).mp h

omit [DecidableEq X] in
/-- A graph from lists is in the general fragment when the check says so. -/
theorem scModes_of_check {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)}
    (h : scB (mkG thr rfL coL) (mkG thr rfL coL).events = true) : (mkG thr rfL coL).ScModes :=
  (scB_iff fun e he => (mem_events e).mpr he).mp h

/-- A graph from lists is outside the fragment of the DRF-SC theorem when the check says so. -/
theorem not_scSync_of_check {thr : List (List (Lab Md X V O))} {rfL coL : List (Eid × Eid)}
    (h : scSyncB (mkG thr rfL coL) (mkG thr rfL coL).events = false) :
    ¬ (mkG thr rfL coL).ScSync := fun hs => by
  rw [(scSyncB_iff fun e he => (mem_events e).mpr he).mpr hs] at h; cases h

end Sync

/-! ## Convex accesses -/

section Convex
variable {G : Graph Md X V O}

/-- **Program order is same-thread order in a graph of memory accesses**: with no spawn, join,
failed join or barrier label, each immediate step of program order is within a thread, forward. -/
theorem po_idx_of_loc (hloc : ∀ e l, G.lab e = some l → l.loc?.isSome = true) {a b : Eid}
    (h : G.po a b) : a.tid = b.tid ∧ a.idx < b.idx := by
  have hno : ∀ e l, G.lab e = some l → l.loc? = none → False := fun e l hl hn => by
    have := hloc e l hl
    rw [hn] at this
    cases this
  have step : ∀ x y, G.poStep x y → x.tid = y.tid ∧ x.idx < y.idx := by
    intro x y hxy
    rcases Graph.poStep_iff_union.mp hxy with hs | hs | hs | ⟨u, hs, -⟩ | (⟨u, hs, -⟩ | ⟨u, hs, -⟩) | ⟨b', n, ⟨hs, -⟩ | ⟨hs, -⟩⟩
    · exact ⟨hs.1, hs.2.1⟩
    · exact (hno _ _ hs.1 rfl).elim
    · exact (hno _ _ hs.1 rfl).elim
    all_goals exact (hno _ _ hs rfl).elim
  induction h with
  | single h1 => exact step _ _ h1
  | tail _ h2 ih =>
    have := step _ _ h2
    exact ⟨ih.1.trans this.1, Nat.lt_trans ih.2 this.2⟩

/-- Every event of a graph accesses a location, decided. -/
def locsB (G : Graph Md X V O) : Bool :=
  G.events.all fun e => (G.lab e).all fun l => l.loc?.isSome

/-- Every event of a graph accesses a location when `locsB` says so. -/
theorem loc_of_locsB (h : locsB G = true) : ∀ e l, G.lab e = some l → l.loc?.isSome = true :=
  fun e l hl => by
    have := List.all_eq_true.mp h e ((mem_events e).mpr (mem_of_lab hl))
    rw [hl] at this
    simpa using this

variable {γ : Type} [DecidableEq γ]

/-- Accesses convex in same-thread order, decided on the events: an event between two of one
access, forward in their thread, is of that access. -/
def convexB (grp : Md → Option γ) (pos : Md → Nat) (G : Graph Md X V O) : Bool :=
  G.events.all fun a => G.events.all fun m => G.events.all fun b =>
    !decide (a.tid = m.tid ∧ a.idx < m.idx ∧ m.tid = b.tid ∧ m.idx < b.idx) ||
      match G.lab a, G.lab m, G.lab b with
      | some la, some lm, some lb => !RE.accB grp pos a la b lb || RE.accB grp pos a la m lm
      | _, _, _ => true

/-- **Accesses are convex in program order** in a graph of memory accesses when the check says
so (`po_idx_of_loc`). -/
theorem accConvex_of_check {grp : Md → Option γ} {pos : Md → Nat} (hl : locsB G = true)
    (h : convexB grp pos G = true) : G.AccConvex grp pos := by
  intro a m b la lm lb ha hm hb ham hmb hab
  obtain ⟨t1, i1⟩ := po_idx_of_loc (loc_of_locsB hl) ham
  obtain ⟨t2, i2⟩ := po_idx_of_loc (loc_of_locsB hl) hmb
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h a
    ((mem_events a).mpr (mem_of_lab ha))) m ((mem_events m).mpr (mem_of_lab hm))) b
    ((mem_events b).mpr (mem_of_lab hb))
  simpa [ha, hm, hb, t1, t2, i1, i2, hab] using this

end Convex

end FVM.Memory.Binding.DRF
