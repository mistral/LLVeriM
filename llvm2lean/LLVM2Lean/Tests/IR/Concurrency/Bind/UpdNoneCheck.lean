import LLVM2Lean.Tests.IR.Concurrency.Bind.CohDefault
import FVM.Libraries.Memory.Binding.RaceVal
import FVM.Libraries.Memory.Binding.Check
import FVM.Libraries.Memory.WeakModels.Extension.Coh

/-!
# Updates that read no write see their predecessors, decided (`IR/Concurrency/Bind/Req.lean`)

LLVM's default asks of a log's graph, beside the race rule, that every update that reads no write,
does not race and has a coherence-immediate predecessor have no other write to its location
happening before it in the graph where every such update reads its predecessor
(`LlvmUpdNoneOk`, `Graph.UpdNoneOk`, `Graph.readPred`). On a graph from lists this is decided:

* **Racing reads of either kind, read off the rows of happens-before** (`racyAB`, exact:
  `racyAB_iff`; a data race or a mixed-size race, `raceAB`).
* **The predecessors the rule gives** (`updPreds`): each listed update that reads no write and does
  not race, with its coherence-immediate predecessor (`coImmB`, exact for a well-formed graph:
  `coImmB_iff`); exactly the rule's (`mem_updPreds_iff`).
* **The graph where they read them** is the graph from lists with those sources added
  (`readPred_lists`, through `Graph.readPred_eq`).
* **The check** (`updNoneB`): both graphs well formed with their happens-before rows checked, and no
  constrained update with another write to its location before it in the second's rows
  (`updNoneBad`). Sound (`updNoneOk_of_check`) and complete (`not_updNoneOk_of_check`).
* **On a log's graph** (`updNoneL`, `updNoneBadL`): `LlvmUpdNoneOk` of `graphL L`.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.UpdNoneCheck

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Bind.Key (graphL)
open LLVM2Lean.Tests.IR.Concurrency.Bind.NoTear (coLog)
open FVM.Concurrency.Check (mkG wfB wfB_iff evAt exists_evAt anyBelow anyBelow_iff
  allBelow allBelow_iff bget isRB isRB_iff isWB isWB_iff sameLocB sameLocB_iff)
open FVM.Concurrency.Graph (rfOf)
open FVM.Memory.Binding.DRF (raceAB atomicB atomicB_iff apartB_iff)
open FVM.Memory.Binding.RaceVal (hbRows hbOk hb_spec evs_spec mayseeB mayseeB_iff)
open FVM.Memory.Binding (rfList coList)

/-! ## Sources from lists -/

theorem rfOf_append (l₁ l₂ : List (Eid × Eid)) (e : Eid) :
    rfOf (l₁ ++ l₂) e = (rfOf l₁ e).or (rfOf l₂ e) := by
  induction l₁ with
  | nil => simp [rfOf]
  | cons x l ih =>
    obtain ⟨r, w⟩ := x
    by_cases h : e = r <;> simp [rfOf, h, ih]

theorem rfOf_mem {l : List (Eid × Eid)} {e w : Eid} (h : rfOf l e = some w) : (e, w) ∈ l := by
  induction l with
  | nil => simp [rfOf] at h
  | cons x l ih =>
    obtain ⟨r, w'⟩ := x
    by_cases he : e = r
    · subst he; simp [rfOf] at h; subst h; simp
    · simp [rfOf, he] at h; exact List.mem_cons_of_mem _ (ih h)

theorem rfOf_of_mem {l : List (Eid × Eid)} {e w : Eid} (h : (e, w) ∈ l) :
    ∃ w', rfOf l e = some w' := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨r, w'⟩ := x
    by_cases he : e = r
    · exact ⟨w', by simp [rfOf, he]⟩
    · simp only [List.mem_cons, Prod.mk.injEq, he, false_and, false_or] at h
      obtain ⟨w'', h⟩ := ih h
      exact ⟨w'', by simp [rfOf, he, h]⟩

section Lists
variable {thr : List (List (BLab Empty))} {rfL coL : List (Eid × Eid)}
  {rs : RE ByteMode ByteLoc Byte Empty}

/-! ## Racing reads of either kind, decided -/

/-- **The `i`-th listed event is a racing read**, races of either kind, read off the rows of
happens-before over `rs`: it reads, and it and the writes it may see include two accesses that
race (`raceAB`). -/
def racyAB (thr : List (List (BLab Empty))) (rfL coL : List (Eid × Eid))
    (rs : RE ByteMode ByteLoc Byte Empty) (i : Nat) : Bool :=
  isRB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events i) &&
    anyBelow (mkG thr rfL coL).events.length fun j =>
      anyBelow (mkG thr rfL coL).events.length fun k =>
        (decide (j = i) || mayseeB (mkG thr rfL coL) (mkG thr rfL coL).events
          (hbRows thr rfL coL rs) i j) &&
        (decide (k = i) || mayseeB (mkG thr rfL coL) (mkG thr rfL coL).events
          (hbRows thr rfL coL rs) i k) &&
        raceAB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL rs) j k

/-- **A race of either kind between two listed events, read off the rows.** -/
theorem raceA_of_raceAB (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true)
    {j k : Nat} (hj : j < (mkG thr rfL coL).events.length)
    (hk : k < (mkG thr rfL coL).events.length)
    (h : raceAB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL rs) j k = true) :
    (mkG thr rfL coL).RaceA ((RC11.hb rs).den (mkG thr rfL coL))
      (evAt (mkG thr rfL coL).events j) (evAt (mkG thr rfL coL).events k) := by
  have hs := hb_spec (rs := rs) hw hok
  unfold raceAB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hne, hl⟩, hW⟩, ha⟩, h1⟩, h2⟩ := h
  have n1 : ¬ (RC11.hb rs).den (mkG thr rfL coL) (evAt (mkG thr rfL coL).events j)
      (evAt (mkG thr rfL coL).events k) := fun e => by
    rw [(hs j k hj hk).mpr e] at h1; cases h1
  have n2 : ¬ (RC11.hb rs).den (mkG thr rfL coL) (evAt (mkG thr rfL coL).events k)
      (evAt (mkG thr rfL coL).events j) := fun e => by
    rw [(hs k j hk hj).mpr e] at h2; cases h2
  have hW' := hW.imp isWB_iff.mp isWB_iff.mp
  rcases ha with ha | ha
  · refine .inl ⟨hne, sameLocB_iff.mp hl, hW', fun ⟨a1, a2⟩ => ?_, n1, n2⟩
    rw [atomicB_iff.mpr a1, atomicB_iff.mpr a2] at ha
    cases ha
  · exact .inr ⟨hne, sameLocB_iff.mp hl, hW', apartB_iff.mp ha, n1, n2⟩

/-- **A race of either kind between two listed events shows in the rows.** -/
theorem raceAB_of_raceA (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true)
    {j k : Nat} (hj : j < (mkG thr rfL coL).events.length)
    (hk : k < (mkG thr rfL coL).events.length)
    (h : (mkG thr rfL coL).RaceA ((RC11.hb rs).den (mkG thr rfL coL))
      (evAt (mkG thr rfL coL).events j) (evAt (mkG thr rfL coL).events k)) :
    raceAB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL rs) j k = true := by
  have hs := hb_spec (rs := rs) hw hok
  obtain ⟨hab, hba⟩ := h.not_hb
  have hjk : bget (hbRows thr rfL coL rs) j k = false := by
    cases e : bget (hbRows thr rfL coL rs) j k
    · rfl
    · exact absurd ((hs j k hj hk).mp e) hab
  have hkj : bget (hbRows thr rfL coL rs) k j = false := by
    cases e : bget (hbRows thr rfL coL rs) k j
    · rfl
    · exact absurd ((hs k j hk hj).mp e) hba
  have hw' : (isWB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events j) ||
      isWB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events k)) = true := by
    have hw : (mkG thr rfL coL).isW (evAt (mkG thr rfL coL).events j) ∨
        (mkG thr rfL coL).isW (evAt (mkG thr rfL coL).events k) := by
      rcases h with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> exact h
    rcases hw with h | h <;> simp [isWB_iff.mpr h]
  unfold raceAB
  rcases h with ⟨hne, hloc, -, hna, -⟩ | ⟨hne, hloc, -, hap, -⟩
  · have hna' : (atomicB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events j) &&
        atomicB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events k)) = false := by
      cases h1 : atomicB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events j) <;>
        cases h2 : atomicB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events k) <;> try rfl
      exact absurd ⟨atomicB_iff.mp h1, atomicB_iff.mp h2⟩ hna
    simp [hne, sameLocB_iff.mpr hloc, hw', hna', hjk, hkj]
  · simp [hne, sameLocB_iff.mpr hloc, hw', apartB_iff.mpr hap, hjk, hkj]

/-- **The racing-read check is exact.** -/
theorem racyAB_iff (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true) {i : Nat}
    (hi : i < (mkG thr rfL coL).events.length) :
    racyAB thr rfL coL rs i = true ↔
      (mkG thr rfL coL).RacyRead ((RC11.hb rs).den (mkG thr rfL coL))
        (evAt (mkG thr rfL coL).events i) := by
  have hs := hb_spec (rs := rs) hw hok
  constructor
  · intro h
    unfold racyAB at h
    simp only [Bool.and_eq_true, anyBelow_iff] at h
    obtain ⟨hr, j, hj, k, hk, ⟨m1, m2⟩, hab⟩ := h
    refine ⟨isRB_iff.mp hr, _, _, ?_, ?_, raceA_of_raceAB hw hok hj hk hab⟩
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at m1
      rcases m1 with rfl | m1
      · exact .inl rfl
      · exact .inr ((mayseeB_iff hs evs_spec hi hj).mp m1)
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at m2
      rcases m2 with rfl | m2
      · exact .inl rfl
      · exact .inr ((mayseeB_iff hs evs_spec hi hk).mp m2)
  · rintro ⟨hr, a, b, ha, hb', hab⟩
    have side : ∀ z, (z = evAt (mkG thr rfL coL).events i ∨
        (mkG thr rfL coL).MaySee ((RC11.hb rs).den (mkG thr rfL coL))
          (evAt (mkG thr rfL coL).events i) z) →
        ∃ j < (mkG thr rfL coL).events.length, evAt (mkG thr rfL coL).events j = z ∧
          (decide (j = i) || mayseeB (mkG thr rfL coL) (mkG thr rfL coL).events
            (hbRows thr rfL coL rs) i j) = true := by
      rintro z (rfl | hz)
      · exact ⟨i, hi, rfl, by simp⟩
      · obtain ⟨j, hj, rfl⟩ := exists_evAt (evs_spec _ (Graph.mem_of_has hz.1))
        exact ⟨j, hj, rfl, by rw [(mayseeB_iff hs evs_spec hi hj).mpr hz, Bool.or_true]⟩
    obtain ⟨j, hj, rfl, mj⟩ := side a ha
    obtain ⟨k, hk, rfl, mk⟩ := side b hb'
    unfold racyAB
    simp only [Bool.and_eq_true, anyBelow_iff]
    exact ⟨isRB_iff.mpr hr, j, hj, k, hk, ⟨mj, mk⟩, raceAB_of_raceA hw hok hj hk hab⟩

/-! ## The predecessors the rule gives -/

/-- **`p` is the coherence-immediate predecessor of `u`**, decided on the listed events. -/
def coImmB (thr : List (List (BLab Empty))) (rfL coL : List (Eid × Eid)) (p u : Eid) : Bool :=
  decide ((p, u) ∈ coL) &&
    (mkG thr rfL coL).events.all fun x => !(decide ((p, x) ∈ coL) && decide ((x, u) ∈ coL))

theorem coImmB_iff (hW : (mkG thr rfL coL).Wf) {p u : Eid} :
    coImmB thr rfL coL p u = true ↔ (mkG thr rfL coL).CoImm p u := by
  unfold coImmB Graph.CoImm
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    have hm : x ∈ (mkG thr rfL coL).events :=
      (Graph.mem_events x).mpr (Graph.mem_of_isW (hW.co_dom p x hx).2.1)
    exact (h2 x hm).resolve_left fun h => h hx
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x _ => by
      by_cases hx : (p, x) ∈ coL
      · exact .inr (h2 x hx)
      · exact .inl hx⟩

/-- **The `i`-th listed event is an update the rule constrains**: an update that reads no write
and does not race. -/
def updB (thr : List (List (BLab Empty))) (rfL coL : List (Eid × Eid))
    (rs : RE ByteMode ByteLoc Byte Empty) (i : Nat) : Bool :=
  ((mkG thr rfL coL).lab (evAt (mkG thr rfL coL).events i)).any Lab.isU &&
    decide ((mkG thr rfL coL).rf (evAt (mkG thr rfL coL).events i) = none) &&
    !racyAB thr rfL coL rs i

/-- **The sources the rule gives** (`Graph.readPred`): each listed update that reads no write and
does not race, with its coherence-immediate predecessor. -/
def updPreds (thr : List (List (BLab Empty))) (rfL coL : List (Eid × Eid))
    (rs : RE ByteMode ByteLoc Byte Empty) : List (Eid × Eid) :=
  (coL.filter fun pu => coImmB thr rfL coL pu.1 pu.2 &&
    anyBelow (mkG thr rfL coL).events.length fun i =>
      decide (evAt (mkG thr rfL coL).events i = pu.2) && updB thr rfL coL rs i).map
    fun pu => (pu.2, pu.1)

/-- **They are exactly the rule's.** -/
theorem mem_updPreds_iff (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true)
    {u p : Eid} :
    (u, p) ∈ updPreds thr rfL coL rs ↔
      (mkG thr rfL coL).UpdNone ((mkG thr rfL coL).RacyRead ((RC11.hb rs).den (mkG thr rfL coL)))
        u ∧ (mkG thr rfL coL).CoImm p u := by
  have hW := wfB_iff.mp hw
  unfold updPreds
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, anyBelow_iff, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p', u'⟩, ⟨-, hc, i, hi, hiu, hu⟩, rfl, rfl⟩
    subst hiu
    unfold updB at hu
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hu
    obtain ⟨⟨hU, hn⟩, hr⟩ := hu
    refine ⟨⟨(Graph.has_iff _ _).mpr hU, hn, fun h => ?_⟩, (coImmB_iff hW).mp hc⟩
    rw [(racyAB_iff hw hok hi).mpr h] at hr
    cases hr
  · rintro ⟨⟨hU, hn, hr⟩, hp⟩
    obtain ⟨i, hi, rfl⟩ := exists_evAt (evs_spec _ (Graph.mem_of_has hU))
    refine ⟨(p, evAt (mkG thr rfL coL).events i), ⟨hp.1, (coImmB_iff hW).mpr hp, i, hi, rfl, ?_⟩,
      rfl, rfl⟩
    unfold updB
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨⟨(Graph.has_iff _ _).mp hU, hn⟩, ?_⟩
    cases h : racyAB thr rfL coL rs i
    · rfl
    · exact absurd ((racyAB_iff hw hok hi).mp h) hr

/-- **The graph where they read their predecessors is the graph from lists with those sources
added** (`Graph.readPred_eq`). -/
theorem readPred_lists (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true) :
    (mkG thr rfL coL).readPred
        ((mkG thr rfL coL).RacyRead ((RC11.hb rs).den (mkG thr rfL coL))) =
      mkG thr (rfL ++ updPreds thr rfL coL rs) coL := by
  have hW := wfB_iff.mp hw
  refine (Graph.readPred_eq (f := rfOf (rfL ++ updPreds thr rfL coL rs))
    (fun u p hu hp => ?_) (fun e he => ?_)).trans rfl
  · have h0 : rfOf rfL u = none := hu.2.1
    rw [rfOf_append, h0, Option.none_or]
    obtain ⟨p', hp'⟩ := rfOf_of_mem ((mem_updPreds_iff hw hok).mpr ⟨hu, hp⟩)
    rw [hp', Graph.CoImm.unique hW ((mem_updPreds_iff hw hok).mp (rfOf_mem hp')).2 hp]
  · show rfOf (rfL ++ updPreds thr rfL coL rs) e = rfOf rfL e
    rw [rfOf_append]
    cases h1 : rfOf rfL e with
    | some w => rfl
    | none =>
      cases h2 : rfOf (updPreds thr rfL coL rs) e with
      | none => rfl
      | some p =>
        have := (mem_updPreds_iff hw hok).mp (rfOf_mem h2)
        exact absurd this.2 (he p this.1)

/-! ## The check -/

/-- **`Graph.UpdNoneOk` fails, decided**: some update the rule constrains has another write to its
location happening before it, in the graph where the constrained updates read their
predecessors. -/
def updNoneBad (thr : List (List (BLab Empty))) (rfL coL : List (Eid × Eid))
    (rs : RE ByteMode ByteLoc Byte Empty) : Bool :=
  anyBelow (mkG thr rfL coL).events.length fun i =>
    anyBelow (mkG thr rfL coL).events.length fun k =>
      (updPreds thr rfL coL rs).any (fun up => decide (up.1 = evAt (mkG thr rfL coL).events i)) &&
        decide (evAt (mkG thr rfL coL).events k ≠ evAt (mkG thr rfL coL).events i) &&
        isWB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events k) &&
        sameLocB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events k)
          (evAt (mkG thr rfL coL).events i) &&
        bget (hbRows thr (rfL ++ updPreds thr rfL coL rs) coL rs) k i

/-- **The checks the decision needs**: both graphs well formed and their happens-before rows
checked. -/
def updNoneOkB (thr : List (List (BLab Empty))) (rfL coL : List (Eid × Eid))
    (rs : RE ByteMode ByteLoc Byte Empty) : Bool :=
  wfB thr rfL coL && hbOk thr rfL coL rs && wfB thr (rfL ++ updPreds thr rfL coL rs) coL &&
    hbOk thr (rfL ++ updPreds thr rfL coL rs) coL rs

/-- **`Graph.UpdNoneOk` holds, decided** (`updNoneOk_of_check`). -/
def updNoneB (thr : List (List (BLab Empty))) (rfL coL : List (Eid × Eid))
    (rs : RE ByteMode ByteLoc Byte Empty) : Bool :=
  updNoneOkB thr rfL coL rs && !updNoneBad thr rfL coL rs

/-- **The check is sound.** -/
theorem updNoneOk_of_check (h : updNoneB thr rfL coL rs = true) :
    (mkG thr rfL coL).UpdNoneOk (RC11.hb rs).den (Graph.racyOf (RC11.hb rs).den) := by
  simp only [updNoneB, updNoneOkB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hw, hok⟩, hw'⟩, hok'⟩, hbad⟩ := h
  intro u p hu hp w hne hwW hl hhb
  rw [Graph.racyOf, readPred_lists hw hok] at hhb
  have hm := (mem_updPreds_iff hw hok).mpr ⟨hu, hp⟩
  obtain ⟨i, hi, rfl⟩ := exists_evAt (evs_spec _ (Graph.mem_of_has hu.1))
  obtain ⟨k, hk, rfl⟩ := exists_evAt (evs_spec _ (Graph.mem_of_isW hwW))
  have hb := (hb_spec hw' hok' k i hk hi).mpr hhb
  have := (Bool.eq_false_iff.mp hbad) (anyBelow_iff.mpr ⟨i, hi, anyBelow_iff.mpr ⟨k, hk, ?_⟩⟩)
  · exact this
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨_, hm, rfl⟩, hne⟩, isWB_iff.mpr hwW⟩, sameLocB_iff.mpr hl⟩, hb⟩

/-- **And complete**: when the checks pass and some constrained update has another write before
it, the rule fails. -/
theorem not_updNoneOk_of_check (h : updNoneOkB thr rfL coL rs = true)
    (hbad : updNoneBad thr rfL coL rs = true) :
    ¬ (mkG thr rfL coL).UpdNoneOk (RC11.hb rs).den (Graph.racyOf (RC11.hb rs).den) := by
  simp only [updNoneOkB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hw, hok⟩, hw'⟩, hok'⟩ := h
  intro hn
  obtain ⟨i, hi, hbad⟩ := anyBelow_iff.mp hbad
  obtain ⟨k, hk, hbad⟩ := anyBelow_iff.mp hbad
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hbad
  obtain ⟨⟨⟨⟨⟨⟨u, p⟩, hm, rfl⟩, hne⟩, hwW⟩, hl⟩, hb⟩ := hbad
  obtain ⟨hu, hp⟩ := (mem_updPreds_iff hw hok).mp hm
  refine hn _ p hu hp _ hne (isWB_iff.mp hwW) (sameLocB_iff.mp hl) ?_
  rw [Graph.racyOf, readPred_lists hw hok]
  exact (hb_spec hw' hok' k i hk hi).mp hb

end Lists

/-! ## On a log's graph -/

/-- A log's threads' labels, as its graph has them (`graphL`). -/
abbrev thrLog (L : BLog Event) : List (List (BLab Empty)) :=
  (poolLabels Key.bSC.plab (Key.bSC.mlog L) (numThr (Key.bSC.mlog L))).thr

/-- A log's sources, as its graph has them. -/
abbrev rfLog (L : BLog Event) : List (Eid × Eid) :=
  rfList Key.bSC.plab (PoolEv.src Key.bSC.rsrc) (PoolEv.key Key.bSC.wkey) (Key.bSC.mlog L)
    (numThr (Key.bSC.mlog L))

/-- **`LlvmUpdNoneOk` of a log's graph, decided.** -/
def updNoneL (L : BLog Event) : Bool := updNoneB (thrLog L) (rfLog L) (coLog L) RC11.rs20

/-- **Its failure, decided**: the checks pass and a constrained update has another write before
it. -/
def updNoneBadL (L : BLog Event) : Bool :=
  updNoneOkB (thrLog L) (rfLog L) (coLog L) RC11.rs20 &&
    updNoneBad (thrLog L) (rfLog L) (coLog L) RC11.rs20

theorem updNoneOk_of_updNoneL {L : BLog Event} (h : updNoneL L = true) :
    LlvmUpdNoneOk (O := Empty) (graphL L) :=
  updNoneOk_of_check h

theorem not_updNoneOk_of_updNoneBadL {L : BLog Event} (h : updNoneBadL L = true) :
    ¬ LlvmUpdNoneOk (O := Empty) (graphL L) := by
  simp only [updNoneBadL, Bool.and_eq_true] at h
  exact not_updNoneOk_of_check h.1 h.2

end LLVM2Lean.Tests.IR.Concurrency.Bind.UpdNoneCheck
