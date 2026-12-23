import FVM.Libraries.Concurrency.Model.Check
import FVM.Libraries.Concurrency.Model.Init
import FVM.Libraries.Concurrency.PoolGraph.Exact
import FVM.Libraries.Memory.Binding.DRF.Check
import FVM.Libraries.Memory.Binding.RaceVal
import FVM.Libraries.Memory.Binding.LogicRace

/-!
# The consistency of the graph of a pool run, racing reads and updates' sources, decided

The graph of a pool run read off its keys (`poolGraph`) is a graph from lists (`Check.mkG`): its
threads, its reads-from pairs and its coherence pairs, each computed from the run
(`poolGraph_eq_mkG`; docs: bindings, "FVM.Libraries.Memory.Binding.Check"). So the checks of
`Model.Check` (`Check.wfB`, `Check.cons_of_check`) decide whether a model accepts the graph of a
run, and a binding's judgement of a log reads them. For SC over memories whose locations start at
`0`, `initB` decides the initial values of sourceless reads (`initVal_of_initB`), and
`sc_of_checks` reads the three checks as a consistent graph.

Two more checks read a graph from lists, or a log, for the hypotheses of the race rule and of the
pool logic's DRF theorem; a language's tests prove them on a litmus graph by evaluation.

* **Racing reads** (namespace `RaceVal`; docs: bindings, "The race rule"): `racyReadB G evs H i`
  decides whether the `i`-th listed event is a racing read (`Graph.RacyRead`), happens-before
  read off the rows `H`, for modes none of which are apart (`racyReadB_iff`), through `mayseeB`
  (`Graph.MaySee`, `mayseeB_iff`) and the data-race check `DRF.raceB` (`raceB_iff`). On a graph
  from lists, with RC11's happens-before as rows (`hbRows`, its closure check `hbOk`, `hb_spec`),
  `racyRead_of_check`, `not_racyRead_of_check` and `racyOk_of_check` read the verdicts off; the
  latter says that every racing read names no source and has a label the instance accepts
  (`racyOkB`). `setLab` changes one label of the threads, and the graph with a racing read's
  value changed is a revaluation (`revalAt_setLab`).
* **Updates read the last write** (namespace `LogicRace`; docs: bindings, "From the pool logic to
  DRF-SC"): `rfLastB obs Lf G` decides `RfLast obs Lf G` (`rfLast_of_check`), through the last
  position before an update that writes its location (`lastW`, `lastW_eq`; `writeAtB` decides
  `WriteAt`).
-/

namespace FVM.Memory.Binding

open FVM.Concurrency Graph
open FVM.Concurrency.Check (mkG wfB wfB_iff okB consB checkB_eq coOf cons_of_check isWB isWB_iff
  sameLocB sameLocB_iff)

section Eq

variable {Md X V O P : Type} [DecidableEq X] (lab : P → Option (Lab Md X V O))
  (src key : P → Option Nat)

/-- The reads-from pairs of a run's graph. -/
def rfList (L : List (Nat × P)) (n : Nat) : List (Eid × Eid) :=
  ((poolLabels lab L n).events.map fun r => (srcOf lab src key L n r).map (r, ·)).filterMap id

/-- The coherence pairs of a run's graph. -/
def coList (L : List (Nat × P)) (n : Nat) : List (Eid × Eid) :=
  ((poolLabels lab L n).events.flatMap fun a => (poolLabels lab L n).events.map (a, ·)).filter
    fun e => isWB (poolLabels lab L n) e.1 && isWB (poolLabels lab L n) e.2 &&
      sameLocB (poolLabels lab L n) e.1 e.2 &&
      match keyAt lab key L e.1, keyAt lab key L e.2 with
      | some ka, some kb => decide (ka < kb)
      | _, _ => false

theorem srcOf_none {L : List (Nat × P)} {n : Nat} (htag : ∀ q ∈ L, q.1 < n) {r : Eid}
    (hr : r ∉ (poolLabels lab L n).events) : srcOf lab src key L n r = none := by
  unfold srcOf
  cases h : evAt lab L r with
  | none => rfl
  | some q => exact absurd ((mem_events r).mpr (mem_of_evAt lab htag h)) hr

/-- **The graph of a run is the graph of its lists.** -/
theorem poolGraph_eq_mkG {L : List (Nat × P)} {n : Nat} (htag : ∀ q ∈ L, q.1 < n) :
    poolGraph lab src key L n =
      mkG (poolLabels lab L n).thr (rfList lab src key L n) (coList lab key L n) := by
  have hrf : srcOf lab src key L n = rfOf (rfList lab src key L n) :=
    funext fun r => by
      rw [rfList, rfOf_filterMap]
      split
      · rfl
      · rename_i h; exact srcOf_none lab src key htag h
  have hco : (fun a b => (poolGraph lab src key L n).co a b) = fun a b =>
      (a, b) ∈ coList lab key L n := by
    funext a b
    apply propext
    simp only [coList, List.mem_filter, List.mem_flatMap, List.mem_map, Bool.and_eq_true,
      isWB_iff]
    constructor
    · rintro ⟨ha, hb, hs, ka, kb, h1, h2, h3⟩
      refine ⟨⟨a, (mem_events a).mpr (mem_of_has ha), b, (mem_events b).mpr (mem_of_has hb),
        rfl⟩, ⟨⟨ha, hb⟩, sameLocB_iff.mpr hs⟩, ?_⟩
      simp [h1, h2, h3]
    · rintro ⟨-, ⟨⟨ha, hb⟩, hs⟩, hk⟩
      refine ⟨ha, hb, sameLocB_iff.mp hs, ?_⟩
      revert hk
      cases h1 : keyAt lab key L a <;> cases h2 : keyAt lab key L b <;> simp
  exact graph_eq rfl hrf hco

end Eq

section SC

variable {Md O : Type}

/-- Every sourceless read returns the initial value `0`, decided on the events. -/
def initB (G : Graph Md Nat Nat O) : Bool :=
  G.events.all fun r => match G.rf r, G.loc? r, (G.lab r).bind Lab.rval? with
    | none, some x, some v => v == (fun _ => (0 : Nat)) x
    | _, _, _ => true

theorem initVal_of_initB {G : Graph Md Nat Nat O} (h : initB G = true) : G.InitVal fun _ => 0 := by
  intro r x v hrf hloc hv
  have hm : G.mem r := by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact mem_of_lab hl
  have := List.all_eq_true.mp h r ((mem_events r).mpr hm)
  simp only [hrf, hloc, hv, beq_iff_eq] at this
  exact this

/-- **SC with initial values `0` accepts a graph of lists** when the checks pass. -/
theorem sc_of_checks {thr : List (List (Lab Md Nat Nat O))} {rfL coL : List (Eid × Eid)}
    (hw : wfB thr rfL coL = true)
    (h : (okB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events SC.cat &&
      consB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events .anyValue
        SC.cat && initB (mkG thr rfL coL)) = true) :
    (mkG thr rfL coL).Wf ∧
      (SC.splitInit (fun _ => (0 : Nat)) : SplitModel Md Nat Nat O).cons (mkG thr rfL coL) := by
  simp only [Bool.and_eq_true] at h
  exact ⟨wfB_iff.mp hw,
    ⟨cons_of_check hw (by rw [checkB_eq]; simp [h.1.1, h.1.2]), initVal_of_initB h.2⟩, trivial⟩

end SC

end FVM.Memory.Binding

namespace FVM.Memory.Binding.RaceVal

open FVM.Concurrency Graph FVM.Memory.WeakModels
open FVM.Concurrency.Check (mkG wfB coOf coOf_iff wfB_iff ev evOk ev_spec bget evAt anyBelow
  allBelow anyBelow_iff allBelow_iff isRB isWB sameLocB isRB_iff isWB_iff sameLocB_iff)
open FVM.Memory.Binding.DRF (raceB atomicB_iff)

/-! ## Deciding racing reads -/

section Decide

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] (G : Graph Md X V O) (evs : List Eid)
  (H : List Nat)

/-- the `j`-th listed event may be seen by the `i`-th, happens-before read off the rows `H` -/
def mayseeB (i j : Nat) : Bool :=
  isWB G (evAt evs j) && sameLocB G (evAt evs i) (evAt evs j) && !bget H i j &&
    allBelow evs.length fun k => !(isWB G (evAt evs k) && sameLocB G (evAt evs i) (evAt evs k) &&
      bget H j k && bget H k i)

/-- the `i`-th listed event is a racing read, happens-before read off the rows `H` -/
def racyReadB (i : Nat) : Bool :=
  isRB G (evAt evs i) && anyBelow evs.length fun a =>
    (decide (evAt evs a = evAt evs i) || mayseeB G evs H i a) && anyBelow evs.length fun b =>
      (decide (evAt evs b = evAt evs i) || mayseeB G evs H i b) && raceB G evs H a b

/-- every listed racing read names no source and has a label `okB` accepts -/
def racyOkB (okB : Lab Md X V O → Bool) : Bool :=
  allBelow evs.length fun i =>
    !racyReadB G evs H i || (decide (G.rf (evAt evs i) = none) && (G.lab (evAt evs i)).any okB)

variable {G evs H} {hb : Rel}
  (hspec : ∀ i j, i < evs.length → j < evs.length →
    (bget H i j = true ↔ hb (evAt evs i) (evAt evs j)))
  (hevs : ∀ e, G.mem e → e ∈ evs)
include hspec

/-- `DRF.raceB` decides `Graph.Race` under `hb`, when the rows `H` are `hb`'s on the listed
events. -/
theorem raceB_iff {i j : Nat} (hi : i < evs.length) (hj : j < evs.length) :
    raceB G evs H i j = true ↔ G.Race hb (evAt evs i) (evAt evs j) := by
  unfold raceB Graph.Race
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, isWB_iff,
    Bool.eq_false_iff, ne_eq, hspec i j hi hj, hspec j i hj hi, atomicB_iff, and_assoc]
  exact and_congr_right fun _ => and_congr_left fun _ => sameLocB_iff

include hevs in
omit [ModeClass Md] in
/-- `mayseeB` decides `Graph.MaySee` under `hb`, when the rows `H` are `hb`'s on the listed events
and every event is listed. -/
theorem mayseeB_iff {i j : Nat} (hi : i < evs.length) (hj : j < evs.length) :
    mayseeB G evs H i j = true ↔ G.MaySee hb (evAt evs i) (evAt evs j) := by
  unfold mayseeB Graph.MaySee
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isWB_iff,
    hspec i j hi hj, allBelow_iff, and_assoc]
  refine and_congr_right fun _ => and_congr sameLocB_iff (and_congr_right fun _ => ?_)
  constructor
  · intro h w' hw' hl hww hwr
    obtain ⟨k, hk, rfl⟩ := Check.exists_evAt (hevs _ (mem_of_has hw'))
    exact h k hk ⟨hw', sameLocB_iff.mpr hl, (hspec j k hj hk).mpr hww, (hspec k i hk hi).mpr hwr⟩
  · intro h k hk ⟨hw', hl, h1, h2⟩
    exact h _ hw' (sameLocB_iff.mp hl) ((hspec j k hj hk).mp h1) ((hspec k i hk hi).mp h2)

include hevs in
/-- **The racing-read check is exact**, for modes none of which are apart (`ModeClass.apart`'s
default): the rule's racing reads are then those of data races. -/
theorem racyReadB_iff (hap : ∀ m m' : Md, ModeClass.apart m m' = false) {i : Nat}
    (hi : i < evs.length) : racyReadB G evs H i = true ↔ G.RacyRead hb (evAt evs i) := by
  unfold racyReadB Graph.RacyRead
  simp only [Bool.and_eq_true, isRB_iff, anyBelow_iff, Bool.or_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ha, h1, b, hb', h2, hr⟩
    exact ⟨_, _, h1.imp_right (mayseeB_iff hspec hevs hi ha).mp,
      h2.imp_right (mayseeB_iff hspec hevs hi hb').mp, .inl ((raceB_iff hspec ha hb').mp hr)⟩
  · rintro ⟨a, b, h1, h2, hr⟩
    replace hr := hr.resolve_right (Graph.apartFree_of hap hb a b)
    obtain ⟨ma, mb⟩ := Graph.RaceA.mem (G := G) (hb := hb) (.inl hr)
    obtain ⟨k, hk, rfl⟩ := Check.exists_evAt (hevs _ ma)
    obtain ⟨l, hl, rfl⟩ := Check.exists_evAt (hevs _ mb)
    exact ⟨k, hk, h1.imp_right (mayseeB_iff hspec hevs hi hk).mpr, l, hl,
      h2.imp_right (mayseeB_iff hspec hevs hi hl).mpr, (raceB_iff hspec hk hl).mpr hr⟩

include hevs in
/-- Every racing read names no source and has an accepted label, when the check says so. -/
theorem racyOk_of_racyOkB (hap : ∀ m m' : Md, ModeClass.apart m m' = false)
    {ok : Lab Md X V O → Prop} {okB : Lab Md X V O → Bool}
    (hokB : ∀ l, okB l = true ↔ ok l) (h : racyOkB G evs H okB = true) :
    ∀ r, G.RacyRead hb r → G.rf r = none ∧ ∃ l, G.lab r = some l ∧ ok l := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := Check.exists_evAt (hevs _ (mem_of_has hr.1))
  have := allBelow_iff.mp h i hi
  rw [(racyReadB_iff hspec hevs hap hi).mpr hr] at this
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    Option.any_eq_true] at this
  obtain ⟨hrf, l, hl, hok⟩ := this
  exact ⟨hrf, l, hl, (hokB l).mp hok⟩

end Decide

/-! ## Graphs from lists -/

section Lists

variable {Md X V O : Type} [ModeClass Md] [DecidableEq X] {thr : List (List (Lab Md X V O))}
  {rfL coL : List (Eid × Eid)} {rs : RE Md X V O}

/-- RC11's happens-before over `rs` on a graph from lists, as rows -/
abbrev hbRows (thr : List (List (Lab Md X V O))) (rfL coL : List (Eid × Eid)) (rs : RE Md X V O) :
    List Nat :=
  ev (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events (RC11.hb rs)

/-- The closures of happens-before check. -/
abbrev hbOk (thr : List (List (Lab Md X V O))) (rfL coL : List (Eid × Eid)) (rs : RE Md X V O) :
    Bool :=
  evOk (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events (RC11.hb rs)

/-- **The rows `hbRows` are RC11's happens-before** on a well-formed graph from lists, when its
closures check (`hbOk`). -/
theorem hb_spec (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true) :
    ∀ i j, i < (mkG thr rfL coL).events.length → j < (mkG thr rfL coL).events.length →
      (bget (hbRows thr rfL coL rs) i j = true ↔
        (RC11.hb rs).den (mkG thr rfL coL) (evAt (mkG thr rfL coL).events i)
          (evAt (mkG thr rfL coL).events j)) :=
  ev_spec rfl (wfB_iff.mp hw) (coOf_iff (rfL := rfL)) (fun e he => (mem_events e).mpr he) _ hok

omit [ModeClass Md] [DecidableEq X] in
/-- Every event of a graph from lists is listed in its events. -/
theorem evs_spec : ∀ e, (mkG thr rfL coL).mem e → e ∈ (mkG thr rfL coL).events :=
  fun e he => (mem_events e).mpr he

/-- An event is a racing read when the check says so. -/
theorem racyRead_of_check (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true)
    {e : Eid} (h : anyBelow (mkG thr rfL coL).events.length (fun i =>
      decide (evAt (mkG thr rfL coL).events i = e) &&
        racyReadB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL rs) i) = true)
    (hap : ∀ m m' : Md, ModeClass.apart m m' = false := by intros; rfl) :
    (mkG thr rfL coL).RacyRead ((RC11.hb rs).den (mkG thr rfL coL)) e := by
  obtain ⟨i, hi, h⟩ := anyBelow_iff.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← h.1]
  exact (racyReadB_iff (hb_spec hw hok) evs_spec hap hi).mp h.2

/-- An event is not a racing read when the check says so. -/
theorem not_racyRead_of_check (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true)
    {e : Eid} (h : allBelow (mkG thr rfL coL).events.length (fun i =>
      !(decide (evAt (mkG thr rfL coL).events i = e) &&
        racyReadB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL rs) i)) = true)
    (hap : ∀ m m' : Md, ModeClass.apart m m' = false := by intros; rfl) :
    ¬ (mkG thr rfL coL).RacyRead ((RC11.hb rs).den (mkG thr rfL coL)) e := by
  intro hr
  obtain ⟨i, hi, rfl⟩ := Check.exists_evAt (evs_spec _ (mem_of_has hr.1))
  have := allBelow_iff.mp h i hi
  rw [(racyReadB_iff (hb_spec hw hok) evs_spec hap hi).mpr hr] at this
  simp at this

/-- Every racing read names no source and has an accepted label, when the check says so. -/
theorem racyOk_of_check {ok : Lab Md X V O → Prop} {okB : Lab Md X V O → Bool}
    (hokB : ∀ l, okB l = true ↔ ok l) (hw : wfB thr rfL coL = true)
    (hok : hbOk thr rfL coL rs = true)
    (h : racyOkB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL rs) okB = true)
    (hap : ∀ m m' : Md, ModeClass.apart m m' = false := by intros; rfl) :
    ∀ r, (mkG thr rfL coL).RacyRead ((RC11.hb rs).den (mkG thr rfL coL)) r →
      (mkG thr rfL coL).rf r = none ∧ ∃ l, (mkG thr rfL coL).lab r = some l ∧ ok l :=
  racyOk_of_racyOkB (hb_spec hw hok) evs_spec hap hokB h

/-- The threads with the label at `r` replaced by `l`. -/
def setLab {L : Type} (thr : List (List L)) (r : Eid) (l : L) : List (List L) :=
  thr.modify r.tid fun ls => ls.set r.idx l

omit [ModeClass Md] [DecidableEq X] in
/-- The labels of the graph of `setLab thr r l`: `l` at `r` if `r` has a label, the labels of
`thr` elsewhere. -/
theorem lab_setLab {r : Eid} {l : Lab Md X V O} (e : Eid) :
    (mkG (setLab thr r l) rfL coL).lab e =
      if e = r then ((mkG thr rfL coL).lab e).map (fun _ => l) else (mkG thr rfL coL).lab e := by
  obtain ⟨t, i⟩ := e
  obtain ⟨rt, ri⟩ := r
  simp only [Graph.lab, mkG, setLab, List.getElem?_modify, Eid.mk.injEq]
  cases thr[t]? with
  | none => simp
  | some ls =>
    by_cases ht : rt = t
    · subst ht
      by_cases hi : ri = i
      · subst hi
        simp only [Option.map_eq_map, Option.map_some, ↓reduceIte, Option.bind_some,
          List.getElem?_set, and_self]
        cases h : ls[ri]? with
        | none => simp [List.getElem?_eq_none_iff.mp h]
        | some a => simp [(List.getElem?_eq_some_iff.mp h).1]
      · simp [hi, Ne.symm hi]
    · simp [ht, Ne.symm ht]

omit [ModeClass Md] [DecidableEq X] in
/-- **The graph with the read value at a racing read changed is a revaluation.** -/
theorem revalAt_setLab {S : Eid → Prop} {r : Eid} {lr : Lab Md X V O}
    (hlr : (mkG thr rfL coL).lab r = some lr) (hS : S r) (v : V) :
    (mkG thr rfL coL).RevalAt S (mkG (setLab thr r (lr.setRval v)) rfL coL) := by
  refine ⟨rfl, fun _ _ => rfl, fun e => ?_⟩
  rw [lab_setLab]
  by_cases he : e = r
  · subst he
    exact .inr ⟨hS, v, by simp [hlr]⟩
  · exact .inl (by simp [he])

end Lists

end FVM.Memory.Binding.RaceVal

namespace FVM.Memory.Binding.LogicRace

open FVM FVM.Concurrency

/-! ## Updates read the last write, decided -/

section Check

variable {E Loc V Md O : Type} [DecidableEq Loc]

/-- Position `w` of the log writes `l`, decided. -/
def writeAtB (Lf : List (Ev E (Access Loc V Md))) (w : Nat) (l : Loc) : Bool :=
  match Lf[w]? with
  | some (_, .mem a) => decide (a.cell? = some l) && a.isWrite
  | _ => false

/-- `writeAtB` decides `WriteAt`. -/
theorem writeAtB_iff {Lf : List (Ev E (Access Loc V Md))} {w : Nat} {l : Loc} :
    writeAtB Lf w l = true ↔ WriteAt Lf w l := by
  unfold writeAtB WriteAt
  constructor
  · intro h
    split at h
    · rename_i x a hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨x, a, hx, h.1, h.2⟩
    · cases h
  · rintro ⟨x, a, hx, h1, h2⟩
    rw [hx]
    simp [h1, h2]

/-- The last position before `q` that writes `l`. -/
def lastW (Lf : List (Ev E (Access Loc V Md))) (l : Loc) : Nat → Option Nat
  | 0 => none
  | q + 1 => if writeAtB Lf q l then some q else lastW Lf l q

/-- `lastW` finds the write of `l` before `q` that no other write of `l` before `q` follows. -/
theorem lastW_eq {Lf : List (Ev E (Access Loc V Md))} {l : Loc} {w : Nat} (hW : WriteAt Lf w l) :
    ∀ q, w < q → (∀ r, w < r → r < q → ¬ WriteAt Lf r l) → lastW Lf l q = some w
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | q + 1, h, hn => by
    simp only [lastW]
    by_cases hq : w = q
    · subst hq
      rw [writeAtB_iff.mpr hW]; rfl
    · have hq' : ¬ WriteAt Lf q l := hn q (by omega) (by omega)
      have : writeAtB Lf q l = false := by
        cases hb : writeAtB Lf q l
        · rfl
        · exact absurd (writeAtB_iff.mp hb) hq'
      rw [this]
      exact lastW_eq hW q (by omega) fun r h1 h2 => hn r h1 (by omega)

/-- **`RfLast`, decided**: every update reads, in the graph, the last write before it. -/
def rfLastB (obs : E → Option O) (Lf : List (Ev E (Access Loc V Md))) (G : Graph Md Loc V O) :
    Bool :=
  (List.range Lf.length).all fun q =>
    match Lf[q]? with
    | some (_, .mem (.update l _ _ _)) => match lastW Lf l q with
      | some w => decide (G.rf (eidAt obs Lf q) = some (eidAt obs Lf w))
      | none => true
    | _ => true

/-- A graph's updates read the last write before them in the log when the check says so. -/
theorem rfLast_of_check {obs : E → Option O} {Lf : List (Ev E (Access Loc V Md))}
    {G : Graph Md Loc V O} (h : rfLastB obs Lf G = true) : RfLast obs Lf G := by
  intro q x l vr vw m w hq hwq hW hn
  have hlt : q < Lf.length := by
    rcases Nat.lt_or_ge q Lf.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hq; cases hq
  have := List.all_eq_true.mp h q (List.mem_range.mpr hlt)
  simp only [hq, lastW_eq hW q hwq hn, decide_eq_true_eq] at this
  exact this

end Check

end FVM.Memory.Binding.LogicRace
