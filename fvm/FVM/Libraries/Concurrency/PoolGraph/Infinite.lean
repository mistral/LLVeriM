import FVM.Libraries.Concurrency.PoolGraph.Basic
import FVM.Libraries.Concurrency.Graph.Construct
import FVM.Libraries.Concurrency.Graph.Infinite
import FVM.Libraries.Concurrency.PoolGraph.OfTrace

/-!
# The graph of a possibly infinite pool run, and graph models as run models

`poolRunGraph` (`PoolGraph.Basic`) is the graph of a run that ends: a finite list of tagged
events. A run that does not end is a stream (`Str`, the trace of a `div`), so its graph is a
possibly infinite graph (`IG`, `Graph.Infinite`). This module builds it the same way, and
connects the three views of a run: the trace base's `T`, the runs that models of runs judge
(`Run`, `PoolGraph.OfTrace`) and the graphs (docs: graph of a pool run, "Graph models as models of
runs").

* **Labels** (`evStr`, `labStr`): thread `t`'s labelled events of the stream, in order, through
  the trace base's filter on partial streams (`Str.filterMap`): the `i`-th of them is the graph's
  event `⟨t, i⟩`, as for a finite run (`evStr_ofList`: it is `evAt`).
* **Reads-from and coherence** come from the annotations, as in `poolGraph`: a write's key
  (`keyStr`), a read's named source (`src`). A read's source is the first known write, in the
  order of `Graph.events` (by thread, then by index, `Eid.LexLt`), at its location with the key it
  names (`srcStr`, through `lexLeast`); a finite run takes the first such in `Graph.events`, which
  is the same event (`find?_events`). A read that names a key no known write has gets no source in
  the possibly infinite graph, whose reads-from must point at known events; `SrcsFound` keeps the
  distinction, as `missingSrc` does for finite runs.
* **On a run that ends, it is the finite graph** (`streamIG_ofList`, `poolRunIG_ofList`):
  `streamIG (ofList L) = IG.ofGraph (poolGraph … L n)` when every event's thread is less than `n`;
  along every interleaving with the threads of the configuration reached (`Reach.poolRunIG`).
* **Graph models as run models** (`GraphModel.runModel`): a run is consistent when every read
  that names a source has one and the graph of the run is consistent as a possibly infinite
  graph (`ConsistentInf`: well formed, every well-formed closed finite prefix consistent). On a
  run that ends it is the model itself, for a prefix-closed model that reads only events
  (`GraphModel.runModel_fin`); a graph model is thus a model of runs (docs: pool,
  "Models of runs"), and of the pool's runs through `Run.ofT`.

The graph of a stream is not monotone in the stream in general: a write added later with a key
and location some earlier write has would become the first one if it lies in an earlier thread.
Such a graph is ill-formed (coherence orders writes by key, `poolGraph_wf`), and a well-formed
graph's source is the unique write with the key at the location.
-/

namespace FVM.Concurrency

open FVM Lean.Order Graph

variable {Md X V O : Type}

/-! ## The least event in thread-then-index order -/

/-- `a` comes before `b` in the order of `Graph.events`: by thread, then by index. -/
def Eid.LexLt (a b : Eid) : Prop := a.tid < b.tid ∨ (a.tid = b.tid ∧ a.idx < b.idx)

theorem Eid.lexLt_asymm {a b : Eid} (h : a.LexLt b) : ¬ b.LexLt a := by
  rcases h with h | ⟨h1, h2⟩ <;> rintro (h' | ⟨h1', h2'⟩) <;> omega

theorem exists_least_nat {Q : Nat → Prop} {n : Nat} (hn : Q n) :
    ∃ m, Q m ∧ ∀ m', Q m' → m ≤ m' := by
  have key : ∀ k n, n ≤ k → Q n → ∃ m, Q m ∧ ∀ m', Q m' → m ≤ m' := by
    intro k
    induction k with
    | zero => intro n _ hQ; exact ⟨n, hQ, fun m' _ => by omega⟩
    | succ k ih =>
      intro n hn hQ
      by_cases h : ∃ m, m < n ∧ Q m
      · obtain ⟨m, hm, hQm⟩ := h; exact ih m (by omega) hQm
      · exact ⟨n, hQ, fun m' hm' => Nat.le_of_not_lt fun hlt => h ⟨m', hlt, hm'⟩⟩
  exact key n n (Nat.le_refl n) hn

/-- A satisfiable predicate on events has a least event in thread-then-index order. -/
theorem exists_lexLeast {Q : Eid → Prop} (h : ∃ e, Q e) :
    ∃ e, Q e ∧ ∀ e', Q e' → e = e' ∨ e.LexLt e' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨t, ⟨i, hti⟩, ht⟩ := exists_least_nat (Q := fun t => ∃ i, Q ⟨t, i⟩) ⟨e.idx, he⟩
  obtain ⟨j, hj, hjl⟩ := exists_least_nat (Q := fun j => Q ⟨t, j⟩) hti
  refine ⟨⟨t, j⟩, hj, fun e' he' => ?_⟩
  rcases Nat.lt_or_eq_of_le (ht e'.tid ⟨e'.idx, he'⟩) with hlt | heq
  · exact .inr (.inl hlt)
  · have h2 := hjl e'.idx (by rw [heq]; exact he')
    rcases Nat.lt_or_eq_of_le h2 with hlt' | heq'
    · exact .inr (.inr ⟨heq, hlt'⟩)
    · left; cases e'; simp only at heq heq'; subst heq heq'; rfl

open Classical in
/-- The least event, in the order of `Graph.events`, that satisfies `Q`, if any. -/
noncomputable def lexLeast (Q : Eid → Prop) : Option Eid :=
  if h : ∃ e, Q e then some (Classical.choose (exists_lexLeast h)) else none

theorem lexLeast_eq_some {Q : Eid → Prop} {w : Eid} (hw : Q w)
    (hl : ∀ e', Q e' → w = e' ∨ w.LexLt e') : lexLeast Q = some w := by
  unfold lexLeast
  split
  · rename_i h
    obtain ⟨hc, hcl⟩ := Classical.choose_spec (exists_lexLeast h)
    congr 1
    rcases hcl w hw with h1 | h1
    · exact h1
    · rcases hl _ hc with h2 | h2
      · exact h2.symm
      · exact absurd h2 (Eid.lexLt_asymm h1)
  · rename_i h; exact absurd ⟨w, hw⟩ h

theorem lexLeast_eq_none {Q : Eid → Prop} (h : ∀ e, ¬ Q e) : lexLeast Q = none := by
  unfold lexLeast
  split
  · rename_i h'; obtain ⟨e, he⟩ := h'; exact absurd he (h e)
  · rfl

theorem lexLeast_spec {Q : Eid → Prop} {w : Eid} (h : lexLeast Q = some w) : Q w := by
  unfold lexLeast at h
  split at h
  · rename_i h'; cases h; exact (Classical.choose_spec (exists_lexLeast h')).1
  · cases h

theorem lexLeast_congr {Q Q' : Eid → Prop} (h : ∀ e, Q e ↔ Q' e) : lexLeast Q = lexLeast Q' := by
  have : Q = Q' := funext fun e => propext (h e)
  rw [this]

/-- In a list sorted in thread-then-index order, `find?` returns the least element passing. -/
theorem find?_of_pairwise {l : List Eid} (hl : l.Pairwise Eid.LexLt) {q : Eid → Bool} {w : Eid}
    (h : l.find? q = some w) : ∀ w' ∈ l, q w' = true → w = w' ∨ w.LexLt w' := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    intro w' hw' hq
    cases ha : q a
    · simp only [List.find?_cons, ha] at h
      rcases List.mem_cons.mp hw' with rfl | hw'
      · rw [ha] at hq; cases hq
      · exact ih hl.2 h w' hw' hq
    · simp only [List.find?_cons, ha, Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact .inl rfl
      · exact .inr (hl.1 w' hw')

/-- A graph's events are listed in thread-then-index order. -/
theorem events_pairwise (G : Graph Md X V O) : G.events.Pairwise Eid.LexLt := by
  unfold Graph.events
  rw [List.pairwise_flatMap]
  refine ⟨fun t _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => .inr ⟨rfl, h⟩
  · refine List.pairwise_lt_range.imp fun h a ha b hb => ?_
    simp only [List.mem_map] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    exact .inl h

/-- **The first event of a graph passing a test is the least member passing it.** -/
theorem find?_events (G : Graph Md X V O) (q : Eid → Bool) :
    G.events.find? q = lexLeast (fun w => G.mem w ∧ q w = true) := by
  cases h : G.events.find? q with
  | none =>
    symm
    apply lexLeast_eq_none
    rintro w ⟨hm, hq⟩
    exact List.find?_eq_none.mp h w ((mem_events w).mpr hm) hq
  | some w =>
    symm
    refine lexLeast_eq_some ⟨(mem_events w).mp (List.mem_of_find?_eq_some h),
      List.find?_some h⟩ ?_
    rintro w' ⟨hm', hq'⟩
    exact find?_of_pairwise (events_pairwise G) h w' ((mem_events w').mpr hm') hq'

/-! ## A finite graph that `IG.ofGraph` keeps well formed -/

/-- A source that is a member is kept by `IG.ofGraph`. -/
theorem IG.ofGraph_rf {H : Graph Md X V O} {r w : Eid} (h : H.rf r = some w) (hr : H.mem r)
    (hw : H.mem w) : (IG.ofGraph H).rf r = some w := by
  simp only [IG.ofGraph]
  split
  · exact h
  · rename_i hn; exact absurd ⟨hr, w, h, hw⟩ hn

/-- A source that is not a member is dropped by `IG.ofGraph`. -/
theorem IG.ofGraph_rf_none {H : Graph Md X V O} {r : Eid} (h : ∀ w, H.rf r = some w → ¬ H.mem w) :
    (IG.ofGraph H).rf r = none := by
  simp only [IG.ofGraph]
  split
  · rename_i hc; obtain ⟨-, w, hw, hm⟩ := hc; exact absurd hm (h w hw)
  · rfl

/-- **A finite graph is well formed when its possibly infinite image is** and its reads-from and
coherence relate members only (`IG.ofGraph` drops a source that is not a member). -/
theorem wf_of_ofGraph {H : Graph Md X V O} (hW : (IG.ofGraph H).Wf)
    (hrf : ∀ r w, H.rf r = some w → H.mem r ∧ H.mem w)
    (hco : ∀ a b, H.co a b → H.mem a ∧ H.mem b) : H.Wf := by
  have hlab : ∀ e, (IG.ofGraph H).lab e.tid e.idx = H.lab e := fun _ => rfl
  have has : ∀ p e, (IG.ofGraph H).Has p e ↔ H.has p e := fun p e => by
    simp only [IG.Has, Graph.has, hlab]
  have sl : ∀ a b, (IG.ofGraph H).SameLoc a b ↔ H.sameLoc a b := fun a b => by
    simp only [IG.SameLoc, Graph.sameLoc, Graph.loc?, hlab]
  have hrf' : ∀ r w, H.rf r = some w → (IG.ofGraph H).rf r = some w := fun r w h =>
    IG.ofGraph_rf h (hrf r w h).1 (hrf r w h).2
  have hco' : ∀ a b, H.co a b → (IG.ofGraph H).co a b := fun a b h => ⟨h, hco a b h⟩
  refine ⟨fun r w h => ?_, fun a b h => ?_, fun a h => hW.co_irrefl a (hco' a a h),
    fun a b c h1 h2 => (hW.co_trans a b c (hco' a b h1) (hco' b c h2)).1,
    fun a b ha hb hs hne => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hW.rf_dom r w (hrf' r w h)
    exact ⟨(has _ _).mp h1, (has _ _).mp h2, (sl _ _).mp h3⟩
  · obtain ⟨h1, h2, h3⟩ := hW.co_dom a b (hco' a b h)
    exact ⟨(has _ _).mp h1, (has _ _).mp h2, (sl _ _).mp h3⟩
  · rcases hW.co_total a b ((has _ _).mpr ha) ((has _ _).mpr hb) ((sl _ _).mpr hs) hne with h | h
    · exact .inl h.1
    · exact .inr h.1

/-! ## The graph of a stream of tagged events -/

section Stream

variable {P K : Type} (lab : P → Option (Lab Md X V O))

/-- Thread `t`'s labelled events, as a partial map on tagged events. -/
def selLab (t : Nat) (q : Nat × P) : Option P :=
  if q.1 = t ∧ (lab q.2).isSome = true then some q.2 else none

/-- **Thread `t`'s labelled events of a stream**, in order: index `i` is the run's event behind
the graph's event `⟨t, i⟩`. -/
noncomputable def evStr (s : Str (Nat × P)) (t : Nat) : Str P := Str.filterMap (selLab lab t) s

/-- The labels of the graph of a stream. -/
noncomputable def labStr (s : Str (Nat × P)) : PG (Lab Md X V O) :=
  fun t i => (evStr lab s t i).bind lab

/-- The coherence key of the graph's event `e`, if the run's event behind it carries one. -/
noncomputable def keyStr (key : P → Option K) (s : Str (Nat × P)) (e : Eid) : Option K :=
  (evStr lab s e.tid e.idx).bind key

/-- The location of the graph's event `e`, if it has one. -/
noncomputable def locStr (s : Str (Nat × P)) (e : Eid) : Option X :=
  (labStr lab s e.tid e.idx).bind Lab.loc?

/-- `e` is a known write. -/
def IsWAt (l : PG (Lab Md X V O)) (e : Eid) : Prop := ∃ x, l e.tid e.idx = some x ∧ x.isW = true

/-- **The source of the read `r`**: the least known write, in thread-then-index order, at its
location whose key is the one the read names. -/
noncomputable def srcStr (src key : P → Option K) (s : Str (Nat × P)) (r : Eid) : Option Eid :=
  match (evStr lab s r.tid r.idx).bind src with
  | none => none
  | some k => lexLeast fun w =>
      IsWAt (labStr lab s) w ∧ locStr lab s w = locStr lab s r ∧ keyStr lab key s w = some k

theorem evStr_lab {s : Str (Nat × P)} {t i : Nat} {q : P} (h : evStr lab s t i = some q) :
    (lab q).isSome = true := by
  obtain ⟨n, l, _, hq⟩ := Str.filterMap_apply.mp h
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hq)
  unfold selLab at hp
  split at hp
  · rename_i hc; cases hp; exact hc.2
  · cases hp

theorem known_of_evStr {s : Str (Nat × P)} {e : Eid} {q : P} (h : evStr lab s e.tid e.idx = some q)
    :
    KnownAt (labStr lab s) e := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (evStr_lab lab h)
  exact ⟨x, by simp only [labStr, h, Option.bind_some, hx]⟩

variable [LT K]

/-- **The graph of a stream of tagged events**: labels from `lab`, reads-from from the sources the
reads name (`srcStr`), coherence by key among the writes of a location. -/
noncomputable def streamIG (src key : P → Option K) (s : Str (Nat × P)) : IG Md X V O where
  lab := labStr lab s
  rf := srcStr lab src key s
  co a b := IsWAt (labStr lab s) a ∧ IsWAt (labStr lab s) b ∧
    (∃ x, locStr lab s a = some x ∧ locStr lab s b = some x) ∧
    ∃ ka kb, keyStr lab key s a = some ka ∧ keyStr lab key s b = some kb ∧ ka < kb
  rf_dom r w h := by
    unfold srcStr at h
    split at h
    · cases h
    · rename_i k hk
      obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨⟨x, hx, -⟩, -, -⟩ := lexLeast_spec h
      exact ⟨known_of_evStr lab hq, x, hx⟩
  co_dom a b h := ⟨let ⟨x, hx, _⟩ := h.1; ⟨x, hx⟩, let ⟨x, hx, _⟩ := h.2.1; ⟨x, hx⟩⟩

/-- Every read that names a source has one: a read naming a key no known write at its location
carries makes the run inconsistent, as `missingSrc` makes the finite graph ill-formed. -/
def SrcsFound (src key : P → Option K) (s : Str (Nat × P)) : Prop :=
  ∀ r k, (evStr lab s r.tid r.idx).bind src = some k → (srcStr lab src key s r).isSome = true

/-! ### On a run that ends -/

theorem filterMap_selLab (t : Nat) (L : List (Nat × P)) :
    L.filterMap (selLab lab t) =
      ((Concurrency.projThr Prod.fst L t).filter fun q => (lab q.2).isSome).map Prod.snd := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    simp only [List.filterMap_cons, Concurrency.projThr, List.filter_cons] at ih ⊢
    by_cases h1 : q.1 = t <;> cases h2 : (lab q.2).isSome <;> simp [selLab, h1, h2, ih]

/-- On a finite run, the stream's labelled events are those `evAt` reads. -/
theorem evStr_ofList (L : List (Nat × P)) (e : Eid) :
    evStr lab (Str.ofList L) e.tid e.idx = evAt lab L e := by
  rw [evStr, Str.filterMap_ofList, Str.ofList_apply, filterMap_selLab, evAt,
    List.getElem?_map]

omit [LT K] in
theorem evAt_of_le {L : List (Nat × P)} {n : Nat} (hn : ∀ q ∈ L, q.1 < n) {e : Eid}
    (he : n ≤ e.tid) : evAt lab L e = none := by
  have : Concurrency.projThr Prod.fst L e.tid = [] := List.filter_eq_nil_iff.mpr fun q hq => by
    have := hn q hq; simp only [beq_iff_eq]; omega
  simp [evAt, this]

omit [LT K] in
theorem poolGraph_lab [DecidableEq K] [DecidableEq X] [LT K] (src key : P → Option K)
    (L : List (Nat × P)) {n : Nat} (hn : ∀ q ∈ L, q.1 < n) (e : Eid) :
    (poolGraph lab src key L n).lab e = labStr lab (Str.ofList L) e.tid e.idx := by
  rw [labStr, evStr_ofList]
  by_cases he : e.tid < n
  · exact lab_evAt lab L n _ _ e he
  · rw [evAt_of_le lab hn (Nat.le_of_not_lt he)]
    simp [Graph.lab, poolGraph, poolLabels, LabRun.graph, he]

variable [DecidableEq K] [DecidableEq X]

/-- **On a run that ends, the graph of the stream is the finite graph**, over any number of
threads greater than every thread of the run. -/
theorem streamIG_ofList (src key : P → Option K) (L : List (Nat × P)) {n : Nat}
    (hn : ∀ q ∈ L, q.1 < n) :
    streamIG lab src key (Str.ofList L) = IG.ofGraph (poolGraph lab src key L n) := by
  have hl : ∀ e, (poolLabels lab L n).lab e = labStr lab (Str.ofList L) e.tid e.idx :=
    poolGraph_lab lab src key L hn
  have hk : ∀ e, keyAt lab key L e = keyStr lab key (Str.ofList L) e := fun e => by
    rw [keyAt, keyStr, evStr_ofList]
  have hw : ∀ e, (poolLabels lab L n).isW e ↔ IsWAt (labStr lab (Str.ofList L)) e := fun e => by
    simp only [Graph.isW, Graph.has, IsWAt, hl]
  have hloc : ∀ e, (poolLabels lab L n).loc? e = locStr lab (Str.ofList L) e := fun e => by
    simp only [Graph.loc?, locStr, hl]
  have hmem : ∀ e, IsWAt (labStr lab (Str.ofList L)) e → (poolLabels lab L n).mem e :=
    fun e h => mem_of_has ((hw e).mpr h)
  refine IG.ext' ?_ ?_ ?_
  · funext t i; exact (hl ⟨t, i⟩).symm
  · funext r
    simp only [IG.ofGraph]
    show srcStr lab src key (Str.ofList L) r = _
    have hrf : (poolGraph lab src key L n).rf r = srcOf lab src key L n r := rfl
    rw [hrf]
    unfold srcStr srcOf
    rw [evStr_ofList]
    cases hkr : (evAt lab L r).bind src with
    | none => simp
    | some k =>
      obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.mp hkr
      have hmr : (poolLabels lab L n).mem r := by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (evStr_lab lab ((evStr_ofList lab L r).trans
            hq))
        have : (poolLabels lab L n).lab r = some x := by
          rw [hl, labStr, evStr_ofList, hq, Option.bind_some, hx]
        exact mem_of_lab this
      have hQ : ∀ w, ((poolLabels lab L n).mem w ∧
          (Option.any Lab.isW ((poolLabels lab L n).lab w) &&
            (poolLabels lab L n).loc? w == (poolLabels lab L n).loc? r &&
            keyAt lab key L w == some k) = true) ↔
          (IsWAt (labStr lab (Str.ofList L)) w ∧
            locStr lab (Str.ofList L) w = locStr lab (Str.ofList L) r ∧
            keyStr lab key (Str.ofList L) w = some k) := fun w => by
        simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, hloc, hk]
        constructor
        · rintro ⟨-, ⟨⟨x, hx, hxw⟩, hlw⟩, hkw⟩
          exact ⟨⟨x, (hl w).symm.trans hx, hxw⟩, hlw, hkw⟩
        · rintro ⟨⟨x, hx, hxw⟩, hlw, hkw⟩
          exact ⟨hmem w ⟨x, hx, hxw⟩, ⟨⟨x, (hl w).trans hx, hxw⟩, hlw⟩, hkw⟩
      simp only
      rw [find?_events, lexLeast_congr hQ]
      cases hL : lexLeast fun w => IsWAt (labStr lab (Str.ofList L)) w ∧
          locStr lab (Str.ofList L) w = locStr lab (Str.ofList L) r ∧
          keyStr lab key (Str.ofList L) w = some k with
      | none =>
        simp only [Option.getD_none]
        split
        · rename_i hc
          obtain ⟨-, w, hw, hmw⟩ := hc
          cases hw
          exact absurd hmw (missingSrc_not_mem lab L n (fun _ => none) (fun _ _ => False))
        · rfl
      | some w =>
        have hmw := hmem w (lexLeast_spec hL).1
        simp only [Option.getD_some]
        split
        · rfl
        · rename_i hc; exact absurd ⟨hmr, w, rfl, hmw⟩ hc
  · funext a b
    apply propext
    show _ ↔ ((poolLabels lab L n).isW a ∧ (poolLabels lab L n).isW b ∧
      (poolLabels lab L n).sameLoc a b ∧ ∃ ka kb, keyAt lab key L a = some ka ∧
        keyAt lab key L b = some kb ∧ ka < kb) ∧ (poolLabels lab L n).mem a ∧
      (poolLabels lab L n).mem b
    simp only [Graph.sameLoc, hw, hloc, hk]
    constructor
    · rintro ⟨ha, hb, hs, hkk⟩; exact ⟨⟨ha, hb, hs, hkk⟩, hmem a ha, hmem b hb⟩
    · rintro ⟨h, -, -⟩; exact h

end Stream

/-! ## The graph of a pool run, finite or infinite -/

section Pool

variable {E K : Type} [LT K]

/-- **The graph of a possibly infinite pool run** over a logging memory: the stream's events
labelled by `PoolEv.lab`, reads-from and coherence from the sources and keys the accesses' modes
carry (`poolRunGraph` for a run that ends). -/
noncomputable def poolRunIG (obs : E → Option O) (rsrc wkey : Md → Option K)
    (s : Str (Ev E (Access X V Md))) : IG Md X V O :=
  streamIG (PoolEv.lab obs) (PoolEv.src rsrc) (PoolEv.key wkey) (s.map numEv)

theorem Str.map_ofList {α β : Type} (f : α → β) (L : List α) :
    (Str.ofList L).map f = Str.ofList (L.map f) := by
  rw [Str.ofList, Str.map_prepend]; rfl

variable [DecidableEq K] [DecidableEq X]

/-- **On a run that ends, the graph of the pool run is `poolRunGraph`'s.** -/
theorem poolRunIG_ofList (obs : E → Option O) (rsrc wkey : Md → Option K)
    (L : List (Ev E (Access X V Md))) {n : Nat} (hn : ∀ q ∈ numLog L, q.1 < n) :
    poolRunIG obs rsrc wkey (Str.ofList L) = IG.ofGraph (poolRunGraph obs rsrc wkey L n) := by
  rw [poolRunIG, Str.map_ofList]
  exact streamIG_ofList _ _ _ _ hn

/-- Along every interleaving, with the threads of the configuration reached. -/
theorem Reach.poolRunIG {σ μ ε C R : Type} {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E (Access X V Md))} (h : Reach p po k₀ l k)
    (obs : E → Option O) (rsrc wkey : Md → Option K) :
    poolRunIG obs rsrc wkey (Str.ofList l) =
      IG.ofGraph (poolRunGraph obs rsrc wkey l k.width) :=
  poolRunIG_ofList obs rsrc wkey l h.numLog_tags_lt

/-- **A graph model as a model of runs**: a run, finite or infinite, is
consistent when every read that names a source has one and the graph of the run is consistent as
a possibly infinite graph (`ConsistentInf`). Through `Run.ofT` it judges the pool's runs, which
end or diverge. -/
def GraphModel.runModel (m : GraphModel Md X V O) (obs : E → Option O)
    (rsrc wkey : Md → Option K) : RunModel (Ev E (Access X V Md)) := fun ρ =>
  SrcsFound (PoolEv.lab obs) (PoolEv.src rsrc) (PoolEv.key wkey) (ρ.toStr.map numEv) ∧
    ConsistentInf m.cons (poolRunIG obs rsrc wkey ρ.toStr)

/-- **On a run that ends, the run model is the graph model** on `poolRunGraph`, for a
prefix-closed model that reads only events. -/
theorem GraphModel.runModel_fin (m : GraphModel Md X V O) [m.PrefixClosed]
    (hext : ReadsEvents m.cons) (obs : E → Option O) (rsrc wkey : Md → Option K)
    (L : List (Ev E (Access X V Md))) {n : Nat} (hn : ∀ q ∈ numLog L, q.1 < n) :
    m.runModel obs rsrc wkey (.fin L) ↔
      (poolRunGraph obs rsrc wkey L n).Wf ∧ m.cons (poolRunGraph obs rsrc wkey L n) := by
  have hG := poolRunIG_ofList obs rsrc wkey L hn
  have hrfG : ∀ r, srcStr (PoolEv.lab obs) (PoolEv.src rsrc) (PoolEv.key wkey)
      (Str.ofList (L.map numEv)) r =
        (IG.ofGraph (poolRunGraph obs rsrc wkey L n)).rf r := fun r => by
    have := congrFun (congrArg IG.rf hG) r
    rwa [poolRunIG, Str.map_ofList] at this
  have hpc : ∀ (G : Graph Md X V O) (k : Nat → Nat), G.Wf → G.PorfClosed k → m.cons G →
      m.cons (G.restrict k) := fun G k hW hk hc => GraphModel.PrefixClosed.restrict G k hW hk hc
  have hsrc : ∀ r k, (evAt (PoolEv.lab obs) (numLog L) r).bind (PoolEv.src rsrc) = some k →
      ∃ w, (poolRunGraph obs rsrc wkey L n).rf r = some w := fun r k hk => by
    show ∃ w, srcOf _ _ _ (numLog L) n r = some w
    unfold srcOf
    rw [hk]
    exact ⟨_, rfl⟩
  simp only [GraphModel.runModel, Run.toStr, hG, Str.map_ofList]
  constructor
  · rintro ⟨hs, hc⟩
    have hW : (poolRunGraph obs rsrc wkey L n).Wf := by
      refine wf_of_ofGraph hc.1 (fun r w h => ?_) (fun a b h => ⟨mem_of_has h.1, mem_of_has h.2.1⟩)
      have h' : srcOf (PoolEv.lab obs) (PoolEv.src rsrc) (PoolEv.key wkey) (numLog
          L) n r = some w := h
      unfold srcOf at h'
      split at h'
      · cases h'
      · rename_i k hk
        obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.mp hk
        have hmr := mem_of_evAt (PoolEv.lab obs) hn hq
        rcases srcOf_spec (PoolEv.lab obs) h with ⟨hw, -⟩ | rfl
        · exact ⟨hmr, mem_of_has hw⟩
        · exfalso
          have hfound := hs r k (by rw [evStr_ofList]; exact hk)
          rw [hrfG, IG.ofGraph_rf_none fun w hw hm => ?_] at hfound
          · cases hfound
          · rw [h] at hw; cases hw
            exact missingSrc_not_mem (PoolEv.lab obs) (numLog L) n (fun _ => none) (fun _ _ =>
                False) hm
    exact ⟨hW, (consistentInf_ofGraph m.cons hpc hext _ hW).mp hc⟩
  · rintro ⟨hW, hc⟩
    refine ⟨fun r k hk => ?_, (consistentInf_ofGraph m.cons hpc hext _ hW).mpr hc⟩
    rw [evStr_ofList] at hk
    obtain ⟨w, hw⟩ := hsrc r k hk
    obtain ⟨hr, hw', -⟩ := hW.rf_dom r w hw
    rw [hrfG, IG.ofGraph_rf hw (mem_of_has hr) (mem_of_has hw')]
    rfl

end Pool

end FVM.Concurrency
