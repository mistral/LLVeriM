import FVM.Libraries.Concurrency.PoolGraph.Basic
import FVM.Libraries.Concurrency.Graph.Ext

/-!
# The graph of a pool run extended by one entry

A decoder extends a partial run one event at a time, choosing the event's annotations: a read's
source key, a write's coherence key. This module says what that does to the graph of the run read
off the annotations (`poolGraph`), so that a property of graphs extended by one event (`Graph.snoc`,
`Graph.Ext`) transfers to logs (docs: graph of a pool run, "The graph of a growing log").

* `numThr L`: the threads a log's events use, one more than the largest tag; the graph of a log is
  taken over them.
* `poolGraph_snoc`: appending an entry of thread `t` whose label is `l` appends `l` to thread `t`
  of a well-formed graph. Its source is the write at its location carrying the key it names (or
  none, if it names none), and a write is coherence-last at its location when its key exceeds the
  keys of the writes there. A key no write of the log has would make the graph ill-formed
  (`not_wf_of_srcOf_missing`); with keys ordered strictly, the keys of a well-formed graph's writes
  at one location are distinct, so each read's source is determined.
* `poolGraph_rekey`: keys given to the keyless writes of a well-formed graph's run keep the graph,
  so a memory that keys every write reaches the graphs of runs with keyless writes.
* Appending to a run keeps the event behind each event of its graph and its key
  (`evAt_append_of_mem`, `keyAt_append_of_mem`); a write of the graph carries the key of a writing
  entry (`keyAt_of_isW`).
-/

namespace FVM.Concurrency

open Graph

variable {Md X V O : Type}

/-! ## The threads a log uses -/

section Nthr

variable {P : Type}

/-- The threads a log's events use: one more than the largest tag (`0` for an empty log). -/
def numThr (L : List (Nat × P)) : Nat := (L.map (·.1 + 1)).foldr max 0

theorem foldr_max_eq (l : List Nat) (b : Nat) : l.foldr max b = max (l.foldr max 0) b := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, ih]; omega

theorem lt_nthr {L : List (Nat × P)} {q : Nat × P} (h : q ∈ L) : q.1 < numThr L := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    simp only [numThr, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- Logs with the same tags, in order, use the same threads. -/
theorem nthr_congr {P' : Type} {L : List (Nat × P)} {L' : List (Nat × P')}
    (h : L.map Prod.fst = L'.map Prod.fst) : numThr L = numThr L' := by
  have e : ∀ {Q : Type} (M : List (Nat × Q)), M.map (·.1 + 1) = (M.map Prod.fst).map (· + 1) :=
    fun M => by simp only [List.map_map]; rfl
  simp only [numThr, e, h]

theorem nthr_snoc (L : List (Nat × P)) (q : Nat × P) : numThr (L ++ [q]) = max (numThr L) (q.1 + 1) :=
    by
  simp only [numThr, List.map_append, List.foldr_append, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil]
  rw [foldr_max_eq]; omega

/-- A thread beyond the log's has no event. -/
theorem proj_ge_nthr {L : List (Nat × P)} {u : Nat} (h : numThr L ≤ u) :
    Concurrency.projThr Prod.fst L u = [] :=
  List.filter_eq_nil_iff.mpr fun q hq => by have := lt_nthr hq; simp; omega

end Nthr

/-! ## One entry appended -/

section Snoc

variable {P K : Type} (lab : P → Option (Lab Md X V O))

theorem thr_poolLabels (L : List (Nat × P)) (n u : Nat) :
    (poolLabels lab L n).thr[u]?.getD [] =
      if u < n then (Concurrency.projThr Prod.fst L u).filterMap (lab ·.2) else [] := by
  simp only [poolLabels, LabRun.graph]
  split
  · rename_i h; simp [List.getElem?_range h, labelRun_proj]
  · rename_i h; simp [List.getElem?_eq_none (by simpa using h : (List.range n).length ≤ u)]

/-- Over the threads the log uses, thread `u`'s labels are its entries' labels. -/
theorem thr_poolLabels_nthr (L : List (Nat × P)) (u : Nat) :
    (poolLabels lab L (numThr L)).thr[u]?.getD [] = (Concurrency.projThr Prod.fst L u).filterMap (lab
        ·.2) := by
  rw [thr_poolLabels]
  split
  · rfl
  · rw [proj_ge_nthr (by omega)]; rfl

theorem len_poolLabels (L : List (Nat × P)) (u : Nat) :
    (poolLabels lab L (numThr L)).len u =
      ((Concurrency.projThr Prod.fst L u).filter fun q => (lab q.2).isSome).length := by
  rw [len_eq, thr_poolLabels_nthr, List.length_filterMap_eq_countP, List.countP_eq_length_filter]

variable {L : List (Nat × P)} {t : Nat} {p : P} {l : Lab Md X V O}

theorem proj_snoc (L : List (Nat × P)) (t : Nat) (p : P) (u : Nat) :
    Concurrency.projThr Prod.fst (L ++ [(t, p)]) u =
      Concurrency.projThr Prod.fst L u ++ if u = t then [(t, p)] else [] := by
  by_cases h : u = t
  · subst h; simp [proj_snoc_self Prod.fst L (u, p)]
  · simp [h, proj_snoc_other Prod.fst L (t, p) (Ne.symm h)]

/-- **The run's event behind each graph event**, after an entry with a label is appended: the new
entry behind the next event of its thread, the old ones elsewhere. -/
theorem evAt_snoc (hl : lab p = some l) (e : Eid) :
    evAt lab (L ++ [(t, p)]) e =
      if e = (poolLabels lab L (numThr L)).next t then some p else evAt lab L e := by
  obtain ⟨u, i⟩ := e
  simp only [evAt, Graph.next, len_poolLabels, Eid.mk.injEq]
  rw [proj_snoc]
  by_cases hu : u = t
  · subst hu
    simp only [↓reduceIte, true_and, List.filter_append, List.filter_cons, hl, Option.isSome_some,
      List.filter_nil]
    rcases Nat.lt_trichotomy i ((Concurrency.projThr Prod.fst L u).filter fun q => (lab
        q.2).isSome).length
      with h | h | h
    · rw [List.getElem?_append_left h]; simp [Nat.ne_of_lt h]
    · subst h; simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
      simp [Nat.ne_of_gt h]
  · simp [hu]

/-- **The labels of the extended log's graph are those of the graph extended by `l`.** -/
theorem thr_poolLabels_snoc (hl : lab p = some l) :
    (poolLabels lab (L ++ [(t, p)]) (numThr (L ++ [(t, p)]))).thr =
      ((poolLabels lab L (numThr L)).snoc t l none).thr := by
  apply List.ext_getElem?
  intro u
  have h1 : ∀ (G : Graph Md X V O) (v : Nat), G.thr[v]? = if v < G.thr.length then
      some (G.thr[v]?.getD []) else none := fun G v => by
    split
    · rename_i h; simp [List.getElem?_eq_getElem h]
    · rename_i h; exact List.getElem?_eq_none (by omega)
  rw [h1, h1 ((poolLabels lab L (numThr L)).snoc t l none)]
  have hlen1 : (poolLabels lab (L ++ [(t, p)]) (numThr (L ++ [(t, p)]))).thr.length =
      max (numThr L) (t + 1) := by simp [poolLabels, LabRun.graph, nthr_snoc]
  have hlen2 : ((poolLabels lab L (numThr L)).snoc t l none).thr.length =
      max (numThr L) (t + 1) := by simp [Graph.snoc, snocThr, poolLabels, LabRun.graph]
  rw [hlen1, hlen2]
  split
  · congr 1
    rw [thr_snoc, thr_poolLabels_nthr, thr_poolLabels_nthr, proj_snoc, List.filterMap_append]
    by_cases hu : u = t
    · simp [hu, hl]
    · simp [hu]
  · rfl

theorem lab_poolLabels_snoc (hl : lab p = some l) (e : Eid) :
    (poolLabels lab (L ++ [(t, p)]) (numThr (L ++ [(t, p)]))).lab e =
      if e = (poolLabels lab L (numThr L)).next t then some l else (poolLabels lab L (numThr
          L)).lab e := by
  rw [show (poolLabels lab (L ++ [(t, p)]) (numThr (L ++ [(t, p)]))).lab e =
    ((poolLabels lab L (numThr L)).snoc t l none).lab e by unfold Graph.lab; rw [thr_poolLabels_snoc
        lab hl]]
  exact lab_snoc e

end Snoc

/-! ## The graph of the extended log -/

section Graph

variable {P K : Type} [LT K] [DecidableEq K] [DecidableEq X] (lab : P → Option (Lab Md X V O))
  (src key : P → Option K)

/-- In a well-formed graph of a run, a read's source is a write at its location carrying the key
the read names. -/
theorem srcOf_of_wf {L : List (Nat × P)} {n : Nat} (hW : (poolGraph lab src key L n).Wf)
    {r w : Eid} (h : srcOf lab src key L n r = some w) :
    (poolGraph lab src key L n).isW w ∧
      (poolGraph lab src key L n).loc? w = (poolGraph lab src key L n).loc? r ∧
      keyAt lab key L w = (evAt lab L r).bind src :=
  (srcOf_spec lab h).resolve_right fun hm => not_wf_of_srcOf_missing lab (hm ▸ h) hW

/-- **In a well-formed graph of a run, the writes at one location carry distinct keys**:
coherence orders them by key, and is total on them. -/
theorem key_inj_of_wf (hirr : ∀ k : K, ¬ k < k) {L : List (Nat × P)} {n : Nat}
    (hW : (poolGraph lab src key L n).Wf) {a b : Eid} (ha : (poolGraph lab src key L n).isW a)
    (hb : (poolGraph lab src key L n).isW b)
    (hab : (poolGraph lab src key L n).sameLoc a b) (hk : keyAt lab key L a = keyAt lab key L b) :
    a = b := by
  refine Classical.byContradiction fun hne => ?_
  rcases hW.co_total a b ha hb hab hne with ⟨-, -, -, ka, kb, h1, h2, h3⟩ | ⟨-, -, -, ka, kb, h1,
      h2, h3⟩
  · rw [hk, h2] at h1; cases h1; exact hirr _ h3
  · rw [hk, h1] at h2; cases h2; exact hirr _ h3

/-- **The labels of a run's graph are labels of the run's entries.** -/
theorem lab_poolGraph_mem {L : List (Nat × P)} {n : Nat} {a : Eid} {l : Lab Md X V O}
    (h : (poolGraph lab src key L n).lab a = some l) : ∃ q ∈ L, lab q.2 = some l := by
  have hm : l ∈ (poolGraph lab src key L n).thr[a.tid]?.getD [] := by
    rw [Graph.lab_getD] at h; exact List.mem_of_getElem? h
  have : l ∈ (poolLabels lab L n).thr[a.tid]?.getD [] := hm
  rw [thr_poolLabels] at this
  split at this
  · obtain ⟨q, hq, hl⟩ := List.mem_filterMap.mp this
    exact ⟨q, (List.mem_filter.mp hq).1, hl⟩
  · cases this

/-- **In a well-formed graph of a run, a write that carries no key is the only write at its
location**: coherence is total on the writes at a location, and orders them by key. -/
theorem eq_of_keyless {L : List (Nat × P)} {n : Nat} (hW : (poolGraph lab src key L n).Wf)
    {w w' : Eid} (hw : (poolGraph lab src key L n).isW w) (hk : keyAt lab key L w = none)
    (hw' : (poolGraph lab src key L n).isW w') (hs : (poolGraph lab src key L n).sameLoc w w') :
    w' = w := by
  refine Classical.byContradiction fun hne => ?_
  rcases hW.co_total w w' hw hw' hs (Ne.symm hne) with ⟨-, -, -, _, _, h, -⟩ | ⟨-, -, -, _, _, -, h,
      -⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h

/-- The graph of the empty run has no event. -/
theorem poolGraph_nil_mem (n : Nat) (e : Eid) :
    ¬ (poolGraph lab src key ([] : List (Nat × P)) n).mem e := by
  simp [Graph.mem, Graph.lab, poolGraph, poolLabels, LabRun.graph, labelRun, LabRun.proj]
  intro _ _ _ h; simp [h]

/-- The graph of the empty run is well formed. -/
theorem poolGraph_nil_wf (n : Nat) : (poolGraph lab src key ([] : List (Nat × P)) n).Wf where
  rf_dom r w h := by simp [poolGraph, srcOf, evAt] at h
  co_dom a _ h := absurd (mem_of_has h.1) (poolGraph_nil_mem lab src key n a)
  co_irrefl a h := absurd (mem_of_has h.1) (poolGraph_nil_mem lab src key n a)
  co_trans a _ _ h := absurd (mem_of_has h.1) (poolGraph_nil_mem lab src key n a)
  co_total a _ ha := absurd (mem_of_has ha) (poolGraph_nil_mem lab src key n a)

/-- `find?` returns the only element that passes. -/
theorem find?_eq_of_unique {α : Type} {f : α → Bool} {l : List α} {w : α} (hw : w ∈ l)
    (hf : f w = true) (hu : ∀ x ∈ l, f x = true → x = w) : l.find? f = some w := by
  cases h : l.find? f with
  | none => exact absurd hf (by simpa using List.find?_eq_none.mp h w hw)
  | some x => rw [hu x (List.mem_of_find?_eq_some h) (List.find?_some h)]

variable {L : List (Nat × P)} {t : Nat} {p : P} {l : Lab Md X V O}

omit [DecidableEq X] in
/-- A write has a location. -/
theorem loc_isSome_of_isW {G : Graph Md X V O} {e : Eid} (h : G.isW e) : (G.loc? e).isSome := by
  obtain ⟨l, hl, hW⟩ := h
  simp only [Graph.loc?, hl, Option.bind_some]
  cases l <;> simp_all [Lab.isW, Lab.loc?]

variable {L : List (Nat × P)} {t : Nat} {p : P} {l : Lab Md X V O}

local notation "PL" => poolLabels lab L (numThr L)
local notation "PL'" => poolLabels lab (L ++ [(t, p)]) (numThr (L ++ [(t, p)]))

omit [LT K] [DecidableEq K] [DecidableEq X] in
theorem isW_snoc_ne (hl : lab p = some l) {e : Eid} (he : e ≠ (PL).next t) : (PL').isW e ↔ (PL).isW
    e := by
  simp only [Graph.isW, Graph.has, lab_poolLabels_snoc lab hl, he, ↓reduceIte]

omit [LT K] [DecidableEq K] [DecidableEq X] in
theorem loc_snoc_ne' (hl : lab p = some l) {e : Eid} (he : e ≠ (PL).next t) : (PL').loc? e =
    (PL).loc? e := by
  simp only [Graph.loc?, lab_poolLabels_snoc lab hl, he, ↓reduceIte]

omit [LT K] [DecidableEq K] [DecidableEq X] in
theorem isW_snoc_next (hl : lab p = some l) : (PL').isW ((PL).next t) ↔ l.isW = true := by
  simp [Graph.isW, Graph.has, lab_poolLabels_snoc lab hl]

omit [LT K] [DecidableEq K] [DecidableEq X] in
theorem loc_snoc_next' (hl : lab p = some l) : (PL').loc? ((PL).next t) = l.loc? := by
  simp [Graph.loc?, lab_poolLabels_snoc lab hl]

omit [LT K] [DecidableEq K] [DecidableEq X] in
theorem keyAt_snoc (hl : lab p = some l) (e : Eid) : keyAt lab key (L ++ [(t, p)]) e =
    if e = (PL).next t then key p else keyAt lab key L e := by
  simp only [keyAt, evAt_snoc lab hl]; split <;> rfl

/-- **The graph of a log extended by one entry** whose label is `l`: when the graph of the log is
well formed and

* if the entry names a source key, a write at its location carries that key, the new event's
  source `s` being that write (or none, if it names none);
* if it writes, it carries a key greater than the keys of every write at its location, or no write
  is at its location,

the graph of the extended log is the graph of the log with `l` appended to thread `t`. The entry
may both name a source and write (an update): its key, greater than its source's, names no other
write. -/
theorem poolGraph_snoc' (hirr : ∀ k : K, ¬ k < k) (htr : ∀ a b c : K, a < b → b < c → a < c)
    (hl : lab p = some l) (hW : (poolGraph lab src key L (numThr L)).Wf) (s : Option Eid)
    (hs0 : src p = none → s = none)
    (hs : ∀ k, src p = some k → ∃ w, s = some w ∧
      (poolGraph lab src key L (numThr L)).isW w ∧ (poolGraph lab src key L (numThr
          L)).loc? w = l.loc? ∧
      keyAt lab key L w = some k)
    (hk : l.isW = true → (∃ kn, key p = some kn ∧ ∀ w, (poolGraph lab src key L (numThr L)).isW w →
      (poolGraph lab src key L (numThr
          L)).loc? w = l.loc? → ∃ k, keyAt lab key L w = some k ∧ k < kn) ∨
      ∀ w, (poolGraph lab src key L (numThr L)).isW w → (poolGraph lab src key L (numThr
          L)).loc? w ≠ l.loc?) :
    poolGraph lab src key (L ++ [(t, p)]) (numThr (L ++ [(t, p)])) =
      (poolGraph lab src key L (numThr L)).snoc t l s := by
  have hasymm : ∀ a b : K, a < b → ¬ b < a := fun a b h1 h2 => hirr a (htr _ _ _ h1 h2)
  have hnW : ¬ (PL).isW ((PL).next t) := fun h => not_mem_next (mem_of_has h)
  have hmem' : ∀ e, (PL).mem e → e ∈ (PL').events := fun e h => by
    rw [mem_events]; unfold Graph.mem; rw [lab_poolLabels_snoc lab hl, ite_eq_right (ne_next
        h)]; exact h
  -- the write a key names at a location, in the extended log's graph
  have huniq : ∀ (k : K) (w : Eid), (PL).isW w → keyAt lab key L w = some k →
      (∀ kn, l.isW = true → (PL).loc? w = l.loc? → key p = some kn → kn ≠ k) →
      ((PL').events.find? fun e => ((PL').lab e).any Lab.isW && (PL').loc? e == (PL).loc? w &&
        keyAt lab key (L ++ [(t, p)]) e == some k) = some w := by
    intro k w hw hwk hnew
    have hwn : w ≠ (PL).next t := ne_next (mem_of_has hw)
    refine find?_eq_of_unique (hmem' w (mem_of_has hw)) ?_ ?_
    · simp only [Bool.and_eq_true, beq_iff_eq, keyAt_snoc lab key hl, hwn, ↓reduceIte,
        loc_snoc_ne' lab hl hwn, hwk, and_true]
      exact (has_iff _ _).mp ((isW_snoc_ne lab hl hwn).mpr hw)
    · intro e _ he
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨⟨heW, hex⟩, hek⟩ := he
      have heW' : (PL').isW e := (has_iff _ _).mpr heW
      by_cases hen : e = (PL).next t
      · subst hen
        rw [keyAt_snoc lab key hl, ite_eq_left rfl] at hek
        exact absurd rfl (hnew k ((isW_snoc_next lab hl).mp heW')
          (by rw [← hex, loc_snoc_next' lab hl]) hek)
      · rw [keyAt_snoc lab key hl, ite_eq_right hen] at hek
        have heG : (PL).isW e := (isW_snoc_ne lab hl hen).mp heW'
        rw [loc_snoc_ne' lab hl hen] at hex
        have hsl : (PL).sameLoc e w := (sameLoc_iff e w).mpr ⟨loc_isSome_of_isW heG, hex⟩
        exact key_inj_of_wf lab src key hirr hW heG hw hsl (by rw [hek, hwk])
  have hthr : (poolGraph lab src key (L ++ [(t, p)]) (numThr (L ++ [(t, p)]))).thr =
      ((poolGraph lab src key L (numThr L)).snoc t l s).thr := thr_poolLabels_snoc lab hl
  have hrf : ∀ r, srcOf lab src key (L ++ [(t, p)]) (numThr (L ++ [(t, p)])) r =
      if r = (PL).next t then s else srcOf lab src key L (numThr L) r := by
    intro r
    unfold srcOf
    rw [evAt_snoc lab hl]
    by_cases hr : r = (PL).next t
    · rw [ite_eq_left hr, ite_eq_left hr, Option.bind_some]
      cases hsp : src p with
      | none => exact (hs0 hsp).symm
      | some k =>
        obtain ⟨w, rfl, hw, hwl, hwk⟩ := hs k hsp
        have hloc : (PL').loc? r = (PL).loc? w := by rw [hr, loc_snoc_next' lab hl]; exact hwl.symm
        dsimp only
        rw [hloc, huniq k w hw hwk fun kn hlW _ hkn hkk => by
          rcases hk hlW with ⟨kn', hkn', hlt⟩ | hno
          · rw [hkn] at hkn'; cases hkn'
            obtain ⟨k', hk', hlt'⟩ := hlt _ hw hwl
            rw [hwk] at hk'; cases hk'
            exact hirr _ (hkk ▸ hlt')
          · exact hno _ hw hwl]
        rfl
    · rw [ite_eq_right hr, ite_eq_right hr]
      cases hsr : (evAt lab L r).bind src with
      | none => rfl
      | some k =>
        dsimp only
        have hsrc : srcOf lab src key L (numThr L) r = some
            ((((PL).events.find? fun w => ((PL).lab w).any Lab.isW && (PL).loc? w == (PL).loc? r &&
              keyAt lab key L w == some k)).getD (missingSrc (numThr L))) := by
          unfold srcOf; rw [hsr]
        obtain ⟨hw0, hl0, hk0⟩ := srcOf_of_wf lab src key hW hsrc
        rw [hsr] at hk0
        have hloc : (PL').loc? r = (PL).loc? _ := (loc_snoc_ne' lab hl hr).trans hl0.symm
        rw [hloc, huniq k _ hw0 hk0 fun kn hlW hwl hkn hkk => by
          rcases hk hlW with ⟨kn', hkn', hlt⟩ | hno
          · rw [hkn] at hkn'; cases hkn'
            obtain ⟨k', hk', hlt'⟩ := hlt _ hw0 hwl
            rw [hk0] at hk'; cases hk'
            exact hirr _ (hkk ▸ hlt')
          · exact hno _ hw0 hwl]
        rfl
  have hco : ∀ a b, (poolGraph lab src key (L ++ [(t, p)]) (numThr (L ++ [(t, p)]))).co a b ↔
      ((poolGraph lab src key L (numThr L)).snoc t l s).co a b := by
    intro a b
    show ((PL').isW a ∧ (PL').isW b ∧ (PL').sameLoc a b ∧ ∃ ka kb,
        keyAt lab key (L ++ [(t, p)]) a = some ka ∧ keyAt lab key (L ++ [(t, p)]) b = some kb ∧
          ka < kb) ↔
      ((PL).isW a ∧ (PL).isW b ∧ (PL).sameLoc a b ∧ ∃ ka kb, keyAt lab key L a = some ka ∧
        keyAt lab key L b = some kb ∧ ka < kb) ∨
      (b = (PL).next t ∧ l.isW = true ∧ (PL).isW a ∧ (PL).loc? a = l.loc?)
    simp only [keyAt_snoc lab key hl]
    by_cases ha : a = (PL).next t <;> by_cases hb : b = (PL).next t
    · subst ha; subst hb
      simp only [↓reduceIte]
      refine ⟨fun ⟨_, _, _, ka, kb, h1, h2, h3⟩ => ?_, fun h => ?_⟩
      · rw [h1] at h2; cases h2; exact absurd h3 (hirr _)
      · rcases h with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> exact absurd h hnW
    · subst ha
      simp only [↓reduceIte, hb]
      refine ⟨fun ⟨hW1, hW2, hsl, ka, kb, h1, h2, h3⟩ => ?_, fun h => ?_⟩
      · have hbW := (isW_snoc_ne lab hl hb).mp hW2
        obtain ⟨y, hy1, hy2⟩ := hsl
        rw [loc_snoc_next' lab hl] at hy1; rw [loc_snoc_ne' lab hl hb] at hy2
        have hbl : (PL).loc? b = l.loc? := by rw [hy2, hy1]
        rcases hk ((isW_snoc_next lab hl).mp hW1) with ⟨kn, hkn, hlt⟩ | hno
        · rw [hkn] at h1; cases h1
          obtain ⟨k, hk1, hk2⟩ := hlt b hbW hbl
          rw [hk1] at h2; cases h2
          exact absurd h3 (hasymm _ _ hk2)
        · exact absurd hbl (hno b hbW)
      · rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hnW
        · exact h.elim
    · subst hb
      simp only [↓reduceIte, ha, true_and]
      refine ⟨fun ⟨hW1, hW2, hsl, ka, kb, h1, h2, h3⟩ => .inr ⟨(isW_snoc_next lab hl).mp hW2,
        (isW_snoc_ne lab hl ha).mp hW1, ?_⟩, fun h => ?_⟩
      · obtain ⟨y, hy1, hy2⟩ := hsl
        rw [loc_snoc_ne' lab hl ha] at hy1; rw [loc_snoc_next' lab hl] at hy2
        rw [hy1, hy2]
      · rcases h with ⟨_, h, _⟩ | ⟨hlW, haW, hal⟩
        · exact absurd h hnW
        · obtain ⟨kn, hkn, hlt⟩ := (hk hlW).resolve_right fun hno => hno a haW hal
          obtain ⟨k, hk1, hk2⟩ := hlt a haW hal
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (loc_isSome_of_isW haW)
          refine ⟨(isW_snoc_ne lab hl ha).mpr haW, (isW_snoc_next lab hl).mpr hlW,
            ⟨y, by rw [loc_snoc_ne' lab hl ha, hy], by rw [loc_snoc_next' lab hl, ← hal, hy]⟩,
            k, kn, hk1, hkn, hk2⟩
    · simp only [ha, hb, ite_false, false_and, or_false]
      rw [isW_snoc_ne lab hl ha, isW_snoc_ne lab hl hb]
      simp only [Graph.sameLoc, loc_snoc_ne' lab hl ha, loc_snoc_ne' lab hl hb]
  show Graph.mk _ _ _ = Graph.mk _ _ _
  congr 1
  · funext r; exact hrf r
  · funext a b; exact propext (hco a b)

/-- **The graph of a log extended by one entry** that names a source key only if it does not
write (`poolGraph_snoc'`). -/
theorem poolGraph_snoc (hirr : ∀ k : K, ¬ k < k) (htr : ∀ a b c : K, a < b → b < c → a < c)
    (hl : lab p = some l) (hW : (poolGraph lab src key L (numThr L)).Wf) (s : Option Eid)
    (hs0 : src p = none → s = none)
    (hs : ∀ k, src p = some k → l.isW = false ∧ ∃ w, s = some w ∧
      (poolGraph lab src key L (numThr L)).isW w ∧ (poolGraph lab src key L (numThr
          L)).loc? w = l.loc? ∧
      keyAt lab key L w = some k)
    (hk : l.isW = true → (∃ kn, key p = some kn ∧ ∀ w, (poolGraph lab src key L (numThr L)).isW w →
      (poolGraph lab src key L (numThr
          L)).loc? w = l.loc? → ∃ k, keyAt lab key L w = some k ∧ k < kn) ∨
      ∀ w, (poolGraph lab src key L (numThr L)).isW w → (poolGraph lab src key L (numThr
          L)).loc? w ≠ l.loc?) :
    poolGraph lab src key (L ++ [(t, p)]) (numThr (L ++ [(t, p)])) =
      (poolGraph lab src key L (numThr L)).snoc t l s :=
  poolGraph_snoc' lab src key hirr htr hl hW s hs0 (fun k h => (hs k h).2) hk

end Graph

/-! ## Keys given to keyless writes -/

section Rekey

variable {P K : Type} [LT K] [DecidableEq K] [DecidableEq X] (lab : P → Option (Lab Md X V O))
  (src : P → Option K) {key : P → Option K}

/-- `find?` reads its test only on the list's elements. -/
theorem find?_congr {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.find? f = l.find? g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.find?_cons, h x (List.mem_cons_self ..),
      find?_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **Keys given to the keyless writes of a well-formed graph's run keep the graph**: such a
write is the only write at its location (`eq_of_keyless`), so coherence orders it with no other
write, and no read at its location names a source (one would be this write, whose key the read
cannot name). The new keys (`key'`) agree with the old wherever the old give one; whether an event
that writes nothing gains a key does not matter. So a memory that keys every write
reaches the graphs of runs with keyless writes. -/
theorem poolGraph_rekey (hirr : ∀ k : K, ¬ k < k) {key' : P → Option K}
    (hk : ∀ p, key p = none ∨ key' p = key p) {L : List (Nat × P)} {n : Nat}
    (hW : (poolGraph lab src key L n).Wf) :
    poolGraph lab src key' L n = poolGraph lab src key L n := by
  have hka : ∀ e, keyAt lab key L e = none ∨ keyAt lab key' L e = keyAt lab key L e := by
    intro e
    unfold keyAt
    cases evAt lab L e with
    | none => exact .inr rfl
    | some p => simpa using hk p
  have honly : ∀ {a b : Eid}, (poolGraph lab src key L n).isW a → keyAt lab key L a = none →
      (poolGraph lab src key L n).isW b → (poolGraph lab src key L n).sameLoc a b → b = a :=
    fun ha hk hb hs => eq_of_keyless lab src key hW ha hk hb hs
  have hco : ∀ a b, ((poolLabels lab L n).isW a ∧ (poolLabels lab L n).isW b ∧
      (poolLabels lab L n).sameLoc a b ∧ ∃ ka kb, keyAt lab key' L a = some ka ∧
        keyAt lab key' L b = some kb ∧ ka < kb) ↔
      ((poolLabels lab L n).isW a ∧ (poolLabels lab L n).isW b ∧
      (poolLabels lab L n).sameLoc a b ∧ ∃ ka kb, keyAt lab key L a = some ka ∧
        keyAt lab key L b = some kb ∧ ka < kb) := by
    intro a b
    refine ⟨fun ⟨haW, hbW, hs, ka, kb, h1, h2, h3⟩ => ⟨haW, hbW, hs, ka, kb, ?_, ?_, h3⟩,
      fun ⟨haW, hbW, hs, ka, kb, h1, h2, h3⟩ => ⟨haW, hbW, hs, ka, kb, ?_, ?_, h3⟩⟩
    · rcases hka a with hn | he
      · have := honly haW hn hbW hs
        subst this
        rw [h1] at h2; cases h2; exact absurd h3 (hirr _)
      · rwa [← he]
    · rcases hka b with hn | he
      · obtain ⟨x, hx1, hx2⟩ := hs
        have := honly hbW hn haW ⟨x, hx2, hx1⟩
        subst this
        rw [h1] at h2; cases h2; exact absurd h3 (hirr _)
      · rwa [← he]
    · rcases hka a with hn | he
      · rw [hn] at h1; cases h1
      · rw [he, h1]
    · rcases hka b with hn | he
      · rw [hn] at h2; cases h2
      · rw [he, h2]
  have hrf : ∀ r, srcOf lab src key' L n r = srcOf lab src key L n r := by
    intro r
    cases hkr : (evAt lab L r).bind src with
    | none => simp only [srcOf, hkr]
    | some k =>
      have hsr : ∀ w, srcOf lab src key L n r = some w → _ := fun w h =>
        srcOf_of_wf lab src key hW h
      simp only [srcOf, hkr] at hsr ⊢
      obtain ⟨hw0W, hw0l, hw0k⟩ := hsr _ rfl
      congr 2
      refine find?_congr fun w _ => ?_
      rcases hka w with hn | he
      · rw [hn]
        cases hc : ((poolLabels lab L n).lab w).any Lab.isW &&
            (poolLabels lab L n).loc? w == (poolLabels lab L n).loc? r &&
            keyAt lab key' L w == some k with
        | false => simp
        | true =>
          exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨hwW, hwl⟩, hwk⟩ := hc
          have hwW' : (poolGraph lab src key L n).isW w := (has_iff _ _).mpr hwW
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (loc_isSome_of_isW hwW')
          have := honly hwW' hn hw0W ⟨y, hy, by rw [hw0l, ← hy]; exact hwl.symm⟩
          rw [this, hn] at hw0k
          cases hw0k
      · rw [he]
  show Graph.mk _ _ _ = Graph.mk _ _ _
  congr 1
  · funext r; exact hrf r
  · funext a b; exact propext (hco a b)

end Rekey

/-! ## The entries behind a graph's events -/

section Entries

variable {P K : Type} (lab : P → Option (Lab Md X V O))

/-- The run's event behind a graph event is one of the run's entries. -/
theorem evAt_entry {L : List (Nat × P)} {e : Eid} {p : P} (h : evAt lab L e = some p) :
    ∃ j, (j, p) ∈ L := by
  unfold evAt at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x.1, (List.mem_filter.mp (List.mem_filter.mp (List.mem_of_getElem? hx)).1).1⟩

/-- **Appending to a run keeps the event behind each event of its graph.** -/
theorem evAt_append_of_mem {L M : List (Nat × P)} {n : Nat} {e : Eid}
    (he : (poolLabels lab L n).mem e) : evAt lab (L ++ M) e = evAt lab L e := by
  rw [Graph.mem_iff, Graph.len_eq, thr_poolLabels] at he
  split at he
  · rw [List.length_filterMap_eq_countP, List.countP_eq_length_filter] at he
    simp only [Concurrency.projThr] at he
    simp only [evAt, Concurrency.projThr, List.filter_append]
    rw [List.getElem?_append_left he]
  · simp at he

theorem keyAt_append_of_mem (key : P → Option K) {L M : List (Nat × P)} {n : Nat} {e : Eid}
    (he : (poolLabels lab L n).mem e) : keyAt lab key (L ++ M) e = keyAt lab key L e := by
  simp only [keyAt, evAt_append_of_mem lab he]

/-- **A write of a run's graph carries the key of a writing entry of the run.** -/
theorem keyAt_of_isW (key : P → Option K) {L : List (Nat × P)} {n : Nat} {w : Eid}
    (hw : (poolLabels lab L n).isW w) :
    ∃ q ∈ L, (lab q.2).any Lab.isW = true ∧ keyAt lab key L w = key q.2 := by
  obtain ⟨l, hl, hW⟩ := hw
  have ht : w.tid < n := by
    refine Classical.byContradiction fun hn => ?_
    rw [Graph.lab_getD, thr_poolLabels, ite_eq_right hn] at hl
    cases hl
  rw [lab_evAt lab L n _ _ w ht] at hl
  obtain ⟨p, hp, hpl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨j, hj⟩ := evAt_entry lab hp
  exact ⟨(j, p), hj, by simp [hpl, hW], by simp [keyAt, hp]⟩

end Entries

end FVM.Concurrency
