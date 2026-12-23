import FVM.Libraries.Concurrency.Graph.Basic

/-!
# Appending one event to a thread of a graph

`Graph.snoc G t l src` is `G` with the label `l` appended to thread `t` (threads up to `t` created
empty): the new event `Graph.next G t` reads from `src` and, if it writes, is coherence-last at its
location (docs: graphs and models, "Extension by a sink"). Its labels, locations and reads-from
agree with `G`'s off the new event (`lab_snoc_ne`, `loc_snoc_ne`, `rf_snoc_ne`, …). It is how a
decoder extends a partial run by one event, and what the extensibility of SC rests on
(`Model.Extension.Extend`, `snoc_pre`).
-/

namespace FVM.Concurrency

variable {Md X V O : Type}

/-! ## Appending one event to a thread -/

/-- The threads `thr` with `ls` appended to thread `t` (threads up to `t` created empty). -/
def snocThr (thr : List (List (Lab Md X V O))) (t : Nat) (ls : List (Lab Md X V O)) :
    List (List (Lab Md X V O)) :=
  (List.range (max thr.length (t + 1))).map fun u => thr[u]?.getD [] ++ if u = t then ls else []

theorem snocThr_getD (thr : List (List (Lab Md X V O))) (t : Nat) (ls : List (Lab Md X V O))
    (u : Nat) : (snocThr thr t ls)[u]?.getD [] = thr[u]?.getD [] ++ if u = t then ls else [] := by
  by_cases h : u < max thr.length (t + 1)
  · simp [snocThr, h]
  · have h1 : thr[u]? = none := List.getElem?_eq_none (by omega)
    have h2 : u ≠ t := by omega
    simp [snocThr, h, h1, h2]

/-- The next event of thread `t`. -/
def Graph.next (G : Graph Md X V O) (t : Nat) : Eid := ⟨t, G.len t⟩

/-- **`G` with the label `l` appended to thread `t`**: the new event reads from `src`, and, if
it writes, is coherence-last at its location. -/
def Graph.snoc (G : Graph Md X V O) (t : Nat) (l : Lab Md X V O) (src : Option Eid) :
    Graph Md X V O where
  thr := snocThr G.thr t [l]
  rf r := if r = G.next t then src else G.rf r
  co a b := G.co a b ∨ (b = G.next t ∧ l.isW = true ∧ G.isW a ∧ G.loc? a = l.loc?)

namespace Graph

theorem lab_getD (G : Graph Md X V O) (e : Eid) : G.lab e = (G.thr[e.tid]?.getD [])[e.idx]? := by
  unfold Graph.lab; cases G.thr[e.tid]? <;> simp

variable {G : Graph Md X V O} {t : Nat} {l : Lab Md X V O} {src : Option Eid}

theorem thr_snoc (u : Nat) :
    (G.snoc t l src).thr[u]?.getD [] = G.thr[u]?.getD [] ++ if u = t then [l] else [] :=
  snocThr_getD _ _ _ _

theorem not_mem_next : ¬ G.mem (G.next t) := by
  rw [mem_iff]; simp [Graph.next]

theorem ne_next {a : Eid} (h : G.mem a) : a ≠ G.next t := fun he => not_mem_next (he ▸ h)

theorem lab_snoc (e : Eid) :
    (G.snoc t l src).lab e = if e = G.next t then some l else G.lab e := by
  rw [lab_getD, lab_getD G, thr_snoc]
  obtain ⟨u, i⟩ := e
  by_cases ht : u = t
  · subst ht
    have hl := len_eq (G := G) u
    simp only [↓reduceIte, Graph.next, Eid.mk.injEq, true_and, List.getElem?_append]
    rcases Nat.lt_trichotomy i (G.len u) with h | h | h
    · have h' : i < (G.thr[u]?.getD []).length := hl ▸ h
      simp [h', Nat.ne_of_lt h]
    · subst h; simp [hl]
    · have h' : ¬ i < (G.thr[u]?.getD []).length := by omega
      have h'' : i ≠ G.len u := by omega
      simp only [h', ↓reduceIte, h'']
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · simp [ht, Graph.next]

theorem lab_snoc_next : (G.snoc t l src).lab (G.next t) = some l := by simp [lab_snoc]

theorem lab_snoc_ne {e : Eid} (h : e ≠ G.next t) : (G.snoc t l src).lab e = G.lab e := by
  simp [lab_snoc, h]

theorem lab_snoc_of_mem {e : Eid} (h : G.mem e) : (G.snoc t l src).lab e = G.lab e :=
  lab_snoc_ne (ne_next h)

theorem mem_snoc {e : Eid} : (G.snoc t l src).mem e ↔ G.mem e ∨ e = G.next t := by
  by_cases h : e = G.next t
  · subst h; simp [Graph.mem, lab_snoc_next]
  · simp [Graph.mem, lab_snoc_ne h, h]

theorem has_snoc_ne {p : Lab Md X V O → Bool} {e : Eid} (h : e ≠ G.next t) :
    (G.snoc t l src).has p e ↔ G.has p e := by
  simp [Graph.has, lab_snoc_ne h]

theorem has_snoc_next {p : Lab Md X V O → Bool} :
    (G.snoc t l src).has p (G.next t) ↔ p l = true := by
  simp [Graph.has, lab_snoc_next]

theorem isW_snoc_ne {e : Eid} (h : e ≠ G.next t) : (G.snoc t l src).isW e ↔ G.isW e := has_snoc_ne h
theorem isR_snoc_ne {e : Eid} (h : e ≠ G.next t) : (G.snoc t l src).isR e ↔ G.isR e := has_snoc_ne h

theorem loc_snoc_ne {e : Eid} (h : e ≠ G.next t) : (G.snoc t l src).loc? e = G.loc? e := by
  simp [Graph.loc?, lab_snoc_ne h]

theorem loc_snoc_next : (G.snoc t l src).loc? (G.next t) = l.loc? := by
  simp [Graph.loc?, lab_snoc_next]

theorem rf_snoc_next : (G.snoc t l src).rf (G.next t) = src := by simp [Graph.snoc]

theorem rf_snoc_ne {e : Eid} (h : e ≠ G.next t) : (G.snoc t l src).rf e = G.rf e := by
  simp [Graph.snoc, h]

theorem sameLoc_snoc_ne {a b : Eid} (ha : a ≠ G.next t) (hb : b ≠ G.next t) :
    (G.snoc t l src).sameLoc a b ↔ G.sameLoc a b := by
  simp [Graph.sameLoc, loc_snoc_ne ha, loc_snoc_ne hb]

theorem mem_of_isW {e : Eid} (h : G.isW e) : G.mem e := mem_of_has h

end Graph

end FVM.Concurrency
