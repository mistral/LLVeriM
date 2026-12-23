import FVM.Libraries.Concurrency.Graph.Basic

/-!
# Prefixes of a graph

A prefix keeps an initial segment of each thread (`restrict n`: thread `t`'s first `n t` events),
with reads-from and coherence masked to what remains. A prefix is **closed** (`PorfClosed n`) when
it keeps the `po ∪ rf` predecessors of every event it keeps: each read's source, the synchronising
`spawn` of every thread it keeps an event of, every event and every synchronising `spawn` of a
thread it keeps a `join` of, the source of every failed-join edge into an event it keeps, and every
synchronising arrival and drop of a barrier phase it keeps a leave of (docs: graphs and models,
"Closed prefixes and the construction").

Facts: what remains (`lab_restrict`, `mem_restrict`); well-formedness, values and well-formed
thread creation and joins survive a closed prefix (`Wf.restrict`, `ValOk.restrict`,
`SyncWf.restrict`), and a well-formed prefix keeps each of its reads' sources
(`rfClosed_of_wf_restrict`); the edges of a prefix are edges of the graph (`porfStep_restrict`);
dropping a thread's last event removes exactly one event (`size_dropLast`); when thread `0` comes
first, a closed prefix keeps it whole as soon as it keeps another thread's event
(`InitFirst.whole`).
-/

namespace FVM.Concurrency
namespace Graph
variable {Md X V O : Type}

/-- Keep thread `t`'s first `n t` events; reads-from and coherence are masked to what remains. -/
def restrict (G : Graph Md X V O) (n : Nat → Nat) : Graph Md X V O where
  thr := G.thr.mapIdx fun t l => l.take (n t)
  rf r := if r.idx < n r.tid then G.rf r else none
  co a b := G.co a b ∧ a.idx < n a.tid ∧ b.idx < n b.tid

/-- `n` keeps every read's source -/
def RfClosed (G : Graph Md X V O) (n : Nat → Nat) : Prop :=
  ∀ r w, G.rf r = some w → r.idx < n r.tid → w.idx < n w.tid

/-- **A closed prefix**: `n` keeps the `po ∪ rf` predecessors of every event it keeps. -/
def PorfClosed (G : Graph Md X V O) (n : Nat → Nat) : Prop :=
  ∀ a b, G.porfStep a b → b.idx < n b.tid → a.idx < n a.tid

/-- the per-thread lengths with thread `t` one shorter -/
def lensDrop (G : Graph Md X V O) (t : Nat) : Nat → Nat :=
  fun u => if u = t then G.len t - 1 else G.len u

/-- Drop thread `t`'s last event. -/
def dropLast (G : Graph Md X V O) (t : Nat) : Graph Md X V O := G.restrict (G.lensDrop t)

/-- the last event of thread `t` -/
def lastOf (G : Graph Md X V O) (t : Nat) : Eid := ⟨t, G.len t - 1⟩

/-- the total number of events -/
def size (G : Graph Md X V O) : Nat := ((List.range G.thr.length).map G.len).sum

variable {G : Graph Md X V O}

theorem PorfClosed.rfClosed {n : Nat → Nat} (h : G.PorfClosed n) : G.RfClosed n :=
  fun r w hr hk => h w r (.inr hr) hk

/-- A closed prefix keeps every `po ∪ rf` ancestor of a kept event. -/
theorem PorfClosed.of_transGen {n : Nat → Nat} (h : G.PorfClosed n) {a b : Eid}
    (hab : Relation.TransGen G.porfStep a b) (hb : b.idx < n b.tid) : a.idx < n a.tid := by
  induction hab with
  | single h1 => exact h _ _ h1 hb
  | tail _ h2 ih => exact ih (h _ _ h2 hb)

/-- A closed prefix keeps every program-order predecessor of a kept event. -/
theorem PorfClosed.of_po {n : Nat → Nat} (h : G.PorfClosed n) {a b : Eid} (hab : G.po a b)
    (hb : b.idx < n b.tid) : a.idx < n a.tid :=
  h.of_transGen (transGen_mono (fun _ _ => .inl) hab) hb

theorem len_restrict (n : Nat → Nat) (t : Nat) : (G.restrict n).len t = min (n t) (G.len t) := by
  rw [len_eq, len_eq]; unfold restrict
  simp only [List.getElem?_mapIdx]
  cases G.thr[t]? <;> simp [List.length_take]

theorem thr_length_restrict (n : Nat → Nat) : (G.restrict n).thr.length = G.thr.length := by
  simp [restrict]

theorem lab_restrict (n : Nat → Nat) (e : Eid) :
    (G.restrict n).lab e = if e.idx < n e.tid then G.lab e else none := by
  unfold lab restrict
  simp only [List.getElem?_mapIdx]
  cases G.thr[e.tid]? with
  | none => simp
  | some l => simp only [Option.map_some, Option.bind_some, List.getElem?_take]

theorem lab_restrict_of_lt {n : Nat → Nat} {e : Eid} (h : e.idx < n e.tid) :
    (G.restrict n).lab e = G.lab e := by
  simp [lab_restrict, h]

theorem lab_of_restrict {n : Nat → Nat} {e : Eid} {l : Lab Md X V O}
    (h : (G.restrict n).lab e = some l) : e.idx < n e.tid ∧ G.lab e = some l := by
  rw [lab_restrict] at h; split at h <;> simp_all

theorem mem_restrict (n : Nat → Nat) (e : Eid) :
    (G.restrict n).mem e ↔ G.mem e ∧ e.idx < n e.tid := by
  unfold mem; rw [lab_restrict]; split <;> simp_all

theorem has_restrict (n : Nat → Nat) (p : Lab Md X V O → Bool) (e : Eid) :
    (G.restrict n).has p e ↔ G.has p e ∧ e.idx < n e.tid := by
  unfold has; rw [lab_restrict]; split <;> simp_all

theorem loc?_restrict (n : Nat → Nat) (e : Eid) :
    (G.restrict n).loc? e = if e.idx < n e.tid then G.loc? e else none := by
  unfold loc?; rw [lab_restrict]; split <;> rfl

theorem rf_restrict (n : Nat → Nat) (r : Eid) :
    (G.restrict n).rf r = if r.idx < n r.tid then G.rf r else none := rfl

theorem rf_restrict_some {n : Nat → Nat} {r w : Eid} (h : (G.restrict n).rf r = some w) :
    r.idx < n r.tid ∧ G.rf r = some w := by
  rw [rf_restrict] at h; split at h <;> simp_all

theorem sameLoc_restrict {n : Nat → Nat} {a b : Eid} (ha : a.idx < n a.tid)
    (hb : b.idx < n b.tid) : (G.restrict n).sameLoc a b ↔ G.sameLoc a b := by
  unfold sameLoc; simp [loc?_restrict, ha, hb]

theorem sameLoc_of_restrict {n : Nat → Nat} {a b : Eid} (h : (G.restrict n).sameLoc a b) :
    G.sameLoc a b := by
  obtain ⟨x, ha, hb⟩ := h
  rw [loc?_restrict] at ha hb
  refine ⟨x, ?_, ?_⟩
  · split at ha
    · exact ha
    · simp at ha
  · split at hb
    · exact hb
    · simp at hb

/-- **A well-formed prefix keeps the source of each of its reads**, the converse of `Wf.restrict`:
a read it keeps with a source outside it would have no source write among its events. -/
theorem rfClosed_of_wf_restrict {n : Nat → Nat} (h : (G.restrict n).Wf) : G.RfClosed n := by
  intro r w hrw hr
  have : (G.restrict n).rf r = some w := by rw [rf_restrict]; simp [hr, hrw]
  exact ((has_restrict n _ w).mp (h.rf_dom r w this).2.1).2

/-- Well-formedness survives a prefix closed under reads-from. -/
theorem Wf.restrict (hG : G.Wf) {n : Nat → Nat} (hn : G.RfClosed n) : (G.restrict n).Wf where
  rf_dom r w h := by
    obtain ⟨hr, h⟩ := rf_restrict_some h
    obtain ⟨hR, hW, hL⟩ := hG.rf_dom r w h
    have hw := hn r w h hr
    exact ⟨(has_restrict n _ r).mpr ⟨hR, hr⟩, (has_restrict n _ w).mpr ⟨hW, hw⟩,
      (sameLoc_restrict hr hw).mpr hL⟩
  co_dom a b h := by
    obtain ⟨h, ha, hb⟩ := h
    obtain ⟨hA, hB, hL⟩ := hG.co_dom a b h
    exact ⟨(has_restrict n _ a).mpr ⟨hA, ha⟩, (has_restrict n _ b).mpr ⟨hB, hb⟩,
      (sameLoc_restrict ha hb).mpr hL⟩
  co_irrefl a h := hG.co_irrefl a h.1
  co_trans a b c h1 h2 := ⟨hG.co_trans a b c h1.1 h2.1, h1.2.1, h2.2.2⟩
  co_total a b ha hb hab hne := by
    obtain ⟨ha, ia⟩ := (has_restrict n _ a).mp ha
    obtain ⟨hb, ib⟩ := (has_restrict n _ b).mp hb
    rcases hG.co_total a b ha hb (sameLoc_of_restrict hab) hne with h | h
    · exact .inl ⟨h, ia, ib⟩
    · exact .inr ⟨h, ib, ia⟩

/-- Values survive a prefix closed under reads-from. -/
theorem ValOk.restrict (hG : G.ValOk) {n : Nat → Nat} (hn : G.RfClosed n) :
    (G.restrict n).ValOk := by
  intro r w h
  obtain ⟨hr, h⟩ := rf_restrict_some h
  rw [lab_restrict_of_lt hr, lab_restrict_of_lt (hn r w h hr)]
  exact hG r w h

/-- The prefix's immediate program-order edges are edges of the graph. -/
theorem poStep_restrict (n : Nat → Nat) : Rel.Sub (G.restrict n).poStep G.poStep := by
  intro a b h
  rw [poStep_iff_union] at h ⊢
  rcases h with ⟨ht, hi, hb⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨u, ha, hb⟩ | (⟨u, ha, hb⟩ | ⟨u, ha, hb⟩) |
    hE
  · exact .inl ⟨ht, hi, ((mem_restrict n b).mp hb).1⟩
  · exact .inr (.inl ⟨(lab_of_restrict ha).2, ((mem_restrict n b).mp hb).1⟩)
  · exact .inr (.inr (.inl ⟨(lab_of_restrict hb).2, ((mem_restrict n a).mp ha).1⟩))
  · exact .inr (.inr (.inr (.inl ⟨u, (lab_of_restrict ha).2, (lab_of_restrict hb).2⟩)))
  · exact .inr (.inr (.inr (.inr (.inl (.inl
      ⟨u, (lab_of_restrict ha).2, (lab_of_restrict hb).2⟩)))))
  · exact .inr (.inr (.inr (.inr (.inl (.inr
      ⟨u, (lab_of_restrict ha).2, (lab_of_restrict hb).2⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr
      (barE_of_lab (fun _ h => (lab_of_restrict h).2) (fun _ h => (lab_of_restrict h).2) hE)))))

/-- The prefix's program order is contained in the graph's. -/
theorem po_restrict (n : Nat → Nat) : Rel.Sub (G.restrict n).po G.po :=
  fun _ _ => transGen_mono (poStep_restrict n)

/-- The prefix's immediate `po ∪ rf` edges are edges of the graph. -/
theorem porfStep_restrict (n : Nat → Nat) : Rel.Sub (G.restrict n).porfStep G.porfStep :=
  fun _ _ h => h.elim (fun h => .inl (poStep_restrict n _ _ h)) fun h => .inr (rf_restrict_some h).2

/-- The prefix's causal edges are edges of the graph. -/
theorem cau_restrict (n : Nat → Nat) : Rel.Sub (G.restrict n).cau G.cau :=
  fun _ _ ⟨la, lb, ha, hb, h⟩ => ⟨la, lb, (lab_of_restrict ha).2, (lab_of_restrict hb).2, h⟩

/-- The prefix's `po ∪ rf ∪ cau` edges are edges of the graph. -/
theorem porfc_restrict (n : Nat → Nat) : Rel.Sub (G.restrict n).porfc G.porfc :=
  fun _ _ h => h.elim (fun h => .inl (h.elim (fun h => .inl (po_restrict n _ _ h))
    fun h => .inr (rf_restrict_some h).2)) fun h => .inr (cau_restrict n _ _ h)

/-- An immediate `po ∪ rf` edge between kept events is an edge of the prefix. -/
theorem porfStep_of_kept {n : Nat → Nat} {a b : Eid} (h : G.porfStep a b)
    (ha : G.mem a ∧ a.idx < n a.tid) (hb : G.mem b ∧ b.idx < n b.tid) :
    (G.restrict n).porfStep a b := by
  have hb' := (mem_restrict n b).mpr hb
  have ha' := (mem_restrict n a).mpr ha
  rcases h with h | h
  · refine .inl (poStep_iff_union.mpr ?_)
    rcases poStep_iff_union.mp h with ⟨ht, hi, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨u, hla, hlb⟩ |
      (⟨u, hla, hlb⟩ | ⟨u, hla, hlb⟩) | hE
    · exact .inl ⟨ht, hi, hb'⟩
    · exact .inr (.inl ⟨by rw [lab_restrict_of_lt ha.2]; exact hl, hb'⟩)
    · exact .inr (.inr (.inl ⟨by rw [lab_restrict_of_lt hb.2]; exact hl, ha'⟩))
    · exact .inr (.inr (.inr (.inl ⟨u, by rw [lab_restrict_of_lt ha.2]; exact hla,
        by rw [lab_restrict_of_lt hb.2]; exact hlb⟩)))
    · exact .inr (.inr (.inr (.inr (.inl (.inl ⟨u, by rw [lab_restrict_of_lt ha.2]; exact hla,
        by rw [lab_restrict_of_lt hb.2]; exact hlb⟩)))))
    · exact .inr (.inr (.inr (.inr (.inl (.inr ⟨u, by rw [lab_restrict_of_lt ha.2]; exact hla,
        by rw [lab_restrict_of_lt hb.2]; exact hlb⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (barE_of_lab
        (fun _ h => by rw [lab_restrict_of_lt ha.2]; exact h)
        (fun _ h => by rw [lab_restrict_of_lt hb.2]; exact h) hE)))))
  · exact .inr (by show (G.restrict n).rf b = some a; simp [rf_restrict, hb.2]; exact h)

/-- **Well-formed thread creation and joins survive a closed prefix that keeps the unordered
spawns of its threads**: a closed prefix keeps the synchronising `spawn` of every thread it keeps an
event or a `join` of, by the creation and spawn-join edges; an unordered spawn has no such edge, so
the prefix is asked to keep it (`hu`), as every prefix of a run does. -/
theorem SyncWf.restrict (hG : G.SyncWf) {n : Nat → Nat} (hn : G.PorfClosed n)
    (hu : ∀ a b u, G.lab a = some (.spawn u .unsync) → G.mem b → b.idx < n b.tid →
      (b.tid = u ∨ G.lab b = some (.join u)) → a.idx < n a.tid) :
    (G.restrict n).SyncWf where
  spawned b hb hb0 := by
    obtain ⟨hbG, hbk⟩ := (mem_restrict n b).mp hb
    obtain ⟨a, k, ha⟩ := hG.spawned b hbG hb0
    refine ⟨a, k, ?_⟩
    cases k with
    | sync =>
      rw [lab_restrict_of_lt (hn a b (.inl (poStep_iff_union.mpr (.inr (.inl ⟨ha, hbG⟩)))) hbk)]
      exact ha
    | unsync => rw [lab_restrict_of_lt (hu a b _ ha hbG hbk (.inl rfl))]; exact ha
  spawn_once a b u k k' ha hb :=
    hG.spawn_once a b u k k' (lab_of_restrict ha).2 (lab_of_restrict hb).2
  spawn_ne_zero a k ha := hG.spawn_ne_zero a k (lab_of_restrict ha).2
  join_spawned b u hb := by
    obtain ⟨hbk, hbG⟩ := lab_of_restrict hb
    obtain ⟨a, k, ha⟩ := hG.join_spawned b u hbG
    refine ⟨a, k, ?_⟩
    cases k with
    | sync =>
      rw [lab_restrict_of_lt
        (hn a b (.inl (poStep_iff_union.mpr (.inr (.inr (.inr (.inl ⟨u, ha, hbG⟩)))))) hbk)]
      exact ha
    | unsync => rw [lab_restrict_of_lt (hu a b u ha (mem_of_lab hbG) hbk (.inr hbG))]; exact ha
  join_once a b u ha hb := hG.join_once a b u (lab_of_restrict ha).2 (lab_of_restrict hb).2
  po_acyclic := Acyclic.mono (po_restrict n) hG.po_acyclic

/-! ## Dropping a thread's last event -/

theorem mem_dropLast (t : Nat) (e : Eid) :
    (G.dropLast t).mem e ↔ G.mem e ∧ e ≠ G.lastOf t := by
  unfold dropLast lensDrop lastOf
  rw [mem_restrict, mem_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun he => ?_⟩
    subst he; simp at h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    split
    · rename_i ht
      have : e.idx ≠ G.len t - 1 := fun hi => h2 (by cases e; simp_all)
      subst ht; omega
    · exact h1

theorem lt_lensDrop {t : Nat} {e : Eid} (he : G.mem e) (hne : e ≠ G.lastOf t) :
    e.idx < G.lensDrop t e.tid := by
  have := (mem_dropLast t e).mpr ⟨he, hne⟩
  exact ((mem_restrict _ e).mp this).2

theorem sum_update (N t : Nat) (f g : Nat → Nat) (ht : t < N) (hfg : ∀ u, u ≠ t → f u = g u)
    (h : f t + 1 = g t) : ((List.range N).map f).sum + 1 = ((List.range N).map g).sum := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    by_cases hN : t = N
    · subst hN
      have : ((List.range t).map f).sum = ((List.range t).map g).sum := by
        congr 1; apply List.map_congr_left; intro u hu
        exact hfg u (by simp at hu; omega)
      omega
    · have := ih (by omega); have := hfg N (Ne.symm hN); omega

theorem size_dropLast {t : Nat} (ht : 0 < G.len t) : (G.dropLast t).size + 1 = G.size := by
  have htl : t < G.thr.length := thr_length_of_mem (e := ⟨t, 0⟩) ((mem_iff _).mpr ht)
  unfold size dropLast
  rw [thr_length_restrict]
  apply sum_update _ t _ _ htl
  · intro u hu; rw [len_restrict]; simp [lensDrop, hu]
  · rw [len_restrict]; simp [lensDrop]; omega

theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h; simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem size_eq_zero (h : G.size = 0) (e : Eid) : ¬ G.mem e := by
  intro he
  have htl := thr_length_of_mem he
  rw [mem_iff] at he
  have : G.len e.tid ≤ G.size := by
    unfold size
    apply le_sum_of_mem
    simp only [List.mem_map, List.mem_range]
    exact ⟨e.tid, htl, rfl⟩
  omega

theorem exists_mem_of_size (h : G.size ≠ 0) : ∃ e, G.mem e := by
  have : ∀ N, ((List.range N).map G.len).sum ≠ 0 → ∃ u, 0 < G.len u := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      intro hs
      by_cases hN : G.len N = 0
      · exact ih (by omega)
      · exact ⟨N, by omega⟩
  obtain ⟨u, hu⟩ := this _ h
  exact ⟨⟨u, 0⟩, (mem_iff _).mpr hu⟩

/-! ## The initialising thread in a prefix -/

/-- **A closed prefix keeps the initialising thread whole** (`G.len 0 ≤ n 0`) as soon as it keeps
an event of another thread, when thread `0` comes first (`InitFirst`), so it keeps every initial
write: what a construction that puts thread `0` first produces. -/
theorem InitFirst.whole (hG : G.InitFirst) {n : Nat → Nat} (hn : G.PorfClosed n) {b : Eid}
    (hb : G.mem b) (hb0 : b.tid ≠ 0) (hk : b.idx < n b.tid) : G.len 0 ≤ n 0 := by
  cases h0 : G.len 0 with
  | zero => exact Nat.zero_le _
  | succ k =>
    have ha : G.mem ⟨0, k⟩ := (mem_iff _).mpr (by simp [h0])
    have : k < n 0 := hn.of_po (hG _ _ ha hb rfl hb0) hk
    omega

end Graph
end FVM.Concurrency
