import FVM.Libraries.Concurrency.Graph.Basic

/-!
# The graph of one thread

The graph of one thread's labels, a conservative extension of the order of a list
(docs: graph of a pool run, "Reading the graph off the keys"):

* **Conservative extension** (one thread): the graph of one thread's labels (`oneThread`) has
  program order exactly the order of the list when the thread neither spawns nor joins itself
  and joins a thread only after spawning it (`oneThread_po`, `SyncEdgesForward`), no reads-from,
  `porf = po` acyclic. The graph of a trace of observable events
  (`Graph.ofTrace`) is well formed, its observable projection is the trace
  (`Graph.ofTrace_obsThread`), and the trace order is a linearization of `porf` with the trace as
  observable sequence (`Graph.ofTrace_isLin`, `Graph.ofTrace_obsSeq`). A pool run of one thread has
  that thread's graph (`graph_single`, `PoolGraph.Ann`).
-/

namespace FVM.Concurrency

open Graph

variable {Md X V O : Type}

/-! ## One thread -/

/-- The graph of one thread's labels: no reads-from, no coherence. -/
def oneThread (l : List (Lab Md X V O)) : Graph Md X V O where
  thr := [l]
  rf _ := none
  co _ _ := False

/-- A trace of observable events as a graph: one thread of `obs` labels. -/
def Graph.ofTrace (l : List O) : Graph Md X V O := oneThread (l.map Lab.obs)

theorem oneThread_lab (l : List (Lab Md X V O)) (e : Eid) :
    (oneThread l).lab e = if e.tid = 0 then l[e.idx]? else none := by
  rcases e with ⟨t, i⟩
  cases t <;> simp [Graph.lab, oneThread]

theorem oneThread_mem (l : List (Lab Md X V O)) (e : Eid) :
    (oneThread l).mem e ↔ e.tid = 0 ∧ e.idx < l.length := by
  simp only [Graph.mem, oneThread_lab]
  split <;> simp_all

/-- **The synchronisation edges of the list `l` go forward**: every `join u` comes after every
`spawn u` (a pool never joins a thread before creating it: the join of a thread that does not exist
yet is a fault); the failed-join edges go forward: a join of `u` attempted before its creation
comes before every `spawn u`, and a join of `u` attempted after `u` was joined comes after every
`join u`; and the barrier edges go forward (`Lab.barEdge`): every arrival at a phase comes before
every leave of it, and every synchronising drop before every leave of the first phase it counts in
(a phase is left once complete, after its last arrival or drop). -/
def SyncEdgesForward (l : List (Lab Md X V O)) : Prop :=
  (∀ i j u : Nat, l[i]? = some (Lab.spawn u) → l[j]? = some (Lab.join u) → i < j) ∧
  (∀ i j u : Nat, l[i]? = some (Lab.early u) → l[j]? = some (Lab.spawn u) → i < j) ∧
  (∀ i j u : Nat, l[i]? = some (Lab.join u) → l[j]? = some (Lab.rejoin u) → i < j) ∧
  (∀ (i j : Nat) (la lb : Lab Md X V O), l[i]? = some la → l[j]? = some lb → la.barEdge lb = true →
    i < j)

/-- A list with no `spawn`, no `rejoin` and no leave of a barrier phase has its synchronisation
edges forward. -/
theorem syncEdgesForward_of_forall {l : List (Lab Md X V O)}
    (h : ∀ u, Lab.spawn u ∉ l ∧ Lab.rejoin u ∉ l) (hb : ∀ β n d, Lab.leave β n d ∉ l) :
    SyncEdgesForward l :=
  ⟨fun _ _ u hi _ => absurd (List.mem_of_getElem? hi) (h u).1,
    fun _ _ u _ hj => absurd (List.mem_of_getElem? hj) (h u).1,
    fun _ _ u _ hj => absurd (List.mem_of_getElem? hj) (h u).2,
    fun _ _ _ _ _ hj he => by
      obtain ⟨β, n, ⟨-, d, rfl⟩ | ⟨-, m, k, rfl, -⟩⟩ := Lab.barEdge_iff.mp he
      · exact absurd (List.mem_of_getElem? hj) (hb β n d)
      · exact absurd (List.mem_of_getElem? hj) (hb β m (some k))⟩

/-- **Program order of one thread is the order of its list**, when the thread neither spawns
nor joins itself (a pool never lets it: a child's id is fresh, and a self-join is a fault) and its
cross-thread edges go forward in the list (`SyncEdgesForward`: a join after the spawn, the
failed-join and barrier edges forward). -/
theorem oneThread_po (l : List (Lab Md X V O)) (hl : Lab.spawn 0 ∉ l ∧ Lab.join 0 ∉ l)
    (hsj : SyncEdgesForward l) (a b : Eid) :
    (oneThread l).po a b ↔ a.tid = 0 ∧ b.tid = 0 ∧ a.idx < b.idx ∧ b.idx < l.length := by
  have step : ∀ a b, (oneThread l).poStep a b ↔ (oneThread l).sb a b := by
    intro a b
    refine ⟨fun h => ?_, fun h => poStep_iff_union.mpr (.inl h)⟩
    rcases poStep_iff_union.mp h with h | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨u, ha, hb⟩ |
      (⟨u, ha, hb⟩ | ⟨u, ha, hb⟩) | hE
    · exact h
    · have h0 := ((oneThread_mem l b).mp hb).1
      rw [oneThread_lab, h0] at ha
      split at ha
      · exact absurd (List.mem_of_getElem? ha) hl.1
      · cases ha
    · have h0 := ((oneThread_mem l a).mp ha).1
      rw [oneThread_lab, h0] at hb
      split at hb
      · exact absurd (List.mem_of_getElem? hb) hl.2
      · cases hb
    · have hmb := mem_of_lab hb
      have h0a := ((oneThread_mem l a).mp (mem_of_lab ha)).1
      have h0b := ((oneThread_mem l b).mp hmb).1
      simp only [oneThread_lab, h0a, h0b, ↓reduceIte] at ha hb
      exact ⟨h0a.trans h0b.symm, hsj.1 _ _ _ ha hb, hmb⟩
    · have hmb := mem_of_lab hb
      have h0a := ((oneThread_mem l a).mp (mem_of_lab ha)).1
      have h0b := ((oneThread_mem l b).mp hmb).1
      simp only [oneThread_lab, h0a, h0b, ↓reduceIte] at ha hb
      exact ⟨h0a.trans h0b.symm, hsj.2.1 _ _ _ ha hb, hmb⟩
    · have hmb := mem_of_lab hb
      have h0a := ((oneThread_mem l a).mp (mem_of_lab ha)).1
      have h0b := ((oneThread_mem l b).mp hmb).1
      simp only [oneThread_lab, h0a, h0b, ↓reduceIte] at ha hb
      exact ⟨h0a.trans h0b.symm, hsj.2.2.1 _ _ _ ha hb, hmb⟩
    · obtain ⟨la, hla, lb, hlb, he⟩ := (barE_iff a b).mp hE
      have ha : (oneThread l).lab a = some la := Option.mem_toList.mp hla
      have hb : (oneThread l).lab b = some lb := Option.mem_toList.mp hlb
      have hmb := mem_of_lab hb
      have h0a := ((oneThread_mem l a).mp (mem_of_lab ha)).1
      have h0b := ((oneThread_mem l b).mp hmb).1
      simp only [oneThread_lab, h0a, h0b, ↓reduceIte] at ha hb
      exact ⟨h0a.trans h0b.symm, hsj.2.2.2 _ _ _ _ ha hb he, hmb⟩
  have sb_iff : ∀ a b, (oneThread l).sb a b ↔
      a.tid = 0 ∧ b.tid = 0 ∧ a.idx < b.idx ∧ b.idx < l.length := by
    intro a b
    simp only [Graph.sb, oneThread_mem]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩; exact ⟨h₁ ▸ h₃, h₃, h₂, h₄⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩; exact ⟨h₁.trans h₂.symm, h₃, h₂, h₄⟩
  rw [← sb_iff]
  constructor
  · intro h
    induction h with
    | single h1 => exact (step _ _).mp h1
    | tail _ h2 ih =>
      have h2 := (sb_iff _ _).mp ((step _ _).mp h2)
      have ih := (sb_iff _ _).mp ih
      exact (sb_iff _ _).mpr ⟨ih.1, h2.2.1, by omega, h2.2.2.2⟩
  · exact fun h => .single (poStep_iff_union.mpr (.inl h))

theorem oneThread_porf (l : List (Lab Md X V O)) (a b : Eid) :
    (oneThread l).porf a b ↔ (oneThread l).po a b := by
  simp [Graph.porf, Rel.union, Graph.rfE, oneThread]

theorem oneThread_acyclic (l : List (Lab Md X V O)) (hl : Lab.spawn 0 ∉ l ∧ Lab.join 0 ∉ l)
    (hsj : SyncEdgesForward l) : Acyclic (oneThread l).porf :=
  acyclic_of_rank Eid.idx fun a b h =>
    ((oneThread_po l hl hsj a b).mp ((oneThread_porf l a b).mp h)).2.2.1

theorem Graph.ofTrace_sync (l : List O) :
    Lab.spawn 0 ∉ l.map (Lab.obs (Md := Md) (X := X) (V := V)) ∧
      Lab.join 0 ∉ l.map (Lab.obs (Md := Md) (X := X) (V := V)) := by
  simp

theorem Graph.ofTrace_syncEdgesForward (l : List O) :
    SyncEdgesForward (l.map (Lab.obs (Md := Md) (X := X) (V := V))) :=
  syncEdgesForward_of_forall (fun _ => by simp) (fun _ _ _ => by simp)

/-- **Program order of a trace's graph is the order of the trace.** -/
theorem Graph.ofTrace_po (l : List O) (a b : Eid) :
    (Graph.ofTrace l : Graph Md X V O).po a b ↔
      a.tid = 0 ∧ b.tid = 0 ∧ a.idx < b.idx ∧ b.idx < l.length := by
  rw [Graph.ofTrace, oneThread_po _ (Graph.ofTrace_sync l) (Graph.ofTrace_syncEdgesForward l),
    List.length_map]

theorem Graph.ofTrace_isW (l : List O) (e : Eid) : ¬ (Graph.ofTrace l : Graph Md X V O).isW e := by
  rintro ⟨lb, hl, hw⟩
  simp only [Graph.ofTrace, oneThread_lab] at hl
  split at hl
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at hl
    obtain ⟨o, _, rfl⟩ := hl
    simp [Lab.isW] at hw
  · cases hl

theorem Graph.ofTrace_isR (l : List O) (e : Eid) : ¬ (Graph.ofTrace l : Graph Md X V O).isR e := by
  rintro ⟨lb, hl, hr⟩
  simp only [Graph.ofTrace, oneThread_lab] at hl
  split at hl
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at hl
    obtain ⟨o, _, rfl⟩ := hl
    simp [Lab.isR] at hr
  · cases hl

theorem Graph.ofTrace_wf (l : List O) : (Graph.ofTrace l : Graph Md X V O).Wf where
  rf_dom _ _ h := by cases h
  co_dom _ _ h := h.elim
  co_irrefl _ h := h
  co_trans _ _ _ h := h.elim
  co_total a _ ha := absurd ha (Graph.ofTrace_isW l a)

theorem filterMap_obs (l : List O) :
    (l.map (Lab.obs (Md := Md) (X := X) (V := V))).filterMap Lab.obs? = l := by
  induction l with
  | nil => rfl
  | cons o l ih => show o :: (l.map Lab.obs).filterMap Lab.obs? = o :: l; rw [ih]

theorem Graph.ofTrace_obsThread (l : List O) : (Graph.ofTrace l : Graph Md X V O).obsThread 0 = l :=
  filterMap_obs l

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (by simp),
      filterMap_congr_mem (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem filterMap_range_getElem? {α β : Type} (r : List α) (h : α → Option β) :
    (List.range r.length).filterMap (fun k => r[k]?.bind h) = r.filterMap h := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero, Option.bind_some, Function.comp_def,
      List.getElem?_cons_succ, ih, List.filterMap_cons]

/-- The trace order of a one-thread graph with `n` events. -/
def traceIds (n : Nat) : List Eid := (List.range n).map fun i => ⟨0, i⟩

theorem getElem?_traceIds (n k : Nat) :
    (traceIds n)[k]? = if k < n then some ⟨0, k⟩ else none := by
  simp only [traceIds, List.getElem?_map]
  split
  · next h => rw [List.getElem?_range h]; rfl
  · next h => rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]; rfl

/-- The trace order is a linearization of `porf` (here `po`). -/
theorem Graph.ofTrace_isLin (l : List O) :
    (Graph.ofTrace l : Graph Md X V O).IsLin (Graph.ofTrace l : Graph Md X V O).porf
      (traceIds l.length) where
  nodup := by
    unfold traceIds
    rw [List.Nodup, List.pairwise_map]
    exact List.nodup_range.imp fun h e => h (by injection e)
  mem_iff e := by
    rcases e with ⟨t, i⟩
    simp only [traceIds, List.mem_map, List.mem_range, Graph.ofTrace, oneThread_mem,
      List.length_map]
    constructor
    · rintro ⟨i', hi', he⟩; cases he; exact ⟨rfl, hi'⟩
    · rintro ⟨rfl, hi⟩; exact ⟨i, hi, rfl⟩
  ext a b h := by
    rw [Graph.ofTrace, oneThread_porf,
      oneThread_po _ (Graph.ofTrace_sync l) (Graph.ofTrace_syncEdgesForward l)] at h
    obtain ⟨ha, hb, hab, hbl⟩ := h
    rcases a with ⟨ta, ia⟩; rcases b with ⟨tb, ib⟩
    simp only at ha hb hab hbl; subst ha; subst hb
    simp only [List.length_map] at hbl
    refine ⟨ia, ib, hab, ?_, ?_⟩
    · rw [getElem?_traceIds]; simp [Nat.lt_trans hab hbl]
    · rw [getElem?_traceIds]; simp [hbl]

/-- Along the trace order, the observable sequence of a trace's graph is the trace. -/
theorem Graph.ofTrace_obsSeq (l : List O) :
    (Graph.ofTrace l : Graph Md X V O).obsSeq (traceIds l.length) = l := by
  simp only [Graph.obsSeq, traceIds, List.filterMap_map, Function.comp_def, Graph.ofTrace,
    oneThread_lab, ite_true]
  have := filterMap_range_getElem? (l.map (Lab.obs (Md := Md) (X := X) (V := V))) Lab.obs?
  simp only [List.length_map] at this
  rw [this, filterMap_obs]

end FVM.Concurrency
