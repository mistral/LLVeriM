import FVM.Libraries.Concurrency.PoolGraph.OneThread
import FVM.Libraries.Concurrency.Pool.Events.Thread

/-!
# Labelled runs, and the graph read off their annotations

The run's events that the graph keeps, each with its thread and its label, and the graph whose
cross-thread edges the events' annotations name (docs: graph of a pool run, "Reading the graph off
the keys"):

* **Labelled runs.** `LabRun Md X V O`: the run's events that the graph keeps, each with its thread
  and its label. A pool run becomes one by labelling its events (`labelRun`: a memory event by its
  access, a `spawn` and a `join` by themselves, a thread's own event by an observable label or not
  at all). A re-interleaving of the run has the same graph (`graph_of_sameThreads`).
* **Reads-from and coherence from annotations** (`poolGraph`): a write carries a coherence key, a
  read the key of the write it reads from (`srcOf`, `srcOf_spec`); the graph depends only on the
  per-thread projections (`poolGraph_of_sameThreads`), a one-thread run has its thread's order
  as program order (`poolGraph_po_single`), the graph is well formed when the annotations are
  (`poolGraph_wf`), and a read that names a source no write has makes it ill-formed
  (`not_wf_of_srcOf_missing`).
* **The run and its graph:** the `k`-th entry of a run is event `idAt k` of its graph
  (`lab_idAt`, `LabRun.idAt_eq`), so the pool's observable trace is the observable projection of
  the graph along the run order (`obsSeq_ids`). Distinct entries are distinct events
  (`LabRun.idAt_inj`), every event of the graph is an entry's (`LabRun.exists_idAt`), and within a
  thread a later event is a later entry (`LabRun.lt_of_idx_lt`), with `countP_take_lt` and
  `exists_countP_take` on lists; `filterMap_split₁` and `filterMap_split₂` serve the rank below.
-/

namespace FVM.Concurrency

open Graph

variable {Md X V O : Type}

/-! ## Pool runs -/

/-- A pool run: the interleaved trace, each event tagged with its thread. -/
abbrev LabRun (Md X V O : Type) := List (Nat × Lab Md X V O)

/-- Thread `t`'s log in a run: its events in run order. Across the pool's steps this is the
thread's program order. Within one step it is a convention of the pool: the step's own events
come first, then its memory events (`Pool.Basic`), whatever order the step performed them
in. A model must not read program order between an observable event and a memory event of the
same step. -/
def LabRun.proj (r : LabRun Md X V O) (t : Nat) : List (Lab Md X V O) := r.filterMap (selThr t)

/-- The graph of a run over `n` threads, with the reads-from and coherence the memory chose. -/
def LabRun.graph (r : LabRun Md X V O) (n : Nat) (rf : Eid → Option Eid) (co : Eid → Eid → Prop) :
    Graph Md X V O :=
  ⟨(List.range n).map r.proj, rf, co⟩

/-- A thread's projection is the thread's events of `Pool.Events.Thread`, without the tag. -/
theorem LabRun.proj_eq (r : LabRun Md X V O) (t : Nat) :
    r.proj t = (Concurrency.projThr Prod.fst r t).map Prod.snd := filterMap_sel r t

/-- **A re-interleaving of a run has the same graph**: the graph reads only the per-thread
projections. -/
theorem graph_of_sameThreads {r r' : LabRun Md X V O} (h : SameThreads Prod.fst r r') (n : Nat)
    (rf : Eid → Option Eid) (co : Eid → Eid → Prop) : r.graph n rf co = r'.graph n rf co := by
  have : r.proj = r'.proj := funext fun t => by rw [LabRun.proj_eq, LabRun.proj_eq, h t]
  simp only [LabRun.graph, this]

/-- The labelled run of a run of events `P` tagged with their thread: each event the labelling
`lab` keeps, with its thread and its label. For a pool, `lab` labels a memory event by its access,
a `spawn` and a `join` by themselves, and a thread's own event by an observable label or not at
all. -/
def labelRun {P : Type} (lab : P → Option (Lab Md X V O)) (L : List (Nat × P)) : LabRun Md X V O :=
  L.filterMap fun p => (lab p.2).map fun l => (p.1, l)

/-- Labelling commutes with projecting on a thread. -/
theorem labelRun_proj {P : Type} (lab : P → Option (Lab Md X V O)) (L : List (Nat × P))
    (t : Nat) : (labelRun lab L).proj t = (Concurrency.projThr Prod.fst L t).filterMap (lab ·.2) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨u, x⟩ := p
    simp only [labelRun, LabRun.proj, Concurrency.projThr, List.filterMap_cons, List.filter_cons,
      beq_iff_eq] at ih ⊢
    cases hx : lab x <;> by_cases h : u = t <;> simp [selThr, h, hx, ih]

/-- Labelling keeps re-interleavings. -/
theorem labelRun_sameThreads {P : Type} (lab : P → Option (Lab Md X V O)) {L L' : List (Nat × P)}
    (h : SameThreads Prod.fst L L') :
    SameThreads Prod.fst (labelRun lab L) (labelRun lab L') := by
  intro t
  have key : ∀ M : List (Nat × P), Concurrency.projThr Prod.fst (labelRun lab M) t =
      ((Concurrency.projThr Prod.fst M t).filterMap (lab ·.2)).map ((t, ·)) := by
    intro M
    induction M with
    | nil => rfl
    | cons p M ih =>
      obtain ⟨u, x⟩ := p
      simp only [labelRun, Concurrency.projThr, List.filterMap_cons, List.filter_cons,
        beq_iff_eq] at ih ⊢
      cases hx : lab x <;> by_cases hu : u = t <;> simp_all
  rw [key, key, h t]

/-! ## Reads-from and coherence from the events' annotations -/

section Ann

variable {P K : Type} (lab : P → Option (Lab Md X V O))

/-- The run's event that is the graph's event `e`: the `e.idx`-th labelled event of thread
`e.tid`. -/
def evAt (L : List (Nat × P)) (e : Eid) : Option P :=
  ((Concurrency.projThr Prod.fst L e.tid).filter fun p => (lab p.2).isSome)[e.idx]?.map Prod.snd

/-- **The run's event behind a graph event is an entry of the graph event's thread**: `evAt`
reads thread `e.tid`'s entries only. -/
theorem tid_mem_of_evAt {L : List (Nat × P)} {e : Eid} {q : P} (h : evAt lab L e = some q) :
    (e.tid, q) ∈ L := by
  simp only [evAt, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  have hm := List.mem_of_getElem? hr
  simp only [List.mem_filter, Concurrency.projThr, beq_iff_eq] at hm
  obtain ⟨⟨hm, ht⟩, -⟩ := hm
  rw [← ht]
  exact hm

theorem getElem?_filterMap_eq {Q : Type} (l : List (Nat × Q)) (f : Q → Option (Lab Md X V O))
    (i : Nat) : ((l.filter fun p => (f p.2).isSome)[i]?.map Prod.snd).bind f =
      (l.filterMap (f ·.2))[i]? := by
  induction l generalizing i with
  | nil => simp
  | cons p l ih =>
    cases hp : f p.2 with
    | none => simp [hp, ih]
    | some x => cases i <;> simp [hp, ih]

/-- The graph's label of an event is the labelling of the run's event behind it. -/
theorem lab_evAt (L : List (Nat × P)) (n : Nat) (rf : Eid → Option Eid) (co : Eid → Eid → Prop)
    (e : Eid) (he : e.tid < n) :
    ((labelRun lab L).graph n rf co).lab e = (evAt lab L e).bind lab := by
  simp only [Graph.lab, LabRun.graph, List.getElem?_map, List.getElem?_range he, Option.map_some,
    Option.bind_some, labelRun_proj, evAt, getElem?_filterMap_eq]

/-- A re-interleaving keeps the run's event behind each graph event. -/
theorem evAt_of_sameThreads {L L' : List (Nat × P)} (h : SameThreads Prod.fst L L') (e : Eid) :
    evAt lab L e = evAt lab L' e := by
  simp only [evAt, h e.tid]

variable [LT K] [DecidableEq K] [DecidableEq X]

/-- The coherence key of the graph's event `e`, if the run's event behind it carries one. -/
def keyAt (key : P → Option K) (L : List (Nat × P)) (e : Eid) : Option K :=
  (evAt lab L e).bind key

/-- The labels of a pool run's graph over `n` threads, before reads-from and coherence. -/
abbrev poolLabels (L : List (Nat × P)) (n : Nat) : Graph Md X V O :=
  (labelRun lab L).graph n (fun _ => none) fun _ _ => False

/-- The event a read names as its source when no write matches: thread `n`'s first event, which
a graph over `n` threads does not have. A read that names no source has none (`rf = none`, which
the model reads as it chooses); a read that names a source no write at its location carries
gets this one, so that the graph is not well formed (`not_wf_of_srcOf_missing`). -/
def missingSrc (n : Nat) : Eid := ⟨n, 0⟩

/-- The source of the read `r`: the write at its location whose coherence key is the one the read
names (`src`), the first such in the graph's event order; `missingSrc n` when there is none.
Keys are unique per location in a well-formed graph (coherence is a strict total order on them),
so the source is determined. -/
def srcOf (src key : P → Option K) (L : List (Nat × P)) (n : Nat) (r : Eid) : Option Eid :=
  match (evAt lab L r).bind src with
  | none => none
  | some k => some (((poolLabels lab L n).events.find? fun w =>
      ((poolLabels lab L n).lab w).any Lab.isW && (poolLabels lab L n).loc? w ==
        (poolLabels lab L n).loc? r && keyAt lab key L w == some k).getD (missingSrc n))

/-- **The graph of a pool run over `n` threads**, with reads-from and coherence read off the events'
annotations: a write's coherence key `key` (coherence orders same-location writes by key; with a
dense key type, a new write can take any place among the writes present) and a read's source `src`,
the key of the write it reads from. Both ride on the event, in the mode of the access the memory
logs: the thread's oracle chooses them, as arguments of the request, where the memory leaves them
open, and the memory gives them otherwise (docs: pool, "Events and runs"); log order plays no
part. Sources name writes by key, not by event identity: neither the oracle nor the memory knows
the threads' event counts. -/
def poolGraph (src key : P → Option K) (L : List (Nat × P)) (n : Nat) : Graph Md X V O :=
  let G := poolLabels lab L n
  { thr := G.thr
    rf := srcOf lab src key L n
    co := fun a b => G.isW a ∧ G.isW b ∧ G.sameLoc a b ∧
      ∃ ka kb, keyAt lab key L a = some ka ∧ keyAt lab key L b = some kb ∧ ka < kb }

omit [LT K] [DecidableEq K] [DecidableEq X] in
theorem missingSrc_not_mem (L : List (Nat × P)) (n : Nat) (rf : Eid → Option Eid)
    (co : Eid → Eid → Prop) : ¬ ((labelRun lab L).graph n rf co).mem (missingSrc n) := by
  simp [Graph.mem, Graph.lab, LabRun.graph, missingSrc]

/-- **A read's source is a write at its location carrying the key the read names**, or the
missing source. -/
theorem srcOf_spec {src key : P → Option K} {L : List (Nat × P)} {n : Nat} {r w : Eid}
    (h : srcOf lab src key L n r = some w) :
    ((poolGraph lab src key L n).isW w ∧
      (poolGraph lab src key L n).loc? w = (poolGraph lab src key L n).loc? r ∧
      keyAt lab key L w = (evAt lab L r).bind src) ∨ w = missingSrc n := by
  unfold srcOf at h
  split at h
  · cases h
  · rename_i k hk
    cases hf : List.find? _ (poolLabels lab L n).events with
    | none => rw [hf] at h; cases h; exact .inr rfl
    | some w' =>
      rw [hf] at h; cases h
      have := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact .inl ⟨(has_iff _ _).mpr this.1.1, this.1.2, this.2.trans hk.symm⟩

/-- **A read that names a source no write has makes the graph ill-formed**: its source is the
missing one, which is not a write of the graph. -/
theorem not_wf_of_srcOf_missing {src key : P → Option K} {L : List (Nat × P)} {n : Nat} {r : Eid}
    (h : srcOf lab src key L n r = some (missingSrc n)) : ¬ (poolGraph lab src key L n).Wf :=
  fun hw => missingSrc_not_mem lab L n (fun _ => none) (fun _ _ => False)
    (mem_of_has (hw.rf_dom r _ h).2.1)

/-- **A re-interleaving of a pool run has the same graph.** -/
theorem poolGraph_of_sameThreads (src key : P → Option K) {L L' : List (Nat × P)}
    (h : SameThreads Prod.fst L L') (n : Nat) :
    poolGraph lab src key L n = poolGraph lab src key L' n := by
  have he : evAt lab L = evAt lab L' := funext (evAt_of_sameThreads lab h)
  have hG : poolLabels lab L n = poolLabels lab L' n :=
    graph_of_sameThreads (labelRun_sameThreads lab h) _ _ _
  have hk : keyAt lab key L = keyAt lab key L' := by funext e; simp only [keyAt, he]
  have hs : srcOf lab src key L n = srcOf lab src key L' n := by
    funext r; unfold srcOf; rw [he, hG, hk]
  simp only [poolGraph, hs, hk, hG]

/-! ### Runs that agree on what the graph reads of their events -/

section Congr

variable {P' : Type} (lab' : P' → Option (Lab Md X V O))

omit [LT K] [DecidableEq K] [DecidableEq X] in
/-- Renaming a run's events (`g`, the threads kept) renames the event behind each graph event. -/
theorem evAt_map (g : P → P') (L : List (Nat × P)) (e : Eid) :
    evAt lab' (L.map fun p => (p.1, g p.2)) e = (evAt (lab' ∘ g) L e).map g := by
  simp only [evAt, Concurrency.projThr, List.filter_map, List.getElem?_map, Option.map_map]
  rfl

omit [LT K] [DecidableEq K] [DecidableEq X] in
/-- Renaming a run's events keeps its labelled run, labelled through the renaming. -/
theorem labelRun_map (g : P → P') (L : List (Nat × P)) :
    labelRun lab' (L.map fun p => (p.1, g p.2)) = labelRun (lab' ∘ g) L := by
  simp only [labelRun, List.filterMap_map]
  rfl

/-- **Renaming a run's events keeps its graph**, its labels, sources and keys read through the
renaming. -/
theorem poolGraph_map (src' key' : P' → Option K) (g : P → P') (L : List (Nat × P)) (n : Nat) :
    poolGraph lab' src' key' (L.map fun p => (p.1, g p.2)) n =
      poolGraph (lab' ∘ g) (src' ∘ g) (key' ∘ g) L n := by
  have he : evAt lab' (L.map fun p => (p.1, g p.2)) = fun e => (evAt (lab' ∘ g) L e).map g :=
    funext (evAt_map lab' g L)
  have hG : poolLabels lab' (L.map fun p => (p.1, g p.2)) n = poolLabels (lab' ∘ g) L n := by
    simp only [poolLabels, labelRun_map]
  have hk : keyAt lab' key' (L.map fun p => (p.1, g p.2)) = keyAt (lab' ∘ g) (key' ∘ g) L := by
    funext e; simp only [keyAt, he, Option.bind_map]
  have hs : srcOf lab' src' key' (L.map fun p => (p.1, g p.2)) n =
      srcOf (lab' ∘ g) (src' ∘ g) (key' ∘ g) L n := by
    funext r; unfold srcOf; rw [he, hG, hk, Option.bind_map]
  simp only [poolGraph, hs, hk, hG]

/-- **Runs that agree on what the graph reads of their events have the same graph**: entry by
entry, the thread, the label, the source a reading event names and the key a writing event
carries. The events may differ in anything else: a key no labelling reads (a read's), a source
(a write's), or a part of the event the labelling forgets. -/
theorem poolGraph_congr (src key : P → Option K) (src' key' : P' → Option K)
    {L : List (Nat × P)} {L' : List (Nat × P')}
    (h : L.map (fun p => (p.1, lab p.2, src p.2, key p.2)) =
      L'.map (fun p => (p.1, lab' p.2, src' p.2, key' p.2))) (n : Nat) :
    poolGraph lab src key L n = poolGraph lab' src' key' L' n := by
  have h1 := poolGraph_map (Md := Md) (X := X) (V := V) (O := O) Prod.fst (fun z => z.2.1)
    (fun z => z.2.2) (fun p => (lab p, src p, key p)) L n
  have h2 := poolGraph_map (Md := Md) (X := X) (V := V) (O := O) Prod.fst (fun z => z.2.1)
    (fun z => z.2.2) (fun p => (lab' p, src' p, key' p)) L' n
  exact h1.symm.trans (h ▸ h2)

end Congr

/-- **One thread:** a pool run all of whose events are thread `0`'s has, as program order, the
order of that thread's labelled events, when the thread neither spawns nor joins itself and its
cross-thread edges go forward (`SyncEdgesForward`), as in a pool's runs. -/
theorem poolGraph_po_single (src key : P → Option K) (L : List (Nat × P))
    (h0 : ∀ p ∈ L, p.1 = 0) (hl : ∀ p ∈ L, lab p.2 ≠ some (.spawn 0) ∧ lab p.2 ≠ some (.join 0))
    (hsj : SyncEdgesForward (L.filterMap (lab ·.2))) (a b : Eid) :
    (poolGraph lab src key L 1).po a b ↔ a.tid = 0 ∧ b.tid = 0 ∧ a.idx < b.idx ∧
      b.idx < (L.filterMap (lab ·.2)).length := by
  have hproj : Concurrency.projThr Prod.fst L 0 = L := List.filter_eq_self.mpr fun p hp => by
    simp [h0 p hp]
  have hthr : (poolGraph lab src key L 1).thr = [L.filterMap (lab ·.2)] := by
    simp [poolGraph, poolLabels, LabRun.graph, labelRun_proj, hproj]
  have hpo : (poolGraph lab src key L 1).po = (oneThread (L.filterMap (lab ·.2)) :
      Graph Md X V O).po := po_eq_of_thr (by rw [hthr]; rfl)
  rw [hpo, oneThread_po _ ?_ hsj]
  constructor <;> intro h <;> obtain ⟨p, hp, hpl⟩ := List.mem_filterMap.mp h
  · exact (hl p hp).1 hpl
  · exact (hl p hp).2 hpl

omit [LT K] [DecidableEq K] [DecidableEq X] in
/-- The run's event behind a graph event has a label. -/
theorem lab_isSome_of_evAt {L : List (Nat × P)} {r : Eid} {q : P} (h : evAt lab L r = some q) :
    (lab q).isSome := by
  unfold evAt at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (List.mem_filter.mp (List.mem_of_getElem? hx)).2

omit [LT K] [DecidableEq K] [DecidableEq X] in
/-- A graph event with a run event behind it is an event of the graph over `n` threads, when the
run's events belong to them. -/
theorem mem_of_evAt {L : List (Nat × P)} {n : Nat} (htag : ∀ p ∈ L, p.1 < n) {r : Eid} {q : P}
    (h : evAt lab L r = some q) : (poolLabels lab L n).mem r := by
  have ht : r.tid < n := by
    refine Classical.byContradiction fun hn => ?_
    have : Concurrency.projThr Prod.fst L r.tid = [] := List.filter_eq_nil_iff.mpr fun p hp => by
      have := htag p hp; simp; omega
    simp [evAt, this] at h
  unfold Graph.mem
  rw [lab_evAt lab L n _ _ r ht, h]
  simpa using lab_isSome_of_evAt lab h

/-- **The graph of a pool run is well formed when its annotations are**: every event that names a
source is a read, and a write at its location carries the key it names; every write carries a
key, and no two writes at one location share one; the keys are strictly totally ordered; and the
run's events belong to its `n` threads. The hypotheses but the order are checks on the graph's
events. -/
theorem poolGraph_wf {src key : P → Option K} {L : List (Nat × P)} {n : Nat}
    (hirr : ∀ k : K, ¬ k < k) (htr : ∀ a b c : K, a < b → b < c → a < c)
    (htot : ∀ a b : K, a ≠ b → a < b ∨ b < a) (htag : ∀ p ∈ L, p.1 < n)
    (hsrc : ∀ r ∈ (poolLabels lab L n).events, ∀ k ∈ ((evAt lab L r).bind src).toList,
      (poolLabels lab L n).isR r ∧ ∃ w ∈ (poolLabels lab L n).events,
        (poolLabels lab L n).isW w ∧ (poolLabels lab L n).loc? w = (poolLabels lab L n).loc? r ∧
        keyAt lab key L w = some k)
    (hkey : ∀ w ∈ (poolLabels lab L n).events, (poolLabels lab L n).isW w →
      (keyAt lab key L w).isSome)
    (huniq : ∀ a ∈ (poolLabels lab L n).events, ∀ b ∈ (poolLabels lab L n).events,
      (poolLabels lab L n).isW a → (poolLabels lab L n).isW b →
      (poolLabels lab L n).sameLoc a b → keyAt lab key L a = keyAt lab key L b → a = b) :
    (poolGraph lab src key L n).Wf := by
  have hev : ∀ {e}, (poolLabels lab L n).mem e → e ∈ (poolLabels lab L n).events :=
    (mem_events _).mpr
  have sameLoc_symm : ∀ {a b}, (poolLabels lab L n).sameLoc a b →
      (poolLabels lab L n).sameLoc b a := fun ⟨x, ha, hb⟩ => ⟨x, hb, ha⟩
  refine ⟨fun r w h => ?_, fun a b h => ⟨h.1, h.2.1, h.2.2.1⟩, fun a h => ?_,
    fun a b c h₁ h₂ => ?_, fun a b hA hB hab hne => ?_⟩
  · change srcOf lab src key L n r = some w at h
    unfold srcOf at h
    split at h
    · cases h
    · rename_i k hk
      obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨hR, w', hw'e, hW', hloc', hkey'⟩ :=
        hsrc r (hev (mem_of_evAt lab htag hq)) k (by simp [hk])
      generalize hf : List.find? _ (poolLabels lab L n).events = res at h
      cases res with
      | none =>
        have := List.find?_eq_none.mp hf w' hw'e
        simp [(has_iff _ _).mp hW', hloc', hkey'] at this
      | some w'' =>
        cases h
        have hp := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        obtain ⟨⟨hW, hloc⟩, -⟩ := hp
        refine ⟨hR, (has_iff _ _).mpr hW, ?_⟩
        obtain ⟨l, hl, hr⟩ := hR
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Lab.loc?_isSome_of_isR hr)
        have hrx : (poolLabels lab L n).loc? r = some x := by simp [Graph.loc?, hl, hx]
        exact ⟨x, hrx, hloc.trans hrx⟩
  · obtain ⟨-, -, -, ka, kb, ha, hb, hlt⟩ := h
    rw [ha] at hb; cases hb; exact hirr _ hlt
  · obtain ⟨hA, -, ⟨x, hax, hbx⟩, ka, kb, h1, h2, hlt1⟩ := h₁
    obtain ⟨-, hC, ⟨y, hby, hcy⟩, kb', kc, h3, h4, hlt2⟩ := h₂
    rw [h2] at h3; cases h3
    rw [hbx] at hby; cases hby
    exact ⟨hA, hC, ⟨x, hax, hcy⟩, ka, kc, h1, h4, htr _ _ _ hlt1 hlt2⟩
  · obtain ⟨ka, hka⟩ := Option.isSome_iff_exists.mp (hkey a (hev (mem_of_has hA)) hA)
    obtain ⟨kb, hkb⟩ := Option.isSome_iff_exists.mp (hkey b (hev (mem_of_has hB)) hB)
    have hk : ka ≠ kb := fun he => hne
      (huniq a (hev (mem_of_has hA)) b (hev (mem_of_has hB)) hA hB hab (by rw [hka, hkb, he]))
    rcases htot ka kb hk with h | h
    · exact .inl ⟨hA, hB, hab, ka, kb, hka, hkb, h⟩
    · exact .inr ⟨hB, hA, sameLoc_symm hab, kb, ka, hkb, hka, h⟩

end Ann

/-- **One thread:** the pool run of a thread-0 log has that log's graph. -/
theorem proj_single (l : List (Lab Md X V O)) :
    LabRun.proj (l.map fun a => ((0 : Nat), a)) 0 = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [LabRun.proj, selThr, List.map_cons, List.filterMap_cons, ite_true] at ih ⊢
    rw [ih]

theorem graph_single (l : List (Lab Md X V O)) :
    LabRun.graph (l.map fun a => (0, a)) 1 (fun _ => none) (fun _ _ => False) = oneThread l := by
  unfold LabRun.graph oneThread
  congr 1
  show [LabRun.proj (l.map fun a => ((0 : Nat), a)) 0] = [l]
  rw [proj_single]

/-- The event name of a run's `k`-th entry: its thread and how many earlier entries it has. -/
def LabRun.idAt (r : LabRun Md X V O) (k : Nat) : Eid :=
  match r[k]? with
  | some p => ⟨p.1, (r.take k).countP fun q => decide (q.1 = p.1)⟩
  | none => ⟨0, 0⟩

/-- The run order, as event names. -/
def LabRun.ids (r : LabRun Md X V O) : List Eid := (List.range r.length).map r.idAt

theorem LabRun.proj_length (r : LabRun Md X V O) (t : Nat) :
    (r.proj t).length = r.countP fun q => decide (q.1 = t) := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    simp only [LabRun.proj, selThr, List.filterMap_cons, List.countP_cons] at ih ⊢
    by_cases h : p.1 = t <;> simp [h, ih]

theorem LabRun.proj_append (r r' : LabRun Md X V O) (t : Nat) :
    (r ++ r').proj t = r.proj t ++ r'.proj t := List.filterMap_append

/-- **A run's `k`-th entry is the event `idAt k` of its graph.** -/
theorem lab_idAt (r : LabRun Md X V O) (n : Nat) (rf : Eid → Option Eid) (co : Eid → Eid → Prop)
    (hn : ∀ p ∈ r, p.1 < n) (k : Nat) (hk : k < r.length) :
    (r.graph n rf co).lab (r.idAt k) = some r[k].2 := by
  have hr : r[k]? = some r[k] := List.getElem?_eq_getElem hk
  simp only [LabRun.idAt, hr]
  have ht : r[k].1 < n := hn _ (List.getElem_mem hk)
  simp only [Graph.lab, LabRun.graph, List.getElem?_map, List.getElem?_range ht, Option.map_some,
    Option.bind_some]
  generalize ht' : r[k].1 = t
  have hsplit : r.proj t = LabRun.proj (r.take k) t ++ LabRun.proj (r.drop k) t := by
    rw [← LabRun.proj_append, List.take_append_drop]
  rw [hsplit, List.getElem?_append_right (Nat.le_of_eq (LabRun.proj_length _ _)),
    LabRun.proj_length,
    Nat.sub_self, List.drop_eq_getElem_cons hk]
  simp only [LabRun.proj, selThr, List.filterMap_cons, ht', ↓reduceIte, List.getElem?_cons_zero]

/-- **The pool's observable trace is the graph's observable sequence along the run order.** -/
theorem obsSeq_ids (r : LabRun Md X V O) (n : Nat) (rf : Eid → Option Eid)
    (co : Eid → Eid → Prop) (hn : ∀ p ∈ r, p.1 < n) :
    (r.graph n rf co).obsSeq r.ids = r.filterMap fun p => p.2.obs? := by
  simp only [Graph.obsSeq, LabRun.ids, List.filterMap_map, Function.comp_def]
  rw [← filterMap_range_getElem? r (fun p => p.2.obs?)]
  apply filterMap_congr_mem
  intro k hk
  rw [List.mem_range] at hk
  rw [lab_idAt r n rf co hn k hk, List.getElem?_eq_getElem hk]
  rfl

/-! ## The run order on the graph's events -/

/-- Up to a later position, a list has more elements that `p` accepts than up to an earlier
position that holds one. -/
theorem countP_take_lt {α : Type} (l : List α) (p : α → Bool) {x y : Nat} (hxy : x < y)
    (hx : x < l.length) (hp : p l[x] = true) :
    (l.take x).countP p < (l.take y).countP p := by
  have h1 : (l.take (x + 1)).countP p = (l.take x).countP p + 1 := by
    rw [List.take_succ_eq_append_getElem hx, List.countP_append]
    simp [hp]
  have h2 : (l.take (x + 1)).countP p ≤ (l.take y).countP p := by
    have : (l.take y).take (x + 1) = l.take (x + 1) := by
      rw [List.take_take]; congr 1; omega
    rw [← this]
    exact (List.take_sublist _ _).countP_le
  omega

/-- The event of a run's entry: its thread, and how many earlier entries of that thread the run
has. -/
theorem LabRun.idAt_eq (r : LabRun Md X V O) {k : Nat} (hk : k < r.length) :
    r.idAt k = ⟨r[k].1, (r.take k).countP fun q => decide (q.1 = r[k].1)⟩ := by
  simp only [LabRun.idAt, List.getElem?_eq_getElem hk]

/-- **Within a thread, a later event of the graph is a later entry of the run.** -/
theorem LabRun.lt_of_idx_lt (r : LabRun Md X V O) {x y : Nat} (hx : x < r.length)
    (hy : y < r.length) (ht : (r.idAt x).tid = (r.idAt y).tid)
    (hi : (r.idAt x).idx < (r.idAt y).idx) : x < y := by
  rw [r.idAt_eq hx, r.idAt_eq hy] at ht hi
  simp only at ht hi
  simp only [ht] at hi
  refine Nat.lt_of_not_le fun hyx => ?_
  rcases Nat.lt_or_eq_of_le hyx with hlt | rfl
  · have := countP_take_lt r (fun q => decide (q.1 = r[y].1)) hlt hy (by simp)
    omega
  · omega

/-- **Distinct entries of a run are distinct events of its graph.** -/
theorem LabRun.idAt_inj (r : LabRun Md X V O) {x y : Nat} (hx : x < r.length)
    (hy : y < r.length) (h : r.idAt x = r.idAt y) : x = y := by
  have ht : (r.idAt x).tid = (r.idAt y).tid := by rw [h]
  have hi : (r.idAt x).idx = (r.idAt y).idx := by rw [h]
  rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd (r.lt_of_idx_lt hy hx ht.symm (by
      rw [r.idAt_eq hx, r.idAt_eq hy] at ht hi
      simp only at ht hi
      have := countP_take_lt r (fun q => decide (q.1 = r[x].1)) hxy hx (by simp)
      simp only [ht] at this hi
      rw [r.idAt_eq hx, r.idAt_eq hy]
      simp only [ht]
      omega)) (by omega)
  · exact hxy
  · exact absurd (r.lt_of_idx_lt hx hy ht (by
      rw [r.idAt_eq hx, r.idAt_eq hy] at ht hi
      simp only at ht hi
      have := countP_take_lt r (fun q => decide (q.1 = r[y].1)) hxy hy (by simp)
      simp only [← ht] at this hi
      rw [r.idAt_eq hx, r.idAt_eq hy]
      simp only [ht]
      omega)) (by omega)

/-- The `i`-th entry of thread `t`, counted from `0`, is at some position of the list. -/
theorem exists_countP_take {α : Type} (t : Nat) :
    ∀ (l : List (Nat × α)) (i : Nat), i < l.countP (fun q => decide (q.1 = t)) →
      ∃ k, ∃ hk : k < l.length, l[k].1 = t ∧ (l.take k).countP (fun q => decide (q.1 = t)) = i
  | [], i, h => by simp at h
  | p :: l, i, h => by
    by_cases hp : p.1 = t
    · cases i with
      | zero => exact ⟨0, by simp, hp, by simp⟩
      | succ i =>
        rw [List.countP_cons] at h
        obtain ⟨k, hk, hkt, hc⟩ := exists_countP_take t l i (by simp [hp] at h; omega)
        exact ⟨k + 1, by simp; omega, by simpa using hkt, by
          rw [List.take_succ_cons, List.countP_cons]; simp [hp, hc]⟩
    · rw [List.countP_cons] at h
      obtain ⟨k, hk, hkt, hc⟩ := exists_countP_take t l i (by simpa [hp] using h)
      exact ⟨k + 1, by simp; omega, by simpa using hkt, by
        rw [List.take_succ_cons, List.countP_cons]; simp [hp, hc]⟩

/-- **Every event of a run's graph is the event of one of its entries.** -/
theorem LabRun.exists_idAt (r : LabRun Md X V O) {n : Nat} {rf : Eid → Option Eid}
    {co : Eid → Eid → Prop} {e : Eid} (he : (r.graph n rf co).mem e) :
    ∃ k, ∃ _ : k < r.length, r.idAt k = e := by
  rw [Graph.mem_iff, Graph.len_eq] at he
  have ht : e.tid < n := Nat.lt_of_not_le fun hc => by
    simp [LabRun.graph,
      List.getElem?_eq_none (by simp; omega : (List.range n).length ≤ e.tid)] at he
  simp only [LabRun.graph, List.getElem?_map, List.getElem?_range ht, Option.map_some,
    Option.getD_some, LabRun.proj_length] at he
  obtain ⟨k, hk, hkt, hc⟩ := exists_countP_take e.tid r e.idx he
  refine ⟨k, hk, ?_⟩
  rw [r.idAt_eq hk]
  simp only [hkt, hc]

/-- An entry of a `filterMap` comes from an element of the list. -/
theorem filterMap_split₁ {α β : Type} (g : α → Option β) :
    ∀ (L : List α) (x : Nat) (v : β), (L.filterMap g)[x]? = some v →
      ∃ A d B, L = A ++ d :: B ∧ g d = some v
  | [], x, v, h => by simp at h
  | a :: L, x, v, h => by
    cases ha : g a with
    | none =>
      rw [List.filterMap_cons, ha] at h
      obtain ⟨A, d, B, rfl, hd⟩ := filterMap_split₁ g L x v h
      exact ⟨a :: A, d, B, rfl, hd⟩
    | some b =>
      rw [List.filterMap_cons, ha] at h
      cases x with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        exact ⟨[], a, L, rfl, by rw [ha, h]⟩
      | succ x =>
        rw [List.getElem?_cons_succ] at h
        obtain ⟨A, d, B, rfl, hd⟩ := filterMap_split₁ g L x v h
        exact ⟨a :: A, d, B, rfl, hd⟩

/-- Two entries of a `filterMap` come from two elements of the list, in the same order. -/
theorem filterMap_split₂ {α β : Type} (g : α → Option β) :
    ∀ (L : List α) (x y : Nat) (v w : β), x < y → (L.filterMap g)[x]? = some v →
      (L.filterMap g)[y]? = some w →
      ∃ A d B e C, L = A ++ d :: (B ++ e :: C) ∧ g d = some v ∧ g e = some w
  | [], x, y, v, w, _, h, _ => by simp at h
  | a :: L, x, y, v, w, hxy, hx, hy => by
    cases ha : g a with
    | none =>
      rw [List.filterMap_cons, ha] at hx hy
      obtain ⟨A, d, B, e, C, rfl, hd, he⟩ := filterMap_split₂ g L x y v w hxy hx hy
      exact ⟨a :: A, d, B, e, C, rfl, hd, he⟩
    | some b =>
      rw [List.filterMap_cons, ha] at hx hy
      obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      rw [List.getElem?_cons_succ] at hy
      cases x with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        obtain ⟨B, e, C, rfl, he⟩ := filterMap_split₁ g L y w hy
        exact ⟨[], a, B, e, C, rfl, by rw [ha, hx], he⟩
      | succ x =>
        rw [List.getElem?_cons_succ] at hx
        obtain ⟨A, d, B, e, C, rfl, hd, he⟩ := filterMap_split₂ g L x y v w (by omega) hx hy
        exact ⟨a :: A, d, B, e, C, rfl, hd, he⟩

end FVM.Concurrency
