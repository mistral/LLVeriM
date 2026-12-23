import FVM.Libraries.Concurrency.Graph.Construct

/-!
# Litmus graphs and sequential consistency, for the graph tests

A test-support module. Litmus graphs over natural-number locations and values with a trivial mode,
given by their threads and the pairs of their reads-from and coherence (`mk`). Thread `0` is the
initialising thread: it writes `0` to every location and spawns thread `1`, which spawns thread
`2`. Location `x` is `0`, `y` is `1`.

* `check`: a decidable check of well-formedness and values on such a graph (`check_sound`).
* `sc`: sequential consistency (every read has a source, values, `acyclic (po ∪ rf ∪ co ∪ fr)`),
  prefix-closed and porf-acyclic, so the construction theorem applies to it. Every read needs a
  source: the model has no undefined value for a read of a location thread `0` did not write.
* `syncB`: a decidable check of well-formed thread creation and joins (`syncWf_of_syncB`).
* `mpOk`: message passing with its SC outcome, SC-consistent (`mpOk_sc`).
* `rankOk`: a decidable check that a rank `base[t] + i` grows along every edge but the order
  within a thread (which it always respects), giving SC's acyclicity (`acyclic_of_rankOk`);
  `sjB` decides the spawn-join and failed-join edges.
* `closedB`: a decidable check that a prefix is closed (`porfClosed_of_closedB`).
-/

namespace FVM.Tests.Concurrency.Graph

open FVM.Concurrency Graph

abbrev Lbl := Lab Unit Nat Nat Empty
abbrev Gr := Graph Unit Nat Nat Empty

/-- A graph from its threads, its reads-from pairs (`Graph.rfOf`) and its coherence pairs. -/
def mk (thr : List (List Lbl)) (rfL coL : List (Eid × Eid)) : Gr :=
  ⟨thr, rfOf rfL, fun a b => (a, b) ∈ coL⟩

instance (thr : List (List Lbl)) (rfL coL : List (Eid × Eid)) (a b : Eid) :
    Decidable ((mk thr rfL coL).co a b) :=
  inferInstanceAs (Decidable ((a, b) ∈ coL))

def isRB (G : Gr) (e : Eid) : Bool := (G.lab e).any Lab.isR
def isWB (G : Gr) (e : Eid) : Bool := (G.lab e).any Lab.isW
def sameLocB (G : Gr) (a b : Eid) : Bool := (G.loc? a).isSome && G.loc? a == G.loc? b

/-- Well-formedness and values, checked on the listed pairs and the events. -/
def check (thr : List (List Lbl)) (rfL coL : List (Eid × Eid)) : Bool :=
  let G := mk thr rfL coL
  rfL.all (fun p => isRB G p.1 && isWB G p.2 && sameLocB G p.1 p.2 &&
    (G.lab p.1).bind Lab.rval? == (G.lab p.2).bind Lab.wval?) &&
  coL.all (fun p => isWB G p.1 && isWB G p.2 && sameLocB G p.1 p.2 && p.1 != p.2) &&
  coL.all (fun p => coL.all fun q => q.1 != p.2 || coL.contains (p.1, q.2)) &&
  G.events.all (fun a => G.events.all fun b =>
    !(isWB G a && isWB G b && sameLocB G a b && a != b) || coL.contains (a, b) ||
      coL.contains (b, a)) &&
  G.events.all (fun r => !isRB G r || (G.rf r).isSome) &&
  G.events.all (fun e => !(G.lab e).any Lab.isCausal)

theorem sameLocB_iff {G : Gr} {a b : Eid} : sameLocB G a b = true ↔ G.sameLoc a b := by
  simp [sameLocB, sameLoc_iff]

variable {thr : List (List Lbl)} {rfL coL : List (Eid × Eid)}

/-- **The check is sound**: well-formed, values along reads-from, every read has a source. -/
theorem check_sound (h : check thr rfL coL = true) :
    (mk thr rfL coL).Wf ∧ (mk thr rfL coL).ValOk ∧
      ∀ r, (mk thr rfL coL).isR r → ((mk thr rfL coL).rf r).isSome := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := h
  have hR : ∀ {e}, isRB (mk thr rfL coL) e = true ↔ (mk thr rfL coL).isR e :=
    (has_iff _ _).symm
  have hW : ∀ {e}, isWB (mk thr rfL coL) e = true ↔ (mk thr rfL coL).isW e :=
    (has_iff _ _).symm
  refine ⟨⟨fun r w hrw => ?_, fun a b hab => ?_, fun a ha => ?_, fun a b c hab hbc => ?_,
    fun a b ha hb hab hne => ?_⟩, fun r w hrw => ?_, fun r hr => ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h1 _ (mem_of_rfOf hrw)
    exact ⟨hR.mp h1, hW.mp h2, sameLocB_iff.mp h3⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h2 _ hab
    exact ⟨hW.mp h1, hW.mp h2, sameLocB_iff.mp h3⟩
  · exact (h2 _ ha).2 rfl
  · rcases h3 _ hab _ hbc with h | h
    · exact absurd rfl h
    · exact h
  · have hma := (mem_events a).mpr (mem_of_has ha)
    have hmb := (mem_events b).mpr (mem_of_has hb)
    rcases h4 a hma b hmb with (h | h) | h
    · rw [hW.mpr ha, hW.mpr hb, sameLocB_iff.mpr hab] at h
      simp at h
      exact absurd h hne
    · exact .inl h
    · exact .inr h
  · exact (h1 _ (mem_of_rfOf hrw)).2
  · rcases h5 r ((mem_events r).mpr (mem_of_has hr)) with h | h
    · rw [hR.mpr hr] at h; cases h
    · exact h

/-! ## Thread creation and joins -/

/-- `a` and `b` spawn the same thread, whatever the spawns' kinds, or join the same thread. -/
def sameSyncB : Option Lbl → Option Lbl → Bool
  | some (.spawn u _), some (.spawn u' _) => u == u'
  | some (.join u), some (.join u') => u == u'
  | _, _ => false

/-- A joined thread is spawned in the graph, by a spawn of either kind. -/
def joinSpawnedB (G : Gr) : Option Lbl → Bool
  | some (.join u) => G.events.any fun a =>
    G.lab a == some (.spawn u) || G.lab a == some (.spawn u .unsync)
  | _ => true

/-- An event that spawns thread `0`, of either kind. -/
def spawnsZeroB : Option Lbl → Bool
  | some (.spawn 0 _) => true
  | _ => false

/-- `SyncWf` but its acyclicity, checked on the events. -/
def syncB (G : Gr) : Bool :=
  G.events.all fun b =>
    (b.tid == 0 || G.events.any fun a =>
      G.lab a == some (.spawn b.tid) || G.lab a == some (.spawn b.tid .unsync)) &&
    !spawnsZeroB (G.lab b) && joinSpawnedB G (G.lab b) &&
    (G.events.all fun a => !sameSyncB (G.lab a) (G.lab b) || a == b)

theorem syncWf_of_syncB {G : Gr} (h : syncB G = true) (hac : Acyclic G.po) : G.SyncWf := by
  have ev : ∀ {e l}, G.lab e = some l → e ∈ G.events := fun hl =>
    (mem_events _).mpr (mem_of_lab hl)
  simp only [syncB, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun b hm h0 => ?_, fun a b u k k' ha hb => ?_, fun a k ha => ?_, fun b u hb => ?_,
    fun a b u ha hb => ?_, hac⟩
  · rcases (h b ((mem_events b).mpr hm)).1.1.1 with h' | ⟨a, -, ha | ha⟩
    · exact absurd h' h0
    · exact ⟨a, .sync, ha⟩
    · exact ⟨a, .unsync, ha⟩
  · have := (h b (ev hb)).2 a (ev ha)
    rw [ha, hb] at this; simpa [sameSyncB] using this
  · have := (h a (ev ha)).1.1.2
    rw [ha] at this; simp [spawnsZeroB] at this
  · have := (h b (ev hb)).1.2
    rw [hb] at this
    simp only [joinSpawnedB, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    obtain ⟨a, -, ha | ha⟩ := this
    · exact ⟨a, .sync, ha⟩
    · exact ⟨a, .unsync, ha⟩
  · have := (h b (ev hb)).2 a (ev ha)
    rw [ha, hb] at this; simpa [sameSyncB] using this

/-! ## Sequential consistency -/

/-- The relation sequential consistency keeps acyclic. -/
def scRel (G : Gr) : Rel := Rel.union G.po (Rel.union G.rfE (Rel.union G.co G.fr))

/-- **Sequential consistency, for the tests**: every read has a source (initial values are thread
`0`'s writes), values follow reads-from, and `po ∪ rf ∪ co ∪ fr` is acyclic. Its scope is litmus
graphs whose thread `0` writes every location read: a read with no source write (a location
allocated after the start, or one thread `0` does not initialise) has no consistent graph, for any
value. `Concurrency.Model`'s SC (`FVM.Concurrency.SC.cat`, `Model.SC`) takes the rule as a
parameter: `Sourceless.forbidden` is this one, `Sourceless.anyValue` lets such a read have no source
and leaves its value to the language. -/
def sc : GraphModel Unit Nat Nat Empty where
  cons G := G.ValOk ∧ (∀ r, G.isR r → (G.rf r).isSome) ∧ Acyclic (scRel G) ∧ Acyclic G.porfc
  hb G := G.po

instance : sc.PorfAcyclic := ⟨fun _ _ h => h.2.2.2⟩

/-- The relation of a prefix is contained in the graph's. -/
theorem scRel_restrict (G : Gr) (n : Nat → Nat) : Rel.Sub (scRel (G.restrict n)) (scRel G) := by
  intro a b h
  rcases h with h | h | h | ⟨hne, w0, hrf, hco⟩
  · exact .inl (po_restrict n a b h)
  · exact .inr (.inl (rf_restrict_some h).2)
  · exact .inr (.inr (.inl h.1))
  · exact .inr (.inr (.inr ⟨hne, w0, (rf_restrict_some hrf).2, hco.1⟩))

instance : sc.PrefixClosed where
  restrict G n _ hn hc := by
    obtain ⟨hv, hsrc, hac, hpc⟩ := hc
    refine ⟨hv.restrict hn.rfClosed, fun r hr => ?_, Acyclic.mono (scRel_restrict G n) hac,
      Acyclic.mono (porfc_restrict n) hpc⟩
    obtain ⟨hr, hk⟩ := (has_restrict n _ r).mp hr
    simpa [rf_restrict, hk] using hsrc r hr

/-- **The construction theorem for SC**: a graph is built under SC iff it is well-formed and
SC-consistent. -/
theorem built_iff_sc (G : Gr) : Built sc G ↔ G.Wf ∧ sc.cons G := built_iff G

/-! ## Ranks -/

/-- The rank of an event: its thread's base plus its index. -/
def rank (base : List Nat) (e : Eid) : Nat := base.getD e.tid 0 + e.idx

/-- `a` spawns the thread `b` joins (a spawn-join edge, `sjE`), a failed-join edge joins them
(`badE`), or a barrier edge does (`barE`). -/
def sjB (G : Gr) (a b : Eid) : Bool :=
  match G.lab a, G.lab b with
  | some la, some lb => la.sjEdge lb || la.badEdge lb || la.barEdge lb
  | _, _ => false

theorem sjB_iff {G : Gr} {a b : Eid} :
    sjB G a b = true ↔ G.sjE a b ∨ G.badE a b ∨ G.barE a b := by
  unfold sjB sjE badE barE
  cases G.lab a with
  | none => simp
  | some la =>
    cases G.lab b with
    | none => simp
    | some lb => simp [Lab.sjEdge_iff, Lab.badEdge_iff, Lab.barEdge_iff, or_assoc]

/-- `rank base` grows along every edge between events other than the order within a thread. -/
def rankOk (thr : List (List Lbl)) (rfL coL : List (Eid × Eid)) (base : List Nat) : Bool :=
  let G := mk thr rfL coL
  G.events.all fun a => G.events.all fun b =>
    !(G.lab a == some (.spawn b.tid) || G.lab b == some (.join a.tid) || sjB G a b ||
        G.rf b == some a ||
        coL.contains (a, b) || (a != b && coL.any fun p => G.rf a == some p.1 && p.2 == b)) ||
      decide (rank base a < rank base b)

theorem acyclic_of_rankOk {base : List Nat} (hc : check thr rfL coL = true)
    (hr : rankOk thr rfL coL base = true) : Acyclic (scRel (mk thr rfL coL)) := by
  have hw := (check_sound hc).1
  simp only [rankOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    at hr
  have edge : ∀ a b, (mk thr rfL coL).mem a → (mk thr rfL coL).mem b →
      ((mk thr rfL coL).lab a = some (.spawn b.tid) ∨ (mk thr rfL coL).lab b = some (.join a.tid)
        ∨ ((mk thr rfL coL).sjE a b ∨ (mk thr rfL coL).badE a b ∨ (mk thr rfL coL).barE a b) ∨
        (mk thr rfL coL).rf b = some a ∨
        (a, b) ∈ coL ∨
        (mk thr rfL coL).fr a b) →
      rank base a < rank base b := by
    intro a b ha hb he
    rcases hr a ((mem_events a).mpr ha) b ((mem_events b).mpr hb) with h | h
    · exfalso
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
        Bool.and_eq_false_iff, bne_eq_false_iff_eq, List.any_eq_false, beq_iff_eq,
        Bool.and_eq_true, not_and] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h6⟩, h3⟩, h4⟩, h5⟩ := h
      rcases he with he | he | he | he | he | ⟨hne, w0, hrf, hco⟩
      · exact h1 he
      · exact h2 he
      · exact Bool.false_ne_true (h6.symm.trans (sjB_iff.mpr he))
      · exact h3 he
      · exact Bool.false_ne_true (h4.symm.trans (List.contains_iff_mem.mpr he))
      · rcases h5 with h5 | h5
        · exact hne h5
        · exact h5 _ hco hrf rfl
    · exact h
  have step : ∀ a b, (mk thr rfL coL).poStep a b → rank base a < rank base b := by
    intro a b h
    have hm := mem_of_poStep h
    rcases Graph.poStep_iff_union.mp h with ⟨ht, hi, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ | hl
    · simp only [rank, ht]; omega
    · exact edge a b hm.1 hm.2 (.inl hl)
    · exact edge a b hm.1 hm.2 (.inr (.inl hl))
    · exact edge a b hm.1 hm.2 (.inr (.inr (.inl hl)))
  apply acyclic_of_rank (rank base)
  intro a b h
  rcases h with h | h | h | h
  · induction h with
    | single h1 => exact step _ _ h1
    | tail _ h2 ih => exact Nat.lt_trans ih (step _ _ h2)
  · have := mem_of_rf hw h
    exact edge a b this.2 this.1 (.inr (.inr (.inr (.inl h))))
  · have := hw.co_dom a b h
    exact edge a b (mem_of_has this.1) (mem_of_has this.2.1) (.inr (.inr (.inr (.inr (.inl h)))))
  · obtain ⟨hne, w0, hrf, hco⟩ := h
    exact edge a b (mem_of_rf hw hrf).1 (mem_of_has (hw.co_dom _ _ hco).2.1)
      (.inr (.inr (.inr (.inr (.inr ⟨hne, w0, hrf, hco⟩)))))

/-! ## Closed prefixes -/

/-- The immediate `po ∪ rf` edges, decided on the labels and reads-from. -/
def porfB (G : Gr) (a b : Eid) : Bool :=
  (a.tid == b.tid && decide (a.idx < b.idx)) || G.lab a == some (.spawn b.tid) ||
    G.lab b == some (.join a.tid) || sjB G a b || G.rf b == some a

theorem porfB_of_porfStep {G : Gr} {a b : Eid} (h : G.porfStep a b) : porfB G a b = true := by
  unfold porfB
  rcases h with h | hr
  · rcases Graph.poStep_iff_union.mp h with ⟨ht, hi, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ | hl
    · simp [ht, hi]
    · simp [hl]
    · simp [hl]
    · simp [sjB_iff.mpr hl]
  · simp [show G.rf b = some a from hr]

/-- `n` keeps the immediate `po ∪ rf` predecessors of what it keeps, checked on the events. -/
def closedB (G : Gr) (n : Nat → Nat) : Bool :=
  G.events.all fun a => G.events.all fun b =>
    !(porfB G a b && decide (b.idx < n b.tid)) || decide (a.idx < n a.tid)

/-- The check gives a closed prefix of a well-formed graph. -/
theorem porfClosed_of_closedB {G : Gr} {n : Nat → Nat} (hW : G.Wf) (h : closedB G n = true) :
    G.PorfClosed n := by
  intro a b hab hb
  have hm := mem_of_porfStep hW hab
  simp only [closedB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at h
  rcases h a ((mem_events a).mpr hm.1) b ((mem_events b).mpr hm.2) with (h | h) | h
  · rw [porfB_of_porfStep hab] at h; cases h
  · exact absurd hb h
  · exact h

/-- A litmus graph that passes the check has no causal edge. -/
theorem check_noCau (h : check thr rfL coL = true) (a b : Eid) : ¬ (mk thr rfL coL).cau a b := by
  simp only [check, Bool.and_eq_true] at h
  exact not_cau_of_check h.2 a b

/-- An SC-consistent litmus graph, from the two checks. -/
theorem sc_of_checks {base : List Nat} (hc : check thr rfL coL = true)
    (hr : rankOk thr rfL coL base = true) : sc.cons (mk thr rfL coL) :=
  ⟨(check_sound hc).2.1, (check_sound hc).2.2, acyclic_of_rankOk hc hr,
    Acyclic.mono (fun a b h => h.elim (fun h => h.elim .inl fun h => .inr (.inl h))
      fun h => absurd h (check_noCau hc a b)) (acyclic_of_rankOk hc hr)⟩

/-! ## Message passing, sequentially consistent outcome -/

/-- The initialising thread: `x := 0; y := 0; spawn 1`. -/
def init : List Lbl := [.wr () 0 0, .wr () 1 0, .spawn 1]

/-- Coherence: each initial write before the thread write to its location. -/
def coMP : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨1, 2⟩)]

/-- MP with outcome `(a, b)`: `spawn 2; x := 1; y := 1 ∥ a := y; b := x`. -/
def mpThr (a b : Nat) : List (List Lbl) :=
  [init, [.spawn 2, .wr () 0 1, .wr () 1 1], [.rd () 1 a, .rd () 0 b]]

/-- The SC outcome `a = 1, b = 1`. -/
abbrev mpOk : Gr := mk (mpThr 1 1) [(⟨2, 0⟩, ⟨1, 2⟩), (⟨2, 1⟩, ⟨1, 1⟩)] coMP

theorem mpOk_check : check (mpThr 1 1) [(⟨2, 0⟩, ⟨1, 2⟩), (⟨2, 1⟩, ⟨1, 1⟩)] coMP = true := by
  decide

theorem mpOk_wf : mpOk.Wf := (check_sound mpOk_check).1

/-- The SC outcome is SC-consistent (ranks: thread `0` first, then `1`, then `2`). -/
theorem mpOk_sc : sc.cons mpOk := sc_of_checks (base := [0, 3, 6]) mpOk_check (by decide)

end FVM.Tests.Concurrency.Graph
