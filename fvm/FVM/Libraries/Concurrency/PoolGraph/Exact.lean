import FVM.Libraries.Concurrency.PoolGraph.Basic
import FVM.Libraries.Concurrency.Graph.Lin
import FVM.Libraries.Concurrency.PoolGraph.Take

/-!
# A memory that keeps the graph and checks each step is exact for safety

`PoolGraph.Basic` states the correspondence between a memory that checks each step of a run and a
graph model (`Corresponds`, `LinExact`); this module proves it for every graph model whose
consistency is closed under closed prefixes (`GraphModel.PrefixClosed`), and, for `Corresponds`,
implies that `po ∪ rf ∪ cau` is acyclic (`GraphModel.PorfAcyclic`). The step check is the model on
the graph of the run so far, `ok G := G.Wf ∧ m.cons G` (docs: graph of a pool run, "Exactness of
step checks").

* **Runs of a linearization** (`linRun G l`): the events `l` of `G` with their threads and
  labels. When `l` linearizes `porf`, the run's order is `l` (`linRun_ids`), its graph is `G`
  (`linRun_graph`), and the graph of its first `k` entries is the closed prefix of `G` that keeps,
  per thread, the events among the first `k` of `l` (`linRun_prefixGraph`). The facts on lists
  behind it: a prefix of a linearization lists each thread's events in index order with no gap
  (`ThreadOrdered`, `ThreadOrdered.filter_eq`), so the `k`-th entry is event `idAt k`.
* **`linExact`**: every `porf`-linearization of a well-formed consistent graph is the order of a
  step-by-step accepted run, for a prefix-closed model. **`corresponds`**: among well-formed
  graphs, the consistent ones are the graphs of step-by-step accepted runs that respect `porf`,
  for a prefix-closed porf-acyclic model. Together with `obs_linearizes`, the observable traces of
  such runs are exactly the observable sequences of the `porf`-linearizations.
* **The pool's own runs** (`poolRunGraph_take_iff`, `Reach.poolRunGraph_take_iff`): for a
  prefix-closed porf-acyclic model, a pool run passes the check at every prefix of its log, on the
  graph read off the prefix's keys, exactly when its graph is well formed and consistent and its
  labelled run respects `porf`. The labelled run of a log is the run of its own order
  (`linRun_ids_self`); checking each prefix of the log is accepting it step by step
  (`stepwise_iff_take`); the run's position ranks program order (`poolRunGraph_poStep_lt`). Not
  every order that `linExact` gives is a run's: the pool logs each move's events together, logs a
  unsynchronised drop before the leaves of its phase with no program-order edge between them
  (`SlotsFirst`, `Graph.not_barE_of_unsync`), and wakes a thread that waits for a condition on
  memory (`Wait.cond`) with no event. That the pool emits, for the graph of one of its runs, a run
  in some order that respects `porf`, so that no consistent graph is lost, is not proved.

**How the checking memory learns about spawns and joins.** The pool answers `spawn` and `join`
itself (`Next.spawn`, `Wait.join`), without a memory operation, and emits them as events of the
run (`PoolEv.spawn`, `PoolEv.join`), labelled `Lab.spawn` and `Lab.join` (`PoolEv.lab`). The step
check is applied to the graph of the labelled run so far, which therefore has the
thread-creation and join edges of program order. A memory whose state holds only its accesses
(the logging memory's log) does not see them: the check that `Corresponds` describes reads the
pool's run, the memory's accesses together with the pool's spawns and joins, not the memory
state alone.
-/

namespace FVM.Concurrency

open Graph

variable {Md X V O : Type}

/-! ## Lists of events in thread order -/

/-- The number of events of thread `t` in `l`. -/
def tcount (l : List Eid) (t : Nat) : Nat := l.countP fun e => decide (e.tid = t)

theorem tcount_append (l m : List Eid) (t : Nat) :
    tcount (l ++ m) t = tcount l t + tcount m t := List.countP_append

/-- Every event of `l` comes after the events of its thread with a smaller index: `l` is a prefix
of a linearization of program order, without duplicates. -/
def ThreadOrdered (l : List Eid) : Prop :=
  l.Nodup ∧ ∀ a ∈ l, ∀ j, j < a.idx → Before l ⟨a.tid, j⟩ a

theorem mem_of_before {l : List Eid} {a b : Eid} (h : Before l a b) : a ∈ l :=
  let ⟨_, _, _, hi, _⟩ := h; List.mem_of_getElem? hi

/-- Before an event of the first part of a list without duplicates is before it in that part. -/
theorem before_of_append {l m : List Eid} (hnd : (l ++ m).Nodup) {a b : Eid} (ha : a ∈ l)
    (h : Before (l ++ m) b a) : Before l b a := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp ha
  have hpl : p < l.length := (List.getElem?_eq_some_iff.mp hp).1
  have hjl : j < (l ++ m).length := (List.getElem?_eq_some_iff.mp hj).1
  have hjp : j = p :=
    (hnd.getElem?_inj hjl).mp (hj.trans (by rw [List.getElem?_append_left hpl]; exact hp.symm))
  subst hjp
  exact ⟨i, j, hij, by rwa [List.getElem?_append_left (by omega)] at hi, hp⟩

theorem mem_of_before_snoc {l : List Eid} {b e : Eid} (h : Before (l ++ [e]) b e)
    (hnd : (l ++ [e]).Nodup) : b ∈ l := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  have hjl : j < (l ++ [e]).length := (List.getElem?_eq_some_iff.mp hj).1
  have hje : j = l.length :=
    (hnd.getElem?_inj hjl).mp (hj.trans List.getElem?_concat_length.symm)
  rw [List.getElem?_append_left (by omega)] at hi
  exact List.mem_of_getElem? hi

theorem ThreadOrdered.of_append {l m : List Eid} (h : ThreadOrdered (l ++ m)) : ThreadOrdered l :=
  ⟨List.Nodup.sublist (List.sublist_append_left l m) h.1, fun a ha j hj =>
    before_of_append h.1 ha (h.2 a (List.mem_append_left m ha) j hj)⟩

theorem not_mem_of_snoc {l : List Eid} {e : Eid} (hnd : (l ++ [e]).Nodup) : e ∉ l := fun he => by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hpl : p < l.length := (List.getElem?_eq_some_iff.mp hp).1
  have := (hnd.getElem?_inj (by simp; omega : p < (l ++ [e]).length)).mp
    ((List.getElem?_append_left hpl).trans (hp.trans List.getElem?_concat_length.symm))
  omega

/-- The event appended to a thread-ordered list is the next of its thread. -/
theorem ThreadOrdered.snoc_idx {l : List Eid} {e : Eid} (h : ThreadOrdered (l ++ [e]))
    (hf : l.filter (fun x => decide (x.tid = e.tid)) =
      (List.range (tcount l e.tid)).map fun i => ⟨e.tid, i⟩) :
    e.idx = tcount l e.tid := by
  have hmem : ∀ i, (⟨e.tid, i⟩ : Eid) ∈ l ↔ i < tcount l e.tid := fun i => by
    have : (⟨e.tid, i⟩ : Eid) ∈ l ↔ (⟨e.tid, i⟩ : Eid) ∈ l.filter (fun x => decide (x.tid =
        e.tid)) := by
      simp [List.mem_filter]
    rw [this, hf]
    simp
  rcases Nat.lt_trichotomy e.idx (tcount l e.tid) with hlt | heq | hgt
  · exact absurd ((hmem e.idx).mpr hlt) (not_mem_of_snoc h.1)
  · exact heq
  · exact absurd ((hmem _).mp (mem_of_before_snoc (h.2 e (by simp) _ hgt) h.1)) (Nat.lt_irrefl _)

/-- **A thread-ordered list lists each thread's events in index order, with no gap.** -/
theorem ThreadOrdered.filter_eq {l : List Eid} (h : ThreadOrdered l) (t : Nat) :
    l.filter (fun e => decide (e.tid = t)) = (List.range (tcount l t)).map fun i => ⟨t, i⟩ := by
  revert h t
  refine snoc_induction (motive := fun l => ThreadOrdered l → ∀ t,
    l.filter (fun e => decide (e.tid = t)) = (List.range (tcount l t)).map fun i => ⟨t, i⟩)
    (fun _ _ => rfl) ?_ l
  intro l e ih h t
  have ih' := ih h.of_append
  rw [List.filter_append, tcount_append, ih' t]
  by_cases het : e.tid = t
  · subst het
    have hidx := h.snoc_idx (ih' e.tid)
    have h1 : tcount [e] e.tid = 1 := by simp [tcount]
    rw [h1, List.range_succ, List.map_append, ← hidx]
    simp
  · have h0 : tcount [e] t = 0 := by simp [tcount, het]
    rw [h0, Nat.add_zero]
    simp [het]

theorem ThreadOrdered.mem_iff {l : List Eid} (h : ThreadOrdered l) (e : Eid) :
    e ∈ l ↔ e.idx < tcount l e.tid := by
  have : e ∈ l ↔ e ∈ l.filter (fun x => decide (x.tid = e.tid)) := by simp [List.mem_filter]
  rw [this, h.filter_eq e.tid]
  simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hi => ⟨e.idx, hi, rfl⟩⟩

theorem ThreadOrdered.last_idx {l : List Eid} {e : Eid} (h : ThreadOrdered (l ++ [e])) :
    e.idx = tcount l e.tid :=
  h.snoc_idx (h.of_append.filter_eq e.tid)

/-! ## Prefixes of a linearization -/

theorem porf_of_porfStep {G : Graph Md X V O} {a b : Eid} (h : G.porfStep a b) : G.porf a b := by
  rcases h with h | h
  · exact .inl (.single h)
  · exact .inr h

/-- **A prefix of a `porf`-linearization is thread-ordered.** -/
theorem Graph.IsLin.threadOrdered_take {G : Graph Md X V O} {l : List Eid} (hl : G.IsLin G.porf l)
    (k : Nat) : ThreadOrdered (l.take k) := by
  refine ⟨List.Nodup.sublist (List.take_sublist k l) hl.nodup, fun a ha j hj => ?_⟩
  have hma := (hl.mem_iff a).mp (List.mem_of_mem_take ha)
  have hb := hl.ext ⟨a.tid, j⟩ a (.inl (.single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, hj, hma⟩))))
  rw [← List.take_append_drop k l] at hb
  exact before_of_append (by rw [List.take_append_drop]; exact hl.nodup) ha hb

/-- **A prefix of a `porf`-linearization is a closed prefix**, keeping per thread the events
among it. -/
theorem Graph.IsLin.porfClosed_take {G : Graph Md X V O} {l : List Eid} (hl : G.IsLin G.porf l)
    (k : Nat) : G.PorfClosed (tcount (l.take k)) := by
  intro a b hab hb
  have ho := hl.threadOrdered_take k
  have hbk : b ∈ l.take k := (ho.mem_iff b).mpr hb
  have hb' := hl.ext _ _ (porf_of_porfStep hab)
  rw [← List.take_append_drop k l] at hb'
  exact (ho.mem_iff a).mp
    (mem_of_before (before_of_append (by rw [List.take_append_drop]; exact hl.nodup) hbk hb'))

theorem ThreadOrdered.tcount_le {G : Graph Md X V O} {l : List Eid} (h : ThreadOrdered l)
    (hm : ∀ e ∈ l, G.mem e) (t : Nat) : tcount l t ≤ G.len t := by
  cases hc : tcount l t with
  | zero => exact Nat.zero_le _
  | succ c =>
    have hin : (⟨t, c⟩ : Eid) ∈ l := (h.mem_iff _).mpr (by show c < tcount l t; omega)
    exact (Graph.mem_iff _).mp (hm _ hin)

/-! ## The run of a linearization -/

/-- **The labelled run of a list of events** of `G`: each event with its thread and label. -/
def linRun (G : Graph Md X V O) (l : List Eid) : LabRun Md X V O :=
  l.filterMap fun e => (G.lab e).map fun x => (e.tid, x)

theorem linRun_cons_of {G : Graph Md X V O} {e : Eid} {x : Lab Md X V O} (hx : G.lab e = some x)
    (l : List Eid) : linRun G (e :: l) = (e.tid, x) :: linRun G l := by
  simp [linRun, hx]

theorem linRun_length {G : Graph Md X V O} :
    ∀ {l : List Eid}, (∀ e ∈ l, G.mem e) → (linRun G l).length = l.length
  | [], _ => rfl
  | e :: l, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h e (by simp))
    rw [linRun_cons_of hx, List.length_cons, List.length_cons,
      linRun_length fun e he => h e (List.mem_cons_of_mem _ he)]

theorem linRun_take {G : Graph Md X V O} :
    ∀ {l : List Eid}, (∀ e ∈ l, G.mem e) → ∀ k, (linRun G l).take k = linRun G (l.take k)
  | [], _, k => by simp [linRun]
  | e :: l, h, 0 => by simp [linRun]
  | e :: l, h, k + 1 => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h e (by simp))
    rw [linRun_cons_of hx, List.take_succ_cons, List.take_succ_cons, linRun_cons_of hx,
      linRun_take (fun e he => h e (List.mem_cons_of_mem _ he)) k]

theorem linRun_getElem? {G : Graph Md X V O} :
    ∀ {l : List Eid}, (∀ e ∈ l, G.mem e) → ∀ k (hk : k < l.length),
      ∃ x, (linRun G l)[k]? = some (l[k].tid, x)
  | [], _, k, hk => absurd hk (Nat.not_lt_zero _)
  | e :: l, h, 0, _ => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h e (by simp))
    exact ⟨x, by rw [linRun_cons_of hx]; rfl⟩
  | e :: l, h, k + 1, hk => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h e (by simp))
    rw [linRun_cons_of hx]
    exact linRun_getElem? (fun e he => h e (List.mem_cons_of_mem _ he)) k
      (by simp at hk; omega)

theorem countP_linRun {G : Graph Md X V O} (t : Nat) :
    ∀ {l : List Eid}, (∀ e ∈ l, G.mem e) →
      (linRun G l).countP (fun q => decide (q.1 = t)) = tcount l t
  | [], _ => rfl
  | e :: l, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h e (by simp))
    rw [linRun_cons_of hx, List.countP_cons, countP_linRun t fun e he => h e (List.mem_cons_of_mem _
        he)]
    simp [tcount, List.countP_cons]

theorem proj_linRun (G : Graph Md X V O) (l : List Eid) (t : Nat) :
    (linRun G l).proj t = (l.filter fun e => decide (e.tid = t)).filterMap G.lab := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    show List.filterMap (selThr t) (linRun G (e :: l)) = _
    cases hx : G.lab e with
    | none =>
      have : linRun G (e :: l) = linRun G l := by simp [linRun, hx]
      rw [this]
      by_cases he : e.tid = t
      · simp only [List.filter_cons, he, decide_true, ite_true, List.filterMap_cons, hx]
        exact ih
      · simp only [List.filter_cons, he, decide_false]
        exact ih
    | some x =>
      rw [linRun_cons_of hx, List.filterMap_cons]
      by_cases he : e.tid = t
      · simp only [selThr, he, ite_true, List.filter_cons, decide_true, List.filterMap_cons, hx]
        exact congrArg _ ih
      · simp only [selThr, he, ite_false, List.filter_cons, decide_false]
        exact ih

theorem lab_eq_getD (G : Graph Md X V O) (t i : Nat) :
    G.lab ⟨t, i⟩ = (G.thr[t]?.getD [])[i]? := by
  simp only [Graph.lab]
  cases G.thr[t]? <;> rfl

theorem filterMap_lab_range (G : Graph Md X V O) (t : Nat) :
    ∀ m, m ≤ G.len t →
      ((List.range m).map fun i => (⟨t, i⟩ : Eid)).filterMap G.lab = (G.thr[t]?.getD []).take m
  | 0, _ => by simp
  | m + 1, hm => by
    rw [len_eq] at hm
    rw [List.range_succ, List.map_append, List.filterMap_append,
      filterMap_lab_range G t m (by rw [len_eq]; omega), List.take_add_one,
      List.getElem?_eq_getElem (by omega : m < (G.thr[t]?.getD []).length)]
    simp [lab_eq_getD, List.getElem?_eq_getElem (by omega : m < (G.thr[t]?.getD []).length)]

/-- The run of a thread-ordered list of events has, as thread `t`, the first of `t`'s events. -/
theorem linRun_proj {G : Graph Md X V O} {l : List Eid} (h : ThreadOrdered l)
    (hm : ∀ e ∈ l, G.mem e) (t : Nat) :
    (linRun G l).proj t = (G.thr[t]?.getD []).take (tcount l t) := by
  rw [proj_linRun, h.filter_eq t, filterMap_lab_range G t _ (h.tcount_le hm t)]

/-- **The `k`-th entry of the run of a linearization is the `k`-th event.** -/
theorem linRun_idAt {G : Graph Md X V O} {l : List Eid} (hm : ∀ e ∈ l, G.mem e) {k : Nat}
    (hk : k < l.length) (ho : ThreadOrdered (l.take (k + 1))) : (linRun G l).idAt k = l[k] := by
  obtain ⟨x, hx⟩ := linRun_getElem? hm k hk
  simp only [LabRun.idAt, hx]
  rw [linRun_take hm, countP_linRun _ (fun e he => hm e (List.mem_of_mem_take he))]
  rw [List.take_succ_eq_append_getElem hk] at ho
  rw [← ho.last_idx]

theorem Graph.IsLin.mem {G : Graph Md X V O} {r : Rel} {l : List Eid} (hl : G.IsLin r l) :
    ∀ e ∈ l, G.mem e := fun e he => (hl.mem_iff e).mp he

/-- **The run of a `porf`-linearization has the linearization as its order.** -/
theorem linRun_ids {G : Graph Md X V O} {l : List Eid} (hl : G.IsLin G.porf l) :
    (linRun G l).ids = l := by
  apply List.ext_getElem
  · simp [LabRun.ids, linRun_length hl.mem]
  · intro k _ h2
    simp only [LabRun.ids, List.getElem_map, List.getElem_range]
    exact linRun_idAt hl.mem h2 (hl.threadOrdered_take (k + 1))

theorem graph_eq {G H : Graph Md X V O} (h1 : G.thr = H.thr) (h2 : G.rf = H.rf)
    (h3 : G.co = H.co) : G = H := by
  cases G; cases H; cases h1; cases h2; cases h3; rfl

/-- **The run of a `porf`-linearization has the graph as its graph.** -/
theorem linRun_graph {G : Graph Md X V O} {l : List Eid} {n : Nat} (hl : G.IsLin G.porf l)
    (hn : G.thr.length = n) : (linRun G l).graph n G.rf G.co = G := by
  have ho : ThreadOrdered l := by simpa using hl.threadOrdered_take l.length
  have hc : ∀ t, tcount l t = G.len t := by
    intro t
    apply Nat.le_antisymm (ho.tcount_le hl.mem t)
    refine Nat.le_of_not_lt fun hlt => ?_
    have : (⟨t, tcount l t⟩ : Eid) ∈ l := (hl.mem_iff _).mpr ((Graph.mem_iff _).mpr hlt)
    exact Nat.lt_irrefl _ ((ho.mem_iff _).mp this)
  refine graph_eq ?_ rfl rfl
  apply List.ext_getElem?
  intro t
  simp only [LabRun.graph]
  by_cases ht : t < n
  · rw [List.getElem?_map, List.getElem?_range ht, Option.map_some, linRun_proj ho hl.mem, hc,
      len_eq, List.take_length, List.getElem?_eq_getElem (hn ▸ ht)]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- **A run is the run of its own order**: its graph's events listed in the run's order, each with
its thread and label, give the run back. -/
theorem linRun_ids_self (r : LabRun Md X V O) (n : Nat) (rf : Eid → Option Eid)
    (co : Eid → Eid → Prop) (hn : ∀ p ∈ r, p.1 < n) : linRun (r.graph n rf co) r.ids = r := by
  unfold linRun LabRun.ids
  rw [List.filterMap_map]
  calc _ = (List.range r.length).filterMap (fun k => r[k]?.bind some) := by
        apply filterMap_congr_mem
        intro k hk
        rw [List.mem_range] at hk
        simp only [Function.comp_def, List.getElem?_eq_getElem hk, Option.bind_some]
        rw [lab_idAt r n rf co hn k hk, r.idAt_eq hk]
        rfl
    _ = r.filterMap some := filterMap_range_getElem? r some
    _ = r := by simp

/-- **The graph of the first `k` entries of the run of a `porf`-linearization is the closed
prefix it keeps.** -/
theorem linRun_prefixGraph {G : Graph Md X V O} {l : List Eid} {n : Nat} (hl : G.IsLin G.porf l)
    (hn : G.thr.length = n) (k : Nat) :
    (linRun G l).prefixGraph n G.rf G.co k = G.restrict (tcount (l.take k)) := by
  have hmk : ∀ e ∈ l.take k, G.mem e := fun e he => hl.mem e (List.mem_of_mem_take he)
  have ho := hl.threadOrdered_take k
  have hthr : (LabRun.graph ((linRun G l).take k) n G.rf G.co).thr =
      (G.restrict (tcount (l.take k))).thr := by
    apply List.ext_getElem?
    intro t
    simp only [LabRun.graph, Graph.restrict, List.getElem?_mapIdx]
    by_cases ht : t < n
    · rw [List.getElem?_map, List.getElem?_range ht, Option.map_some, linRun_take hl.mem,
        linRun_proj ho hmk, List.getElem?_eq_getElem (hn ▸ ht)]
      rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
      rfl
  have hlab : ∀ e, ((LabRun.graph ((linRun G l).take k) n G.rf G.co).lab e).isSome = true ↔
      e.idx < tcount (l.take k) e.tid := fun e => by
    have : (LabRun.graph ((linRun G l).take k) n G.rf G.co).lab e =
        (G.restrict (tcount (l.take k))).lab e := by simp only [Graph.lab, hthr]
    rw [this]
    show (G.restrict _).mem e ↔ _
    rw [mem_restrict]
    exact ⟨fun h => h.2, fun h => ⟨hmk e ((ho.mem_iff e).mpr h), h⟩⟩
  refine graph_eq hthr (funext fun e => ?_) (funext fun a => funext fun b => propext ?_)
  · show (if _ then _ else _) = if e.idx < tcount (l.take k) e.tid then G.rf e else none
    by_cases h : e.idx < tcount (l.take k) e.tid
    · simp [h, (hlab e).mpr h]
    · simp [h, mt (hlab e).mp h]
  · show G.co a b ∧ (LabRun.graph ((linRun G l).take k) n G.rf G.co).mem a ∧
        (LabRun.graph ((linRun G l).take k) n G.rf G.co).mem b ↔
      G.co a b ∧ a.idx < tcount (l.take k) a.tid ∧ b.idx < tcount (l.take k) b.tid
    simp only [Graph.mem, hlab]

/-- The graph of a whole run, with reads-from and coherence restricted to its events, is the
graph itself when it is well formed. -/
theorem prefixGraph_length {r : LabRun Md X V O} {n : Nat} {G : Graph Md X V O} (hW : G.Wf)
    (hg : r.graph n G.rf G.co = G) : r.prefixGraph n G.rf G.co r.length = G := by
  have h0 : LabRun.graph (r.take r.length) n G.rf G.co = G := by rw [List.take_length]; exact hg
  refine graph_eq ?_ (funext fun e => ?_) (funext fun a => funext fun b => propext ?_)
  · show (LabRun.graph (r.take r.length) n G.rf G.co).thr = G.thr
    rw [h0]
  · show (if ((LabRun.graph (r.take r.length) n G.rf G.co).lab e).isSome then G.rf e else
      none) = G.rf e
    rw [h0]
    split
    · rfl
    · rename_i h
      cases hw : G.rf e with
      | none => rfl
      | some w => exact absurd (mem_of_has (hW.rf_dom e w hw).1) h
  · show G.co a b ∧ (LabRun.graph (r.take r.length) n G.rf G.co).mem a ∧
        (LabRun.graph (r.take r.length) n G.rf G.co).mem b ↔ G.co a b
    rw [h0]
    exact ⟨fun h => h.1, fun h => ⟨h, mem_of_has (hW.co_dom a b h).1,
      mem_of_has (hW.co_dom a b h).2.1⟩⟩

/-! ## Exactness -/

/-- **Exactness of the run order** for a prefix-closed model: every `porf`-linearization of a
well-formed consistent graph is the order of a run that the memory accepts step by step, each
step checking the model on the graph so far. -/
theorem linExact (m : GraphModel Md X V O) [m.PrefixClosed] (n : Nat) :
    LinExact n (fun G => G.Wf ∧ m.cons G) m.cons := by
  intro G l hn hW hc hl
  refine ⟨linRun G l, linRun_ids hl, linRun_graph hl hn, fun k _ => ?_⟩
  rw [linRun_prefixGraph hl hn]
  have hcl := hl.porfClosed_take k
  exact ⟨hW.restrict hcl.rfClosed, GraphModel.PrefixClosed.restrict G _ hW hcl hc⟩

/-- **The interleaving correspondence** for a prefix-closed porf-acyclic model: a
memory that keeps the graph and checks the model at each step is exact for safety. Among the
well-formed graphs over `n` threads, the consistent ones are exactly the graphs of the runs it
accepts step by step and that respect `porf`. -/
theorem corresponds (m : GraphModel Md X V O) [m.PrefixClosed] [m.PorfAcyclic] (n : Nat) :
    Corresponds n (fun G => G.Wf ∧ m.cons G) m.cons := by
  intro G hn hW
  constructor
  · intro hc
    obtain ⟨l, hl⟩ := exists_lin G G.porf (GraphModel.PorfAcyclic.porf G hW hc)
      (fun _ _ h => mem_of_porf hW h)
    obtain ⟨r, hr, hg, hs⟩ := linExact m n G l hn hW hc hl
    exact ⟨r, hs, hg, by rw [LabRun.Respects, hr]; exact hl⟩
  · rintro ⟨r, hs, hg, -⟩
    have := (hs r.length (Nat.le_refl _)).2
    rwa [prefixGraph_length hW hg] at this

/-! ## The pool's own runs -/

section Pool

variable {K σ μ ε E C R : Type} [LT K] [DecidableEq K] [DecidableEq X]

/-- **A pool run passes the step check at every prefix of its log exactly when its graph is well
formed and consistent and the run's order respects `porf`**, for a prefix-closed porf-acyclic model,
the check being the model on the graph read off the keys of the prefix. It is `Corresponds`'s
judgement of one run, for the pool's own runs; that a consistent graph has a run of the pool that
passes is not proved (docs: graph of a pool run, "What the library leaves open"). The labelled run of
the log is accepted step by step exactly when every prefix passes (`stepwise_iff_take`). Its order
respects program order since the run's position is a rank (`poolRunGraph_poStep_lt`), and
reads-from since a prefix whose graph is well formed keeps its reads' sources
(`rfClosed_of_take_wf`), porf-acyclicity excluding an update that reads from itself. Conversely,
an order that respects `porf` is a linearization, whose prefixes are closed
(`linRun_prefixGraph`). The hypotheses are `LogShape` and `SlotsFirst` (every arrival before the
leaves of its slot, a barrier's phase or a rendezvous's meeting), as for `poolRunGraph_po_acyclic`,
and the codes of all the log's threads below `n`. -/
theorem poolRunGraph_take_iff (m : GraphModel Md X V O) [m.PrefixClosed] [m.PorfAcyclic]
    (obs : E → Option O) (rsrc wkey : Md → Option K) {k₀ : Cfg σ μ E C R}
    {L : List (Ev E (Access X V Md))} {n : Nat} (hS : LogShape k₀ L) (hA : SlotsFirst L)
    (hn : ∀ p ∈ numLog L, p.1 < n) :
    (∀ j, (poolRunGraph obs rsrc wkey (L.take j) n).Wf ∧
        m.cons (poolRunGraph obs rsrc wkey (L.take j) n)) ↔
      ((poolRunGraph obs rsrc wkey L n).Wf ∧ m.cons (poolRunGraph obs rsrc wkey L n)) ∧
        (labelRun (PoolEv.lab obs) (numLog L)).Respects (poolRunGraph obs rsrc wkey L n) := by
  have htake : ∀ j, poolRunGraph obs rsrc wkey (L.take j) n =
      poolGraph (PoolEv.lab obs) (PoolEv.src rsrc) (PoolEv.key wkey) ((numLog L).take j) n := by
    intro j; simp only [poolRunGraph, numLog, List.map_take]
  have hn' : ∀ p ∈ labelRun (PoolEv.lab obs) (numLog L), p.1 < n := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := List.mem_filterMap.mp hp
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp hpq
    exact hn q hq
  have hlen : (poolRunGraph obs rsrc wkey L n).thr.length = n := by
    simp [poolRunGraph, poolGraph, poolLabels, LabRun.graph]
  have hmem : ∀ e, (poolRunGraph obs rsrc wkey L n).mem e →
      ((labelRun (PoolEv.lab obs) (numLog L)).graph n (fun _ => none) fun _ _ => False).mem e :=
    fun _ h => h
  have hlab : ∀ k (hk : k < (labelRun (PoolEv.lab obs) (numLog L)).length),
      (poolRunGraph obs rsrc wkey L n).lab ((labelRun (PoolEv.lab obs) (numLog L)).idAt k) =
        some (labelRun (PoolEv.lab obs) (numLog L))[k].2 :=
    fun k hk => lab_idAt _ n (fun _ => none) (fun _ _ => False) hn' k hk
  have hbef : ∀ x y, x < y → y < (labelRun (PoolEv.lab obs) (numLog L)).length →
      Before (labelRun (PoolEv.lab obs) (numLog L)).ids
        ((labelRun (PoolEv.lab obs) (numLog L)).idAt x)
        ((labelRun (PoolEv.lab obs) (numLog L)).idAt y) := fun x y hxy hy =>
    ⟨x, y, hxy, by simp [LabRun.ids, List.getElem?_range (Nat.lt_trans hxy hy)],
      by simp [LabRun.ids, List.getElem?_range hy]⟩
  constructor
  · intro hall
    have hok : (poolRunGraph obs rsrc wkey L n).Wf ∧ m.cons (poolRunGraph obs rsrc wkey L n) := by
      have := hall L.length
      rwa [List.take_length] at this
    refine ⟨hok, ⟨?_, fun e => ?_, fun a b hab => ?_⟩⟩
    · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun hx hy hxy h => ?_)
      exact Nat.ne_of_lt hxy
        (LabRun.idAt_inj _ (List.mem_range.mp hx) (List.mem_range.mp hy) h)
    · constructor
      · intro he
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        exact Graph.mem_of_lab (hlab k (List.mem_range.mp hk))
      · intro he
        obtain ⟨k, hk, rfl⟩ := LabRun.exists_idAt _ (hmem _ he)
        exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    · rcases hab with hpo | hrf
      · have key : ∀ a b, (poolRunGraph obs rsrc wkey L n).po a b → ∃ x y, x < y ∧
            y < (labelRun (PoolEv.lab obs) (numLog L)).length ∧
            (labelRun (PoolEv.lab obs) (numLog L)).idAt x = a ∧
            (labelRun (PoolEv.lab obs) (numLog L)).idAt y = b := by
          intro a b h
          induction h with
          | single h =>
            obtain ⟨ha, hb⟩ := Graph.mem_of_poStep h
            obtain ⟨x, hx, rfl⟩ := LabRun.exists_idAt _ (hmem _ ha)
            obtain ⟨y, hy, rfl⟩ := LabRun.exists_idAt _ (hmem _ hb)
            exact ⟨x, y, poolRunGraph_poStep_lt obs rsrc wkey hS hA hn' hx hy h, hy, rfl, rfl⟩
          | tail _ h ih =>
            obtain ⟨x, y, hxy, hy, rfl, rfl⟩ := ih
            obtain ⟨z, hz, rfl⟩ := LabRun.exists_idAt _ (hmem _ (Graph.mem_of_poStep h).2)
            exact ⟨x, z, Nat.lt_trans hxy (poolRunGraph_poStep_lt obs rsrc wkey hS hA hn' hy hz h),
              hz, rfl, rfl⟩
        obtain ⟨x, y, hxy, hy, rfl, rfl⟩ := key a b hpo
        exact hbef x y hxy hy
      · obtain ⟨hR, hW, -⟩ := hok.1.rf_dom b a hrf
        obtain ⟨y, hy, rfl⟩ := LabRun.exists_idAt _ (hmem _ (mem_of_has hR))
        obtain ⟨x, hx, rfl⟩ := LabRun.exists_idAt _ (hmem _ (mem_of_has hW))
        refine hbef x y ?_ hy
        have hne : x ≠ y := fun h => by
          subst h
          exact GraphModel.PorfAcyclic.porf _ hok.1 hok.2 _ (.single (.inr hrf))
        refine Nat.lt_of_le_of_ne (Nat.le_of_not_lt fun hyx => ?_) hne
        obtain ⟨j, hj⟩ := exists_labelRun_take (PoolEv.lab obs) (numLog L) (y + 1)
        have hWj := (hall j).1
        rw [htake] at hWj
        have hcl := rfClosed_of_take_wf (PoolEv.lab obs) j hok.1 hWj
        have hin : ∀ z (hz : z < (labelRun (PoolEv.lab obs) (numLog L)).length),
            ((labelRun (PoolEv.lab obs) (numLog L)).idAt z).idx <
              labCount (PoolEv.lab obs) ((numLog L).take j)
                ((labelRun (PoolEv.lab obs) (numLog L)).idAt z).tid ↔ z < y + 1 := by
          intro z hz
          rw [labCount_eq_countP, hj, LabRun.idAt_eq _ hz]
          simp only
          constructor
          · intro h
            refine Nat.lt_of_not_le fun hzy => ?_
            have : ((labelRun (PoolEv.lab obs) (numLog L)).take (y + 1)).countP
                (fun q => decide (q.1 = (labelRun (PoolEv.lab obs) (numLog L))[z].1)) ≤
                ((labelRun (PoolEv.lab obs) (numLog L)).take z).countP
                (fun q => decide (q.1 = (labelRun (PoolEv.lab obs) (numLog L))[z].1)) := by
              have e : ((labelRun (PoolEv.lab obs) (numLog L)).take z).take (y + 1) =
                  (labelRun (PoolEv.lab obs) (numLog L)).take (y + 1) := by
                rw [List.take_take]; congr 1; omega
              rw [← e]
              exact (List.take_sublist _ _).countP_le
            omega
          · intro h
            exact countP_take_lt _ _ h hz (by simp)
        have hb := (hin y hy).mpr (Nat.lt_succ_self y)
        have ha := (hin x hx).mp (hcl _ _ hrf hb)
        omega
  · rintro ⟨⟨hW, hc⟩, hR⟩ j
    rw [htake]
    refine (stepwise_iff_take (PoolEv.lab obs) (fun G (h : G.Wf ∧ m.cons G) => h.1) hn hW).mp ?_ j
    intro k _
    have hlr : linRun (poolRunGraph obs rsrc wkey L n)
        (labelRun (PoolEv.lab obs) (numLog L)).ids = labelRun (PoolEv.lab obs) (numLog L) :=
      linRun_ids_self _ n (fun _ => none) (fun _ _ => False) hn'
    have hcl := hR.porfClosed_take k
    have := linRun_prefixGraph hR hlen k
    rw [hlr] at this
    show (LabRun.prefixGraph _ n (poolRunGraph obs rsrc wkey L n).rf
      (poolRunGraph obs rsrc wkey L n).co k).Wf ∧ m.cons (LabRun.prefixGraph _ n
        (poolRunGraph obs rsrc wkey L n).rf (poolRunGraph obs rsrc wkey L n).co k)
    rw [this]
    exact ⟨hW.restrict hcl.rfClosed, GraphModel.PrefixClosed.restrict _ _ hW hcl hc⟩

/-- **A run of the pool passes the step check at every prefix of its log exactly when its graph is
well formed and consistent and the run's order respects `porf`**, for a prefix-closed porf-acyclic
model, the graph being over the codes of the threads of the configuration reached (`Cfg.width`),
from a configuration that agrees with the empty log (`ShapeInv k₀ k₀ []`, as the start's does,
`Cfg.init_shapeInv`) and whose pool objects are sound (`Cfg.ObjsOk`, as the start's are,
`Cfg.init_objsOk`). -/
theorem Reach.poolRunGraph_take_iff (m : GraphModel Md X V O) [m.PrefixClosed] [m.PorfAcyclic]
    {p : Prog σ μ ε E C R (Access X V Md)} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E (Access X V Md))} (h : Reach p po k₀ L k)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E (Access X V Md)))) (hO : k₀.ObjsOk)
    (obs : E → Option O) (rsrc wkey : Md → Option K) :
    (∀ j, (poolRunGraph obs rsrc wkey (L.take j) k.width).Wf ∧
        m.cons (poolRunGraph obs rsrc wkey (L.take j) k.width)) ↔
      ((poolRunGraph obs rsrc wkey L k.width).Wf ∧
          m.cons (poolRunGraph obs rsrc wkey L k.width)) ∧
        (labelRun (PoolEv.lab obs) (numLog L)).Respects (poolRunGraph obs rsrc wkey L k.width) :=
  FVM.Concurrency.poolRunGraph_take_iff m obs rsrc wkey
    ((h.toPostUB (ε := ε) (u := .stop)).shape h0).2 (h.slotsFirst h0 hO) h.numLog_tags_lt

end Pool

end FVM.Concurrency
