import FVM.Libraries.Concurrency.Pool.Reach
import FVM.Libraries.Concurrency.Pool.Events.Thread
import FVM.Core.Trace.Exec

/-!
# The pool's run as one computation of the trace base, and its projections

The pool's run from a configuration is one computation of the trace base `T` (`run`, the least
fixpoint `iter` of the pool step `poolStep`; docs: pool, "Scheduling and the run"): its
trace is the threads' events interleaved, each tagged with its thread; it halts when no
thread can move or a thread faults, and diverges with its whole stream otherwise: under a
scheduler that runs threads forever, or inside one thread's step that diverges. Holds:

1. `run` and its soundness (`run_sound`): a halting run ends at a reachable configuration where
   no thread can move, or in a reachable configuration's fault, with the run's trace. A diverging
   run is sound too (`run_div_sound`): its bounded runs never stop, and each is at a reachable
   configuration whose trace is a prefix of the run's stream, or is that divergence. The bounded
   run is complete (`reach_complete`): every interleaving `Reach` allows is realised at some
   scheduler, of which `n` steps read only the first `n` answers (`runN_congr`). The executable
   run (`runExec`: the pool step in the fuelled loop `Exec.loop` of `FVM.Core.Trace.Exec`, whose
   recursive call is a tail call) that finishes within its fuel is the run (`runExec_done`), so it
   is reachable (`runExec_sound`).
2. A thread's own events in a log (`ownProj j`: the log's projection `projThr` on `j`, with the memory
   and pool events left out, in run order). Along every interleaving, a thread's history follows
   them (`Reach.hist`): the history in a configuration is the history it started with followed by
   the thread's own events in the trace. Events are tagged only with threads that exist
   (`Reach.tags_has`), and threads are never removed (`Reach.has_mono`).

Joins and thread ids along a run are in `Pool.Run.Ids`.
-/

namespace FVM.Concurrency

open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type}

/-! ## The run -/

/-- **The pool's run** from `k`: pool steps from step index `0` until no thread can move or a
thread faults. A least fixpoint, so a run that never stops is the `div` of its whole stream. -/
def run (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) :
    T (Ev E M) (Out σ μ ε E C R) :=
  iter (poolStep p po) (0, k)

theorem run_unfold (p : Prog σ μ ε E C R M) (po : POrc) (n : Nat) (k : Cfg σ μ E C R) :
    iter (poolStep p po) (n, k) = (poolStep p po (n, k) >>= kont (iter (poolStep p po))) :=
  iter_unfold _ _

theorem StepResultSound.assoc {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {l₀ l₁ l : List (Ev E M)} {r : (Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R}
    (h : StepResultSound p po k₀ (l₀ ++ l₁) l r) : StepResultSound p po k₀ l₀ (l₁ ++ l) r := by
  rcases r with ⟨_, k⟩ | ⟨⟨⟩ | ⟨i, f⟩, k⟩ <;> simpa [StepResultSound] using h

/-- **Every halting run is reachable**: it ends at a reachable configuration where no thread
can move, or in a reachable configuration's fault, with the run's trace. -/
theorem run_sound (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R)
    {l : List (Ev E M)} {o : Out σ μ ε E C R} (h : run p po k₀ = .ret l o) :
    StepResultSound p po k₀ [] l (.inr o) := by
  suffices H : ∀ x : Nat × Cfg σ μ E C R, ∀ l₀, Reach p po k₀ l₀ x.2 →
      ∀ l o, iter (poolStep p po) x = .ret l o → StepResultSound p po k₀ l₀ l (.inr o) from
    H (0, k₀) [] (.refl _) l o h
  apply iter.fixpoint_induct (poolStep p po) (fun X => ∀ x l₀, Reach p po k₀ l₀ x.2 →
    ∀ l o, X x = .ret l o → StepResultSound p po k₀ l₀ l (.inr o))
  · exact admissible_pi _ fun x => admissible_pi _ fun _ => admissible_pi _ fun _ =>
      adm_at x (T.adm_of_div (fun y : T (Ev E M) (Out σ μ ε E C R) => ∀ l o, y = .ret l o →
        StepResultSound p po k₀ _ l (.inr o)) fun _ _ _ h => by cases h)
  · intro X ih x l₀ hk l o hx
    obtain ⟨n, k⟩ := x
    replace hx : (poolStep p po (n, k) >>= kont X) = .ret l o := hx
    cases hs : poolStep p po (n, k) with
    | div s => rw [hs] at hx; cases hx
    | ret l₁ r =>
      rw [hs, T.ret_bind] at hx
      have hsnd := poolStep_sound hk hs
      cases r with
      | inr o' =>
        simp only [kont_inr, T.pure_eq, T.prepend_ret] at hx
        cases hx; simpa using hsnd
      | inl y =>
        simp only [kont_inl] at hx
        obtain ⟨l', hy, rfl⟩ := T.prepend_eq_ret hx
        exact (ih y (l₀ ++ l₁) hsnd l' o hy).assoc

/-! ## The executable run -/

/-- **The executable pool run of `p`**: at most `fuel` pool steps from `k`, in the fuelled loop
`Exec.loop` over `poolStep`, with no observer. A language's interpreter runs a pool this way, one
step at a time and without growing the call stack. -/
def runExec (p : Prog σ μ ε E C R M) (po : POrc) (fuel : Nat) (k : Cfg σ μ E C R) :
    Exec.Halt (Ev E M) (Nat × Cfg σ μ E C R) (Out σ μ ε E C R) :=
  (Exec.loop (poolStep p po) (fun _ => ()) (fun _ _ _ => ()) fuel #[] () (0, k)).1

/-- **An executable pool run that finishes within its fuel is the pool's run** (`run`), with the
same events and end. -/
theorem runExec_done (p : Prog σ μ ε E C R M) (po : POrc) (fuel : Nat) (k : Cfg σ μ E C R)
    {out : Array (Ev E M)} {y : Out σ μ ε E C R} (h : runExec p po fuel k = .done out y) :
    run p po k = .ret out.toList y := by
  unfold runExec at h
  generalize hl :
    Exec.loop (poolStep p po) (fun _ => ()) (fun _ _ _ => ()) fuel #[] () (0, k) = r at h
  obtain ⟨h₁, ⟨⟩⟩ := r
  subst h
  obtain ⟨t, ht, hi⟩ := Exec.loop_done _ _ _ fuel #[] () (0, k) out y () hl
  simp only [List.nil_append] at ht
  rw [ht]
  exact hi

/-- **A finished executable pool run is reachable**: it stops where no thread can move, or in a
thread's fault, after an interleaving of the threads' moves with its events (`run_sound`). -/
theorem runExec_sound (p : Prog σ μ ε E C R M) (po : POrc) (fuel : Nat) (k : Cfg σ μ E C R)
    {out : Array (Ev E M)} {y : Out σ μ ε E C R} (h : runExec p po fuel k = .done out y) :
    StepResultSound p po k [] out.toList (.inr y) :=
  run_sound _ po k (runExec_done p po fuel k h)

/-! ## Projections -/

/-- A thread's own event, if the pool event is one. -/
def PoolEv.own? : PoolEv E M → Option E
  | .ev e => some e
  | _ => none

/-- **Thread `j`'s own events** in a pool trace: its projection (`projThr`) with the memory and pool
events left out, in run order. -/
def ownProj (j : Tid) (l : List (Ev E M)) : List E :=
  (projThr Prod.fst l j).filterMap fun e => e.2.own?

@[simp] theorem ownProj_nil (j : Tid) : ownProj j ([] : List (Ev E M)) = [] := rfl

@[simp] theorem ownProj_append (j : Tid) (l l' : List (Ev E M)) :
    ownProj j (l ++ l') = ownProj j l ++ ownProj j l' := by
  rw [ownProj, proj_append, List.filterMap_append]; rfl

@[simp] theorem ownProj_tagEv (j i : Tid) (l : List E) :
    ownProj j (tagEv (M := M) i l) = if i = j then l else [] := by
  by_cases h : i = j <;>
    simp [ownProj, projThr, tagEv, h, List.filter_map, List.filterMap_map, Function.comp_def,
      PoolEv.own?]

@[simp] theorem ownProj_tagMem (p : Prog σ μ ε E C R M) (j i : Tid) (m m' : μ) :
    ownProj j (tagMem p i m m') = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
  rfl

@[simp] theorem ownProj_evs (j i n : Tid) (nx : Next σ μ C R) :
    ownProj j (nx.evs (E := E) (M := M) i n) = [] := by
  cases nx <;> simp [Next.evs, ownProj, projThr, PoolEv.own?]

@[simp] theorem ownProj_join (j i t : Tid) : ownProj j ([(i, .join t)] : List (Ev E M)) = [] := by
  by_cases h : i = j <;> simp [ownProj, projThr, h, PoolEv.own?]

/-- A detach is no thread's own event. -/
@[simp] theorem ownProj_detach (j i t : Tid) :
    ownProj j ([(i, .detach t)] : List (Ev E M)) = [] := by
  by_cases h : i = j <;> simp [ownProj, projThr, h, PoolEv.own?]

/-- A barrier event is no thread's own event. -/
theorem ownProj_bar (j i : Tid) {pe : PoolEv E M} (hpe : pe.isBarOrRdv = true) :
    ownProj j [(i, pe)] = [] := by
  have ho : pe.own? = none := by cases pe <;> simp_all [PoolEv.isBarOrRdv, PoolEv.own?]
  refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
  have hm := (List.mem_filter.mp hx).1
  rw [List.mem_singleton] at hm; subst hm; exact ho

/-! ## Moves and the threads that exist -/

theorem Cfg.has_iff {k : Cfg σ μ E C R} {t : Tid} : k.has t = true ↔ ∃ th, k.get t = some th := by
  simp [Cfg.has, Option.isSome_iff_exists]

theorem Cfg.has_of_get {k : Cfg σ μ E C R} {t : Tid} {th : Thr σ μ E C R} (h : k.get t = some th) :
    k.has t = true := Cfg.has_iff.mpr ⟨th, h⟩

/-- The thread found by its id is one of the configuration's, so its id is among theirs. -/
theorem Cfg.mem_ids_of_get {k : Cfg σ μ E C R} {t : Tid} {th : Thr σ μ E C R}
    (h : k.get t = some th) : t ∈ k.thr.map Thr.id :=
  List.mem_map.mpr ⟨th, Cfg.get_mem h, Cfg.get_id h⟩

theorem Cfg.get_isSome_of_mem {k : Cfg σ μ E C R} {th : Thr σ μ E C R} (h : th ∈ k.thr) :
    k.has th.id = true := by
  unfold Cfg.has Cfg.get
  rw [List.find?_isSome]
  exact ⟨th, h, by simp⟩

/-- The configuration after a step: the stepping thread's new entry, the other threads as they
were, and the spawned child. -/
theorem Cfg.get_after (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) {i : Tid} {th : Thr σ μ E C R}
    (hi : k.get i = some th) (l : List E) (s' : σ) (nx : Next σ μ C R) (t : Tid) :
    (k.after p i th l s' nx).get t =
      if t = i then
        some { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l,
                       status := nx.status th.next }
      else (k.get t).or ((nx.child (E := E) th.next).find? (·.id == t)) := by
  have : (k.after p i th l s' nx).get t =
      ((k.upd i { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l,
                          status := nx.status th.next }).get t).or
        ((nx.child (E := E) th.next).find? (·.id == t)) := List.find?_append
  rw [this, Cfg.get_upd _ (by simpa using Cfg.get_id hi)]
  split
  · subst_vars; simp [hi]
  · rfl

theorem Next.find?_child {n t : Tid} {nx : Next σ μ C R} {u : Thr σ μ E C R}
    (h : (nx.child n).find? (·.id == t) = some u) : t = n ∧ u ∈ nx.child n := by
  have hm := List.mem_of_find?_eq_some h
  have hid : u.id = t := by simpa using List.find?_some h
  cases nx <;> simp_all [Next.child]

/-- A spawned child starts with no history. -/
theorem Next.child_hist {n : Tid} {nx : Next σ μ C R} {u : Thr σ μ E C R} (h : u ∈ nx.child n) :
    u.hist = [] ∧ u.kids = 0 ∧ u.joined = false := by
  cases nx <;> simp_all [Next.child]

/-- A spawned child starts not detached. -/
theorem Next.child_detached {n : Tid} {nx : Next σ μ C R} {u : Thr σ μ E C R}
    (h : u ∈ nx.child n) : u.detached = false := by
  cases nx <;> simp_all [Next.child]

/-- After a join: the joiner running, the joined thread marked, the others as they were. -/
theorem Cfg.get_wake (k : Cfg σ μ E C R) {i t : Tid} {th u : Thr σ μ E C R} (c : C)
    (hth : k.get i = some th) (hu : k.get t = some u) (hit : i ≠ t) (j : Tid) :
    (k.wake i t th u c).get j =
      if j = i then some { th with status := .run c }
      else if j = t then some { u with joined := true } else k.get j := by
  unfold Cfg.wake
  rw [Cfg.get_upd _ (by simpa using Cfg.get_id hth), Cfg.get_upd _ (by simpa using Cfg.get_id hu)]
  by_cases hji : j = i
  · subst hji; simp [hit, hth]
  · rw [ite_eq_right hji, ite_eq_right hji, Cfg.get_upd _ (by simpa using Cfg.get_id hu)]
    by_cases hjt : j = t
    · subst hjt; simp [hu]
    · rw [ite_eq_right hjt, ite_eq_right hjt]

/-- After a detach: the requester running, and marked detached if it detached itself; the detached
thread marked; the others as they were. -/
theorem Cfg.get_detachT (k : Cfg σ μ E C R) {i t : Tid} {th u : Thr σ μ E C R} (c : C)
    (hth : k.get i = some th) (hu : k.get t = some u) (j : Tid) :
    (k.detachT i t th u c).get j =
      if j = i then some { th with detached := decide (t = i) || th.detached, status := .run c }
      else if j = t then some { u with detached := true } else k.get j := by
  have hid := Cfg.get_id hth
  unfold Cfg.detachT
  by_cases hti : t = i
  · subst hti
    rw [hth] at hu; cases hu
    rw [ite_eq_left rfl, Cfg.get_upd _ (by simpa using hid)]
    by_cases hj : j = t
    · subst hj; simp [hth]
    · simp [hj]
  · rw [ite_eq_right hti, Cfg.get_upd _ (by simpa using hid)]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, ite_eq_left rfl, Cfg.get_upd _ (by simpa using Cfg.get_id hu),
        ite_eq_right (Ne.symm hti), hth]
      simp [hti]
    · rw [ite_eq_right hji, ite_eq_right hji, Cfg.get_upd _ (by simpa using Cfg.get_id hu)]
      by_cases hjt : j = t
      · subst hjt; simp [hu]
      · rw [ite_eq_right hjt, ite_eq_right hjt]

/-- A detach keeps the threads that exist. -/
theorem Cfg.has_detachT (k : Cfg σ μ E C R) {i t : Tid} {th u : Thr σ μ E C R} (c : C)
    (hth : k.get i = some th) (hu : k.get t = some u) (j : Tid) :
    (k.detachT i t th u c).has j = k.has j := by
  unfold Cfg.detachT
  split
  · exact Cfg.has_upd _ (by simpa using Cfg.get_id hth) j
  · rw [Cfg.has_upd _ (by simpa using Cfg.get_id hth), Cfg.has_upd _ (by simpa using Cfg.get_id hu)]

/-- After a wake-up: the thread running, the others as they were. -/
theorem Cfg.get_unblock (k : Cfg σ μ E C R) {i : Tid} {th : Thr σ μ E C R} (c : C)
    (hth : k.get i = some th) (j : Tid) :
    (k.unblock i th c).get j = if j = i then some { th with status := .run c } else k.get j := by
  unfold Cfg.unblock
  rw [Cfg.get_upd _ (by simpa using Cfg.get_id hth)]
  split
  · subst_vars; simp [hth]
  · rfl

/-- A thread blocked on a join is not the thread it joins once that one has finished. -/
theorem join_ne {k : Cfg σ μ E C R} {i t : Tid} {th u : Thr σ μ E C R} {f : R → C} {r : R}
    (hth : k.get i = some th) (hst : th.status = .blocked (.join t f)) (hu : k.get t = some u)
    (hus : u.status = .done r) : i ≠ t := by
  rintro rfl; rw [hth] at hu; cases hu; rw [hst] at hus; cases hus

/-- **A move keeps every thread**: a thread that exists before it exists after it. -/
theorem StepCase.has_mono {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') {t : Tid} (ht : k.has t = true) :
    k'.has t = true := by
  cases h with
  | @step th c l₁ nx s' hth hst _ _ =>
    unfold Cfg.has at ht ⊢
    rw [Cfg.get_after p k hth]
    split
    · rfl
    · cases hg : k.get t with
      | none => rw [hg] at ht; cases ht
      | some _ => rfl
  | @join th u t₀ f r hth hst hu _ _ =>
    unfold Cfg.wake
    rw [Cfg.has_upd _ (by simpa using Cfg.get_id hth), Cfg.has_upd _ (by simpa using Cfg.get_id hu)]
    exact ht
  | @wake th q c hth _ _ =>
    unfold Cfg.unblock
    rw [Cfg.has_upd _ (by simpa using Cfg.get_id hth)]
    exact ht
  | bar hth _ hb =>
    obtain ⟨pe, st, -, -, -, h⟩ := Cfg.barMove_ok hb
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [Cfg.has_of_thr h, Cfg.has_upd _ (by simpa using Cfg.get_id hth)] <;> exact ht
  | detach hth _ hu => rw [Cfg.has_detachT _ _ hth hu]; exact ht

theorem StepCase.has {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') : k.has i = true := by
  cases h with
  | step hth => exact Cfg.has_of_get hth
  | join hth => exact Cfg.has_of_get hth
  | wake hth => exact Cfg.has_of_get hth
  | bar hth => exact Cfg.has_of_get hth
  | detach hth => exact Cfg.has_of_get hth

theorem Reach.has_mono {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k₀ l k) {t : Tid} (ht : k₀.has t = true) :
    k.has t = true := by
  induction h with
  | refl => exact ht
  | tail _ hs ih => exact hs.cases.has_mono ih

/-- Updating a thread with an entry of the same id keeps the ids. -/
theorem Cfg.ids_upd (k : Cfg σ μ E C R) {t : Tid} {th : Thr σ μ E C R} (h : th.id = t) :
    (k.upd t th).thr.map Thr.id = k.thr.map Thr.id := by
  simp only [Cfg.upd, List.map_map]
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  split
  · rename_i hu; rw [h, hu]
  · rfl

/-- A detach keeps the ids. -/
theorem Cfg.ids_detachT (k : Cfg σ μ E C R) {i t : Tid} {th u : Thr σ μ E C R} (c : C)
    (hth : k.get i = some th) (hu : k.get t = some u) :
    (k.detachT i t th u c).thr.map Thr.id = k.thr.map Thr.id := by
  unfold Cfg.detachT
  split
  · exact Cfg.ids_upd _ (by simpa using Cfg.get_id hth)
  · rw [Cfg.ids_upd _ (by simpa using Cfg.get_id hth), Cfg.ids_upd _ (by simpa using Cfg.get_id hu)]

/-- **A move keeps the threads there were**, and adds the child of a spawn. -/
theorem StepCase.ids {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') :
    ∃ cs : List Tid, k'.thr.map Thr.id = k.thr.map Thr.id ++ cs ∧ (l = [] → cs = []) := by
  cases h with
  | @step th c l₁ nx s' hth _ _ _ =>
    refine ⟨(nx.child (E := E) th.next).map Thr.id, ?_, ?_⟩
    · simp only [Cfg.after, Cfg.save, List.map_append]
      rw [show ((k.upd i _).thr.map Thr.id) = k.thr.map Thr.id from
        Cfg.ids_upd _ (by simpa using Cfg.get_id hth)]
    · intro hl; cases nx <;> simp_all [Next.evs, Next.child]
  | @join th u t f r hth _ hu _ _ =>
    refine ⟨[], ?_, fun _ => rfl⟩
    unfold Cfg.wake
    rw [Cfg.ids_upd _ (by simpa using Cfg.get_id hth), Cfg.ids_upd _ (by simpa using Cfg.get_id hu),
      List.append_nil]
  | @wake th q c hth _ _ =>
    refine ⟨[], ?_, fun _ => rfl⟩
    unfold Cfg.unblock
    rw [Cfg.ids_upd _ (by simpa using Cfg.get_id hth), List.append_nil]
  | bar hth _ hb =>
    refine ⟨[], ?_, fun _ => rfl⟩
    obtain ⟨pe, st, -, -, -, h⟩ := Cfg.barMove_ok hb
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [h, Cfg.ids_upd _ (by simpa using Cfg.get_id hth), List.append_nil]
  | detach hth _ hu => exact ⟨[], by rw [Cfg.ids_detachT _ _ hth hu, List.append_nil], fun _ => rfl⟩

theorem StepCase.ids_mono {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') {t : Tid} (ht : t ∈ k.thr.map Thr.id) :
    t ∈ k'.thr.map Thr.id := by
  obtain ⟨cs, hcs, -⟩ := h.ids
  rw [hcs]; exact List.mem_append_left _ ht

theorem StepCase.ids_eq_of_nil {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {i : Tid} {l : List (Ev E M)} (h : StepCase p po k i l k') (hl : l = []) :
    k'.thr.map Thr.id = k.thr.map Thr.id := by
  obtain ⟨cs, hcs, hnil⟩ := h.ids
  rw [hcs, hnil hl, List.append_nil]

theorem Reach.ids_mono {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k₀ l k) {t : Tid} (ht : t ∈ k₀.thr.map Thr.id) :
    t ∈ k.thr.map Thr.id := by
  induction h with
  | refl => exact ht
  | tail _ hs ih => exact hs.cases.ids_mono ih

theorem Next.evs_tags (nx : Next σ μ C R) (i n : Tid) :
    ∀ e ∈ nx.evs (E := E) (M := M) i n, e.1 = i := by
  cases nx <;> simp [Next.evs]

/-- Every event of a move is tagged with the moving thread. -/
theorem StepCase.tags {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') : ∀ e ∈ l, e.1 = i := by
  cases h with
  | @step th _ _ nx _ =>
    intro e he
    simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map] at he
    rcases he with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | he
    · rfl
    · rfl
    · exact nx.evs_tags i _ e he
  | join => intro e he; simp at he; rw [he]
  | wake => intro e he; cases he
  | bar _ _ hb =>
    obtain ⟨pe, st, rfl, -⟩ := Cfg.barMove_ok hb
    intro e he; simp at he; rw [he]
  | detach => intro e he; simp at he; rw [he]

/-- **Events are tagged with threads that exist.** -/
theorem Reach.tags_has {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k₀ l k) : ∀ e ∈ l, k.has e.1 = true := by
  induction h with
  | refl => intro e he; cases he
  | tail _ hs ih =>
    have hc := hs.cases
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hc.has_mono (ih e he)
    · rw [hc.tags e he]; exact hc.has_mono hc.has

/-- Saving a step's state keeps the threads that exist. -/
theorem Cfg.has_save (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) {i : Tid} {th : Thr σ μ E C R}
    (hid : th.id = i) (l : List E) (s' : σ) (st : Status μ C R) (t : Tid) :
    (k.save p i th l s' st).has t = k.has t :=
  k.has_upd (t := i) (th := { th with st := s', hist := th.hist ++ l, status := st }) hid t

/-- A step's end that emits no pool event creates no thread. -/
theorem Next.child_eq_nil {nx : Next σ μ C R} {i n : Tid} (h : (nx.evs i n : List (Ev E M)) = []) :
    (nx.child n : List (Thr σ μ E C R)) = [] := by
  cases nx <;> simp_all [Next.evs, Next.child]

/-- **The events of a step's answer are the moving thread's**, and a silent answer keeps the
threads that exist. -/
theorem Cfg.answer_tags {p : Prog σ μ ε E C R M} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hid : th.id = i) {l₁ : List E} (x : Except ε (Next σ μ C R) × σ)
    {l : List (Ev E M)} {r : Except (Fault ε) Unit} {k' : Cfg σ μ E C R}
    (h : k.answer p i th l₁ x = .ret l (r, k')) :
    (∀ e ∈ l, e.1 = i) ∧ (l = [] → ∀ t, k'.has t = k.has t) := by
  have tag_mem : ∀ {m m' : μ} {e : Ev E M}, e ∈ (tagEv i l₁ ++ tagMem p i m m' : List (Ev E M)) →
      e.1 = i := by
    intro m m' e he
    simp only [tagEv, tagMem, tagAccs, List.mem_append, List.mem_map] at he
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  obtain ⟨res, s'⟩ := x
  cases res with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨fun e he => tag_mem he, fun _ t => k.has_save p hid _ _ _ t⟩
  | ok nx =>
    simp only [Cfg.answer] at h
    split at h
    · rename_i f _
      simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      refine ⟨fun e he => ?_, fun _ t => k.has_save p hid _ _ _ t⟩
      rcases List.mem_append.mp he with he | he
      · exact tag_mem he
      · cases f <;> simp_all [Fault.evs]
    · simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      refine ⟨fun e he => ?_, fun hl t => ?_⟩
      · rcases List.mem_append.mp he with he | he
        · exact tag_mem he
        · exact nx.evs_tags i _ e he
      · have hn : (nx.evs i th.next : List (Ev E M)) = [] := by
          simp only [List.append_eq_nil_iff] at hl; exact hl.2
        have hc := Next.child_eq_nil (E := E) hn
        have : (k.after p i th l₁ s' nx).has t =
            (k.save p i { th with kids := nx.kids th.kids } l₁ s' (nx.status th.next)).has t := by
          simp only [Cfg.after, hc, List.append_nil]
        rw [this, Cfg.has_save p k (by simpa using hid)]

/-- **Every event of a move is the moving thread's**, which exists, and a move that emits nothing
keeps the threads that exist (a spawn emits its `spawn` event), faulting or not. -/
theorem move_tags {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {r : Except (Fault ε) Unit} {k' : Cfg σ μ E C R}
    (h : move p po k i = some (.ret l (r, k'))) :
    k.has i = true ∧ (∀ e ∈ l, e.1 = i) ∧ (l = [] → ∀ t, k'.has t = k.has t) := by
  unfold move at h
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    have hid := Cfg.get_id hth
    refine ⟨Cfg.has_of_get hth, ?_⟩
    rw [hth] at h
    dsimp only at h
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | run c =>
      rw [hst] at h
      dsimp only at h
      simp only [Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; simp [Cfg.answerT] at h
      | ret l₁ x =>
        rw [hr] at h
        exact Cfg.answer_tags hid x h
    | blocked w =>
      rw [hst] at h
      dsimp only at h
      cases w with
      | join t f =>
        simp only [Cfg.resume] at h
        cases hu : k.get t with
        | none =>
          rw [hu] at h
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨fun e he => by simp at he; rw [he], fun hl => by cases hl⟩
        | some u =>
          rw [hu] at h
          dsimp only at h
          cases hus : u.status with
          | run _ | blocked _ =>
            rw [hus] at h
            dsimp only at h
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, rfl⟩ := h
              exact ⟨fun e he => by simp at he; rw [he], fun hl => by cases hl⟩
            · split at h
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -, rfl⟩ := h
                exact ⟨fun e he => by simp at he; rw [he], fun hl => by cases hl⟩
              · cases h
          | done r₀ =>
            rw [hus] at h
            dsimp only at h
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, rfl⟩ := h
              exact ⟨fun e he => by simp at he; rw [he], fun hl => by cases hl⟩
            · split at h <;>
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -, rfl⟩ := h
                exact ⟨fun e he => by simp at he; rw [he], fun hl => by cases hl⟩
      | cond q c =>
        simp only [Cfg.resume] at h
        split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨fun e he => (by cases he), fun _ t => Cfg.has_upd _ (by simpa using hid) t⟩
        · cases h
      | bar q =>
        have h' : k.barMove i th q = some (.ret l (r, k')) := h
        cases r with
        | ok u =>
          obtain ⟨pe, st, rfl, -⟩ := Cfg.barMove_ok h'
          exact ⟨fun e he => by simp at he; rw [he], fun hl => by cases hl⟩
        | error f =>
          obtain ⟨b, why, -, rfl, rfl⟩ := Cfg.barMove_err h'
          exact ⟨fun e he => by simp at he; rw [he], fun hl => by cases hl⟩
      | detach t c =>
        simp only [Cfg.resume] at h
        cases hu : k.get t with
        | none =>
          rw [hu] at h
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨fun e he => by simp at he; rw [he], fun hl => by cases hl⟩
        | some u =>
          rw [hu] at h
          dsimp only at h
          split at h
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            exact ⟨fun e he => by simp at he; rw [he], fun hl => by cases hl⟩
          · split at h <;>
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, rfl⟩ := h
              exact ⟨fun e he => by simp at he; rw [he], fun hl => by cases hl⟩

/-! ## Histories along an interleaving -/

/-- A thread's history in configuration `k`, `[]` for a thread that does not exist. -/
def Cfg.hist (k : Cfg σ μ E C R) (j : Tid) : List E := ((k.get j).map Thr.hist).getD []

theorem StepCase.hist {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') (j : Tid) :
    k'.hist j = k.hist j ++ ownProj j l := by
  cases h with
  | step hth hst hr hf =>
    rename_i th c l₁ nx s'
    simp only [Cfg.hist, ownProj_append, ownProj_tagEv, ownProj_tagMem, ownProj_evs,
      List.append_nil]
    rw [Cfg.get_after p k hth]
    by_cases hij : j = i
    · subst hij; simp [hth]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
      cases hg : k.get j with
      | some u => simp
      | none =>
        cases hc : (nx.child (E := E) th.next).find? (·.id == j) with
        | none => rfl
        | some u => simp [(Next.child_hist (Next.find?_child hc).2).1]
  | join hth hst hu hus hj =>
    rename_i th u t f r
    simp only [Cfg.hist, ownProj_join, List.append_nil]
    rw [Cfg.get_wake k _ hth hu (join_ne hth hst hu hus)]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]
      by_cases hjt : j = t
      · subst hjt; simp [hu]
      · rw [ite_eq_right hjt]
  | wake hth hst hq =>
    rename_i th q c
    simp only [Cfg.hist, ownProj_nil, List.append_nil]
    rw [Cfg.get_unblock k _ hth]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]
  | @bar th r _ _ hth _ hb =>
    obtain ⟨pe, st, rfl, hpe, -, h⟩ := Cfg.barMove_ok hb
    simp only [Cfg.hist, ownProj_bar _ _ hpe, List.append_nil]
    have hid := Cfg.get_id hth
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [Cfg.get_of_thr h, Cfg.get_upd _ (by simpa using hid)] <;>
      by_cases hji : j = i <;> simp_all
  | detach hth hst hu hj hd =>
    rename_i th u t c
    simp only [Cfg.hist, ownProj_detach, List.append_nil]
    rw [Cfg.get_detachT k _ hth hu]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]
      by_cases hjt : j = t
      · subst hjt; simp [hu]
      · rw [ite_eq_right hjt]

/-- **Along every interleaving, a thread's history follows its own events**: its history in the
configuration reached is its history at the start, then its own events in the trace
(`ownProj`). -/
theorem Reach.hist {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k₀ l k) (j : Tid) :
    k.hist j = k₀.hist j ++ ownProj j l := by
  induction h with
  | refl => simp
  | tail _ hs ih => rw [hs.cases.hist, ih, ownProj_append, List.append_assoc]

/-! ## Completeness, and the diverging run -/

/-- **A pool step that goes on** is a move of the thread it picks, to the next step index. -/
theorem poolStep_inl {p : Prog σ μ ε E C R M} {po : POrc} {n m : Nat} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : poolStep p po (n, k) = .ret l (.inl (m, k'))) :
    m = n + 1 ∧ ∃ i, k.pick (po.sched n) = some i ∧ MoveOk p po k i l k' := by
  simp only [poolStep] at h
  split at h
  · cases h
  · rename_i i hp
    split at h
    · cases h
    · rename_i x hm
      cases x with
      | div s => cases h
      | ret l' q =>
        rw [T.map_ret] at h
        obtain ⟨res, k''⟩ := q
        cases res with
        | ok u =>
          cases u
          simp only [onMove] at h
          split at h
          · cases h
          · cases h; exact ⟨rfl, i, hp, hm⟩
        | error f => cases h

/-- After `n` pool steps that go on, the step index is `n`. -/
theorem runN_index {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R} :
    ∀ n {m l k}, runN p po n (0, k₀) = .ret l (.inl (m, k)) → m = n := by
  intro n
  induction n with
  | zero => intro m l k h; cases h; rfl
  | succ n ih =>
    intro m l k h
    rw [runN_succ] at h
    cases hn : runN p po n (0, k₀) with
    | div s => rw [hn] at h; cases h
    | ret l₁ r₁ =>
      rw [hn, T.ret_bind] at h
      cases r₁ with
      | inl y =>
        obtain ⟨m₁, k₁⟩ := y
        obtain rfl := ih hn
        dsimp only at h
        cases hs : poolStep p po (m₁, k₁) with
        | div s => rw [hs] at h; cases h
        | ret l₂ r₂ =>
          rw [hs, T.prepend_ret] at h
          cases h
          exact (poolStep_inl hs).1
      | inr o => dsimp only at h; rw [T.prepend_ret] at h; cases h

theorem poolStep_congr {p : Prog σ μ ε E C R M} {thr : Tid → Orc} {s s' : Nat → Nat} {n : Nat}
    (h : s n = s' n) (k : Cfg σ μ E C R) :
    poolStep p ⟨thr, s⟩ (n, k) = poolStep p ⟨thr, s'⟩ (n, k) := by
  simp only [poolStep, h]; rfl

/-- **`n` pool steps read only the scheduler's first `n` answers.** -/
theorem runN_congr {p : Prog σ μ ε E C R M} {thr : Tid → Orc} {k₀ : Cfg σ μ E C R} :
    ∀ n {s s' : Nat → Nat}, (∀ m, m < n → s m = s' m) →
      runN p ⟨thr, s⟩ n (0, k₀) = runN p ⟨thr, s'⟩ n (0, k₀) := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro s s' h
    simp only [runN_succ]
    rw [← ih (fun m hm => h m (by omega))]
    cases hn : runN p ⟨thr, s⟩ n (0, k₀) with
    | div t => rfl
    | ret l r =>
      simp only [T.ret_bind]
      cases r with
      | inl y =>
        obtain ⟨m, k⟩ := y
        obtain rfl := runN_index n hn
        dsimp only
        rw [poolStep_congr (h m (by omega))]
      | inr o => rfl

/-- **Completeness of the scheduler-driven run**: every configuration `Reach` reaches, with its
trace, is reached by the bounded run at some scheduler, the threads' oracles kept; the run is
still going there, or stops there. So indexing into the ready threads (`Cfg.pick`) loses no
interleaving. -/
theorem reach_complete {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k₀ l k) :
    ∃ (s : Nat → Nat) (n : Nat), runN p ⟨po.thr, s⟩ n (0, k₀) = .ret l (.inl (n, k)) ∨
      runN p ⟨po.thr, s⟩ n (0, k₀) = .ret l (.inr (.ok (), k)) := by
  induction h with
  | refl => exact ⟨fun _ => 0, 0, .inl rfl⟩
  | @tail k₁ k₂ l₁ l₂ i _ hs ih =>
    obtain ⟨s, n, hrun⟩ := ih
    -- thread `i` can move at `k₁`
    have hready : k₁.ready i := by
      have := move_isSome p ⟨po.thr, s⟩ k₁ i
      have hm : move p ⟨po.thr, s⟩ k₁ i = move p po k₁ i := rfl
      rw [hm, hs] at this
      exact this.symm
    have hmem : i ∈ k₁.readyList := by
      obtain ⟨th, hth⟩ := Cfg.has_iff.mp hs.cases.has
      exact List.mem_filter.mpr ⟨Cfg.mem_ids_of_get hth, hready⟩
    -- so the run did not stop at `k₁`
    have hrun : runN p ⟨po.thr, s⟩ n (0, k₀) = .ret l₁ (.inl (n, k₁)) := by
      rcases hrun with hrun | hrun
      · exact hrun
      · have hnil : k₁.readyList = [] := (runN_sound p ⟨po.thr, s⟩ k₀ 0 n l₁ _ hrun).2
        rw [hnil] at hmem; cases hmem
    -- schedule thread `i` at step `n`
    let s' : Nat → Nat := fun m => if m = n then k₁.readyList.idxOf i else s m
    have hagree : runN p ⟨po.thr, s'⟩ n (0, k₀) = runN p ⟨po.thr, s⟩ n (0, k₀) :=
      runN_congr n fun m hm => by simp [s', Nat.ne_of_lt hm]
    have hidx := List.idxOf_lt_length_of_mem hmem
    have hpick : k₁.pick (s' n) = some i := by
      simp only [Cfg.pick, s', ite_true, Nat.mod_eq_of_lt hidx]
      rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
    have hmove : move p ⟨po.thr, s'⟩ k₁ i = some (.ret l₂ (.ok (), k₂)) := hs
    refine ⟨s', n + 1, ?_⟩
    simp only [runN_succ, hagree, hrun, T.ret_bind, poolStep, hpick, hmove, T.map_ret, onMove]
    split
    · exact .inr rfl
    · exact .inl rfl

/-- The run is `n` bounded pool steps, then the run from where they lead. -/
theorem runN_bind_iter (p : Prog σ μ ε E C R M) (po : POrc) :
    ∀ n x, (runN p po n x >>= kont (iter (poolStep p po))) = iter (poolStep p po) x :=
  fun n x => (iter_eq_iterN (poolStep p po) n x).symm

/-- **A diverging run is sound**: at every bound `n`, the bounded run has not stopped. It is still
going at a configuration reached with a trace that is a prefix of the run's stream, or a thread's
step has diverged and the bounded run is the run's divergence. -/
theorem run_div_sound (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R)
    {s : Str (Ev E M)} (h : run p po k₀ = .div s) (n : Nat) :
    (∃ l k, runN p po n (0, k₀) = .ret l (.inl (n, k)) ∧ Reach p po k₀ l k ∧ Str.ofList l ⊑ s) ∨
      runN p po n (0, k₀) = .div s := by
  have hb := runN_bind_iter p po n (0, k₀)
  rw [show iter (poolStep p po) (0, k₀) = run p po k₀ from rfl, h] at hb
  cases hn : runN p po n (0, k₀) with
  | div s' => rw [hn, T.div_bind] at hb; cases hb; exact .inr rfl
  | ret l r =>
    rw [hn, T.ret_bind] at hb
    cases r with
    | inr o => rw [kont_inr, T.pure_eq, T.prepend_ret] at hb; cases hb
    | inl y =>
      obtain ⟨m, k⟩ := y
      obtain rfl := runN_index n hn
      rw [kont_inl] at hb
      obtain ⟨s'', -, rfl⟩ := T.prepend_eq_div hb
      exact .inl ⟨l, k, rfl, by simpa [StepResultSound] using runN_sound p po k₀ 0 m l _ hn,
        Str.ofList_le_prepend l s''⟩

end FVM.Concurrency
