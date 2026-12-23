import FVM.Libraries.Concurrency.Pool.Run

/-!
# Joins and thread ids along a pool run

What the `spawn` and `join` events of a run say about the threads (docs: pool, "Thread
ids"):

* **A joined thread has finished** (`Reach.join_done`): a join waits for the thread to finish, and
  a finished thread never moves again. The threads that exist, those joined and those detached
  along a run are those of the start and those the log's `spawn`, `join` and `detach` events name
  (`Reach.has_iff`, `Reach.joined_iff`, `Reach.detached_iff`).
* **Whether and why a join is bad is decided by the log before it, but for a pending join**
  (docs: pool, "Errors and their kinds"): a join that succeeds is good after the log before it
  (`Reach.join_ok`, `JoinOk`), and a join fault's event says why, which the log before it shows
  (`Reach.join_bad`, `JoinFail.Holds`). The one exception is a join that faults because another
  thread waits to join the same thread (`JoinFail.pending`): that reads the other threads' waits,
  which no event shows, so the log shows only that the thread was created and not detached.
* **Ids do not depend on the interleaving** (`Reach.spawns`): the
  threads, barriers and rendezvous a thread creates along a run are its next children in order,
  `i.child (n₀ + j)` for its `j`-th creation in the run, `n₀` the number it had created at the
  start; so a spawned thread's id is a function of its parent's id and of the events the parent
  emitted before the spawn. The ids of a configuration reached from one whose ids form a spawn
  tree form one too (`Cfg.IdsOk`, `Reach.idsOk`): distinct, so a thread is one entry, and every
  thread's next child is fresh (`IdsOk.fresh`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type}

/-! ## A joined thread has finished -/

section Joined

/-- A move keeps every finished thread finished, with its result. -/
theorem StepCase.done_kept {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') {t : Tid} {u : Thr σ μ E C R} {r : R}
    (ht : k.get t = some u) (hu : u.status = .done r) :
    ∃ u', k'.get t = some u' ∧ u'.status = .done r := by
  cases h with
  | @step th c l₁ nx s' hth hst _ _ =>
    have hti : t ≠ i := by rintro rfl; rw [hth] at ht; cases ht; rw [hst] at hu; cases hu
    refine ⟨u, ?_, hu⟩
    rw [Cfg.get_after p k hth, ite_eq_right hti, ht]; rfl
  | @join th u₀ t₀ f r₀ hth hst hu0 hus0 _ =>
    have hti : t ≠ i := by rintro rfl; rw [hth] at ht; cases ht; rw [hst] at hu; cases hu
    rw [Cfg.get_wake k _ hth hu0 (join_ne hth hst hu0 hus0), ite_eq_right hti]
    by_cases htt : t = t₀
    · subst htt
      rw [hu0] at ht; cases ht
      exact ⟨{ u with joined := true }, by simp, hu⟩
    · exact ⟨u, by rw [ite_eq_right htt, ht], hu⟩
  | @wake th q c hth hst _ =>
    have hti : t ≠ i := by rintro rfl; rw [hth] at ht; cases ht; rw [hst] at hu; cases hu
    exact ⟨u, by rw [Cfg.get_unblock k _ hth, ite_eq_right hti, ht], hu⟩
  | @detach th u₀ t₀ c hth hst hu0 _ _ =>
    have hti : t ≠ i := by rintro rfl; rw [hth] at ht; cases ht; rw [hst] at hu; cases hu
    rw [Cfg.get_detachT k _ hth hu0, ite_eq_right hti]
    by_cases htt : t = t₀
    · subst htt
      rw [hu0] at ht; cases ht
      exact ⟨{ u with detached := true }, by simp, hu⟩
    · exact ⟨u, by rw [ite_eq_right htt, ht], hu⟩
  | bar hth hst hb =>
    have hti : t ≠ i := by rintro rfl; rw [hth] at ht; cases ht; rw [hst] at hu; cases hu
    obtain ⟨pe, st, -, -, -, h⟩ := Cfg.barMove_ok hb
    refine ⟨u, ?_, hu⟩
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [Cfg.get_of_thr h, Cfg.get_upd_ne _ (by simpa using Cfg.get_id hth) hti, ht]

/-- **A joined thread has finished**: along every run, a thread that an event of the run joins
is finished. A join waits for the thread to finish, and a finished thread never moves again. -/
theorem Reach.join_done {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) :
    ∀ t j, (j, PoolEv.join t) ∈ L → ∃ u r, k.get t = some u ∧ u.status = .done r := by
  induction h with
  | refl => intro t j hj; cases hj
  | @tail _ _ _ _ i _ hs ih =>
    intro t j hj
    rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨u, r, hu, hus⟩ := ih t j hj
      obtain ⟨u', hu', hus'⟩ := hs.cases.done_kept hu hus
      exact ⟨u', r, hu', hus'⟩
    · rcases hs.cases with @⟨th, c, l₁, nx, s', -, -, -, -⟩ |
          @⟨th, u₀, t₀, f, r₀, hth, hst, hu0, hus, -⟩ | ⟨-, -, -⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, -⟩
      · exfalso
        simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map] at hj
        rcases hj with (⟨_, _, h⟩ | ⟨_, _, h⟩) | h
        · cases h
        · cases h
        · cases nx <;> simp [Next.evs] at h
      · simp only [List.mem_singleton, Prod.mk.injEq, PoolEv.join.injEq] at hj
        obtain ⟨-, htt⟩ := hj
        subst htt
        have hit := join_ne hth hst hu0 hus
        refine ⟨{ u₀ with joined := true }, r₀, ?_, hus⟩
        rw [Cfg.get_wake _ _ hth hu0 hit, ite_eq_right (Ne.symm hit), ite_eq_left rfl]
      · cases hj
      · obtain ⟨pe, st, rfl, hpe, -⟩ := Cfg.barMove_ok hb
        simp only [List.mem_singleton, Prod.mk.injEq] at hj
        rw [← hj.2] at hpe; cases hpe
      · simp at hj

end Joined

/-! ## Whether a join is bad is decided by the log before it, but for a pending join -/

/-- Whether thread `t` has been joined in configuration `k` (`false` for a thread that does not
exist). -/
def Cfg.joinedB (k : Cfg σ μ E C R) (t : Tid) : Bool := ((k.get t).map Thr.joined).getD false

/-- Whether thread `t` has been detached in configuration `k` (`false` for a thread that does not
exist). -/
def Cfg.detachedB (k : Cfg σ μ E C R) (t : Tid) : Bool := ((k.get t).map Thr.detached).getD false

/-- **A join of `t` by `i` is good after the log `L` from `k₀`**: `t` is another thread, created
(at the start or by a `spawn` event of `L`), not joined (at the start or by a `join` event of
`L`), and not detached (at the start or by a `detach` event of `L`). -/
def JoinOk (k₀ : Cfg σ μ E C R) (L : List (Ev E M)) (i t : Tid) : Prop :=
  t ≠ i ∧ (k₀.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ L) ∧
    ¬ (k₀.joinedB t = true ∨ ∃ u, (u, PoolEv.join t) ∈ L) ∧
    ¬ (k₀.detachedB t = true ∨ ∃ u, (u, PoolEv.detach t) ∈ L)

/-- **A detach of `t` is good after the log `L` from `k₀`**: `t` is a thread (another one or the
detaching one itself) created (at the start or by a `spawn` event of `L`), not joined (at the
start or by a `join` event of `L`), and not detached (at the start or by a `detach` event of
`L`). A detach that succeeds is good after the log before it (`PeOk`, `Pool.Shape`). -/
def DetachOk (k₀ : Cfg σ μ E C R) (L : List (Ev E M)) (t : Tid) : Prop :=
  (k₀.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ L) ∧
    ¬ (k₀.joinedB t = true ∨ ∃ u, (u, PoolEv.join t) ∈ L) ∧
    ¬ (k₀.detachedB t = true ∨ ∃ u, (u, PoolEv.detach t) ∈ L)

theorem StepCase.has_iff {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') (t : Tid) :
    k'.has t = true ↔ k.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ l := by
  have noSpawn : ∀ (l₁ : List E) (as : List M) (u : Tid) (kd : DropKind),
      (u, PoolEv.spawn t kd) ∉ (tagEv i l₁ ++ tagAccs i as : List (Ev E M)) := by
    intro l₁ as u kd hm
    simp [tagEv, tagAccs] at hm
  cases h with
  | @step th c l₁ nx s' hth _ _ _ =>
    unfold Cfg.has
    rw [Cfg.get_after p k hth]
    by_cases hti : t = i
    · subst hti; simp [hth]
    · rw [ite_eq_right hti]
      constructor
      · intro hs
        cases hg : k.get t with
        | some v => exact .inl (by simp)
        | none =>
          rw [hg] at hs
          simp only [Option.none_or, Option.isSome_iff_exists] at hs
          obtain ⟨u, hu⟩ := hs
          obtain ⟨rfl, hm⟩ := Next.find?_child hu
          cases nx with
          | spawn c₀ s₀ f kd => exact .inr ⟨i, kd, by simp [Next.evs]⟩
          | _ => simp [Next.child] at hm
      · rintro (hs | ⟨u, kd, hu⟩)
        · cases hg : k.get t with
          | some v => simp
          | none => rw [hg] at hs; cases hs
        · rcases List.mem_append.mp hu with hu | hu
          · exact absurd hu (noSpawn l₁ _ u kd)
          · cases nx <;> simp [Next.evs] at hu
            obtain ⟨rfl, rfl, -⟩ := hu
            cases hg : k.get th.next <;> simp [Next.child]
  | @join th u t₀ f r hth hst hu hus _ =>
    rw [Cfg.wake, Cfg.has_upd _ (by simpa using Cfg.get_id hth),
      Cfg.has_upd _ (by simpa using Cfg.get_id hu)]
    simp
  | @wake th q c hth _ _ =>
    rw [Cfg.unblock, Cfg.has_upd _ (by simpa using Cfg.get_id hth)]
    simp
  | detach hth _ hu =>
    rw [Cfg.has_detachT _ _ hth hu]
    simp
  | bar hth _ hb =>
    obtain ⟨pe, st, rfl, hpe, -, h⟩ := Cfg.barMove_ok hb
    have hno : ¬ ∃ u kd, (u, PoolEv.spawn t kd) ∈ [(i, pe)] := by
      rintro ⟨u, kd, hu⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hu
      rw [← hu.2] at hpe; cases hpe
    simp only [hno, or_false]
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [Cfg.has_of_thr h, Cfg.has_upd _ (by simpa using Cfg.get_id hth)]

theorem StepCase.joined_iff {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') (t : Tid) :
    k'.joinedB t = true ↔ k.joinedB t = true ∨ ∃ u, (u, PoolEv.join t) ∈ l := by
  cases h with
  | @step th c l₁ nx s' hth _ _ _ =>
    have noJoin : ∀ u, (u, PoolEv.join t) ∉
        (tagEv i l₁ ++ tagMem p i k.mem (p.L.get s') ++ nx.evs i th.next : List (Ev E M)) := by
      intro u hm
      simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map] at hm
      rcases hm with (⟨_, _, h⟩ | ⟨_, _, h⟩) | h
      · cases h
      · cases h
      · cases nx <;> simp [Next.evs] at h
    simp only [noJoin, exists_false, or_false]
    unfold Cfg.joinedB
    rw [Cfg.get_after p k hth]
    by_cases hti : t = i
    · subst hti; simp [hth]
    · rw [ite_eq_right hti]
      cases hg : k.get t with
      | some v => rfl
      | none =>
        cases hc : (nx.child (E := E) th.next).find? (·.id == t) with
        | none => rfl
        | some u => simp [(Next.child_hist (Next.find?_child hc).2).2.2]
  | @join th u t₀ f r hth hst hu hus hj =>
    unfold Cfg.joinedB
    rw [Cfg.get_wake k _ hth hu (join_ne hth hst hu hus)]
    by_cases hti : t = i
    · subst hti
      have : t ≠ t₀ := join_ne hth hst hu hus
      simp [hth, this]
    · rw [ite_eq_right hti]
      by_cases htt : t = t₀
      · subst htt; simp
      · rw [ite_eq_right htt]; simp [htt]
  | @wake th q c hth _ _ =>
    unfold Cfg.joinedB
    rw [Cfg.get_unblock k _ hth]
    by_cases hti : t = i
    · subst hti; simp [hth]
    · rw [ite_eq_right hti]; simp
  | @detach th u t₀ c hth _ hu _ _ =>
    unfold Cfg.joinedB
    rw [Cfg.get_detachT k _ hth hu]
    by_cases hti : t = i
    · subst hti; simp [hth]
    · rw [ite_eq_right hti]
      by_cases htt : t = t₀
      · subst htt; simp [hu]
      · rw [ite_eq_right htt]; simp
  | bar hth _ hb =>
    obtain ⟨pe, st, rfl, hpe, -, h⟩ := Cfg.barMove_ok hb
    have hno : ¬ ∃ u, (u, PoolEv.join t) ∈ [(i, pe)] := by
      rintro ⟨u, hu⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hu
      rw [← hu.2] at hpe; cases hpe
    simp only [hno, or_false]
    unfold Cfg.joinedB
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [Cfg.get_of_thr h, Cfg.get_upd _ (by simpa using Cfg.get_id hth)] <;>
      by_cases hti : t = i <;> simp_all

/-- **A move's join event is the join of the thread the mover was blocked on**: the move of
thread `i` emits `join t` only when `i` was blocked on joining `t`. -/
theorem StepCase.join_ev {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') {u t : Tid} (hu : (u, PoolEv.join t) ∈ l) :
    ∃ (th : Thr σ μ E C R) (f : R → C), k.get i = some th ∧ th.status = .blocked (.join t f) := by
  cases h with
  | @step th c l₁ nx s' _ _ _ _ =>
    simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map] at hu
    rcases hu with (⟨_, _, h⟩ | ⟨_, _, h⟩) | h
    · cases h
    · cases h
    · cases nx <;> simp [Next.evs] at h
  | @join th u' t₀ f r hth hst _ _ _ =>
    simp only [List.mem_singleton, Prod.mk.injEq, PoolEv.join.injEq] at hu
    obtain ⟨-, rfl⟩ := hu
    exact ⟨th, f, hth, hst⟩
  | wake => cases hu
  | bar _ _ hb =>
    obtain ⟨pe, st, rfl, hpe, -⟩ := Cfg.barMove_ok hb
    simp only [List.mem_singleton, Prod.mk.injEq] at hu
    rw [← hu.2] at hpe; cases hpe
  | detach => simp at hu

/-- **A move marks detached the threads it detaches**: a thread is detached after it when it was
before or the move's events detach it. -/
theorem StepCase.detached_iff {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {i : Tid} {l : List (Ev E M)} (h : StepCase p po k i l k') (t : Tid) :
    k'.detachedB t = true ↔ k.detachedB t = true ∨ ∃ u, (u, PoolEv.detach t) ∈ l := by
  cases h with
  | @step th c l₁ nx s' hth _ _ _ =>
    have noDetach : ∀ u, (u, PoolEv.detach t) ∉
        (tagEv i l₁ ++ tagMem p i k.mem (p.L.get s') ++ nx.evs i th.next : List (Ev E M)) := by
      intro u hm
      simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map] at hm
      rcases hm with (⟨_, _, h⟩ | ⟨_, _, h⟩) | h
      · cases h
      · cases h
      · cases nx <;> simp [Next.evs] at h
    simp only [noDetach, exists_false, or_false]
    unfold Cfg.detachedB
    rw [Cfg.get_after p k hth]
    by_cases hti : t = i
    · subst hti; simp [hth]
    · rw [ite_eq_right hti]
      cases hg : k.get t with
      | some v => rfl
      | none =>
        cases hc : (nx.child (E := E) th.next).find? (·.id == t) with
        | none => rfl
        | some u => simp [Next.child_detached (Next.find?_child hc).2]
  | @join th u t₀ f r hth hst hu hus hj =>
    unfold Cfg.detachedB
    rw [Cfg.get_wake k _ hth hu (join_ne hth hst hu hus)]
    by_cases hti : t = i
    · subst hti; simp [hth]
    · rw [ite_eq_right hti]
      by_cases htt : t = t₀
      · subst htt; simp [hu]
      · rw [ite_eq_right htt]; simp
  | @wake th q c hth _ _ =>
    unfold Cfg.detachedB
    rw [Cfg.get_unblock k _ hth]
    by_cases hti : t = i
    · subst hti; simp [hth]
    · rw [ite_eq_right hti]; simp
  | @detach th u t₀ c hth _ hu _ _ =>
    unfold Cfg.detachedB
    rw [Cfg.get_detachT k _ hth hu]
    by_cases hti : t = i
    · subst hti
      by_cases htt : t = t₀
      · subst htt; simp [hth]
      · simp [hth, htt, Ne.symm htt]
    · rw [ite_eq_right hti]
      by_cases htt : t = t₀
      · subst htt; simp [hu]
      · rw [ite_eq_right htt]; simp [htt]
  | bar hth _ hb =>
    obtain ⟨pe, st, rfl, hpe, -, h⟩ := Cfg.barMove_ok hb
    have hno : ¬ ∃ u, (u, PoolEv.detach t) ∈ [(i, pe)] := by
      rintro ⟨u, hu⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hu
      rw [← hu.2] at hpe; cases hpe
    simp only [hno, or_false]
    unfold Cfg.detachedB
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [Cfg.get_of_thr h, Cfg.get_upd _ (by simpa using Cfg.get_id hth)] <;>
      by_cases hti : t = i <;> simp_all

/-- **The threads that exist along a run**: those of the start, and those a `spawn` event
created. -/
theorem Reach.has_iff {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) (t : Tid) :
    k.has t = true ↔ k₀.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ L := by
  induction h with
  | refl => simp
  | tail _ hs ih =>
    rw [hs.cases.has_iff, ih]
    simp only [List.mem_append]
    constructor
    · rintro ((h | ⟨u, kd, hu⟩) | ⟨u, kd, hu⟩)
      · exact .inl h
      · exact .inr ⟨u, kd, .inl hu⟩
      · exact .inr ⟨u, kd, .inr hu⟩
    · rintro (h | ⟨u, kd, hu | hu⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨u, kd, hu⟩)
      · exact .inr ⟨u, kd, hu⟩

/-- **The threads joined along a run**: those joined at the start, and those a `join` event names
(every join of a run that does not fault is a join that succeeds). -/
theorem Reach.joined_iff {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) (t : Tid) :
    k.joinedB t = true ↔ k₀.joinedB t = true ∨ ∃ u, (u, PoolEv.join t) ∈ L := by
  induction h with
  | refl => simp
  | tail _ hs ih =>
    rw [hs.cases.joined_iff, ih]
    simp only [List.mem_append]
    constructor
    · rintro ((h | ⟨u, hu⟩) | ⟨u, hu⟩)
      · exact .inl h
      · exact .inr ⟨u, .inl hu⟩
      · exact .inr ⟨u, .inr hu⟩
    · rintro (h | ⟨u, hu | hu⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨u, hu⟩)
      · exact .inr ⟨u, hu⟩

/-- **The threads detached along a run**: those detached at the start, and those a `detach` event
names (every detach of a run that does not fault is one that succeeds). -/
theorem Reach.detached_iff {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) (t : Tid) :
    k.detachedB t = true ↔ k₀.detachedB t = true ∨ ∃ u, (u, PoolEv.detach t) ∈ L := by
  induction h with
  | refl => simp
  | tail _ hs ih =>
    rw [hs.cases.detached_iff, ih]
    simp only [List.mem_append]
    constructor
    · rintro ((h | ⟨u, hu⟩) | ⟨u, hu⟩)
      · exact .inl h
      · exact .inr ⟨u, .inl hu⟩
      · exact .inr ⟨u, .inr hu⟩
    · rintro (h | ⟨u, hu | hu⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨u, hu⟩)
      · exact .inr ⟨u, hu⟩

/-- **A join that succeeds is good after the log before it** (`JoinOk`). -/
theorem Reach.join_ok {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k k' : Cfg σ μ E C R}
    {L l : List (Ev E M)} {i t : Tid} (h : Reach p po k₀ L k) (hs : MoveOk p po k i l k')
    (ht : (i, PoolEv.join t) ∈ l) : JoinOk k₀ L i t := by
  rcases hs.cases with @⟨th, c, l₁, nx, s', -, -, -, -⟩ |
    @⟨th, u, t₀, f, r, hth, hst, hu, hus, hj⟩ | ⟨-, -, -⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, -⟩
  · exfalso
    simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map] at ht
    rcases ht with (⟨_, _, h⟩ | ⟨_, _, h⟩) | h
    · cases h
    · cases h
    · cases nx <;> simp [Next.evs] at h
  · simp only [List.mem_singleton, Prod.mk.injEq, PoolEv.join.injEq] at ht
    obtain ⟨-, rfl⟩ := ht
    have hd := hs.join_detached hth hst hu
    refine ⟨Ne.symm (join_ne hth hst hu hus), (h.has_iff t).mp (Cfg.has_of_get hu),
      fun hj' => ?_, fun hd' => ?_⟩
    · have := (h.joined_iff t).mpr hj'
      simp [Cfg.joinedB, hu, hj] at this
    · have := (h.detached_iff t).mpr hd'
      simp [Cfg.detachedB, hu, hd] at this
  · cases ht
  · obtain ⟨pe, st, rfl, hpe, -⟩ := Cfg.barMove_ok hb
    simp only [List.mem_singleton, Prod.mk.injEq] at ht
    rw [← ht.2] at hpe; cases hpe
  · simp at ht

/-- **Why a failed join or detach failed, read off the log `L` from `k₀` before it**: a join of
itself; of a thread not created (at the start or by a `spawn` event of `L`); of a thread joined (at
the start or by a `join` event of `L`); of a thread detached (at the start or by a `detach` event of
`L`). For a join that faults because another thread waits to join the same thread
(`JoinFail.pending`), the log shows only that the thread was created and not detached: whether
another join of it is pending is not in the log, since a join that blocks emits no event. -/
def JoinFail.Holds (k₀ : Cfg σ μ E C R) (L : List (Ev E M)) (i t : Tid) : JoinFail → Prop
  | .self => t = i
  | .absent => ¬ (k₀.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ L)
  | .joined => k₀.joinedB t = true ∨ ∃ u, (u, PoolEv.join t) ∈ L
  | .detached => k₀.detachedB t = true ∨ ∃ u, (u, PoolEv.detach t) ∈ L
  | .pending => (k₀.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ L) ∧
      ¬ (k₀.detachedB t = true ∨ ∃ u, (u, PoolEv.detach t) ∈ L)

/-- **A join fault emits a failed join's event, which says why, and why is read off the log
before it** (`JoinFail.Holds`), so, for every reason but a pending join, the join is not good there
(`JoinOk` fails): whether and why such a join is bad is read off the `spawn`, `join` and `detach`
events of the log, and its event is in the log. A join that faults because another thread waits to
join the same thread (`JoinFail.pending`) reads the other threads' waits, which no event shows:
the log before it shows only that the thread was created and not detached, and may make the join
good. -/
theorem Reach.join_bad {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k k' : Cfg σ μ E C R}
    {L l : List (Ev E M)} {i t : Tid} (h : Reach p po k₀ L k)
    {w : JoinFail} (he : MoveFault p po k i l (.join t w) k') :
    ∃ why, (i, PoolEv.badJoin t why) ∈ l ∧ JoinFail.Holds k₀ L i t why ∧
      (why ≠ .pending → ¬ JoinOk k₀ L i t) := by
  rcases he.join with ⟨th, c, l₁, s', f, -, -, -, rfl, rfl, -⟩ |
    ⟨th, -, -,
      ⟨hu, rfl⟩ | ⟨u, hu, hj, rfl⟩ | ⟨u, hu, hd, rfl⟩ | ⟨u, hu, hd, -, -, rfl⟩, -⟩
  · exact ⟨.self, by simp, rfl, fun _ ⟨hne, _⟩ => hne rfl⟩
  · have hn : ¬ (k₀.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ L) := fun hc => by
      obtain ⟨u, hu'⟩ := Cfg.has_iff.mp ((h.has_iff t).mpr hc)
      rw [hu] at hu'; cases hu'
    exact ⟨.absent, by simp, hn, fun _ ⟨_, hc, _⟩ => hn hc⟩
  · have hjd : k₀.joinedB t = true ∨ ∃ u, (u, PoolEv.join t) ∈ L :=
      (h.joined_iff t).mp (by simp [Cfg.joinedB, hu, hj])
    exact ⟨.joined, by simp, hjd, fun _ ⟨_, _, hnj, _⟩ => hnj hjd⟩
  · have hdd : k₀.detachedB t = true ∨ ∃ u, (u, PoolEv.detach t) ∈ L :=
      (h.detached_iff t).mp (by simp [Cfg.detachedB, hu, hd])
    exact ⟨.detached, by simp, hdd, fun _ ⟨_, _, _, hnd⟩ => hnd hdd⟩
  · have hc : k₀.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ L :=
      (h.has_iff t).mp (Cfg.has_of_get hu)
    have hnd : ¬ (k₀.detachedB t = true ∨ ∃ u, (u, PoolEv.detach t) ∈ L) := fun hdd => by
      have := (h.detached_iff t).mpr hdd
      simp [Cfg.detachedB, hu, hd] at this
    exact ⟨.pending, by simp, ⟨hc, hnd⟩, fun hne => absurd rfl hne⟩


/-! ## Spawned ids follow the parent's own spawns -/

section Spawns

/-- The thread, barrier or rendezvous a pool event creates, if it is a spawn, a barrier's creation
or a rendezvous's. -/
def PoolEv.spawned? : PoolEv E M → Option Tid
  | .spawn t _ => some t
  | .newBar b => some b
  | .rdv r .new => some r
  | _ => none

/-- **The threads, barriers and rendezvous objects thread `i` creates along a log**, in order: the
ids of its `spawn`, `newBar` and `rdv _ .new` events. -/
def spawnsOf (i : Tid) (L : List (Ev E M)) : List Tid :=
  L.filterMap fun e => if e.1 = i then e.2.spawned? else none

@[simp] theorem spawnsOf_append (i : Tid) (L L' : List (Ev E M)) :
    spawnsOf i (L ++ L') = spawnsOf i L ++ spawnsOf i L' := List.filterMap_append

/-- How many threads, barriers and rendezvous thread `t` has created in configuration `k`, `0` if
it does not exist. -/
def Cfg.kidsOf (k : Cfg σ μ E C R) (t : Tid) : Nat := ((k.get t).map Thr.kids).getD 0

/-- One move: the moving thread creates at most its next child, a thread, a barrier or a
rendezvous, which it counts; the other threads' counts stay. -/
theorem StepCase.spawns {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') (j : Tid) :
    ∃ c, c ≤ 1 ∧ spawnsOf j l = (List.range c).map (fun x => j.child (k.kidsOf j + x)) ∧
      k'.kidsOf j = k.kidsOf j + c := by
  have tagE : ∀ (l₁ : List E), spawnsOf j (tagEv (M := M) i l₁) = [] := fun l₁ => by
    simp [spawnsOf, tagEv, List.filterMap_map, Function.comp_def, PoolEv.spawned?]
  have tagM : ∀ (as : List M), spawnsOf j (tagAccs (E := E) i as) = [] := fun as => by
    simp [spawnsOf, tagAccs, List.filterMap_map, Function.comp_def, PoolEv.spawned?]
  cases h with
  | @step th c l₁ nx s' hth hst _ _ =>
    have hid := Cfg.get_id hth
    have hk : ∀ t, (k.after p i th l₁ s' nx).kidsOf t =
        if t = i then nx.kids th.kids else k.kidsOf t := by
      intro t
      simp only [Cfg.kidsOf]
      rw [Cfg.get_after p k hth]
      by_cases hti : t = i
      · subst hti; simp
      · rw [ite_eq_right hti, ite_eq_right hti]
        cases hg : k.get t with
        | some u => rfl
        | none =>
          cases hc : (nx.child (E := E) th.next).find? (·.id == t) with
          | none => rfl
          | some u => simp [(Next.child_hist (Next.find?_child hc).2).2.1]
    simp only [tagMem, spawnsOf_append, tagE, tagM, List.nil_append]
    by_cases hji : j = i
    · subst hji
      have hk0 : k.kidsOf j = th.kids := by simp [Cfg.kidsOf, hth]
      cases nx with
      | spawn c₀ s₀ kk =>
        refine ⟨1, Nat.le_refl _, ?_, by rw [hk, ite_eq_left rfl, hk0]; rfl⟩
        simp [spawnsOf, Next.evs, PoolEv.spawned?, Thr.next, hid, hk0]
      | cont _ =>
        exact ⟨0, Nat.zero_le _, by simp [spawnsOf, Next.evs],
          by rw [hk, ite_eq_left rfl, hk0]; rfl⟩
      | done _ =>
        exact ⟨0, Nat.zero_le _, by simp [spawnsOf, Next.evs],
          by rw [hk, ite_eq_left rfl, hk0]; rfl⟩
      | block _ =>
        exact ⟨0, Nat.zero_le _, by simp [spawnsOf, Next.evs],
          by rw [hk, ite_eq_left rfl, hk0]; rfl⟩
    · refine ⟨0, Nat.zero_le _, ?_, by rw [hk, ite_eq_right hji]; rfl⟩
      cases nx <;> simp [spawnsOf, Next.evs, Ne.symm hji]
  | @join th u t f r hth hst hu hus _ =>
    refine ⟨0, Nat.zero_le _, by simp [spawnsOf, PoolEv.spawned?], ?_⟩
    simp only [Cfg.kidsOf, Nat.add_zero]
    rw [Cfg.get_wake k _ hth hu (join_ne hth hst hu hus)]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]
      by_cases hjt : j = t
      · subst hjt; simp [hu]
      · rw [ite_eq_right hjt]
  | @wake th q c hth _ _ =>
    refine ⟨0, Nat.zero_le _, rfl, ?_⟩
    simp only [Cfg.kidsOf, Nat.add_zero]
    rw [Cfg.get_unblock k _ hth]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]
  | @detach th u t c hth _ hu _ _ =>
    refine ⟨0, Nat.zero_le _, by simp [spawnsOf, PoolEv.spawned?], ?_⟩
    simp only [Cfg.kidsOf, Nat.add_zero]
    rw [Cfg.get_detachT k _ hth hu]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]
      by_cases hjt : j = t
      · subst hjt; simp [hu]
      · rw [ite_eq_right hjt]
  | @bar th r _ _ hth _ hb =>
    have hid := Cfg.get_id hth
    obtain ⟨pe, st, rfl, hpe, -, h⟩ := Cfg.barMove_ok hb
    by_cases hji : j = i
    · subst hji
      have hk0 : k.kidsOf j = th.kids := by simp [Cfg.kidsOf, hth]
      rcases h with ⟨hnb, h⟩ | ⟨hpe', h⟩
      · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
        · cases pe with
          | rdv r e => cases e <;> simp_all [spawnsOf, PoolEv.spawned?]
          | _ => simp_all [spawnsOf, PoolEv.spawned?, PoolEv.isBarOrRdv]
        · simp only [Cfg.kidsOf, Cfg.get_of_thr h,
            Cfg.get_upd _ (show ({ th with status := st } : Thr σ μ E C R).id = j from hid)]
          simp [hth]
      · refine ⟨1, Nat.le_refl _, ?_, ?_⟩
        · rcases hpe' with rfl | rfl <;> simp [spawnsOf, PoolEv.spawned?, Thr.next, hid, hk0]
        · simp only [Cfg.kidsOf, Cfg.get_of_thr h, Cfg.get_upd _
            (show ({ th with kids := th.kids + 1, status := st } : Thr σ μ E C R).id = j from hid)]
          simp [hth]
    · refine ⟨0, Nat.zero_le _, by simp [spawnsOf, Ne.symm hji], ?_⟩
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · simp only [Cfg.kidsOf, Cfg.get_of_thr h,
          Cfg.get_upd_ne k (show ({ th with status := st } : Thr σ μ E C R).id = i from hid) hji,
          Nat.add_zero]
      · simp only [Cfg.kidsOf, Cfg.get_of_thr h, Cfg.get_upd_ne k
          (show ({ th with kids := th.kids + 1, status := st } : Thr σ μ E C R).id = i from hid)
          hji, Nat.add_zero]

/-- **A spawned thread's id does not depend on the interleaving**: along every run, the threads,
barriers and rendezvous thread `j` creates are, in order, its next children `j.child n₀`,
`j.child (n₀ + 1)`, …, `n₀` being the number it had created at the start; and it has counted
them. So the id a spawn or an object's creation gives is a function of the creator's id and of the
events the creator emitted before it, and every interleaving with the same projections names the
same threads, barriers and rendezvous. -/
theorem Reach.spawns {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) (j : Tid) :
    spawnsOf j L = (List.range (spawnsOf j L).length).map (fun x => j.child (k₀.kidsOf j + x)) ∧
      k.kidsOf j = k₀.kidsOf j + (spawnsOf j L).length := by
  induction h with
  | refl => simp [spawnsOf]
  | @tail k₁ k₂ L₁ l' i _ hs ih =>
    obtain ⟨c, -, hsp, hkd⟩ := hs.cases.spawns j
    obtain ⟨ih₁, ih₂⟩ := ih
    rw [spawnsOf_append, hsp, hkd, ih₂]
    simp only [List.length_append, List.length_map, List.length_range]
    refine ⟨?_, by omega⟩
    rw [List.range_add, List.map_append, List.map_map, ← ih₁]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    congr 1; omega

end Spawns

/-! ## The ids form a spawn tree -/

section Ids

/-- **The ids of a list of (id, number of creations) pairs form a spawn tree**: they are distinct,
and no id is a child its thread has not created yet, or a descendant of one (`IsSuffix`: an id's
descendants end with it). -/
def TreeOk (l : List (Tid × Nat)) : Prop :=
  (l.map Prod.fst).Nodup ∧ ∀ a ∈ l, ∀ b ∈ l, ∀ j, a.2 ≤ j → ¬ a.1.child j <:+ b.1

/-- **The thread ids of a configuration form a spawn tree** (`TreeOk` of its threads' ids and
numbers of creations). Then each thread is one entry, and every thread's next child has an id no
thread has (`IdsOk.fresh`). The start's configuration has it (`Cfg.init_idsOk`), and every move
keeps it (`Reach.idsOk`). -/
def Cfg.IdsOk (k : Cfg σ μ E C R) : Prop := TreeOk (k.thr.map fun u => (u.id, u.kids))

theorem Cfg.init_idsOk (m : μ) (s₀ : σ) (c₀ : C) : (Cfg.init (R := R) (E := E) m s₀ c₀).IdsOk := by
  refine ⟨by simp [Cfg.init], ?_⟩
  simp only [Cfg.init, List.map_cons, List.map_nil, List.mem_singleton]
  rintro a rfl b rfl j - h
  exact Tid.not_child_suffix_self _ _ h

/-- **A thread's next child is fresh.** -/
theorem Cfg.IdsOk.fresh {k : Cfg σ μ E C R} (hk : k.IdsOk) {th : Thr σ μ E C R} (h : th ∈ k.thr) :
    k.get th.next = none := by
  cases hg : k.get th.next with
  | none => rfl
  | some u =>
    exfalso
    have hu := Cfg.get_mem hg
    have hid := Cfg.get_id hg
    exact hk.2 _ (List.mem_map.mpr ⟨th, h, rfl⟩) _ (List.mem_map.mpr ⟨u, hu, rfl⟩) th.kids
      (Nat.le_refl _) (by simp only [hid, Thr.next]; exact List.suffix_refl _)

theorem eq_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, h, a, b, ha, hb, hf => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (by rw [hf]; exact List.mem_map_of_mem hb') h.1
    · exact absurd (by rw [← hf]; exact List.mem_map_of_mem ha') h.1
    · exact eq_of_nodup_map h.2 ha' hb' hf

/-- Distinct ids: the thread found by its id is the only one with that id. -/
theorem Cfg.IdsOk.eq_of_mem {k : Cfg σ μ E C R} (hk : k.IdsOk) {t : Tid} {th u : Thr σ μ E C R}
    (hg : k.get t = some th) (hu : u ∈ k.thr) (hid : u.id = t) : u = th := by
  have hnd : (k.thr.map Thr.id).Nodup := by
    have := hk.1; simpa [List.map_map, Function.comp_def] using this
  have hth := Cfg.get_mem hg
  exact eq_of_nodup_map hnd hu hth (by rw [hid, Cfg.get_id hg])

theorem Cfg.IdsOk.nodup {k : Cfg σ μ E C R} (hk : k.IdsOk) : (k.thr.map Thr.id).Nodup := by
  have := hk.1; simpa [List.map_map, Function.comp_def] using this

/-- A list of threads with the same ids and numbers of creations as another forms a spawn tree iff
it does. -/
theorem Cfg.IdsOk.of_map_eq {k k' : Cfg σ μ E C R}
    (h : k'.thr.map (fun u => (u.id, u.kids)) = k.thr.map fun u => (u.id, u.kids)) (hk : k.IdsOk) :
    k'.IdsOk := by
  unfold Cfg.IdsOk; rw [h]; exact hk

/-- Updating a thread with an entry of the same id and number of creations keeps the ids and
numbers of creations. -/
theorem Cfg.map_idk_upd (k : Cfg σ μ E C R) {t : Tid} {th u : Thr σ μ E C R} (hu : k.get t = some u)
    (hk : k.IdsOk) (hid : th.id = t) (hkids : th.kids = u.kids) :
    (k.upd t th).thr.map (fun v => (v.id, v.kids)) = k.thr.map fun v => (v.id, v.kids) := by
  simp only [Cfg.upd, List.map_map]
  apply List.map_congr_left
  intro v hv
  simp only [Function.comp_apply]
  split
  · rename_i hvt
    have := hk.eq_of_mem hu hv hvt
    subst this
    rw [hid, hkids, hvt]
  · rfl

/-- A detach keeps the ids and the numbers of creations. -/
theorem Cfg.map_idk_detachT (k : Cfg σ μ E C R) {i t : Tid} {th u : Thr σ μ E C R} (c : C)
    (hth : k.get i = some th) (hu : k.get t = some u) (hk : k.IdsOk) :
    (k.detachT i t th u c).thr.map (fun v => (v.id, v.kids)) =
      k.thr.map fun v => (v.id, v.kids) := by
  unfold Cfg.detachT
  split
  · exact k.map_idk_upd hth hk (by simpa using Cfg.get_id hth) rfl
  · rename_i hti
    have h1 :=
      k.map_idk_upd hu hk (th := { u with detached := true }) (by simpa using Cfg.get_id hu) rfl
    have hk1 : (k.upd t { u with detached := true }).IdsOk := Cfg.IdsOk.of_map_eq h1 hk
    have hth1 : (k.upd t { u with detached := true }).get i = some th := by
      rw [Cfg.get_upd_ne _ (by simpa using Cfg.get_id hu) (Ne.symm hti)]; exact hth
    exact ((k.upd t { u with detached := true }).map_idk_upd hth1 hk1
      (th := { th with status := .run c }) (by simpa using Cfg.get_id hth) rfl).trans h1

theorem suffix_child_child {t t' : Tid} {j j' : Nat} (h : t.child j <:+ t'.child j') :
    t.child j = t'.child j' ∨ t.child j <:+ t' := by
  simpa [Tid.child] using List.suffix_cons_iff.mp h

/-- **Counting one more creation keeps the ids a spawn tree**: the thread's next child, which no
id is or descends from, leaves the children still to come. -/
theorem Cfg.IdsOk.of_kids_succ {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {st : Status μ C R} (hth : k.get i = some th) (hk : k.IdsOk)
    (h : k'.thr = (k.upd i { th with kids := th.kids + 1, status := st }).thr) : k'.IdsOk := by
  have hid := Cfg.get_id hth
  have hmap : k'.thr.map (fun v => (v.id, v.kids)) =
      k.thr.map fun v => if v.id = i then (v.id, v.kids + 1) else (v.id, v.kids) := by
    rw [h]
    simp only [Cfg.upd, List.map_map]
    apply List.map_congr_left
    intro v hv
    simp only [Function.comp_apply]
    split
    · rename_i hvi
      have := hk.eq_of_mem hth hv hvi
      subst this
      simp [hvi]
    · rfl
  obtain ⟨hnd, htree⟩ := hk
  unfold Cfg.IdsOk TreeOk
  rw [hmap]
  refine ⟨?_, ?_⟩
  · have : ((k.thr.map fun v => if v.id = i then (v.id, v.kids + 1) else (v.id, v.kids)).map
        Prod.fst) = (k.thr.map fun u => (u.id, u.kids)).map Prod.fst := by
      simp only [List.map_map]; apply List.map_congr_left; intro v _
      simp only [Function.comp_apply]; split <;> rfl
    rw [this]; exact hnd
  · intro a ha b hb j hj hsuf
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    have hb' : (w.id, w.kids) ∈ k.thr.map (fun u => (u.id, u.kids)) := List.mem_map.mpr ⟨w, hw, rfl⟩
    have ha' : (v.id, v.kids) ∈ k.thr.map (fun u => (u.id, u.kids)) := List.mem_map.mpr ⟨v, hv, rfl⟩
    have hw2 : (if w.id = i then (w.id, w.kids + 1) else (w.id, w.kids)).1 = w.id := by
      split <;> rfl
    have hv2 : v.kids ≤ (if v.id = i then (v.id, v.kids + 1) else (v.id, v.kids)).2 := by
      split <;> simp
    have hv1 : (if v.id = i then (v.id, v.kids + 1) else (v.id, v.kids)).1 = v.id := by
      split <;> rfl
    rw [hv1, hw2] at hsuf
    exact htree _ ha' _ hb' j (Nat.le_trans hv2 hj) hsuf

/-- **Every move keeps the ids a spawn tree**: a spawn gives its child the parent's next child id,
which is fresh, a barrier's or a rendezvous's creation counts one more creation
(`Cfg.IdsOk.of_kids_succ`), and every other move keeps the ids and numbers of creations. -/
theorem StepCase.idsOk {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') (hk : k.IdsOk) : k'.IdsOk := by
  cases h with
  | @step th c l₁ nx s' hth hst _ _ =>
    have hid := Cfg.get_id hth
    have hthm := Cfg.get_mem hth
    have hupd := k.map_idk_upd hth hk
      (th := { th with kids := th.kids, st := s', hist := th.hist ++ l₁,
                       status := nx.status th.next }) hid rfl
    cases nx with
    | spawn c₀ s₀ kk kd =>
      -- the spawning thread counts one more child, and the child is appended
      have hmap : (k.after p i th l₁ s' (.spawn c₀ s₀ kk kd)).thr.map (fun v => (v.id, v.kids)) =
          (k.thr.map fun v => if v.id = i then (v.id, v.kids + 1) else (v.id, v.kids)) ++
            [(th.next, 0)] := by
        simp only [Cfg.after, Cfg.save, Cfg.upd, List.map_append, List.map_map, Next.child,
          List.map_cons, List.map_nil, Next.kids]
        congr 1
        apply List.map_congr_left
        intro v hv
        simp only [Function.comp_apply]
        split
        · rename_i hvi
          have := hk.eq_of_mem hth hv hvi
          subst this
          simp [hvi]
        · rfl
      have hfresh := hk.fresh hthm
      obtain ⟨hnd, htree⟩ := hk
      unfold Cfg.IdsOk TreeOk
      rw [hmap]
      have hfst : ((k.thr.map fun v => if v.id = i then (v.id, v.kids + 1) else (v.id, v.kids)).map
          Prod.fst) = k.thr.map Thr.id := by
        simp only [List.map_map]; apply List.map_congr_left; intro v _
        simp only [Function.comp_apply]
        split <;> rfl
      have hnd' : (k.thr.map Thr.id).Nodup := by simpa [List.map_map, Function.comp_def] using hnd
      have hnotin : th.next ∉ k.thr.map Thr.id := by
        intro hm
        obtain ⟨v, hv, hvid⟩ := List.mem_map.mp hm
        have := Cfg.get_isSome_of_mem hv
        rw [hvid] at this
        simp [Cfg.has, hfresh] at this
      refine ⟨?_, ?_⟩
      · rw [List.map_append, hfst]
        exact List.nodup_append.mpr ⟨hnd', by simp, by
          intro a ha b hb; simp at hb; subst hb; exact fun h => hnotin (h ▸ ha)⟩
      · -- every pair: the ids of the old threads and the new child
        have old :
            ∀ a ∈ (k.thr.map fun v => if v.id = i then (v.id, v.kids + 1) else (v.id, v.kids)),
              ∃ v ∈ k.thr, a.1 = v.id ∧ v.kids ≤ a.2 ∧ (v.id = i → a.2 = v.kids + 1) := by
          intro a ha
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
          refine ⟨v, hv, ?_⟩
          by_cases hvi : v.id = i
          · simp [hvi]
          · simp [hvi]
        have hthid : th.next = i.child th.kids := by rw [Thr.next, hid]
        have hk' : k.IdsOk := ⟨hnd, htree⟩
        intro a ha b hb j hj hsuf
        rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨v, hv, hva, hvle, -⟩ := old a ha
          obtain ⟨w, hw, hwb, -, -⟩ := old b hb
          rw [hva] at hsuf; rw [hwb] at hsuf
          exact htree _ (List.mem_map.mpr ⟨v, hv, rfl⟩) _ (List.mem_map.mpr ⟨w, hw, rfl⟩) j
            (Nat.le_trans hvle hj) hsuf
        · obtain ⟨v, hv, hva, hvle, hvi⟩ := old a ha
          simp only [List.mem_singleton] at hb; subst hb
          rw [hva, hthid] at hsuf
          rcases suffix_child_child hsuf with heq | hsuf'
          · obtain ⟨hvid, hjk⟩ := Tid.child_inj.mp heq
            have hv' : v = th := hk'.eq_of_mem hth hv hvid
            subst hv'
            have := hvi hvid
            omega
          · exact htree _ (List.mem_map.mpr ⟨v, hv, rfl⟩) _ (List.mem_map.mpr ⟨th, hthm, rfl⟩) j
              (Nat.le_trans hvle hj) (by rw [hid]; exact hsuf')
        · simp only [List.mem_singleton] at ha; subst ha
          obtain ⟨w, hw, hwb, -, -⟩ := old b hb
          simp only at hsuf
          rw [hwb] at hsuf
          have : th.next <:+ w.id := (List.suffix_cons _ _).trans hsuf
          exact htree _ (List.mem_map.mpr ⟨th, hthm, rfl⟩) _ (List.mem_map.mpr ⟨w, hw, rfl⟩) th.kids
            (Nat.le_refl _) this
        · simp only [List.mem_singleton] at ha hb; subst ha hb
          exact Tid.not_child_suffix_self _ _ hsuf
    | cont _ =>
      exact Cfg.IdsOk.of_map_eq
        (by simpa [Cfg.after, Cfg.save, Next.child, Next.kids] using hupd) hk
    | done _ =>
      exact Cfg.IdsOk.of_map_eq
        (by simpa [Cfg.after, Cfg.save, Next.child, Next.kids] using hupd) hk
    | block _ =>
      exact Cfg.IdsOk.of_map_eq
        (by simpa [Cfg.after, Cfg.save, Next.child, Next.kids] using hupd) hk
  | @join th u t f r hth _ hu _ _ =>
    have h1 :=
      k.map_idk_upd hu hk (th := { u with joined := true }) (by simpa using Cfg.get_id hu) rfl
    have hk1 : (k.upd t { u with joined := true }).IdsOk := Cfg.IdsOk.of_map_eq h1 hk
    have hth1 : (k.upd t { u with joined := true }).get i =
        some (if i = t then { u with joined := true } else th) := by
      rw [Cfg.get_upd _ (by simpa using Cfg.get_id hu)]
      split
      · subst_vars; simp [hu]
      · exact hth
    have h2 := (k.upd t { u with joined := true }).map_idk_upd hth1 hk1
      (th := { th with status := .run (f r) }) (by simpa using Cfg.get_id hth)
      (by split <;> simp_all)
    exact Cfg.IdsOk.of_map_eq h2 hk1
  | @wake th q c hth _ _ =>
    exact Cfg.IdsOk.of_map_eq (k.map_idk_upd hth hk (by simpa using Cfg.get_id hth) rfl) hk
  | @detach th u t c hth _ hu _ _ =>
    exact Cfg.IdsOk.of_map_eq (k.map_idk_detachT c hth hu hk) hk
  | bar hth _ hb =>
    obtain ⟨pe, st, -, -, -, h⟩ := Cfg.barMove_ok hb
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact Cfg.IdsOk.of_map_eq
        (by rw [h]; exact k.map_idk_upd hth hk (by simpa using Cfg.get_id hth) rfl) hk
    · -- a barrier's creation counts one more creation; the ids stay
      exact Cfg.IdsOk.of_kids_succ hth hk (by rw [h])

theorem Reach.idsOk {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k₀ l k) (hk : k₀.IdsOk) : k.IdsOk := by
  induction h with
  | refl => exact hk
  | tail _ hs ih => exact hs.cases.idsOk ih

end Ids

end FVM.Concurrency
