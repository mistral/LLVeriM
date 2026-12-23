import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Moves

/-!
# Steady threads: a holder blocked on a join

The combined rule (`PoolLogic.SyncRule`) lets a thread finish, or block on a join, only with every
slot of both kinds over (`SyncEndOk`): the deadlock arguments of the barriers and the meetings
(`sync_no_stuck`) need each holder of a slot that is not over to be able to move or to wait at a
lower level, and a join has no level. This file lifts that for joins of **steady threads**: a
specification names their indices (`q : X → Prop`); such a thread is never blocked on a join, at a
phase or at a meeting, nor at an arrival that waits or a meet (`Status.Steady`, `SteadyOk`); it may
hold slots, arrive without waiting, test, create, drop, spawn, and wait on a condition or at a
detach, which the pool counts as able to move (the named deviation of the pool's deadlock freedom),
so a join of a steady thread may wait for good there, a stop the logic does not exclude. Another
thread may block on a join of such a thread while it holds slots of either kind, when it holds its
permission (`steadyJn`, `SyncEndJoin`). Provisional: the whole module, and the parameter `sd` of
`syncGhost` and `SyncPSpec` that reaches it (CONTRIBUTING, "Stability tiers"). No language uses it
yet: the front end (`SyncSpec.toSyncPSpec`, hence the launch rule) and the race results fix
`sd = none`, so only a hand-built `SyncPSpec` reaches it (the test
`Tests.Concurrency.PoolLogic.SyncSteadyRun` builds one).

**What it leaves open**, coarser than exact: a thread of a steady index may not block on any join,
even one holding no slot, nor join another steady thread; a holder may block only on a join of a
steady thread whose permission it holds, not on a join given a level (a joined thread whose own
waits are all of lower levels).

**Why no deadlock follows.** In a pool where no thread can move, a holder blocked on a join of a
thread `u` of such an index: the join cannot move, so `u` exists and has not finished
(`Cfg.joinWakes`); `u`'s status is steady, so `u` can move (`Status.Steady.live`): the pool is not
stuck (`SteadyOk.joinsLive`). The level inductions take this case without levels.

Contents: the pool's side (`Status.Steady.live`, `Cfg.barMove_steady`), `SteadyOk` kept by every
move, `steadyJn` kept by the moves that change the join permissions, the agreement at `some q` kept by
every move (`syncGhostS_*`), which the combined component's laws read (`syncGhost`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-! ## The pool's side -/

/-- **A steady status can move unless finished**: running, at a condition, at a detach, or at a
barrier or rendezvous request that is not a wait for a phase or a meeting. -/
theorem Status.Steady.live {k : Cfg σ μ E C R} {st : Status μ C R} (h : st.Steady)
    (hd : ∀ r, st ≠ .done r) : k.live st = true := by
  cases st with
  | run c => rfl
  | done r => exact (hd r rfl).elim
  | blocked w =>
    cases w with
    | join t f => exact h.elim
    | cond p c => rfl
    | detach t c => rfl
    | bar q =>
      cases q with
      | phase b n c => exact h.elim
      | rdv q =>
        cases q with
        | gathered => exact h.elim
        | _ => rfl
      | _ => rfl

/-- The status a step leads to, when it ends as `SteadyEnd` says, is steady. -/
theorem SteadyEnd.status {nx : Next σ μ C R} (h : SteadyEnd nx) (n : Tid) :
    (nx.status n).Steady := by
  cases nx with
  | block w => exact h
  | _ => trivial

/-- **An answered request from a steady status leads to a steady one**: no request a steady status
allows leaves its thread waiting (an arrival that does not wait, a creation, a drop, a test, a free,
a quit all resume it). -/
theorem Cfg.barMove_steady {k k' : Cfg σ μ E C R} {i : Tid} {th th' : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} (hth : k.get i = some th)
    (h : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k')))
    (hq : (Status.blocked (.bar r) : Status μ C R).Steady) (hth' : k'.get i = some th') :
    th'.status.Steady := by
  have hid := Cfg.get_id hth
  have upd : ∀ (k₂ : Cfg σ μ E C R) (th₂ : Thr σ μ E C R), th₂.id = i → k₂.get = k.get →
      (k₂.upd i th₂).get i = some th' → th' = th₂ := by
    intro k₂ th₂ hid₂ _ hx
    rw [Cfg.get_upd _ hid₂] at hx
    split at hx
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hx; rfl
    · exact absurd rfl ‹¬i = i›
  cases r with
  | new n s f =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    rw [upd k _ (by simpa using hid) rfl hth']; trivial
  | arrive b key c opt =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      cases ha : o.arrive i (opt.arr key) with
      | error why => simp [ha] at h
      | ok o' =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        rw [upd (k.setBar o') _ (by simpa using hid) rfl hth']
        have hw : opt.wait = false := hq
        show (ArrOpt.after _ _ _ _ : Status μ C R).Steady
        rw [ArrOpt.after_go hw]; trivial
  | phase b n c => exact hq.elim
  | drop b kd c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      cases ha : o.drop i with
      | error why => simp [ha] at h
      | ok o' =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        rw [upd (k.setBar o') _ (by simpa using hid) rfl hth']; trivial
  | test b sel f =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp at h
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      rw [upd k _ (by simpa using hid) rfl hth']; trivial
  | free b c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp at h
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      rw [upd k _ (by simpa using hid) rfl hth']; trivial
  | rdv q =>
    cases q with
    | new s f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      rw [upd k _ (by simpa using hid) rfl hth']; trivial
    | meet => exact hq.elim
    | gathered => exact hq.elim
    | quit r kd c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      split at h
      · cases h
      · split at h
        · cases h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          unfold Cfg.unblock at hth'
          rw [upd _ _ (by simpa using hid) rfl hth']; trivial

/-! ## Steady threads stay so -/

section Keep

variable {q : X → Prop} {g : Ghost X} {k : Cfg σ μ E C R}

/-- **Joins of steady threads can move once their thread can** (`Cfg.JoinsLive`). -/
theorem SteadyOk.joinsLive (h : SteadyOk q g k) : k.JoinsLive (steadyJn q g) := by
  intro t u ⟨_, hq⟩ hw
  unfold Cfg.joinWakes at hw
  cases hu : k.get u with
  | none => rw [hu] at hw; cases hw
  | some th =>
    rw [hu] at hw
    refine ⟨th, rfl, (h u th hu hq).live fun r hr => ?_⟩
    simp [hr] at hw

/-- A step that spawns nothing keeps `SteadyOk`, when the thread's new status is steady if its index
is one `q` names. -/
theorem SteadyOk.after (p : Prog σ μ ε E C R M) (h : SteadyOk q g k) {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) (l : List E) (s' : σ) {nx : Next σ μ C R}
    (hch : nx.child (E := E) th.next = []) (hi : q (g.ix i) → (nx.status th.next).Steady) :
    SteadyOk q g (k.after p i th l s' nx) := by
  intro t th' ht hq
  rw [Cfg.get_after p k hth, hch] at ht
  split at ht
  · rename_i hti
    subst hti
    cases ht
    exact hi hq
  · simp only [List.find?_nil, Option.or_none] at ht
    exact h t th' ht hq

/-- A spawn keeps `SteadyOk`, at the join permissions after it: the parent and the child run. -/
theorem SteadyOk.spawn (p : Prog σ μ ε E C R M) (h : SteadyOk q g k) {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) (hfresh : k.get th.next = none) (l : List E)
    (s' : σ) {c₀ : C} {s₀ : σ} {f : Tid → C} {kd : DropKind} {x : X} {Q : Perms X} :
    SteadyOk q (g.spawn i th.next x Q) (k.after p i th l s' (.spawn c₀ s₀ f kd)) := by
  intro t th' ht hq
  rw [Cfg.get_after p k hth] at ht
  split at ht
  · cases ht; trivial
  · cases hk : k.get t with
    | some th₀ =>
      rw [hk] at ht
      have ht' : some th₀ = some th' := ht
      cases ht'
      have htn : t ≠ th.next := fun e => by rw [e, hfresh] at hk; cases hk
      have hix : (g.spawn i th.next x Q).ix t = g.ix t := by simp [Ghost.spawn, htn]
      rw [hix] at hq
      exact h t _ hk hq
    | none =>
      rw [hk] at ht
      simp only [Next.child, Option.none_or, List.find?_cons, List.find?_nil] at ht
      split at ht
      · cases ht; trivial
      · cases ht

/-- A wake-up from a join keeps `SteadyOk`: the joiner runs, the joined thread is finished. -/
theorem SteadyOk.wake (h : SteadyOk q g k) {i t : Tid} {th u : Thr σ μ E C R} {c : C}
    (hth : k.get i = some th) (hu : k.get t = some u) (hit : i ≠ t) {v : R}
    (hus : u.status = .done v) (g' : Ghost X) (hix : g'.ix = g.ix) :
    SteadyOk q g' (k.wake i t th u c) := by
  intro j th' ht hq
  rw [hix] at hq
  rw [Cfg.get_wake k c hth hu hit] at ht
  split at ht
  · cases ht; trivial
  · split at ht
    · cases ht; show Status.Steady u.status; rw [hus]; trivial
    · exact h j th' ht hq

/-- A wake-up on a condition keeps `SteadyOk`: the thread runs. -/
theorem SteadyOk.unblock (h : SteadyOk q g k) {i : Tid} {th : Thr σ μ E C R} {c : C}
    (hth : k.get i = some th) : SteadyOk q g (k.unblock i th c) := by
  intro j th' ht hq
  rw [Cfg.get_unblock k c hth] at ht
  split at ht
  · cases ht; trivial
  · exact h j th' ht hq

/-- A detach keeps `SteadyOk`: the detacher runs, the detached thread keeps its status. -/
theorem SteadyOk.detach (h : SteadyOk q g k) {i t : Tid} {th u : Thr σ μ E C R} {c : C}
    (hth : k.get i = some th) (hu : k.get t = some u) (g' : Ghost X) (hix : g'.ix = g.ix) :
    SteadyOk q g' (k.detachT i t th u c) := by
  intro j th' ht hq
  rw [hix] at hq
  rw [Cfg.get_detachT k c hth hu] at ht
  split at ht
  · cases ht; trivial
  · split at ht
    · rename_i hji hjt
      cases ht; subst hjt; exact h _ u hu hq
    · exact h j th' ht hq

/-- An answered request keeps `SteadyOk`: the other threads' entries do not change, or they run,
and the thread whose request is answered leaves a steady status for a steady one. -/
theorem SteadyOk.barMove (h : SteadyOk q g k) {i : Tid} {th : Thr σ μ E C R} {r : BarReq C}
    {l : List (Ev E M)} {k' : Cfg σ μ E C R} (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k'))) (g' : Ghost X)
    (hix : g'.ix = g.ix) : SteadyOk q g' k' := by
  intro j th' ht hq
  rw [hix] at hq
  rcases Cfg.barMove_ok_status hth hb ht with h₀ | ⟨c, hc⟩ | ⟨hji, -, -⟩
  · exact h j th' h₀ hq
  · rw [hc]; trivial
  · subst hji
    have hq₀ := h j th hth hq
    rw [hst] at hq₀
    exact Cfg.barMove_steady hth hb hq₀ ht

end Keep

/-! ## The joins `steadyJn` admits, across the moves that change the permissions -/

/-- **The agreement at one relation gives it at a weaker one** on the threads blocked on a join. -/
theorem SyncOkJ.mono {cy : BarCarry Blk Loc Cell Info} {rc : RdvCarry Blk Loc Cell Info}
    {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {jn jn' : Tid → Tid → Prop}
    (h : SyncOkJ cy g k rc jn)
    (hj : ∀ t th u f, k.get t = some th → th.status = .blocked (.join u f) → jn t u → jn' t u) :
    SyncOkJ cy g k rc jn' :=
  ⟨h.1, h.2.1.mono hj, h.2.2.1.mono hj, h.2.2.2⟩

/-- After a spawn by `i` of `n`, fresh, passing permissions `Q` of `i`'s: a join another thread may
block on keeps its permission and its index. -/
theorem steadyJn_spawn {q : X → Prop} {g : Ghost X} {k : Cfg σ μ E C R} (hho : HoldOk g k)
    {i n : Tid} {x : X} {Q : Perms X} (hn : k.get n = none) (hQ : Q.Sub (g.perms i)) {t u : Tid}
    (hti : t ≠ i) (h : steadyJn q g t u) : steadyJn q (g.spawn i n x Q) t u := by
  obtain ⟨hh, hq⟩ := h
  obtain ⟨-, -, w, hw, -⟩ := hho u t hh
  have hun : u ≠ n := fun e => by rw [e, hn] at hw; cases hw
  have hQu : Q u = none := by
    cases hQ' : Q u with
    | none => rfl
    | some y =>
      obtain ⟨hh', -⟩ := Ghost.perms_eq_some (hQ u y hQ')
      rw [hh] at hh'; exact absurd (Option.some.inj hh') hti
  refine ⟨?_, ?_⟩
  · simp [Ghost.spawn, hun, hQu, hh]
  · simpa [Ghost.spawn, hun] using hq

/-- After `i` joined or detached `t₀`, holding its permission: a join another thread may block on
keeps its permission and its index. -/
theorem steadyJn_join {q : X → Prop} {g : Ghost X} {i t₀ : Tid} {xt : X}
    (hj : g.perms i t₀ = some xt) {t u : Tid} (hti : t ≠ i) (h : steadyJn q g t u) :
    steadyJn q (g.join t₀) t u := by
  obtain ⟨hh, hq⟩ := h
  have hu : u ≠ t₀ := fun e => by
    subst e
    rw [(Ghost.perms_eq_some hj).1] at hh
    exact hti (Option.some.inj hh).symm
  exact ⟨by simp [Ghost.join, hu, hh], hq⟩

/-! ## The agreement with steady threads, kept by every move -/

section Laws

variable {cy : BarCarry Blk Loc Cell Info} {rc : RdvCarry Blk Loc Cell Info}

/-- **The joins a holder may block on, for the indices of steady threads `sd`**: none
for `none`, `steadyJn q` for `some q`. -/
def jnS : Option (X → Prop) → Ghost X → Tid → Tid → Prop
  | none, _ => fun _ _ => False
  | some q, g => steadyJn q g

/-- The agreement with steady threads is the agreement at the joins `jnS` admits. -/
theorem SyncOkS.okJ {sd : Option (X → Prop)} {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (h : SyncOkS cy rc sd g k) : SyncOkJ cy g k rc (jnS sd g.1) := by
  cases sd with
  | none => exact h
  | some q => exact h.1

/-- **A step that blocks on a join a holder may block on** keeps the agreement, whatever slots the
thread holds. -/
theorem syncGhost_ok_step_join (p : Prog σ μ ε E C R M) (po : POrc) {jn : Tid → Tid → Prop}
    {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C}
    {l : List E} {nx : Next σ μ C R} {s' : σ} (hok : SyncOkJ cy g k rc jn) (hjd : JoinedDone k)
    (hids : k.IdsOk) (hth : k.get i = some th) (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) (hch : nx.child (E := E) th.next = []) {t : Tid}
    {f : R → C} (hnx : nx = .block (.join t f)) (hjn : jn i t) :
    SyncOkJ cy g (k.after p i th l s' nx) rc jn := by
  obtain ⟨hho, hbo, hmo, hkd, hco, hca, hmc⟩ := hok
  have hb := barGhost_ok_step_join p po (g := (g.1, g.2.1)) ⟨hho, hbo⟩ hth hst hr hf hch hnx hjn
  have hrd := rdvGhost_ok_step_join p po (g := (g.1, g.2.2.1, g.2.2.2)) ⟨hho, hmo, hkd⟩ hjd hids
    hth hst hr hf hch hnx hjn
  exact ⟨hb.1, hb.2, hrd.2.1, hrd.2.2, hco, hca.of_bars rfl, hmc⟩

/-- The start agrees: no thread holds anything, and the only thread runs. -/
theorem syncGhostS_start_ok (sd : Option (X → Prop)) (x₀ : X) (m : μ) (s₀ : σ) (c₀ : C) :
    SyncOkS cy rc sd ((Ghost.start fun _ => x₀, BarGhost.empty, RdvGhost.empty, fun _ => 0) :
        SyncG X Blk Loc Cell Info) (Cfg.init (R := R) (E := E) m s₀ c₀) := by
  cases sd with
  | none => exact syncGhost_start_ok x₀ m s₀ c₀
  | some q =>
    refine ⟨(syncGhost_start_ok (cy := cy) (rc := rc) x₀ m s₀ c₀).mono
      fun _ _ _ _ _ _ h => h.elim, ?_⟩
    intro t th ht _
    have hm := Cfg.get_mem ht
    simp only [Cfg.init, List.mem_singleton] at hm
    subst hm; trivial

/-- **A step that does not spawn** keeps the agreement with steady threads, when it ends
as `SyncEndOkS` allows. -/
theorem syncGhostS_ok_step (p : Prog σ μ ε E C R M) (po : POrc) {sd : Option (X → Prop)}
    {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C}
    {l : List E} {nx : Next σ μ C R} {s' : σ} (hok : SyncOkS cy rc sd g k) (hjd : JoinedDone k)
    (hids : k.IdsOk) (hth : k.get i = some th) (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) (hch : nx.child (E := E) th.next = [])
    (hend : SyncEndOkS sd (g.1.ix i) (g.view i) nx) :
    SyncOkS cy rc sd g (k.after p i th l s' nx) := by
  cases sd with
  | none => exact syncGhost_ok_step p po hok hjd hids hth hst hr hf hch hend
  | some q =>
    obtain ⟨hok, hq⟩ := hok
    obtain ⟨hqe, hje⟩ := hend
    refine ⟨?_, hq.after p hth l s' hch fun hqi => (hqe hqi).status _⟩
    by_cases hj : ∃ t f, nx = .block (.join t f)
    · obtain ⟨t, f, rfl⟩ := hj
      rcases hje with hidle | ⟨xt, hxt, hqt⟩
      · exact syncGhost_ok_step p po hok hjd hids hth hst hr hf hch hidle
      · have hp := Ghost.perms_eq_some (g := g.1) hxt
        exact syncGhost_ok_step_join p po hok hjd hids hth hst hr hf hch rfl
          ⟨hp.1, by rw [← hp.2]; exact hqt⟩
    · have he : SyncEndOk (g.view i) nx := by
        cases nx with
        | block w =>
          cases w with
          | join t f => exact (hj ⟨t, f, rfl⟩).elim
          | _ => exact hje
        | _ => exact hje
      exact syncGhost_ok_step p po hok hjd hids hth hst hr hf hch he

/-- **A spawn** keeps the agreement with steady threads, at the ghost state after it. -/
theorem syncGhostS_ok_spawn (p : Prog σ μ ε E C R M) (po : POrc) {sd : Option (X → Prop)}
    {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C}
    {l : List E} {c₀ : C} {s₀ : σ} {f : Tid → C} {s' : σ} {x : X}
    {q : Perms X × BarView Blk Loc Cell Info × RdvView Blk Loc Cell Info} {kd : DropKind}
    (hok : SyncOkS cy rc sd g k) (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok (.spawn c₀ s₀ f kd), s'))
    (hq : q.1.Sub (g.1.perms i) ∧ q.2.1.Sub (g.2.1.mview i) ∧ q.2.2.Sub (g.2.2.1.view i)) :
    SyncOkS cy rc sd (g.spawn i th.next x q) (k.after p i th l s' (.spawn c₀ s₀ f kd)) := by
  cases sd with
  | none => exact syncGhost_ok_spawn p po hok hjd hids hth hst hr hq
  | some qp =>
    obtain ⟨hok, hqo⟩ := hok
    have hfresh : k.get th.next = none := hids.fresh (Cfg.get_mem hth)
    refine ⟨(syncGhost_ok_spawn p po hok hjd hids hth hst hr hq).mono
      fun t th' u f' ht hts hj => ?_, hqo.spawn p hth hfresh l s'⟩
    have hti : t ≠ i := by
      rintro rfl
      rw [Cfg.get_after p k hth, ite_eq_left rfl] at ht
      cases ht; simp [Next.status] at hts
    exact steadyJn_spawn hok.1 hfresh hq.1 hti hj

/-- **A join** keeps the agreement with steady threads. -/
theorem syncGhostS_ok_join {sd : Option (X → Prop)} {g : SyncG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i t : Tid} {th u : Thr σ μ E C R} {f : R → C} {v : R} {xt : X}
    (hok : SyncOkS cy rc sd g k) (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.join t f)) (hu : k.get t = some u) (hus : u.status = .done v)
    (huj : u.joined = false) (hj : g.1.perms i t = some xt) :
    SyncOkS cy rc sd (g.1.join t, g.2.1, g.2.2.1, g.2.2.2) (k.wake i t th u (f v)) := by
  cases sd with
  | none => exact syncGhost_ok_join hok hjd hids hth hst hu hus huj hj
  | some qp =>
    obtain ⟨hok, hqo⟩ := hok
    have hit : i ≠ t := fun e => (hok.1 t i (Ghost.perms_eq_some hj).1).2.1 e.symm
    refine ⟨(syncGhost_ok_join hok hjd hids hth hst hu hus huj hj).mono
      fun t' th' w f' ht hts hjn => ?_, hqo.wake hth hu hit hus _ rfl⟩
    have hti : t' ≠ i := by
      rintro rfl
      rw [Cfg.get_wake k _ hth hu hit, ite_eq_left rfl] at ht
      cases ht; simp at hts
    exact steadyJn_join hj hti hjn

/-- **A wake-up on a condition** keeps the agreement with steady threads. -/
theorem syncGhostS_ok_wake {sd : Option (X → Prop)} {g : SyncG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {q : μ → Bool} {c : C}
    (hok : SyncOkS cy rc sd g k) (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.cond q c)) : SyncOkS cy rc sd g (k.unblock i th c) := by
  cases sd with
  | none => exact syncGhost_ok_wake hok hjd hids hth hst
  | some qp => exact ⟨syncGhost_ok_wake hok.1 hjd hids hth hst, hok.2.unblock hth⟩

/-- **A detach** keeps the agreement with steady threads. -/
theorem syncGhostS_ok_detach {sd : Option (X → Prop)} {g : SyncG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i t : Tid} {th u : Thr σ μ E C R} {c : C} {xt : X}
    (hok : SyncOkS cy rc sd g k) (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.detach t c)) (hu : k.get t = some u) (huj : u.joined = false)
    (hud : u.detached = false) (hj : g.1.perms i t = some xt) :
    SyncOkS cy rc sd (g.1.join t, g.2.1, g.2.2.1, g.2.2.2) (k.detachT i t th u c) := by
  cases sd with
  | none => exact syncGhost_ok_detach hok hjd hids hth hst hu huj hud hj
  | some qp =>
    obtain ⟨hok, hqo⟩ := hok
    refine ⟨(syncGhost_ok_detach hok hjd hids hth hst hu huj hud hj).mono
      fun t' th' w f' ht hts hjn => ?_, hqo.detach hth hu _ rfl⟩
    have hti : t' ≠ i := by
      rintro rfl
      rw [Cfg.get_detachT k _ hth hu, ite_eq_left rfl] at ht
      cases ht; simp at hts
    exact steadyJn_join hj hti hjn

/-- **The requests' moves** keep the agreement with steady threads. -/
theorem syncGhostS_bar_step
    {Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    (hob : syncObligation cy rc Inv Wt) {sd : Option (X → Prop)} {g : SyncG X Blk Loc Cell Info}
    {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {r : BarReq C} {l : List (Ev E M)}
    (hok : SyncOkS cy rc sd g k) (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.ok (), k')))
    {th' : Thr σ μ E C R} (hth' : k'.get i = some th') {x : X} {os : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (ha : (syncRequestAssn cy.carryIn rc.meetIn Inv Wt i x (g.view i) r os s h ∗ syncHeld g k) a) :
    ∃ g' : SyncG X Blk Loc Cell Info, SyncOkS cy rc sd g' k' ∧ g'.1.ix = g.1.ix ∧
      g'.1.hold = g.1.hold ∧
      (∀ j, j ≠ i → g'.view j = g.view j) ∧
      (stOf (fun (v : SyncV X Blk Loc Cell Info) t xt => v.1 t = some xt)
          (fun (v : SyncV X Blk Loc Cell Info) t => (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2))
          (syncRequestAssn cy.carryIn rc.meetIn) Inv Post Wt i x (g'.view i) th'.status os s h ∗
        syncHeld g' k') a := by
  cases sd with
  | none => exact syncGhost_bar_step hob hok hjd hids hth hst hb hth' ha
  | some qp =>
    obtain ⟨hok, hqo⟩ := hok
    obtain ⟨g', h₁, h₂, h₂', h₃, h₄⟩ := syncGhost_bar_step (Post := Post) hob hok hjd hids hth hst hb
      hth' ha
    refine ⟨g', ⟨h₁.mono fun t th₁ u f ht hts hjn => ?_, hqo.barMove hth hst hb _ h₂⟩, h₂, h₂', h₃,
      h₄⟩
    have hti : t ≠ i := by
      rintro rfl
      rcases Cfg.barMove_ok_status hth hb ht with h₀ | ⟨c, hc⟩ | ⟨-, r', hr'⟩
      · rw [hth] at h₀; cases h₀; rw [hst] at hts; cases hts
      · rw [hc] at hts; cases hts
      · rw [hr'] at hts; cases hts
    obtain ⟨hh, hq⟩ := hjn
    have hv : g'.1.perms t = g.1.perms t := congrArg (fun v : SyncV X Blk Loc Cell Info => v.1)
      (h₃ t hti)
    have hp : g'.1.perms t u = some (g.1.ix u) := by
      rw [hv]; simp [Ghost.perms, hh]
    obtain ⟨hh', hx⟩ := Ghost.perms_eq_some hp
    exact ⟨hh', by rw [← hx]; exact hq⟩

/-- **No barrier or rendezvous fault** under the agreement with steady threads: a holder
blocked on a join of such a thread can move once that thread can (`SteadyOk.joinsLive`). -/
theorem syncGhostS_bar_fault
    {Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {sd : Option (X → Prop)} {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {r : BarReq C} {l : List (Ev E M)} {b : Tid} {why : BarFail} {os : Orc}
    {s : σ} {h : List E} (hok : SyncOkS cy rc sd g k) (hjd : JoinedDone k) (hids : k.IdsOk)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar r))
    (ha : ∃ a, syncRequestAssn cy.carryIn rc.meetIn Inv Wt i (g.1.ix i) (g.view i) r os s h a)
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.error (.bar b why), k'))) :
    False := by
  cases sd with
  | none => exact syncGhost_bar_fault hok hjd hids hth hst ha hb
  | some qp => exact syncGhost_bar_fault hok.1 hjd hids hth hst ha hb hok.2.joinsLive

end Laws

end FVM.Concurrency
