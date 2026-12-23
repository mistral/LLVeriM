import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Steady
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Progress
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Hand

/-!
# The pool logic at barriers and rendezvous together

The pool logic (`PoolLogic.Logic`) at one ghost component holding both the barriers' ghost state
(the phase rule, `PoolLogic.PhaseRule`) and the rendezvous's (the meeting rule,
`PoolLogic.RdvRule`), for a program whose threads synchronise at both, as threads that meet at
a barrier of their group and at collective operations (`syncGhost`, `SyncPSpec`; docs: pool
logic, "Barriers and rendezvous together").

A thread's view (`SyncV`) is its join permissions, its barrier slots, its rendezvous slots and its
count of creations (which names the threads it spawns, as at the meeting rule's component, and the
barriers it creates). Its assertion at a barrier request is the phase rule's, at a rendezvous
request the meeting rule's, each read at the view's other parts (`syncRequestAssn`), but at a
barrier's creation it is asked at the id the pool gives, `i.child kids`, alone (`barNewAssn`); the specification owes both leaves
(`syncObligation`). The component agrees with a configuration when each logic's agreement holds
(`HoldOk`, `BarsOk`, `MeetsOk`, the counts) and **the level rule holds across kinds** (`CrossOk`):
a thread waits at a barrier's phase or at a meeting only if every slot of the other kind it holds
that is not over has a higher level at its next phase or meetings than the phase or meeting it
waits at (`BarCross`, `RdvCross` in the request assertions). Levels belong to phases and meetings,
so a thread alternates between the kinds with levels rising along its order. It holds
what the barriers and the rendezvous hold (`syncHeld`). Each request's answer is the phase rule's
or the meeting rule's move, the other kind's ghost state unchanged but for the barrier entries a
meeting carries (`RdvCarry`, `MeetCarryOk`; `syncGhost_bar_step`).

## Entries carried by a meeting

A meeting may carry barrier entries between its members, for what meetings carry `rc` (`RdvCarry`,
`SyncRule.Carry`; nothing by default): an arrival hands in entries its thread sees that a meeting
may carry (`BarView.MCarried`), only at a meeting every member of which attends it; they stay held,
hidden from every view (`BarGhost.mview`), by the hander until the meeting completes, then by the
member whose share holds them (`RdvCarry.share`, `BarGhost.reassign`), whose leave shows them to it
(`BarGhost.mreveal`) with what `meetOut` says of them. The agreement keeps it (`MeetCarryOk`). A
meeting carries no memory: an arrival that synchronises with nothing hands in pure facts only.

## What the logic excludes

Adequacy at `SyncPSpec` keeps the invariant along every interleaving, so a program the logic
proves reaches no barrier or rendezvous fault (`SyncPSpec.no_bar_fault`), a pool stuck at a strict
barrier or a strict rendezvous included: a chain of threads each waiting at a phase or a meeting
for the next decreases in level, across kinds by the level rule across kinds and within a kind by
each rule's own argument, so it ends at a thread that can move (`sync_no_stuck`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-- The views after a join or a detach: the joiner's permissions without `t`, the rest kept. -/
theorem syncGhost_view_join {g : SyncG X Blk Loc Cell Info} {i t : Tid} {xt : X}
    (hj : g.1.perms i t = some xt) :
    SyncG.view (g.1.join t, g.2.1, g.2.2.1, g.2.2.2) i =
        ((g.1.perms i).erase t, g.2.1.mview i, g.2.2.1.view i, g.2.2.2 i) ∧
      ∀ j, j ≠ i → SyncG.view (g.1.join t, g.2.1, g.2.2.1, g.2.2.2) j = g.view j := by
  refine ⟨by simp only [SyncG.view]; rw [Ghost.join_perms_self], fun j hji => ?_⟩
  simp only [SyncG.view]
  rw [Ghost.join_perms_other (Ghost.perms_eq_some hj).1 hji]

section Hand

variable {cy : BarCarry Blk Loc Cell Info} {rc : RdvCarry Blk Loc Cell Info}
  {sd : Option (X → Prop)} {hd : Option (X → Option (Perms X))}

/-- Provisional: the start agrees, with hand-overs: no permission held, no thread finished. -/
theorem syncGhostH_start_ok (sd : Option (X → Prop)) (hd : Option (X → Option (Perms X))) (x₀ : X)
    (m : μ) (s₀ : σ) (c₀ : C) :
    SyncOkH cy rc sd hd ((Ghost.start fun _ => x₀, BarGhost.empty, RdvGhost.empty, fun _ => 0) :
        SyncG X Blk Loc Cell Info) (Cfg.init (R := R) (E := E) m s₀ c₀) := by
  cases hd with
  | none => exact syncGhostS_start_ok sd x₀ m s₀ c₀
  | some es =>
    refine ⟨syncGhostS_start_ok sd x₀ m s₀ c₀, Ghost.start_acyclic _, fun t th r ht hts _ => ?_⟩
    simp only [Cfg.init, Cfg.get, List.find?_cons, List.find?_nil] at ht
    split at ht <;> cases ht
    cases hts

/-- **A step without a spawn** keeps the agreement with hand-overs. Provisional. -/
theorem syncGhostH_ok_step (p : Prog σ μ ε E C R M) (po : POrc) {g : SyncG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C} {l : List E} {nx : Next σ μ C R}
    {s' : σ} (hok : SyncOkH cy rc sd hd g k) (hjd : JoinedDone k) (hids : k.IdsOk)
    (hth : k.get i = some th) (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) (hch : nx.child (E := E) th.next = [])
    (hend : SyncEndOkH sd hd (g.1.ix i) (g.view i) nx) :
    SyncOkH cy rc sd hd g (k.after p i th l s' nx) := by
  cases hd with
  | none => exact syncGhostS_ok_step p po hok hjd hids hth hst hr hf hch hend
  | some es =>
    exact ⟨syncGhostS_ok_step p po hok.1 hjd hids hth hst hr hf hch hend.1, hok.2.1,
      EstOk.step p hok.2.2 hth hch fun r hnx => by subst hnx; exact hend.2⟩

/-- **A spawn** keeps the agreement with hand-overs. Provisional. -/
theorem syncGhostH_ok_spawn (p : Prog σ μ ε E C R M) (po : POrc) {g : SyncG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C} {l : List E} {c₀ : C} {s₀ : σ}
    {f : Tid → C} {s' : σ} {x : X}
    {q : Perms X × BarView Blk Loc Cell Info × RdvView Blk Loc Cell Info} {kd : DropKind}
    (hok : SyncOkH cy rc sd hd g k) (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok (.spawn c₀ s₀ f kd), s'))
    (hq : q.1.Sub (g.1.perms i) ∧ q.2.1.Sub (g.2.1.mview i) ∧ q.2.2.Sub (g.2.2.1.view i)) :
    SyncOkH cy rc sd hd (g.spawn i th.next x q) (k.after p i th l s' (.spawn c₀ s₀ f kd)) := by
  cases hd with
  | none => exact syncGhostS_ok_spawn p po hok hjd hids hth hst hr hq
  | some es =>
    have hho := hok.1.okJ.1
    have hfresh : k.get th.next = none := hids.fresh (Cfg.get_mem hth)
    have hni : th.next ≠ i := by rw [← Cfg.get_id hth]; exact Tid.child_ne_self _ _
    exact ⟨syncGhostS_ok_spawn p po hok.1 hjd hids hth hst hr hq,
      hok.2.1.spawn (hho.hold_none hfresh) (hho.not_holder hfresh) hni.symm hq.1,
      EstOk.spawn p hok.2.2 hho hth hfresh hq.1⟩

/-- **A join** keeps the agreement with hand-overs: at `some es`, the joined thread's permissions it
hands over go to the joiner (`HoldOk.joinH`), the holders stay acyclic, and the other finished
threads keep theirs. Provisional. -/
theorem syncGhostH_ok_join {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i t : Tid}
    {th u : Thr σ μ E C R} {f : R → C} {v : R} {xt : X} (hok : SyncOkH cy rc sd hd g k)
    (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.join t f)) (hu : k.get t = some u) (hus : u.status = .done v)
    (huj : u.joined = false) (hj : g.1.perms i t = some xt) :
    SyncOkH cy rc sd hd (syncJoin hd g i t) (k.wake i t th u (f v)) := by
  cases hd with
  | none => exact syncGhostS_ok_join hok hjd hids hth hst hu hus huj hj
  | some es =>
    obtain ⟨hq, hac, hest⟩ := hok
    have hhold := (Ghost.perms_eq_some hj).1
    have hit : i ≠ t := fun e => (hq.okJ.1 t i hhold).2.1 e.symm
    have hH := HoldOk.joinH (estOf es (g.1.ix t)) hq.okJ.1 hac hhold hth hst hu hus
    refine ⟨?_, hac.joinH _ hhold, EstOk.joinH _ hest hhold hth hu hit⟩
    have hold := syncGhostS_ok_join hq hjd hids hth hst hu hus huj hj
    cases sd with
    | none => exact ⟨hH, hold.2⟩
    | some qp =>
      obtain ⟨hJ, hQo⟩ := hold
      refine ⟨⟨hH, (hJ.mono (jn' := steadyJn qp (g.1.joinH i t (estOf es (g.1.ix t))))
        fun t' th' w f' ht hts hjn => ?_).2⟩, hQo⟩
      rw [Cfg.get_wake k _ hth hu hit] at ht
      have hti : t' ≠ i := by
        rintro rfl; rw [ite_eq_left rfl] at ht; cases ht; cases hts
      rw [ite_eq_right hti] at ht
      have htt : t' ≠ t := by
        rintro rfl; rw [ite_eq_left rfl] at ht; cases ht; rw [hus] at hts; cases hts
      obtain ⟨hh, hqq⟩ := hjn
      have hwt : w ≠ t := fun e => by simp [Ghost.join, e] at hh
      have hh' : g.1.hold w = some t' := by simpa [Ghost.join, hwt] using hh
      exact ⟨by simp [Ghost.joinH, hwt, hh', htt], hqq⟩

/-- **The views after a join**, with hand-overs: the joiner's is `syncJoined`, at `some es` its
permissions without `t`'s with what `t` hands over, which `t`, finished, holds. Provisional. -/
theorem syncGhostH_view_join {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i t : Tid}
    {xt : X} {u : Thr σ μ E C R} {r : R} (hok : SyncOkH cy rc sd hd g k) (hu : k.get t = some u)
    (hus : u.status = .done r) (huj : u.joined = false) (hj : g.1.perms i t = some xt) :
    SyncG.view (syncJoin hd g i t) i = syncJoined hd (SyncG.view g i) t ∧
      ∀ j, j ≠ i → j ≠ t → SyncG.view (syncJoin hd g i t) j = SyncG.view g j := by
  cases hd with
  | none => exact ⟨(syncGhost_view_join hj).1, fun j hji _ => (syncGhost_view_join hj).2 j hji⟩
  | some es =>
    obtain ⟨-, hac, hest⟩ := hok
    have hhold := (Ghost.perms_eq_some hj).1
    have hx := (Ghost.perms_eq_some hj).2
    have hE := hest t u r hu hus huj
    refine ⟨?_, fun j hji hjt => ?_⟩
    · simp only [SyncG.view, syncJoin, syncJoined, hj, Option.elim_some, hx]
      rw [Ghost.joinH_perms_self hac hhold hE]
    · simp only [SyncG.view, syncJoin]
      rw [Ghost.joinH_perms_other hhold hji hjt]

/-- **A wake-up on a condition** keeps the agreement with hand-overs. Provisional. -/
theorem syncGhostH_ok_wake {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {q : μ → Bool} {c : C} (hok : SyncOkH cy rc sd hd g k)
    (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.cond q c)) : SyncOkH cy rc sd hd g (k.unblock i th c) := by
  cases hd with
  | none => exact syncGhostS_ok_wake hok hjd hids hth hst
  | some es =>
    refine ⟨syncGhostS_ok_wake hok.1 hjd hids hth hst, hok.2.1,
      hok.2.2.of_threads fun t th' r ht hts _ => ?_⟩
    rw [Cfg.get_unblock k c hth] at ht
    split at ht
    · cases ht; cases hts
    · exact .inl ⟨ht, rfl, fun _ hu => ⟨hu, rfl⟩⟩

/-- **A detach** keeps the agreement with hand-overs: it hands nothing over. Provisional. -/
theorem syncGhostH_ok_detach {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i t : Tid}
    {th u : Thr σ μ E C R} {c : C} {xt : X} (hok : SyncOkH cy rc sd hd g k) (hjd : JoinedDone k)
    (hids : k.IdsOk) (hth : k.get i = some th) (hst : th.status = .blocked (.detach t c))
    (hu : k.get t = some u) (huj : u.joined = false) (hud : u.detached = false)
    (hj : g.1.perms i t = some xt) :
    SyncOkH cy rc sd hd (g.1.join t, g.2.1, g.2.2.1, g.2.2.2) (k.detachT i t th u c) := by
  cases hd with
  | none => exact syncGhostS_ok_detach hok hjd hids hth hst hu huj hud hj
  | some es =>
    have hhold := (Ghost.perms_eq_some hj).1
    have hti : t ≠ i := (hok.1.okJ.1 t i hhold).2.1
    refine ⟨syncGhostS_ok_detach hok.1 hjd hids hth hst hu huj hud hj, hok.2.1.join t,
      EstOk.join hok.2.2 hhold fun t' th' r' ht hts htj => ?_⟩
    rw [Cfg.get_detachT k c hth hu] at ht
    split at ht
    · cases ht; cases hts
    · rename_i hti'
      split at ht
      · rename_i htt
        cases ht
        exact ⟨hti', u, htt ▸ hu, rfl, huj⟩
      · exact ⟨hti', th', ht, rfl, htj⟩

/-- **The requests' moves** keep the agreement with hand-overs: they keep the join permissions'
ghost state, and finish no thread. Provisional. -/
theorem syncGhostH_bar_step
    {Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Post : Tid → X → R → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    (hob : syncObligation cy rc Inv Wt) {g : SyncG X Blk Loc Cell Info} {k k' : Cfg σ μ E C R}
    {i : Tid} {th : Thr σ μ E C R} {r : BarReq C} {l : List (Ev E M)}
    (hok : SyncOkH cy rc sd hd g k) (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) (M := M) i th r = some (.ret l (.ok (), k')))
    {th' : Thr σ μ E C R} (hth' : k'.get i = some th') {x : X} {os : Orc} {s : σ} {h : List E}
    {a : Res Blk Loc Cell Info}
    (ha : (syncRequestAssn cy.carryIn rc.meetIn Inv Wt i x (g.view i) r os s h ∗ syncHeld g k) a) :
    ∃ g' : SyncG X Blk Loc Cell Info, SyncOkH cy rc sd hd g' k' ∧ g'.1.ix = g.1.ix ∧
      (∀ j, j ≠ i → g'.view j = g.view j) ∧
      (stOf (fun (v : SyncV X Blk Loc Cell Info) t xt => v.1 t = some xt)
          (fun (v : SyncV X Blk Loc Cell Info) t => (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2))
          (syncRequestAssn cy.carryIn rc.meetIn) Inv Post Wt i x (g'.view i) th'.status os s h ∗
        syncHeld g' k') a := by
  obtain ⟨g', h1, h2, h2', h3, h4⟩ := syncGhostS_bar_step hob hok.s hjd hids hth hst hb hth' ha
  refine ⟨g', ?_, h2, h3, h4⟩
  cases hd with
  | none => exact h1
  | some es =>
    refine ⟨h1, fun u hu => hok.2.1 u (by unfold Ghost.Reach at hu ⊢; rwa [h2'] at hu), ?_⟩
    refine hok.2.2.of_threads fun t th₁ r₁ ht hts _ => .inl ⟨?_, by rw [h2],
      fun w hw => ⟨by rw [h2']; exact hw, by rw [h2]⟩⟩
    rcases Cfg.barMove_ok_status hth hb ht with h₀ | ⟨c, hc⟩ | ⟨-, r', hr'⟩
    · exact h₀
    · rw [hc] at hts; cases hts
    · rw [hr'] at hts; cases hts

end Hand

/-- **The barriers' and rendezvous's ghost component** of the pool's logic, over specification
indices `X`, for what barrier phases carry `cy` (`BarCarry`) and what meetings carry `rc`
(`RdvCarry`; nothing by default for either), the indices of steady threads `sd` (none by default;
`PoolLogic.SyncRule.Steady`) and the hand-overs `hd` (none by default; `PoolLogic.SyncRule.Hand`: at
`some es` a finished thread's join permissions that `es` names at its index go to its joiner): the
join permissions, both ghost states and the counts of creations; a thread's view is its
permissions, its slots of both kinds and its count; a spawn passes the child permissions and slots
of both kinds, and the id a thread spawns is the one its count names. Provisional: the parameters
`sd` and `hd` (CONTRIBUTING, "Stability tiers"); the component at the default `sd` and `hd` is
stable. A step ends as `SyncEndOkS` says: with `some q`, a thread may block on a join of a thread of
an index `q` names while it holds slots, and such a thread is steady (`Status.Steady`). -/
@[reducible] def syncGhost (X : Type) (cy : BarCarry Blk Loc Cell Info := BarCarry.none)
    (rc : RdvCarry Blk Loc Cell Info := RdvCarry.none) (sd : Option (X → Prop) := none)
    (hd : Option (X → Option (Perms X)) := none) :
    PGhost X σ μ E C R Blk Loc Cell Info where
  St := SyncG X Blk Loc Cell Info
  V := SyncV X Blk Loc Cell Info
  Gift := Perms X × BarView Blk Loc Cell Info × RdvView Blk Loc Cell Info
  ix g := g.1.ix
  view g t := g.view t
  start x₀ := (Ghost.start fun _ => x₀, BarGhost.empty, RdvGhost.empty, fun _ => 0)
  empty := (Perms.empty, BarView.empty, RdvView.empty, 0)
  Ok g k := SyncOkH cy rc sd hd g k
  Hold g k := syncHeld g k
  Fresh i v n := v.1 n = none ∧ n = i.child v.2.2.2
  GiftOk v q := q.1.Sub v.1 ∧ q.2.1.Sub v.2.1 ∧ q.2.2.Sub v.2.2.1
  parent v n x q := ((v.1.without q.1).add n x, v.2.1.without q.2.1, v.2.2.1.without q.2.2,
    v.2.2.2 + 1)
  child q := (q.1, q.2.1, q.2.2, 0)
  spawn g i n x q := g.spawn i n x q
  Joins v t xt := v.1 t = some xt
  joined v t := syncJoined hd v t
  join g i t := syncJoin hd g i t
  detached v t := (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2)
  detach g _ t := (g.1.join t, g.2.1, g.2.2.1, g.2.2.2)
  EndOk x v nx := SyncEndOkH sd hd x v nx
  ReqA := syncRequestAssn cy.carryIn rc.meetIn
  Ob := syncObligation cy rc
  start_ok x₀ m s₀ c₀ := syncGhostH_start_ok sd hd x₀ m s₀ c₀
  start_ix _ _ := rfl
  start_view _ := by simp [SyncG.view]
  start_hold _ _ _ _ := by
    simp [syncHeld, barsHeld, rdvsHeld, RdvGhost.empty, Cfg.init, sepAll, emp_sep]
  hold_bars g _ _ h := syncHeld_bars g h
  fresh _ _ _ _ _ hok hth _ hn := syncGhost_fresh hok.s.okJ hth hn
  ok_step p po _ _ _ _ _ _ _ _ hok hjd hids hth hst hr hf hch hend :=
    syncGhostH_ok_step p po hok hjd hids hth hst hr hf hch hend
  ok_spawn p po _ _ _ _ _ _ _ _ _ _ _ _ _ hok hjd hids hth hst hr hq :=
    syncGhostH_ok_spawn p po hok hjd hids hth hst hr hq
  view_spawn _ _ _ _ _ _ _ hok hth hst hn hq :=
    syncGhost_view_spawn hok.s.okJ (Cfg.has_of_get hth) hn hq ⟨_, _, hth, hst⟩
  ix_spawn _ _ _ _ _ _ := rfl
  hold_spawn g i n x q k := syncHeld_spawn g i n x q k
  join_ix _ _ _ _ _ _ hj := (Ghost.perms_eq_some hj).2
  join_live _ _ _ _ _ hok _ hj :=
    let ⟨_, hti, u, hu, huj⟩ := hok.s.okJ.1 _ _ (Ghost.perms_eq_some hj).1
    ⟨hti, u, hu, huj⟩
  join_one _ _ _ _ _ _ _ _ hi hj :=
    Option.some.inj ((Ghost.perms_eq_some hi).1.symm.trans (Ghost.perms_eq_some hj).1)
  ok_join _ _ _ _ _ _ _ _ _ hok hjd hids hth hst hu hus huj hj :=
    syncGhostH_ok_join hok hjd hids hth hst hu hus huj hj
  view_join _ _ _ _ _ _ _ hok hu hus huj hj := syncGhostH_view_join hok hu hus huj hj
  ix_join _ _ _ := by cases hd <;> rfl
  hold_join _ _ _ _ := by cases hd <;> rfl
  ok_wake _ _ _ _ _ _ hok hjd hids hth hst _ := syncGhostH_ok_wake hok hjd hids hth hst
  ok_detach _ _ _ _ _ _ _ _ hok hjd hids hth hst hu huj hud hj :=
    syncGhostH_ok_detach hok hjd hids hth hst hu huj hud hj
  view_detach _ _ _ _ _ _ hj := syncGhost_view_join hj
  ix_detach _ _ _ := rfl
  hold_detach _ _ _ _ := rfl
  bar_step _ _ _ hob _ _ _ _ _ _ _ hok hjd hids hth hst hb _ hth' _ _ _ _ ha :=
    syncGhostH_bar_step hob hok hjd hids hth hst hb hth' ha
  bar_fault _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok hjd hids hth hst ha hb :=
    syncGhostS_bar_fault hok.s hjd hids hth hst ha hb

/-! ## The pool's logic at both -/

/-- **A pool specification with barriers and rendezvous**, over specification indices `X`: the
pool's specification at the combined component (`syncGhost`), for what barrier phases carry `cy`
(`BarCarry.none` by default), what meetings carry `rc` (`RdvCarry.none` by default) and the indices
of steady threads `sd` and the hand-overs `hd` (none by default for both). Provisional: the
parameters `sd` and `hd` (CONTRIBUTING, "Stability tiers"). A thread's view is its join permissions,
its slots of both kinds and its count of creations; its step ends as `SyncEndOkS` says (`ends`;
`SyncEndOk` at the default `sd`); both leaves are what it owes the component's moves (`ob`,
`syncObligation`). Adequacy, safety and the absence of join, barrier and rendezvous faults are the
pool logic's theorems at this component. -/
abbrev SyncPSpec (p : Prog σ μ ε E C R M) (X : Type)
    (cy : BarCarry Blk Loc Cell Info := BarCarry.none)
    (rc : RdvCarry Blk Loc Cell Info := RdvCarry.none) (sd : Option (X → Prop) := none)
    (hd : Option (X → Option (Perms X)) := none) :=
  PSpec p X (syncGhost (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) X cy rc sd hd)

variable {p : Prog σ μ ε E C R M}

/-- **No barrier or rendezvous fault** in a program the combined logic proves, at any carries,
steady threads and hand-overs: from a configuration satisfying the invariant, no interleaving under
the oracle reaches one, a pool stuck at a strict barrier or a strict rendezvous included. -/
theorem SyncPSpec.no_bar_fault {cy : BarCarry Blk Loc Cell Info} {rc : RdvCarry Blk Loc Cell Info}
    {sd : Option (X → Prop)} {hd : Option (X → Option (Perms X))}
    (sp : SyncPSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X cy rc sd hd)
    {po : POrc} {g₀ : SyncG X Blk Loc Cell Info} {k₀ k k' : Cfg σ μ E C R}
    {l l' : List (Ev E M)} (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ l k) {i b : Tid}
    {why : BarFail} (he : MoveFault p po k i l' (.bar b why) k') : False :=
  FVM.Concurrency.no_bar_fault sp h₀ hr he

end FVM.Concurrency
