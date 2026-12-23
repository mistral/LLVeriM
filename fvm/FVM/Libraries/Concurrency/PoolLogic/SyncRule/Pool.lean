import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Defs
import FVM.Libraries.Concurrency.PoolLogic.RdvRule

/-!
# Barriers and rendezvous in one program: the pool's moves other than the requests

Every move of the pool other than a barrier or rendezvous request keeps the combined component's
agreement (`SyncOkAll`): a step that does not spawn (ending as `SyncEndOk` allows), a spawn
(passing permissions and slots of both kinds), a join, a wake-up and a detach; and the views and
resources after a spawn or a join. Each part is the phase rule's or the meeting rule's lemma, with
the level rule across kinds (`CrossOk`) kept since these moves make no thread wait at a phase or a
meeting, and what meetings carry (`MeetCarryOk`) kept since the moving thread waits at no meeting.
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-- The combined view of thread `t`: its barrier view without the entries in transit through a
meeting (`BarGhost.mview`). -/
abbrev SyncG.view (g : SyncG X Blk Loc Cell Info) (t : Tid) : SyncV X Blk Loc Cell Info :=
  (g.1.perms t, g.2.1.mview t, g.2.2.1.view t, g.2.2.2 t)

/-- The combined ghost state after thread `i` spawned `n` of index `x`, passing `q`. -/
def SyncG.spawn (g : SyncG X Blk Loc Cell Info) (i n : Tid) (x : X)
    (q : Perms X × BarView Blk Loc Cell Info × RdvView Blk Loc Cell Info) :
    SyncG X Blk Loc Cell Info :=
  (g.1.spawn i n x q.1, g.2.1.give n q.2.1, g.2.2.1.give n q.2.2, kidsSpawn g.2.2.2 i n)

variable {p : Prog σ μ ε E C R M} {cy : BarCarry Blk Loc Cell Info} {rc : RdvCarry Blk Loc Cell Info}
  {jn : Tid → Tid → Prop}

/-- **A thread that waits for no meeting has no waiting rendezvous slot**, at rendezvous agreeing
with their ghost state. Provisional. -/
theorem MeetsOk.noWait {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (hm : MeetsOk rg k jn) {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th)
    (hw : th.status.rdvWait = none) : ∀ r j v, rg.slot r i ≠ some (.wait j v) :=
  fun r j v hs => by
    obtain ⟨n, -, h1⟩ := hm.slot_waits r i j v hs
    unfold Cfg.rdvWait at h1; rw [hth] at h1; simp [hw] at h1

/-- **A thread that does not exist has no waiting rendezvous slot.** Provisional. -/
theorem MeetsOk.noWait_none {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    (hm : MeetsOk rg k jn) {n : Tid} (hn : k.get n = none) : ∀ r j v, rg.slot r n ≠ some (.wait j v) :=
  fun r j v hs => by
    obtain ⟨m, -, h1⟩ := hm.slot_waits r n j v hs
    unfold Cfg.rdvWait at h1; rw [hn] at h1; cases h1

/-- Provisional: a barriers' ghost state with the same entries in transit and the same view of
thread `t` gives it the same view without them. -/
theorem BarGhost.mview_congr {bg bg' : BarGhost Blk Loc Cell Info} {t : Tid}
    (hT : bg'.mtransit = bg.mtransit) (hV : bg'.view t = bg.view t) : bg'.mview t = bg.mview t := by
  funext b s
  show (if (bg'.mtransit b s).isSome then none else bg'.view t b s) =
    (if (bg.mtransit b s).isSome then none else bg.view t b s)
  rw [hT, hV]

/-- The start agrees: no permission, no barrier, no rendezvous, every count `0`. -/
theorem syncGhost_start_ok (x₀ : X) (m : μ) (s₀ : σ) (c₀ : C) :
    SyncOkAll cy ((Ghost.start fun _ => x₀, BarGhost.empty, RdvGhost.empty, fun _ => 0) :
        SyncG X Blk Loc Cell Info) (Cfg.init (R := R) (E := E) m s₀ c₀) rc := by
  have hb := barGhost_start_ok (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) (R := R)
    (E := E) x₀ m s₀ c₀
  have hr := rdvGhost_start_ok (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) (R := R)
    (E := E) x₀ m s₀ c₀
  exact ⟨hb.1, hb.2, hr.2.1, hr.2.2, ⟨fun _ _ _ _ _ _ _ _ _ hs => by simp [BarGhost.empty] at hs,
    fun _ _ _ _ _ _ _ _ _ hs => by simp [RdvGhost.empty] at hs,
    fun _ _ _ _ _ _ _ _ _ hs => by simp [RdvGhost.empty] at hs⟩, CarryOk.init m s₀ c₀,
    MeetCarryOk.empty⟩

/-- The spawned id is fresh and named by the count. -/
theorem syncGhost_fresh {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hok : SyncOkJ cy g k rc jn) (hth : k.get i = some th)
    (hn : k.get th.next = none) : g.1.perms i th.next = none ∧ th.next = i.child (g.2.2.2 i) :=
  rdvGhost_fresh (g := (g.1, g.2.2.1, g.2.2.2)) ⟨hok.1, hok.2.2.1, hok.2.2.2.1⟩ hth hn

/-- A step's end as `SyncEndOk` says ends as each kind's core says (`BarEndCore`, `RdvEndCore`). -/
theorem SyncEndOk.cores {v : SyncV X Blk Loc Cell Info} {nx : Next σ μ C R} (h : SyncEndOk v nx) :
    BarEndCore v.2.1 nx ∧ RdvEndCore v.2.2.1 nx := by
  cases nx with
  | done => exact h
  | block w =>
    cases w with
    | join => exact h
    | bar q =>
      cases q with
      | phase => exact (h : False).elim
      | rdv q =>
        cases q with
        | gathered => exact (h : False).elim
        | _ => exact ⟨trivial, trivial⟩
      | _ => exact ⟨trivial, trivial⟩
    | _ => exact ⟨trivial, trivial⟩
  | _ => exact ⟨trivial, trivial⟩

/-- **A step that does not spawn** keeps the agreement, when it ends as `SyncEndOk` allows. -/
theorem syncGhost_ok_step (p : Prog σ μ ε E C R M) (po : POrc) {g : SyncG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C} {l : List E}
    {nx : Next σ μ C R} {s' : σ} (hok : SyncOkJ cy g k rc jn) (hjd : JoinedDone k) (hids : k.IdsOk)
    (hth : k.get i = some th) (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) (hch : nx.child (E := E) th.next = [])
    (hend : SyncEndOk (g.view i) nx) : SyncOkJ cy g (k.after p i th l s' nx) rc jn := by
  obtain ⟨hho, hbo, hmo, hkd, hco, hca, hmc⟩ := hok
  obtain ⟨heb, her⟩ := hend.cores
  have hmv : g.2.1.mview i = g.2.1.view i :=
    hmc.mview_eq (hmo.noWait hth (by rw [hst]; rfl))
  have heb' : BarEndCore (g.2.1.view i) nx := by rw [← hmv]; exact heb
  have hb := barGhost_ok_step p po (g := (g.1, g.2.1)) ⟨hho, hbo⟩ hth hst hr hf hch heb'
  have hrd := rdvGhost_ok_step p po (g := (g.1, g.2.2.1, g.2.2.2)) ⟨hho, hmo, hkd⟩ hjd hids hth
    hst hr hf hch her
  exact ⟨hb.1, hb.2, hrd.2.1, hrd.2.2, hco, hca.of_bars rfl, hmc⟩

/-- **A spawn** keeps the agreement, at the ghost state after it. -/
theorem syncGhost_ok_spawn (p : Prog σ μ ε E C R M) (po : POrc) {g : SyncG X Blk Loc Cell Info}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {c : C} {l : List E} {c₀ : C} {s₀ : σ}
    {f : Tid → C} {s' : σ} {x : X}
    {q : Perms X × BarView Blk Loc Cell Info × RdvView Blk Loc Cell Info} {kd : DropKind}
    (hok : SyncOkJ cy g k rc jn) (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .run c)
    (hr : (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok (.spawn c₀ s₀ f kd), s'))
    (hq : q.1.Sub (g.1.perms i) ∧ q.2.1.Sub (g.2.1.mview i) ∧ q.2.2.Sub (g.2.2.1.view i)) :
    SyncOkJ cy (g.spawn i th.next x q) (k.after p i th l s' (.spawn c₀ s₀ f kd)) rc jn := by
  obtain ⟨hho, hbo, hmo, hkd, hco, hca, hmc⟩ := hok
  obtain ⟨hQ, hWm, hW'⟩ := hq
  have hW : q.2.1.Sub (g.2.1.view i) := fun b s y h => BarGhost.mview_sub _ _ b s y (hWm b s y h)
  have hb := barGhost_ok_spawn p po (g := (g.1, g.2.1)) (x := x) (q := (q.1, q.2.1)) ⟨hho, hbo⟩
    hids hth hst hr ⟨hQ, hW⟩
  have hrd := rdvGhost_ok_spawn p po (g := (g.1, g.2.2.1, g.2.2.2)) (x := x) (q := (q.1, q.2.2))
    ⟨hho, hmo, hkd⟩ hjd hids hth hst hr ⟨hQ, hW'⟩
  have hfresh : k.get th.next = none := hids.fresh (Cfg.get_mem hth)
  have hmc' : MeetCarryOk rc (g.2.1.give th.next q.2.1) (g.2.2.1.give th.next q.2.2) :=
    hmc.give hW (hmo.noWait hth (by rw [hst]; rfl)) (hmo.noWait_none hfresh)
  refine ⟨hb.1, hb.2, hrd.2.1, hrd.2.2, ?_, hca.give _ _ fun _ => Cfg.bar?_of_bars rfl _, hmc'⟩
  show CrossOk (g.2.1.give th.next q.2.1) (g.2.2.1.give th.next q.2.2)
  have hiw : k.barWait i = none := by rw [Cfg.barWait_of_get hth, hst]; rfl
  -- a waiting barrier slot after the spawn waited before it: the parent, running, waits at none
  have hbw : ∀ b s t m, (g.2.1.give th.next q.2.1).slot b s = some (.wait t m) →
      g.2.1.slot b s = some (.wait t m) := by
    intro b s t m hs
    cases hy : q.2.1 b s with
    | none => rwa [BarGhost.give_slot_of_none hy] at hs
    | some y =>
      obtain ⟨_, sg, -, hs0, hw, -, hs'⟩ := BarGhost.give_slot_of_some (n := th.next) hW hy
      rw [hs'] at hs
      cases sg with
      | idle => simp [BarSlot.give] at hs
      | pend => simp [BarSlot.give] at hs
      | wait t₀ m₀ =>
        have e : t₀ = i := hw
        subst e
        have := hbo.slot_waits b s _ _ hs0
        rw [hiw] at this; cases this
  -- an idle barrier slot after the spawn not held by the child was so before it
  have hbi : ∀ b s t m, t ≠ th.next → (g.2.1.give th.next q.2.1).slot b s = some (.idle t m) →
      g.2.1.slot b s = some (.idle t m) := by
    intro b s t m htn hs
    cases hy : q.2.1 b s with
    | none => rwa [BarGhost.give_slot_of_none hy] at hs
    | some y =>
      obtain ⟨_, _, _, _, _, _, hs'⟩ := BarGhost.give_slot_of_some (n := th.next) hW hy
      rw [hs'] at hs
      have e := congrArg (Option.map BarSlot.who) hs
      simp only [Option.map, BarSlot.give_who, Option.some.injEq] at e
      exact (htn e.symm).elim
  -- a pending barrier slot after the spawn not held by the child was so before it
  have hbp : ∀ b s t m, t ≠ th.next → (g.2.1.give th.next q.2.1).slot b s = some (.pend t m) →
      g.2.1.slot b s = some (.pend t m) := by
    intro b s t m htn hs
    cases hy : q.2.1 b s with
    | none => rwa [BarGhost.give_slot_of_none hy] at hs
    | some y =>
      obtain ⟨_, _, _, _, _, _, hs'⟩ := BarGhost.give_slot_of_some (n := th.next) hW hy
      rw [hs'] at hs
      have e := congrArg (Option.map BarSlot.who) hs
      simp only [Option.map, BarSlot.give_who, Option.some.injEq] at e
      exact (htn e.symm).elim
  -- a waiting rendezvous slot stays with its member
  have hrw : ∀ r t j v, (g.2.2.1.give th.next q.2.2).slot r t = some (.wait j v) →
      g.2.2.1.slot r t = some (.wait j v) := by
    intro r t j v hs
    simp only [RdvGhost.give] at hs
    split at hs
    · cases e : g.2.2.1.slot r t with
      | none => rw [e] at hs; cases hs
      | some sg =>
        rw [e] at hs
        cases sg with
        | idle => simp [RSlot.give] at hs
        | wait j₀ v₀ => simpa [RSlot.give] using hs
    · exact hs
  -- an idle rendezvous slot after the spawn not held by the child was so before it
  have hri : ∀ r t' t p, t ≠ th.next →
      (g.2.2.1.give th.next q.2.2).slot r t' = some (.idle t p) →
      g.2.2.1.slot r t' = some (.idle t p) := by
    intro r t' t p htn hs
    simp only [RdvGhost.give] at hs
    split at hs
    · cases e : g.2.2.1.slot r t' with
      | none => rw [e] at hs; cases hs
      | some sg =>
        rw [e] at hs
        cases sg with
        | idle => simp only [Option.map, RSlot.give, Option.some.injEq, RSlot.idle.injEq] at hs
                  exact (htn hs.1.symm).elim
        | wait => simp [RSlot.give] at hs
    · exact hs
  refine ⟨fun b s t m π r t' p π' hs hp hr hp' => ?_,
    fun r t j v π b s m π' hs hp hb hp' hm => ?_, fun r t j v π b s m π' hs hp hb hp' hm => ?_⟩
  · have hs0 := hbw b s t m hs
    have hwt := hbo.slot_waits b s t m hs0
    have htn : t ≠ th.next := fun e => by
      rw [e, Cfg.barWait_none hfresh] at hwt; cases hwt
    exact hco.bar b s t m π r t' p π' hs0 hp (hri r t' t p htn hr) hp'
  · have hs0 := hrw r t j v hs
    obtain ⟨_, -, hwt⟩ := hmo.slot_waits r t j v hs0
    have htn : t ≠ th.next := fun e => by
      rw [e] at hwt; simp [Cfg.rdvWait, hfresh] at hwt
    exact hco.rdv r t j v π b s m π' hs0 hp (hbi b s t m htn hb) hp' hm
  · have hs0 := hrw r t j v hs
    obtain ⟨_, -, hwt⟩ := hmo.slot_waits r t j v hs0
    have htn : t ≠ th.next := fun e => by
      rw [e] at hwt; simp [Cfg.rdvWait, hfresh] at hwt
    exact hco.rdv_pend r t j v π b s m π' hs0 hp (hbp b s t m htn hb) hp' hm

/-- **The views after a spawn** by a running thread. -/
theorem syncGhost_view_spawn {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i n : Tid}
    {x : X} {q : Perms X × BarView Blk Loc Cell Info × RdvView Blk Loc Cell Info}
    (hok : SyncOkJ cy g k rc jn) (hi : k.has i = true) (hn : k.get n = none)
    (hq : q.1.Sub (g.1.perms i) ∧ q.2.1.Sub (g.2.1.mview i) ∧ q.2.2.Sub (g.2.2.1.view i))
    (hrun : ∃ (th : Thr σ μ E C R) (c : C), k.get i = some th ∧ th.status = .run c) :
    (g.spawn i n x q).view i = (((g.1.perms i).without q.1).add n x, (g.2.1.mview i).without q.2.1,
        (g.2.2.1.view i).without q.2.2, g.2.2.2 i + 1) ∧
      (g.spawn i n x q).view n = (q.1, q.2.1, q.2.2, 0) ∧
      ∀ j, j ≠ i → j ≠ n → (g.spawn i n x q).view j = g.view j := by
  obtain ⟨hho, hbo, hmo, hkd, -, -, hmc⟩ := hok
  obtain ⟨th, c, hth, hst⟩ := hrun
  have hW : q.2.1.Sub (g.2.1.view i) := fun b s y h => BarGhost.mview_sub _ _ b s y (hq.2.1 b s y h)
  have hiw := hmo.noWait hth (by rw [hst]; rfl)
  have hnw := hmo.noWait_none hn
  have hmc' : MeetCarryOk rc (g.2.1.give n q.2.1) (g.2.2.1.give n q.2.2) := hmc.give hW hiw hnw
  have hrw : ∀ t, (∀ r j v, g.2.2.1.slot r t ≠ some (.wait j v)) →
      ∀ r j v, (g.2.2.1.give n q.2.2).slot r t ≠ some (.wait j v) := by
    intro t ht r j v hs
    simp only [RdvGhost.give] at hs
    split at hs
    · cases e : g.2.2.1.slot r t with
      | none => rw [e] at hs; cases hs
      | some sg =>
        rw [e] at hs
        cases sg with
        | idle => simp [RSlot.give] at hs
        | wait j₀ v₀ => simp only [Option.map_some, RSlot.give] at hs; rw [hs] at e; exact ht r j v e
    · exact ht r j v hs
  obtain ⟨hb1, hb2, hb3⟩ := barGhost_view_spawn (g := (g.1, g.2.1)) (x := x) (q := (q.1, q.2.1))
    ⟨hho, hbo⟩ hi hn ⟨hq.1, hW⟩
  have hm1 : (g.2.1.give n q.2.1).mview i = (g.2.1.mview i).without q.2.1 := by
    rw [hmc'.mview_eq (hrw i hiw), hmc.mview_eq hiw]; exact (Prod.mk.inj hb1).2
  have hm2 : (g.2.1.give n q.2.1).mview n = q.2.1 := by
    rw [hmc'.mview_eq (hrw n hnw)]; exact (Prod.mk.inj hb2).2
  have hm3 : ∀ j, j ≠ i → j ≠ n → (g.2.1.give n q.2.1).mview j = g.2.1.mview j := fun j hji hjn =>
    BarGhost.mview_congr rfl (Prod.mk.inj (hb3 j hji hjn)).2
  obtain ⟨hr1, hr2, hr3⟩ := rdvGhost_view_spawn (g := (g.1, g.2.2.1, g.2.2.2)) (x := x)
    (q := (q.1, q.2.2)) ⟨hho, hmo, hkd⟩ hi hn ⟨hq.1, hq.2.2⟩ ⟨th, c, hth, hst⟩
  refine ⟨Prod.ext (Prod.mk.inj hb1).1 (Prod.ext hm1 (Prod.mk.inj hr1).2),
    Prod.ext (Prod.mk.inj hb2).1 (Prod.ext hm2 (Prod.mk.inj hr2).2),
    fun j hji hjn => ?_⟩
  have eb := Prod.mk.inj (hb3 j hji hjn)
  exact Prod.ext eb.1 (Prod.ext (hm3 j hji hjn) (Prod.mk.inj (hr3 j hji hjn)).2)

/-- A spawn keeps what the combined component holds. -/
theorem syncHeld_spawn (g : SyncG X Blk Loc Cell Info) (i n : Tid) (x : X)
    (q : Perms X × BarView Blk Loc Cell Info × RdvView Blk Loc Cell Info) (k : Cfg σ μ E C R) :
    syncHeld (g.spawn i n x q) k = syncHeld g k := by
  show barsHeld (g.2.1.give n q.2.1) k ∗ rdvsHeld (g.2.2.1.give n q.2.2) = _
  rw [barsHeld_give (k := k) (k' := k) n q.2.1 rfl, rdvsHeld_give]; rfl

/-- What the combined component holds reads the configuration's barriers only. -/
theorem syncHeld_bars (g : SyncG X Blk Loc Cell Info) {k k' : Cfg σ μ E C R}
    (h : k'.bars = k.bars) : syncHeld g k' = syncHeld g k := by
  unfold syncHeld
  rw [barsHeld_congr h fun _ _ => barHeld_congr rfl (Cfg.bar?_of_bars h _) fun _ _ => rfl]

/-- **A join** keeps the agreement. -/
theorem syncGhost_ok_join {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i t : Tid}
    {th u : Thr σ μ E C R} {f : R → C} {v : R} {xt : X} (hok : SyncOkJ cy g k rc jn)
    (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.join t f)) (hu : k.get t = some u) (hus : u.status = .done v)
    (huj : u.joined = false) (hj : g.1.perms i t = some xt) :
    SyncOkJ cy (g.1.join t, g.2.1, g.2.2.1, g.2.2.2) (k.wake i t th u (f v)) rc jn := by
  obtain ⟨hho, hbo, hmo, hkd, hco, hca, hmc⟩ := hok
  have hb := barGhost_ok_join (g := (g.1, g.2.1)) ⟨hho, hbo⟩ hth hst hu hus hj
  have hrd := rdvGhost_ok_join (g := (g.1, g.2.2.1, g.2.2.2)) ⟨hho, hmo, hkd⟩ hjd hids hth hst hu
    hus huj hj
  exact ⟨hb.1, hb.2, hrd.2.1, hrd.2.2, hco, hca.of_bars rfl, hmc⟩

/-- **A wake-up on a condition** keeps the agreement. -/
theorem syncGhost_ok_wake {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {q : μ → Bool} {c : C} (hok : SyncOkJ cy g k rc jn) (hjd : JoinedDone k)
    (hids : k.IdsOk) (hth : k.get i = some th) (hst : th.status = .blocked (.cond q c)) :
    SyncOkJ cy g (k.unblock i th c) rc jn := by
  obtain ⟨hho, hbo, hmo, hkd, hco, hca, hmc⟩ := hok
  have hb := barGhost_ok_wake (g := (g.1, g.2.1)) ⟨hho, hbo⟩ hth hst
  have hrd := rdvGhost_ok_wake (g := (g.1, g.2.2.1, g.2.2.2)) ⟨hho, hmo, hkd⟩ hjd hids hth hst
  exact ⟨hb.1, hb.2, hrd.2.1, hrd.2.2, hco, hca.of_bars rfl, hmc⟩

/-- **A detach** keeps the agreement. -/
theorem syncGhost_ok_detach {g : SyncG X Blk Loc Cell Info} {k : Cfg σ μ E C R} {i t : Tid}
    {th u : Thr σ μ E C R} {c : C} {xt : X} (hok : SyncOkJ cy g k rc jn) (hjd : JoinedDone k)
    (hids : k.IdsOk) (hth : k.get i = some th) (hst : th.status = .blocked (.detach t c))
    (hu : k.get t = some u) (huj : u.joined = false) (hud : u.detached = false)
    (hj : g.1.perms i t = some xt) :
    SyncOkJ cy (g.1.join t, g.2.1, g.2.2.1, g.2.2.2) (k.detachT i t th u c) rc jn := by
  obtain ⟨hho, hbo, hmo, hkd, hco, hca, hmc⟩ := hok
  have hb := barGhost_ok_detach (g := (g.1, g.2.1)) ⟨hho, hbo⟩ hth hst hu hj
  have hrd := rdvGhost_ok_detach (g := (g.1, g.2.2.1, g.2.2.2)) ⟨hho, hmo, hkd⟩ hjd hids hth hst
    hu huj hud hj
  exact ⟨hb.1, hb.2, hrd.2.1, hrd.2.2, hco, hca.of_bars (by simp), hmc⟩

end FVM.Concurrency
