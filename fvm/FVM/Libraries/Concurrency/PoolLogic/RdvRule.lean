import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Moves

/-!
# The pool logic at rendezvous: the meeting rule

The pool logic (`PoolLogic.Logic`) at the rendezvous's ghost component (`rdvGhost`), for threads
that meet at rendezvous (`Rdv`, `Pool.Barrier.Rendezvous`): the counterpart of the phase rule
(`PoolLogic.PhaseRule`) for an object whose meetings are named by their member lists and gather
their members' payloads.

Each rendezvous has a **rendezvous protocol** (`RdvProtocol`, `RdvRule.Defs`), chosen by the proof
of the step that creates it and fixed from then on: its members by thread id, its meetings in one
global order, each with its key and member list as the program passes them, and for each meeting
`j` and member `t` the resource `pre j t v` handed in with the payload `v` the thread brings, and
the resource `post j t g` taken out of a meeting that gathered `g`. The payload is whatever the
arriving thread brings, so it may depend on the run (an oracle's choice, say). A protocol may say
that some members of a meeting do not attend it (`RdvProtocol.live`, all members by default):
each of them quits the rendezvous before the meeting, and the meeting completes without it once it
has, since the pool counts a member that quit as arrived. **The meeting rule**: a meeting's
attending members redistribute their resources through it, provided
`∗ₜ pre j t (vals t) ⊢ ∗ₜ post j t g` over them for every choice of payloads `vals`, `g` being
every attending member with its payload in member order (`RdvProtocol.rule`,
`RdvProtocol.gatherOf`); each resumes at its control applied to the meeting's gather (the
specification's obligation `rdvObligation`).

## The component

The ghost state (`RdvG`) is the join permissions, the rendezvous's (`RdvGhost`: each one's
protocol, its slots, the pool's number of each meeting once opened, its completions and what each
completed meeting gathered) and each
thread's count of creations. A thread's view (`RdvV`) is its permissions, its slots (`RdvView`)
and its count: a rendezvous names its members by thread id, and the count names the id of the
next thread or object the thread creates (`Thr.next`), so a specification can name the threads it
spawns (`rdvGhost`'s `Fresh`). A slot is a ghost right named by its member: the creator holds all,
a spawn passes some to the child, and only thread `t` arrives with slot `t`.

The component agrees with a configuration (`RdvOkAll`) when the permissions are held as `HoldOk`
says, the rendezvous agree with their ghost state (`MeetsOk`, each object with its protocol as
`MeetOk` says), and the counts are the threads'. `MeetsOk` admits threads waiting for a barrier's
phase, so that a component covering barriers too can hold it beside the barriers' agreement; this
component, which covers no barrier, excludes them: its invariant (`rdvGhost`'s `Ok`) is `RdvOkAll`
and `Cfg.NoPhaseWait`, which every move keeps (`rdvGhost_noPhase_step` and the like).

It holds what the rendezvous hold (`rdvsHeld`): a slot waiting at meeting `j`, having brought `v`,
hands in `pre j t v` until the meeting completes with gather `g`, then holds `post j t g` until its
member leaves. Its own moves answer
the rendezvous requests (`rdvGhost_bar_step`): a creation, an arrival at the slot's next meeting
(the meeting rule, when it completes the meeting), a leave of a completed meeting
(`rdvObligation`) and a quit, allowed once every meeting ahead that lists the member is one it
does not attend (`RdvProtocol.Quits`), which completes each meeting it was the last missing member
of (the meeting rule again).

## What the logic excludes

Adequacy (`adequacy` at `RdvPSpec`) keeps the invariant along every interleaving, so a program the
logic proves reaches no rendezvous fault (`no_bar_fault`, from `rdvGhost_bar_fault`): **absent** (a
member holds a slot of a rendezvous that exists), **gone** (a member arrives at a meeting it attends
and quits only with no such meeting ahead of its slot, so it never arrives once it has quit),
**notMember** (a meeting lists its members), **exit** (at a rendezvous keeping exit order, a member
quits only with no meeting ahead that lists it), **diverge** (at a strict rendezvous, of two
meetings sharing a member not known gone at either, the later one's attending members are members
of the earlier, `RdvProtocol.uniform`; a member is known gone at a meeting when each of its
attending members went through an earlier meeting that lists that member and that it does not
attend, `RdvProtocol.GoneAt`, so the order of the meetings alone tells it), and **stuck**
(`MeetsOk.no_stuck`: meetings have levels, never decreasing along each member's meetings, and a
waiting chain decreases the level, or the meeting at the same level, since meetings are in one
global order; a member that does not attend a meeting and has not quit holds its slot at or before
the meeting, so its holder is in the chain like a member that has not arrived; one level at a time,
`MeetsOk.no_stuck_level`, for a component that interleaves it with the barriers' levels). Levels
belong to meetings, not to rendezvous, so a thread may alternate between rendezvous: with two,
meeting `j` of the first at level `2 * j` and of the second at `2 * j + 1`.

Not covered: barriers (a barrier request has the assertion `False` at this component, and no thread
waits for a phase; a component with both is built on `MeetsOk`, `MeetsOk.no_stuck_level` and
`rdvGhost_bar_fault_of`: docs, pool logic), a quit before a meeting the protocol says the member
attends, a quit before a meeting that lists the member at a rendezvous keeping exit order, slots
passed other than by a spawn, and a meeting sequence that the proof of the creation cannot tell. The
protocol fixes every meeting, with its key, member list and attending members, at the creation, and
a thread neither finishes nor blocks on a join while a meeting of its slot is ahead, nor quits while
a meeting it attends is ahead (`RdvEndOk`, `rdvRequestAssn`), so a protocol cannot be cut short, and
an early end that depends on the run is not covered. A quit is known to come before a meeting only
through the order of the rendezvous's own meetings (`RdvProtocol.GoneAt`): member lists that share
only a member that has quit, its quit ordered before the arrivals by a join, a barrier's phase,
another object or the shared memory alone, or by the member's own later spawns, which pass on the
arriving members' slots, are refused at a strict rendezvous. A join could not carry it anyway: a
thread that joins holds no slot with a meeting ahead, and slots pass only from the creator down
through spawns, so no member arrives after a join that its own thread, or a thread that spawned it,
made. So, unless the values involved are known at the creation, the logic proves none of these: a
loop whose number of meetings depends on what a meeting gathered or on data the threads read (a loop
repeated until a vote over the group says stop, a retry loop whose members meet once per attempt), a
member list computed from a meeting's gather or from data read from memory, and keys that count the
iterations of such a loop. The phase rule has the same limit for a barrier's phases (docs: pool
logic, "What the library leaves open").

**Credits.** The meeting rule extends the phase rule (A. Hobor and C. Gherghina, "Barriers in
Concurrent Separation Logic", ESOP 2011) to meetings named by their members that pass values; the
level rule follows K. R. M. Leino, P. Müller and J. Smans, "Deadlock-Free Channels and Locks",
ESOP 2010 (docs: credits, "The pool logic").
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type} {jn : Tid → Tid → Prop}

/-! ## The component -/

/-- The pool at the start has one thread, the root, running. -/
private theorem init_get (m : μ) (s₀ : σ) (c₀ : C) :
    ∀ t th, (Cfg.init (R := R) (E := E) m s₀ c₀).get t = some th →
      th = { id := .root, st := s₀, status := .run c₀ } := by
  intro t th h
  unfold Cfg.get at h
  simp only [Cfg.init, List.find?_cons, List.find?_nil] at h
  split at h <;> simp_all

/-- The component at the start: no permission held, no rendezvous, every count `0`. -/
theorem rdvGhost_start_ok (x₀ : X) (m : μ) (s₀ : σ) (c₀ : C) :
    RdvOkAll ((Ghost.start fun _ => x₀, RdvGhost.empty, fun _ => 0) :
        RdvG X Blk Loc Cell Info) (Cfg.init (R := R) (E := E) m s₀ c₀) := by
  have hget := init_get (R := R) (E := E) m s₀ c₀
  refine ⟨fun t i ht => by simp [Ghost.start] at ht, ⟨fun r => by simp [RdvGhost.empty],
      List.nodup_nil, fun r π hr => by simp [RdvGhost.empty] at hr,
      fun r t sg hs => by simp [RdvGhost.empty] at hs, by simp [Cfg.init],
      fun o ho => by simp [Cfg.init] at ho, fun r t sg hs => by simp [RdvGhost.empty] at hs,
      fun t r n _ hw => ?_, fun r t j _ hs => by simp [RdvGhost.empty] at hs,
      fun r t j _ _ _ _ _ _ hs => by simp [RdvGhost.empty] at hs,
      fun r t h p _ _ hs => by simp [RdvGhost.empty] at hs⟩,
    fun t th h => by rw [hget t th h]⟩
  unfold Cfg.rdvWait at hw
  cases e : (Cfg.init (R := R) (E := E) m s₀ c₀).get t with
  | none => rw [e] at hw; cases hw
  | some th => rw [e, hget t th e] at hw; simp [Status.rdvWait] at hw

/-- At the start no thread waits for a barrier's phase: the root runs. -/
theorem rdvGhost_start_noPhase (m : μ) (s₀ : σ) (c₀ : C) :
    (Cfg.init (R := R) (E := E) m s₀ c₀).NoPhaseWait := fun t => by
  unfold Cfg.barWait
  cases e : (Cfg.init (R := R) (E := E) m s₀ c₀).get t with
  | none => rfl
  | some th => rw [init_get m s₀ c₀ t th e]; rfl

/-- The views after a join or a detach: the joiner's permissions without `t`, the rest kept. -/
theorem rdvGhost_view_join {g : RdvG X Blk Loc Cell Info} {i t : Tid} {xt : X}
    (hj : g.1.perms i t = some xt) :
    ((g.1.join t).perms i, g.2.1.view i, g.2.2 i) = ((g.1.perms i).erase t, g.2.1.view i, g.2.2 i) ∧
      ∀ j, j ≠ i → ((g.1.join t).perms j, g.2.1.view j, g.2.2 j) =
        (g.1.perms j, g.2.1.view j, g.2.2 j) := by
  refine ⟨by rw [Ghost.join_perms_self], fun j hji => ?_⟩
  rw [Ghost.join_perms_other (Ghost.perms_eq_some hj).1 hji]

/-- **The rendezvous's ghost component** of the pool's logic, over specification indices `X`: the
join permissions, the rendezvous's ghost state and the counts of creations; a thread's view is its
permissions, its slots and its count, a spawn passes the child some permissions and slots, and the
id a thread spawns is the one its count names. Its invariant is `RdvOkAll` and no thread waiting
for a barrier's phase (`Cfg.NoPhaseWait`): the component covers no barrier. -/
@[reducible] def rdvGhost (X : Type) : PGhost X σ μ E C R Blk Loc Cell Info where
  St := RdvG X Blk Loc Cell Info
  V := RdvV X Blk Loc Cell Info
  Gift := Perms X × RdvView Blk Loc Cell Info
  ix g := g.1.ix
  view g t := (g.1.perms t, g.2.1.view t, g.2.2 t)
  start x₀ := (Ghost.start fun _ => x₀, RdvGhost.empty, fun _ => 0)
  empty := (Perms.empty, RdvView.empty, 0)
  Ok g k := RdvOkAll g k ∧ k.NoPhaseWait
  Hold g _ := rdvsHeld g.2.1
  Fresh i v n := v.1 n = none ∧ n = i.child v.2.2
  GiftOk v q := q.1.Sub v.1 ∧ q.2.Sub v.2.1
  parent v n x q := ((v.1.without q.1).add n x, v.2.1.without q.2, v.2.2 + 1)
  child q := (q.1, q.2, 0)
  spawn g i n x q := (g.1.spawn i n x q.1, g.2.1.give n q.2, kidsSpawn g.2.2 i n)
  Joins v t xt := v.1 t = some xt
  joined v t := (v.1.erase t, v.2.1, v.2.2)
  join g _ t := (g.1.join t, g.2.1, g.2.2)
  detached v t := (v.1.erase t, v.2.1, v.2.2)
  detach g _ t := (g.1.join t, g.2.1, g.2.2)
  EndOk _ v nx := RdvEndOk v.2.1 nx
  ReqA := rdvRequestAssn
  Ob := rdvObligation
  start_ok x₀ m s₀ c₀ := ⟨rdvGhost_start_ok x₀ m s₀ c₀, rdvGhost_start_noPhase m s₀ c₀⟩
  start_ix _ _ := rfl
  start_view _ := by simp
  start_hold _ _ _ _ := rfl
  hold_bars _ _ _ _ := rfl
  fresh _ _ _ _ _ hok hth _ hn := rdvGhost_fresh hok.1 hth hn
  ok_step p po _ _ _ _ _ _ _ _ hok hjd hids hth hst hr hf hch hend :=
    ⟨rdvGhost_ok_step p po hok.1 hjd hids hth hst hr hf hch (RdvEndOk.core hend),
      rdvGhost_noPhase_step p hok.2 hth hch hend⟩
  ok_spawn p po _ _ _ _ _ _ _ _ _ _ _ _ _ hok hjd hids hth hst hr hq :=
    ⟨rdvGhost_ok_spawn p po hok.1 hjd hids hth hst hr hq, rdvGhost_noPhase_spawn p hok.2 hids hth⟩
  view_spawn _ _ _ _ _ _ _ hok hth hst hn hq :=
    rdvGhost_view_spawn hok.1 (Cfg.has_of_get hth) hn hq ⟨_, _, hth, hst⟩
  ix_spawn _ _ _ _ _ _ := rfl
  hold_spawn g _ n _ q _ := rdvsHeld_give g.2.1 n q.2
  join_ix _ _ _ _ _ _ hj := (Ghost.perms_eq_some hj).2
  join_live _ _ _ _ _ hok _ hj :=
    let ⟨_, hti, u, hu, huj⟩ := hok.1.1 _ _ (Ghost.perms_eq_some hj).1
    ⟨hti, u, hu, huj⟩
  join_one _ _ _ _ _ _ _ _ hi hj :=
    Option.some.inj ((Ghost.perms_eq_some hi).1.symm.trans (Ghost.perms_eq_some hj).1)
  ok_join _ _ _ _ _ _ _ _ _ hok hjd hids hth hst hu hus huj hj :=
    ⟨rdvGhost_ok_join hok.1 hjd hids hth hst hu hus huj hj,
      rdvGhost_noPhase_join hok.2 hth hst hu hus⟩
  view_join _ _ _ _ _ _ _ _ _ _ _ hj := ⟨(rdvGhost_view_join hj).1, fun j hji _ => (rdvGhost_view_join hj).2 j hji⟩
  ix_join _ _ _ := rfl
  hold_join _ _ _ _ := rfl
  ok_wake _ _ _ _ _ _ hok hjd hids hth hst _ :=
    ⟨rdvGhost_ok_wake hok.1 hjd hids hth hst, rdvGhost_noPhase_wake hok.2 hth⟩
  ok_detach _ _ _ _ _ _ _ _ hok hjd hids hth hst hu huj hud hj :=
    ⟨rdvGhost_ok_detach hok.1 hjd hids hth hst hu huj hud hj,
      rdvGhost_noPhase_detach hok.2 hth hu (hok.1.1 _ _ (Ghost.perms_eq_some hj).1).2.1⟩
  view_detach _ _ _ _ _ _ hj := rdvGhost_view_join hj
  ix_detach _ _ _ := rfl
  hold_detach _ _ _ _ := rfl
  bar_step _ _ _ hob _ _ _ _ _ _ _ hok hjd hids hth hst hb _ hth' _ _ _ _ ha :=
    let ⟨g', h1, h2⟩ := rdvGhost_bar_step hob hok.1 hjd hids hth hst hb hth' ha
    ⟨g', ⟨h1, rdvGhost_noPhase_bar hok.2 hth hb
      (by obtain ⟨a₁, -, -, hA, -⟩ := ha; exact ⟨a₁, hA⟩)⟩, h2⟩
  bar_fault _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok hjd hids hth hst ha hb :=
    rdvGhost_bar_fault hok.1 hok.2 hjd hids hth hst ha hb

/-! ## The meeting rule: the pool's logic at the rendezvous's component -/

/-- **A pool specification with rendezvous**, over specification indices `X`: the pool's
specification at the rendezvous's component (`rdvGhost`). A thread's view is its join permissions,
its slots and its count of creations; its step ends as `RdvEndOk` says (`ends`); the leave of a
meeting is what it owes the rendezvous's moves (`ob`, `rdvObligation`). Adequacy, safety and the
absence of join and rendezvous faults are the pool logic's theorems at this component (`adequacy`,
`safety_kind`, `no_join_fault`, `no_bar_fault`, `run_safe`). -/
abbrev RdvPSpec (p : Prog σ μ ε E C R M) (X : Type) :=
  PSpec p X (rdvGhost (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) X)

variable {p : Prog σ μ ε E C R M}

/-- **No rendezvous fault** in a program the meeting rule proves: from a configuration satisfying
the invariant, no interleaving under the oracle reaches a barrier or rendezvous fault. -/
theorem RdvPSpec.no_bar_fault (sp : RdvPSpec (Blk := Blk) (Loc := Loc) (Cell := Cell)
    (Info := Info) p X) {po : POrc} {g₀ : RdvG X Blk Loc Cell Info} {k₀ k k' : Cfg σ μ E C R}
    {l l' : List (Ev E M)} (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ l k) {i b : Tid}
    {why : BarFail} (he : MoveFault p po k i l' (.bar b why) k') : False :=
  FVM.Concurrency.no_bar_fault sp h₀ hr he

end FVM.Concurrency
