import FVM.Libraries.Concurrency.Pool.Blind

/-!
# The moves of a run that ends at its first fault, and replaying a pool run's choices

**The moves of a run** (`ReachMoves`, `Reach.moves`): a run without a fault is a list of moves,
each a thread's move with its events. A run that ends at its first fault is such a list followed by
the faulting move (`StopMoves`, `PostUB.FaultRun.stopMoves`): no arbitrary move. For a blind program those
runs are runs of the system of local moves (`StopMoves.arbRuns`, `Pool.Blind`), closed under
re-orderings of whole moves into runs of arbitrary continuation (`stopBlockClosed`; docs: pool,
"Blind programs").

**What a move emits** (`Prog.EmitsOk`, `StopMoves.emitsOk`): a condition on each step's events,
as the pool answers it, holds of every move of a run that ends at its first fault when it holds of
the lists of at most one event (a wake-up's). At most one event (`Prog.OneEvent`,
`StopMoves.oneEvent`) is such a condition.

**Controls a predicate admits** (`Cfg.CtlOk`): a condition on a program's steps that fails from
controls no step creates again (a start's setup, a wait on any predicate) is asked of the controls
a predicate admits, which the runs from an admitted start keep (`ReachMoves.ctlOk_of`).

**Oracles read at a thread's own counters** (`Prog.TickLocal`): a program whose threads read their
oracles at counters in their own language states, each step from its counters before it up to its
counters after it, makes the same move at every pool oracle that agrees with its own there
(`move_window`), so a run without a fault is a run at every pool oracle that agrees with its own
at the indices less than the counters each thread ends with (`ReachMoves.orcBelow`). A program
whose controls may carry a computation that reads anywhere (a start's setup) or a predicate to
block on that is not constant (a wait's) has the conditions on the controls a predicate admits,
closed under steps (`Cfg.CtlOk`, `ReachMoves.ctlOk_of`, `Prog.TickLocalOn`,
`ReachMoves.orcBelow_on`).

**Replaying a run.** A thread reads its own oracle (`POrc.thr`), each choice at its counter (docs:
effects layer, "Reading an oracle by index"). So when a program's threads read their oracles at
counters of their own, the answers each thread read, as lists (`Orc.record`), replay the run
(`Reach.replay`, and `Reach.replay_on` for a program that reads at its counters from the controls a
predicate admits, `Prog.TickLocalOn`; docs: pool, "Replaying a run"). The runs here pick the
moving thread themselves, so any scheduler's answers do (`sched`); the scheduled run (`Pool.Run`)
reads them by pool step.

An instance's differential test can so record, for each thread of a run, the answers it read, and
run the pool again at `POrc.ofList` of them: `POrc.replay`, whose compiled form builds the oracle
of each thread of the run's last configuration once (`POrc.replay_eq_once`), so that a step finds
its thread's oracle by a lookup, without recording its answers and turning them into arrays again.
The replay theorems are also stated at it (`ReachMoves.at_replay`, `Reach.at_replay`,
`Reach.at_replay_on`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## The moves of a run that ends at its first fault

Under arbitrary continuation a thread moves arbitrarily after its fault (`ArbMove.arb`), and those
moves emit what a hypothesis on the moves of every run must then cover (a faulted thread may create
a barrier, `PostUB.Reach.arb_newBar`). The runs that end at their first fault take none: their moves
are a run without a fault (`ReachMoves`), then the faulting move (`StopMoves`). They are closed
under whole-move re-orderings too (`stopBlockClosed`), into runs of arbitrary continuation. -/

/-- **The moves of a run without a fault** (`Reach`, each move with its thread and the events it
emitted). -/
inductive ReachMoves (p : Prog σ μ ε E C R M) (po : POrc) :
    Cfg σ μ E C R → List (Tid × List (Ev E M)) → Cfg σ μ E C R → Prop where
  /-- no move -/
  | refl (k : Cfg σ μ E C R) : ReachMoves p po k [] k
  /-- a run without a fault, then a move of a thread that does not fault -/
  | tail {k₀ k k' : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))} {i : Tid} {l : List (Ev E M)} :
      ReachMoves p po k₀ ms k → MoveOk p po k i l k' → ReachMoves p po k₀ (ms ++ [(i, l)]) k'

/-- **The moves of a run that ends at its first fault, a `ub` one**: the moves of a run without a
fault, then the faulting move (`PostUB.FaultRun .stop`). -/
def StopMoves (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R)
    (ms : List (Tid × List (Ev E M))) : Prop :=
  ∃ (ms₀ : List (Tid × List (Ev E M))) (k k' : Cfg σ μ E C R) (i : Tid) (l : List (Ev E M))
    (f : Fault ε), ReachMoves p po k₀ ms₀ k ∧ f.kind p.kind p.poolKinds = .ub ∧
      MoveFault p po k i l f k' ∧ ms = ms₀ ++ [(i, l)]

/-- A run without a fault has its moves. -/
theorem Reach.moves {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R} {l : List (Ev E M)}
    (h : Reach p po k₀ l k) : ∃ ms, ReachMoves p po k₀ ms k ∧ logOf ms = l := by
  induction h with
  | refl => exact ⟨[], .refl _, rfl⟩
  | tail _ hs ih =>
    obtain ⟨ms, hm, rfl⟩ := ih
    exact ⟨_, .tail hm hs, by simp⟩

/-- The moves of a run without a fault are a run without a fault. -/
theorem ReachMoves.reach {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (h : ReachMoves p po k₀ ms k) :
    Reach p po k₀ (logOf ms) k := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => rw [logOf_append]; simpa using Reach.tail ih hs

/-- The moves of a run without a fault are a run of the move system, which takes no fault. -/
theorem ReachMoves.arbRuns {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {k₀ k : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))} (h : ReachMoves p po k₀ ms k) :
    (arbSys p po hB hX).Runs (k₀, ([] : List (Tid × Fault ε))) ms (k, []) := by
  induction h with
  | refl => exact .nil _
  | tail _ hs ih => exact ih.append (.cons (ArbMove.step (fun _ h => by cases h) hs) (.nil _))

/-- **A run that ends at its first fault, a `ub` one, has its moves.** -/
theorem PostUB.FaultRun.stopMoves {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {L : List (Ev E M)} {i : Tid} {f : Fault ε} (hk : f.kind p.kind p.poolKinds = .ub)
    (h : PostUB.FaultRun .stop p po k₀ L i f) : ∃ ms, StopMoves p po k₀ ms ∧ logOf ms = L := by
  obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
  obtain ⟨ms₀, hm, rfl⟩ := hr.moves
  exact ⟨_, ⟨ms₀, k, k', i, l', f, hm, hk, he, rfl⟩, by simp⟩

/-- **The moves of a run that ends at its first fault are those of such a run.** -/
theorem StopMoves.faultRun {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (h : StopMoves p po k₀ ms) :
    ∃ (i : Tid) (f : Fault ε), f.kind p.kind p.poolKinds = .ub ∧
      PostUB.FaultRun .stop p po k₀ (logOf ms) i f := by
  obtain ⟨ms₀, k, k', i, l, f, hm, hk, he, rfl⟩ := h
  exact ⟨i, f, hk, _, k, l, k', hm.reach, he, by simp⟩

/-- **The moves of a run that ends at its first fault are a run of the move system**, with that
fault, for a blind program with a free hook. -/
theorem StopMoves.arbRuns {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {k₀ : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))} (h : StopMoves p po k₀ ms) :
    ∃ (k' : Cfg σ μ E C R) (i : Tid) (f : Fault ε), f.kind p.kind p.poolKinds = .ub ∧
      (arbSys p po hB hX).Runs (k₀, []) ms (k', [(i, f)]) := by
  obtain ⟨ms₀, k, k', i, l, f, hm, hk, he, rfl⟩ := h
  exact ⟨k', i, f, hk,
    (hm.arbRuns hB hX).append (.cons (ArbMove.fault hk (fun _ h => by cases h) he) (.nil _))⟩

/-- **Every move of a run that ends at its first fault is a move of its thread** from some
configuration, ending in a fault or not. -/
theorem StopMoves.moves {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (h : StopMoves p po k₀ ms) :
    ∀ mv ∈ ms, ∃ (k k' : Cfg σ μ E C R) (res : Except (Fault ε) Unit),
      FVM.Concurrency.move p po k mv.1 = some (.ret mv.2 (res, k')) := by
  obtain ⟨ms₀, k, k', i, l, f, hm, -, he, rfl⟩ := h
  have h₀ : ∀ {k : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))}, ReachMoves p po k₀ ms k →
      ∀ mv ∈ ms, ∃ (k k' : Cfg σ μ E C R) (res : Except (Fault ε) Unit),
        FVM.Concurrency.move p po k mv.1 = some (.ret mv.2 (res, k')) := by
    intro k ms hm
    induction hm with
    | refl => intro _ h; cases h
    | tail _ hs ih =>
      intro mv hmv
      rcases List.mem_append.mp hmv with hmv | hmv
      · exact ih mv hmv
      · rw [List.mem_singleton.mp hmv]; exact ⟨_, _, _, hs⟩
  intro mv hmv
  rcases List.mem_append.mp hmv with hmv | hmv
  · exact h₀ hm mv hmv
  · rw [List.mem_singleton.mp hmv]; exact ⟨_, _, _, he⟩

/-- **The moves of a run that ends at its first fault are tagged**: every event of a move is its
thread's (`move_tags`), for every program. -/
theorem StopMoves.tagged {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (h : StopMoves p po k₀ ms) : Tagged ms := fun mv hmv =>
  let ⟨_, _, _, hm⟩ := h.moves mv hmv
  (move_tags hm).2.1

/-- **The moves of a run that ends at its first fault emit events that pass `ok`**, for a program
whose steps emit events that pass it, when every list of at most one event does
(`Prog.EmitsOk.move`). -/
theorem StopMoves.emitsOk {p : Prog σ μ ε E C R M} {ok : List (Ev E M) → Prop} (hok : p.EmitsOk ok)
    (h1 : ∀ l : List (Ev E M), l.length ≤ 1 → ok l) {po : POrc} {k₀ : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (h : StopMoves p po k₀ ms) : ∀ mv ∈ ms, ok mv.2 :=
  fun mv hmv => let ⟨_, _, _, hm⟩ := h.moves mv hmv; hok.move h1 hm

/-- **The moves of a run that ends at its first fault emit at most one event each**, for a program
whose steps emit at most one (`StopMoves.emitsOk`). -/
theorem StopMoves.oneEvent {p : Prog σ μ ε E C R M} (h1 : p.OneEvent) {po : POrc}
    {k₀ : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))} (h : StopMoves p po k₀ ms) :
    ∀ mv ∈ ms, mv.2.length ≤ 1 :=
  h.emitsOk (ok := fun l => l.length ≤ 1) h1 (fun _ h => h)

/-- **The pool's runs that end at their first fault, a `ub` one, are closed under re-orderings of
their moves** (`StopBlockClosed`), for a blind program with a free hook, from a configuration that
keeps to the waits: the decomposition is the run's moves (`StopMoves`), and every re-ordering of
them that keeps each thread's order of the moves touching it is a run of arbitrary continuation
with that fault (`MoveSys.reorderB`). No bound on the events of a step, and no condition on the
faults of another kind. -/
theorem stopBlockClosed {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {k₀ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε))) :
    StopBlockClosed (ε := ε) (StopMoves p po k₀) p po k₀ := by
  intro L i f hf hrun
  obtain ⟨ms, hms, rfl⟩ := hrun.stopMoves hf
  refine ⟨ms, rfl, hms, fun ms' hs => ?_⟩
  obtain ⟨k', j, g, hg, hr⟩ := hms.arbRuns hB hX
  obtain ⟨t₂, h₂, e₂⟩ := MoveSys.reorderB ms' hw hr hs
  have hr₂ := h₂.reachPostUB (k₀ := k₀) (L₀ := []) .refl
  rw [List.nil_append] at hr₂
  exact ⟨j, g, hg, t₂.2, .reach hr₂, ((e₂ j).2 g).mp (List.mem_singleton_self _)⟩


/-! ## Controls a predicate admits

A condition on a program's steps may fail from some of its controls, ones that carry a computation
or a predicate that no step creates again (a start's setup, a wait on any predicate). It is then
asked of the controls a predicate `ok` admits, with the steps from those ending at admitted
controls: the runs from a start whose controls are admitted keep them so (`ReachMoves.ctlOk_of`).
Oracles read at a thread's own counters (`Prog.TickLocalOn`) and choices drawn again
(`Prog.KeyRelabelOn`, `Pool.Keyed`) are asked so. -/

/-- **A barrier request's resumed controls are admitted by `ok`.** -/
def BarReq.CtlOk (ok : C → Prop) : BarReq C → Prop
  | .new _ _ k _ => ∀ b, ok (k b)
  | .arrive _ _ k _ => ok k
  | .phase _ _ k => ok k
  | .drop _ _ k => ok k
  | .test _ _ k => ∀ a, ok (k a)
  | .free _ k => ok k
  | .rdv (.new _ k _) => ∀ r, ok (k r)
  | .rdv (.meet _ _ _ _ _ k) => ∀ g, ok (k g)
  | .rdv (.gathered _ _ _ k) => ∀ g, ok (k g)
  | .rdv (.quit _ _ k) => ok k

/-- **A wait's resumed controls are admitted by `ok`.** -/
def Wait.CtlOk (ok : C → Prop) : Wait μ C R → Prop
  | .join _ k => ∀ r, ok (k r)
  | .cond _ c => ok c
  | .bar r => r.CtlOk ok
  | .detach _ c => ok c

/-- **A status's controls are admitted by `ok`**: the running control, or a blocked thread's
resumed ones. -/
def Status.CtlOk (ok : C → Prop) : Status μ C R → Prop
  | .run c => ok c
  | .done _ => True
  | .blocked w => w.CtlOk ok

/-- **A step's end's controls are admitted by `ok`**: the next control, a spawned child's and the
parent's resumed ones, or a wait's. -/
def Next.CtlOk (ok : C → Prop) : Next σ μ C R → Prop
  | .cont c => ok c
  | .done _ => True
  | .spawn c₀ _ k _ => ok c₀ ∧ ∀ t, ok (k t)
  | .block w => w.CtlOk ok

/-- **Every thread's controls are admitted by `ok`** in configuration `k`. -/
def Cfg.CtlOk (ok : C → Prop) (k : Cfg σ μ E C R) : Prop :=
  ∀ t th, k.get t = some th → th.status.CtlOk ok

/-- **Thread `i`'s controls are admitted by `ok`** in configuration `k`. -/
def Cfg.CtlOkAt (ok : C → Prop) (k : Cfg σ μ E C R) (i : Tid) : Prop :=
  ∀ th, k.get i = some th → th.status.CtlOk ok

/-- **Every thread's controls admitted, thread `i`'s are.** -/
theorem Cfg.CtlOk.ctlOkAt {ok : C → Prop} {k : Cfg σ μ E C R} (hk : k.CtlOk ok) (i : Tid) :
    k.CtlOkAt ok i :=
  fun th h => hk i th h

/-- **A running thread whose controls are admitted runs an admitted control.** -/
theorem Cfg.CtlOkAt.run {ok : C → Prop} {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {c : C} (hk : k.CtlOkAt ok i) (hth : k.get i = some th) (hst : th.status = .run c) : ok c := by
  have h := hk th hth
  rw [hst] at h
  exact h

/-- **Configurations that agree on a thread admit its controls alike.** -/
theorem Cfg.CtlOkAt.of_agrees {p : Prog σ μ ε E C R M} {ok : C → Prop} {k k' : Cfg σ μ E C R}
    {i : Tid} (hk : k.CtlOkAt ok i) (h : Cfg.Agrees p k k' i) : k'.CtlOkAt ok i := by
  intro th ht
  have h' := h.1.symm
  rw [ht] at h'
  obtain ⟨th₀, h₀, he⟩ := h'.some_left
  rw [he.status]
  exact hk th₀ h₀

/-- **Configurations that agree on every thread admit their controls alike.** -/
theorem Cfg.CtlOk.of_agrees {p : Prog σ μ ε E C R M} {ok : C → Prop} {k k' : Cfg σ μ E C R}
    (hk : k.CtlOk ok) (h : ∀ x, Cfg.Agrees p k k' x) : k'.CtlOk ok :=
  fun t th ht => (hk.ctlOkAt t).of_agrees (h t) th ht

/-- **The predicate admitting every control admits a status's.** -/
theorem Status.ctlOk_true : ∀ st : Status μ C R, st.CtlOk fun _ => True
  | .run _ => trivial
  | .done _ => trivial
  | .blocked (.join _ _) => fun _ => trivial
  | .blocked (.cond _ _) => trivial
  | .blocked (.detach _ _) => trivial
  | .blocked (.bar (.new _ _ _ _)) => fun _ => trivial
  | .blocked (.bar (.arrive _ _ _ _)) => trivial
  | .blocked (.bar (.phase _ _ _)) => trivial
  | .blocked (.bar (.drop _ _ _)) => trivial
  | .blocked (.bar (.test _ _ _)) => fun _ => trivial
  | .blocked (.bar (.free _ _)) => trivial
  | .blocked (.bar (.rdv (.new _ _ _))) => fun _ => trivial
  | .blocked (.bar (.rdv (.meet _ _ _ _ _ _))) => fun _ => trivial
  | .blocked (.bar (.rdv (.gathered _ _ _ _))) => fun _ => trivial
  | .blocked (.bar (.rdv (.quit _ _ _))) => trivial

/-- **The predicate admitting every control admits a step's end's.** -/
theorem Next.ctlOk_true : ∀ nx : Next σ μ C R, nx.CtlOk fun _ => True
  | .cont _ => trivial
  | .done _ => trivial
  | .spawn _ _ _ _ => ⟨trivial, fun _ => trivial⟩
  | .block w => Status.ctlOk_true (.blocked w)

/-- **The predicate admitting every control admits every configuration's.** -/
theorem Cfg.ctlOk_true (k : Cfg σ μ E C R) : k.CtlOk fun _ => True :=
  fun _ th _ => Status.ctlOk_true th.status

theorem Next.CtlOk.status {ok : C → Prop} {nx : Next σ μ C R} (h : nx.CtlOk ok) (n : Tid) :
    (nx.status n).CtlOk ok := by
  cases nx with
  | cont c => exact h
  | done r => trivial
  | spawn c₀ s₀ k => exact h.2 n
  | block w => exact h

theorem Next.CtlOk.child {ok : C → Prop} {nx : Next σ μ C R} (h : nx.CtlOk ok) {n : Tid}
    {u : Thr σ μ E C R} (hu : u ∈ nx.child n) : u.status.CtlOk ok := by
  cases nx with
  | spawn c₀ s₀ k =>
    simp only [Next.child, List.mem_singleton] at hu
    subst hu; exact h.1
  | _ => simp [Next.child] at hu

theorem Cfg.CtlOk.of_thr {ok : C → Prop} {k k' : Cfg σ μ E C R} (h : k'.thr = k.thr)
    (hk : k.CtlOk ok) : k'.CtlOk ok := fun t th ht => hk t th (by rwa [Cfg.get_of_thr h] at ht)

theorem Cfg.CtlOk.upd {ok : C → Prop} {k : Cfg σ μ E C R} {t : Tid} {th : Thr σ μ E C R}
    (hk : k.CtlOk ok) (h : th.id = t) (hs : th.status.CtlOk ok) : (k.upd t th).CtlOk ok := by
  intro j v hv
  rw [Cfg.get_upd _ h] at hv
  split at hv
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hv; exact hs
  · exact hk j v hv

/-- **The start's control admitted, its configuration is.** -/
theorem Cfg.init_ctlOk {ok : C → Prop} (m : μ) (s₀ : σ) {c₀ : C} (h : ok c₀) :
    (Cfg.init m s₀ c₀ : Cfg σ μ E C R).CtlOk ok := by
  intro t th ht
  simp only [Cfg.init, Cfg.get, List.find?_cons, List.find?_nil] at ht
  split at ht
  · cases ht; exact h
  · cases ht

/-- **A barrier move resumes controls of the request.** -/
theorem Cfg.barMove_ctlOk {ok : C → Prop} {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {l : List (Ev E M)} (hth : k.get i = some th)
    (h : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k'))) (hr : r.CtlOk ok)
    (hk : k.CtlOk ok) : k'.CtlOk ok := by
  have hid : th.id = i := Cfg.get_id hth
  cases r with
  | new n s f =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact Cfg.CtlOk.of_thr
      (k := k.upd i { th with kids := th.kids + 1, status := .run (f th.next) }) rfl
      (hk.upd hid (hr _))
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
        exact (Cfg.CtlOk.of_thr (Cfg.setBar_thr k o') hk).upd hid
          (by unfold ArrOpt.after; split <;> exact hr)
  | phase b n c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        exact hk.upd hid hr
      · split at h
        · simp at h
        · cases h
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
        exact (Cfg.CtlOk.of_thr (Cfg.setBar_thr k o') hk).upd hid hr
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
      exact hk.upd hid (hr _)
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
      exact hk.upd hid hr
  | rdv q =>
    cases q with
    | new s f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact Cfg.CtlOk.of_thr
        (k := k.upd i { th with kids := th.kids + 1, status := .run (f th.next) }) rfl
        (hk.upd hid (hr _))
    | meet r key ms v kd f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      split at h
      · cases h
      · split at h
        · cases h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          exact (Cfg.CtlOk.of_thr (Cfg.setRdv_thr k _) hk).upd hid hr
    | gathered r n _ f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      split at h
      · cases h
      · split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          exact hk.upd hid (hr _)
        · split at h <;> cases h
    | quit r kd c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      split at h
      · cases h
      · split at h
        · cases h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          exact (Cfg.CtlOk.of_thr (Cfg.setRdv_thr k _) hk).upd hid hr


/-- **A move without a fault keeps the controls admitted**, for a program whose steps from admitted
controls end at admitted controls (`hclose`). -/
theorem StepCase.ctlOk_of {p : Prog σ μ ε E C R M} {ok : C → Prop}
    (hclose : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (nx : Next σ μ C R) (s₁ : σ),
      ok c → (p.step i c).run o s = .ret l (.ok nx, s₁) → nx.CtlOk ok)
    {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)}
    (h : StepCase p po k i l k') (hk : k.CtlOk ok) : k'.CtlOk ok := by
  cases h with
  | step hth hst hr hf =>
    rename_i th c l₁ nx s'
    have hnx := hclose _ _ _ _ _ _ _ ((hk.ctlOkAt i).run hth hst) hr
    intro t u hu
    rw [Cfg.get_after p k hth] at hu
    split at hu
    · cases hu; exact hnx.status _
    · cases hkt : k.get t with
      | some u' => rw [hkt] at hu; cases hu; exact hk t _ hkt
      | none =>
        rw [hkt, Option.none_or] at hu
        exact hnx.child (Next.find?_child hu).2
  | join hth hst hu hus hj =>
    rename_i th u t f r
    have hf : ∀ r, ok (f r) := by have := hk i th hth; rw [hst] at this; exact this
    unfold Cfg.wake
    exact Cfg.CtlOk.upd (th := { th with status := .run (f r) })
      (hk.upd (th := { u with joined := true }) (show u.id = t from Cfg.get_id hu) (hk t u hu))
      (show th.id = i from Cfg.get_id hth) (hf r)
  | wake hth hst hq =>
    rename_i th q c
    have hc : ok c := by have := hk i th hth; rw [hst] at this; exact this
    exact hk.upd (th := { th with status := .run c }) (show th.id = i from Cfg.get_id hth) hc
  | detach hth hst hu hj hd =>
    rename_i th u t c
    have hc : ok c := by have := hk i th hth; rw [hst] at this; exact this
    unfold Cfg.detachT
    split
    · exact hk.upd (th := { th with detached := true, status := .run c })
        (show th.id = i from Cfg.get_id hth) hc
    · exact Cfg.CtlOk.upd (th := { th with status := .run c })
        (hk.upd (th := { u with detached := true }) (show u.id = t from Cfg.get_id hu) (hk t u hu))
        (show th.id = i from Cfg.get_id hth) hc
  | bar hth hst hb =>
    rename_i th r
    have hr : r.CtlOk ok := by have := hk i th hth; rw [hst] at this; exact this
    exact Cfg.barMove_ctlOk hth hb hr hk

/-- **A run without a fault keeps the controls admitted** (`StepCase.ctlOk_of`). -/
theorem ReachMoves.ctlOk_of {p : Prog σ μ ε E C R M} {ok : C → Prop}
    (hclose : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (nx : Next σ μ C R) (s₁ : σ),
      ok c → (p.step i c).run o s = .ret l (.ok nx, s₁) → nx.CtlOk ok)
    {po : POrc} {k₀ k : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))}
    (h : ReachMoves p po k₀ ms k) (hk : k₀.CtlOk ok) : k.CtlOk ok := by
  induction h with
  | refl => exact hk
  | tail _ hs ih => exact hs.cases.ctlOk_of hclose ih

/-- **A move without a fault keeps to the waits**, for a program whose steps from the controls
`ok` admits block only on constant predicates, when the moving thread's controls are admitted
(`MoveOk.waitsOk`, every control admitted). -/
theorem MoveOk.waitsOk_on {p : Prog σ μ ε E C R M} {ok : C → Prop}
    (hcond : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (q : μ → Bool) (c' : C) (s₁ : σ),
      ok c → (p.step i c).run o s = .ret l (.ok (.block (.cond q c')), s₁) → ∀ m m', q m = q m')
    {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (hk : k.CtlOkAt ok i)
    (hw : k.WaitsOk ([] : List (Tid × Fault ε))) (h : MoveOk p po k i l k₁) :
    k₁.WaitsOk ([] : List (Tid × Fault ε)) := by
  intro x th₁ hx
  refine hw.of_status (fun _ _ h => h) ?_
  rcases move_status (show move p po k i = some (.ret l (.ok (), k₁)) from h) hx with
    h1 | h2 | ⟨rfl, th, c, l₀, nx, s₁, hth, hst, hr, hf, hs⟩ | ⟨-, -, h4⟩
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (.inl ⟨_, nx, hs, hf, fun q c' hnx _ => by
      subst hnx; exact hcond _ _ _ _ _ q c' s₁ (hk.run hth hst) hr⟩))
  · exact .inr (.inr (.inr h4))

/-! ## Oracles read at a thread's own counters

A thread that reads its oracle at counters in its own language state, each step from its counters
before the step up to its counters after it, reads each index in at most one step of a run, since
its counters never move back (docs: pool,
"Oracles read at a thread's own counters"): a move is the same at every pool oracle that agrees with
its own between the moving thread's counters before and after it (`move_window`), and a run without
a fault at every pool oracle that agrees with its own at the indices less than the counters each
thread ends with (`ReachMoves.orcBelow`). So a run is replayed at the answers its threads read
(`Reach.replay`), and the per-move oracles of a re-ordered run make one (`POrc.splice`,
`Prog.TickLocal.assembles`, `Pool.Keyed`). -/

/-- **Thread `t`'s counters in `k`**: those of its language state, read by `tk`; zero for a thread
that does not exist. -/
def Cfg.ticksOf (tk : σ → Ticks) (k : Cfg σ μ E C R) (t : Tid) : Ticks :=
  ((k.get t).map fun th => tk th.st).getD {}

/-- **A program whose threads read their oracles at counters of their own** (`tk`): the counters
are not in the memory component (`set`), a step does not move them back (`mono`), and it reads its
oracle of each kind only from its counter before it up to its counter after it (`window`): at an
oracle that agrees there, it makes the same step. -/
structure Prog.TickLocal (p : Prog σ μ ε E C R M) (tk : σ → Ticks) : Prop where
  /-- the counters are not in the memory component -/
  set : ∀ m s, tk (p.L.set m s) = tk s
  /-- a step does not move its counters back -/
  mono : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (r : Except ε (Next σ μ C R)) (s₁ : σ),
    (p.step i c).run o s = .ret l (r, s₁) → ∀ kd, (tk s).get kd ≤ (tk s₁).get kd
  /-- a step reads its oracles only between its counters before and after it -/
  window : ∀ (i : Tid) (c : C) (o o' : Orc) (s : σ) (l : List E) (r : Except ε (Next σ μ C R))
      (s₁ : σ), (p.step i c).run o s = .ret l (r, s₁) →
    (∀ kd n, (tk s).get kd ≤ n → n < (tk s₁).get kd → o.get kd n = o'.get kd n) →
    (p.step i c).run o' s = .ret l (r, s₁)

/-- The oracle that answers as `o` at the indices less than the counters `t`, and as `o'` at the
others. -/
def Orc.splice (t : Ticks) (o o' : Orc) : Orc :=
  ⟨fun n => if n < t.int then o.int n else o'.int n,
    fun n => if n < t.env then o.env n else o'.env n⟩

theorem Orc.splice_lt {t : Ticks} {o o' : Orc} {kd : ChoiceKind} {n : Nat} (h : n < t.get kd) :
    (Orc.splice t o o').get kd n = o.get kd n := by
  cases kd
  · exact ite_eq_left h
  · exact ite_eq_left h

theorem Orc.splice_ge {t : Ticks} {o o' : Orc} {kd : ChoiceKind} {n : Nat} (h : t.get kd ≤ n) :
    (Orc.splice t o o').get kd n = o'.get kd n := by
  cases kd
  · exact ite_eq_right (Nat.not_lt.mpr h)
  · exact ite_eq_right (Nat.not_lt.mpr h)

/-- The pool oracle that answers each thread `t` as `po` at the indices less than its counters
`f t`, and as `po'` at the others; the scheduler is `po`'s. -/
def POrc.splice (f : Tid → Ticks) (po po' : POrc) : POrc :=
  ⟨fun t => Orc.splice (f t) (po.thr t) (po'.thr t), po.sched⟩

/-- After a step's answer, the stepping thread's counters are those of the step's end state. -/
theorem Cfg.answer_ticksOf {p : Prog σ μ ε E C R M} (tk : σ → Ticks) {k k₁ : Cfg σ μ E C R}
    {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th) {l₀ : List E}
    {r : Except ε (Next σ μ C R)} {s₁ : σ} {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.answer p i th l₀ (r, s₁) = .ret l (res, k₁)) : k₁.ticksOf tk i = tk s₁ := by
  unfold Cfg.answer at h
  cases r with
  | error e =>
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    simp [Cfg.ticksOf, Cfg.get_save p k hth]
  | ok nx =>
    dsimp only at h
    split at h
    · simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      simp [Cfg.ticksOf, Cfg.get_save p k hth]
    · simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      simp [Cfg.ticksOf, Cfg.get_after p k hth]

/-- **A move without a fault does not move any thread's counters back.** -/
theorem StepCase.ticksOf_le {p : Prog σ μ ε E C R M} {tk : σ → Ticks} (hT : p.TickLocal tk)
    {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (h : StepCase p po k i l k')
    (j : Tid) (kd : ChoiceKind) : (k.ticksOf tk j).get kd ≤ (k'.ticksOf tk j).get kd := by
  cases h with
  | step hth hst hr hf =>
    rename_i th c l₁ nx s'
    have hm := hT.mono _ _ _ _ _ _ _ hr kd
    rw [Cfg.stateOf, hT.set] at hm
    simp only [Cfg.ticksOf]
    rw [Cfg.get_after p k hth]
    by_cases hji : j = i
    · subst hji; simpa [hth] using hm
    · rw [ite_eq_right hji]
      cases k.get j with
      | some u => exact Nat.le_refl _
      | none => cases kd <;> exact Nat.zero_le _
  | join hth hst hu hus hj =>
    rename_i th u t f r
    simp only [Cfg.ticksOf]
    rw [Cfg.get_wake k _ hth hu (join_ne hth hst hu hus)]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]
      by_cases hjt : j = t
      · subst hjt; simp [hu]
      · rw [ite_eq_right hjt]; exact Nat.le_refl _
  | wake hth hst hq =>
    simp only [Cfg.ticksOf]
    rw [Cfg.get_unblock k _ hth]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]; exact Nat.le_refl _
  | detach hth hst hu hj hd =>
    rename_i th u t c
    simp only [Cfg.ticksOf]
    rw [Cfg.get_detachT k _ hth hu]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]
      by_cases hjt : j = t
      · subst hjt; simp [hu]
      · rw [ite_eq_right hjt]; exact Nat.le_refl _
  | @bar th r _ _ hth _ hb =>
    obtain ⟨pe, st, rfl, -, -, h⟩ := Cfg.barMove_ok hb
    have hid := Cfg.get_id hth
    simp only [Cfg.ticksOf]
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [Cfg.get_of_thr h, Cfg.get_upd _ (by simpa using hid)] <;>
      by_cases hji : j = i <;> simp_all

/-- **A move reads its thread's oracle only between the thread's counters before and after it**:
at a pool oracle that agrees with its own there, it is the same move. -/
theorem move_window {p : Prog σ μ ε E C R M} {tk : σ → Ticks} (hT : p.TickLocal tk)
    {po po' : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)}
    {res : Except (Fault ε) Unit} (h : move p po k i = some (.ret l (res, k₁)))
    (ho : ∀ kd n, (k.ticksOf tk i).get kd ≤ n → n < (k₁.ticksOf tk i).get kd →
      (po.thr i).get kd n = (po'.thr i).get kd n) :
    move p po' k i = some (.ret l (res, k₁)) := by
  unfold move at h ⊢
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    dsimp only at h ⊢
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | blocked w => rw [hst] at h; exact h
    | run c =>
      rw [hst] at h
      dsimp only at h ⊢
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₀ x =>
        obtain ⟨r, s₁⟩ := x
        rw [hr] at h
        have hk : k.ticksOf tk i = tk (k.stateOf p th) := by
          simp [Cfg.ticksOf, hth, Cfg.stateOf, hT.set]
        have hk₁ : k₁.ticksOf tk i = tk s₁ :=
          Cfg.answer_ticksOf tk hth (Option.some.inj h)
        rw [hT.window i c _ _ _ _ _ _ hr fun kd n h₁ h₂ =>
          ho kd n (hk ▸ h₁) (hk₁ ▸ h₂)]
        exact h

/-- **A run without a fault is a run at every pool oracle that agrees with its own at the indices
less than the counters each thread ends with.** -/
theorem ReachMoves.orcBelow {p : Prog σ μ ε E C R M} {tk : σ → Ticks} (hT : p.TickLocal tk)
    {po po' : POrc} {k₀ k : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))}
    (h : ReachMoves p po k₀ ms k) :
    (∀ t kd n, n < (k.ticksOf tk t).get kd → (po.thr t).get kd n = (po'.thr t).get kd n) →
    ReachMoves p po' k₀ ms k := by
  induction h with
  | refl => exact fun _ => .refl _
  | tail _ hs ih =>
    intro ho
    exact .tail
      (ih fun t kd n hn => ho t kd n (Nat.lt_of_lt_of_le hn (hs.cases.ticksOf_le hT t kd)))
      (move_window hT hs fun kd n _ hn => ho _ kd n hn)

/-! ## Oracles read at a thread's own counters, on the controls a predicate admits

A control may carry a computation the conditions of `Prog.TickLocal` fail on (a start's setup that
reads its oracle anywhere), which no step creates again. The conditions are then asked of the
controls a predicate admits (`Prog.TickLocalOn`), closed under steps: the runs from a start whose
controls are admitted keep them so (`ReachMoves.ctlOk`, `ReachMoves.ctlOk_of`), and are runs at
every pool oracle that agrees with their own at the indices less than the counters
(`ReachMoves.orcBelow_on`). With every control admitted it is `Prog.TickLocal`
(`Prog.TickLocal.tickLocalOn`). -/

/-- **A program whose threads read their oracles at counters of their own, on the controls `ok`
admits** (`Prog.TickLocal` asked of those controls only): the counters are not in the memory
component (`set`); from an admitted control a step does not move them back (`mono`), reads its
oracle of each kind only from its counter before it up to its counter after it (`window`), and
ends at admitted controls (`close`). A program whose controls carry computations (such as a
start's setup) has controls the conditions fail on, which its runs need not reach. -/
structure Prog.TickLocalOn (p : Prog σ μ ε E C R M) (tk : σ → Ticks) (ok : C → Prop) : Prop where
  /-- the counters are not in the memory component -/
  set : ∀ m s, tk (p.L.set m s) = tk s
  /-- from an admitted control a step does not move its counters back -/
  mono : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (r : Except ε (Next σ μ C R)) (s₁ : σ),
    ok c → (p.step i c).run o s = .ret l (r, s₁) → ∀ kd, (tk s).get kd ≤ (tk s₁).get kd
  /-- from an admitted control a step reads its oracles only between its counters before and
  after it -/
  window : ∀ (i : Tid) (c : C) (o o' : Orc) (s : σ) (l : List E) (r : Except ε (Next σ μ C R))
      (s₁ : σ), ok c → (p.step i c).run o s = .ret l (r, s₁) →
    (∀ kd n, (tk s).get kd ≤ n → n < (tk s₁).get kd → o.get kd n = o'.get kd n) →
    (p.step i c).run o' s = .ret l (r, s₁)
  /-- a step from an admitted control ends at admitted controls -/
  close : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (nx : Next σ μ C R) (s₁ : σ),
    ok c → (p.step i c).run o s = .ret l (.ok nx, s₁) → nx.CtlOk ok

/-- **Reading at the counters everywhere is reading at them on every control.** -/
theorem Prog.TickLocal.tickLocalOn {p : Prog σ μ ε E C R M} {tk : σ → Ticks}
    (hT : p.TickLocal tk) : p.TickLocalOn tk fun _ => True where
  set := hT.set
  mono i c o s l r s₁ _ := hT.mono i c o s l r s₁
  window i c o o' s l r s₁ _ := hT.window i c o o' s l r s₁
  close _ _ _ _ _ nx _ _ _ := Next.ctlOk_true nx

/-- **A move without a fault keeps the controls admitted** (`StepCase.ctlOk_of`). -/
theorem StepCase.ctlOk {p : Prog σ μ ε E C R M} {tk : σ → Ticks} {ok : C → Prop}
    (hT : p.TickLocalOn tk ok) {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)}
    (h : StepCase p po k i l k') (hk : k.CtlOk ok) : k'.CtlOk ok :=
  h.ctlOk_of hT.close hk

/-- **A run without a fault keeps the controls admitted** (`ReachMoves.ctlOk_of`). -/
theorem ReachMoves.ctlOk {p : Prog σ μ ε E C R M} {tk : σ → Ticks} {ok : C → Prop}
    (hT : p.TickLocalOn tk ok) {po : POrc} {k₀ k : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))}
    (h : ReachMoves p po k₀ ms k) (hk : k₀.CtlOk ok) : k.CtlOk ok :=
  h.ctlOk_of hT.close hk

/-- **A move without a fault from admitted controls does not move any thread's counters back**
(`StepCase.ticksOf_le`). -/
theorem StepCase.ticksOf_le_on {p : Prog σ μ ε E C R M} {tk : σ → Ticks} {ok : C → Prop}
    (hT : p.TickLocalOn tk ok) {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)}
    (hk : k.CtlOk ok) (h : StepCase p po k i l k') (j : Tid) (kd : ChoiceKind) :
    (k.ticksOf tk j).get kd ≤ (k'.ticksOf tk j).get kd := by
  cases h with
  | step hth hst hr hf =>
    rename_i th c l₁ nx s'
    have hc : ok c := by have := hk i th hth; rw [hst] at this; exact this
    have hm := hT.mono _ _ _ _ _ _ _ hc hr kd
    rw [Cfg.stateOf, hT.set] at hm
    simp only [Cfg.ticksOf]
    rw [Cfg.get_after p k hth]
    by_cases hji : j = i
    · subst hji; simpa [hth] using hm
    · rw [ite_eq_right hji]
      cases k.get j with
      | some u => exact Nat.le_refl _
      | none => cases kd <;> exact Nat.zero_le _
  | join hth hst hu hus hj =>
    rename_i th u t f r
    simp only [Cfg.ticksOf]
    rw [Cfg.get_wake k _ hth hu (join_ne hth hst hu hus)]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]
      by_cases hjt : j = t
      · subst hjt; simp [hu]
      · rw [ite_eq_right hjt]; exact Nat.le_refl _
  | wake hth hst hq =>
    simp only [Cfg.ticksOf]
    rw [Cfg.get_unblock k _ hth]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]; exact Nat.le_refl _
  | detach hth hst hu hj hd =>
    rename_i th u t c
    simp only [Cfg.ticksOf]
    rw [Cfg.get_detachT k _ hth hu]
    by_cases hji : j = i
    · subst hji; simp [hth]
    · rw [ite_eq_right hji]
      by_cases hjt : j = t
      · subst hjt; simp [hu]
      · rw [ite_eq_right hjt]; exact Nat.le_refl _
  | @bar th r _ _ hth _ hb =>
    obtain ⟨pe, st, rfl, -, -, h⟩ := Cfg.barMove_ok hb
    have hid := Cfg.get_id hth
    simp only [Cfg.ticksOf]
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [Cfg.get_of_thr h, Cfg.get_upd _ (by simpa using hid)] <;>
      by_cases hji : j = i <;> simp_all

/-- **From admitted controls, a move reads its thread's oracle only between the thread's counters
before and after it** (`move_window`). -/
theorem move_window_on {p : Prog σ μ ε E C R M} {tk : σ → Ticks} {ok : C → Prop}
    (hT : p.TickLocalOn tk ok) {po po' : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} (hk : k.CtlOk ok)
    (h : move p po k i = some (.ret l (res, k₁)))
    (ho : ∀ kd n, (k.ticksOf tk i).get kd ≤ n → n < (k₁.ticksOf tk i).get kd →
      (po.thr i).get kd n = (po'.thr i).get kd n) :
    move p po' k i = some (.ret l (res, k₁)) := by
  unfold move at h ⊢
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    dsimp only at h ⊢
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | blocked w => rw [hst] at h; exact h
    | run c =>
      rw [hst] at h
      dsimp only at h ⊢
      have hc : ok c := by have := hk i th hth; rw [hst] at this; exact this
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₀ x =>
        obtain ⟨r, s₁⟩ := x
        rw [hr] at h
        have hk' : k.ticksOf tk i = tk (k.stateOf p th) := by
          simp [Cfg.ticksOf, hth, Cfg.stateOf, hT.set]
        have hk₁ : k₁.ticksOf tk i = tk s₁ :=
          Cfg.answer_ticksOf tk hth (Option.some.inj h)
        rw [hT.window i c _ _ _ _ _ _ hc hr fun kd n h₁ h₂ =>
          ho kd n (hk' ▸ h₁) (hk₁ ▸ h₂)]
        exact h

/-- **A run without a fault from admitted controls is a run at every pool oracle that agrees with
its own at the indices less than the counters each thread ends with** (`ReachMoves.orcBelow`). -/
theorem ReachMoves.orcBelow_on {p : Prog σ μ ε E C R M} {tk : σ → Ticks} {ok : C → Prop}
    (hT : p.TickLocalOn tk ok) {po po' : POrc} {k₀ k : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (hk₀ : k₀.CtlOk ok) (h : ReachMoves p po k₀ ms k) :
    (∀ t kd n, n < (k.ticksOf tk t).get kd → (po.thr t).get kd n = (po'.thr t).get kd n) →
    ReachMoves p po' k₀ ms k := by
  induction h with
  | refl => exact fun _ => .refl _
  | tail hr hs ih =>
    intro ho
    have hk := hr.ctlOk hT hk₀
    exact .tail (ih fun t kd n hn =>
        ho t kd n (Nat.lt_of_lt_of_le hn (hs.cases.ticksOf_le_on hT hk t kd)))
      (move_window_on hT hk hs fun kd n _ hn => ho _ kd n hn)

/-! ## Replaying a run -/

/-- **The recorded answers of a configuration's threads**: each thread's answers of `po` at the
indices less than the counters it has in `k`, read by `tk` (`Orc.record`, `Cfg.ticksOf`). -/
def POrc.record (po : POrc) (tk : σ → Ticks) (k : Cfg σ μ E C R) : Tid → List Nat × List Nat :=
  fun t => (po.thr t).record (k.ticksOf tk t)

/-- **The replay of a configuration's recorded answers**: thread `t` answers as `po` at the indices
less than its counters in `k` (`POrc.record`), and zero from them on; the scheduler answers from
`sched` (`POrc.ofList`). `Reach.at_replay` replays at it a run that ends at `k`. Compiled code
builds the oracle of each thread of `k` once (`POrc.replay_eq_once`). -/
def POrc.replay (po : POrc) (tk : σ → Ticks) (k : Cfg σ μ E C R) (sched : List Nat) : POrc :=
  POrc.ofList (po.record tk k) sched

/-- **`POrc.replay` with the oracles of `k`'s threads built once** (compiled code only,
`POrc.replay_eq_once`): `POrc.ofListOnce` at the ids of `k`'s threads, so that a step of a thread
of `k` finds its oracle by a lookup among them, where `POrc.ofList` of the recorded answers would
record the thread's answers and turn them into arrays again at each step. -/
def POrc.replayOnce (po : POrc) (tk : σ → Ticks) (k : Cfg σ μ E C R) (sched : List Nat) : POrc :=
  POrc.ofListOnce (k.thr.map (·.id)) (po.record tk k) sched

/-- **Compiled code builds a replay's thread oracles once**: every definition compiled after this
theorem runs `POrc.replayOnce` where it calls `POrc.replay`, in every module that imports this one.
Proofs keep `POrc.replay`. -/
@[csimp] theorem POrc.replay_eq_once : @POrc.replay = @POrc.replayOnce := by
  funext σ μ E C R po tk k sched
  exact POrc.ofList_eq_ofListOnce _ _ _

/-- **The moves of a run without a fault are replayed at the answers its threads read**, for a
program whose threads read their oracles at counters of their own. The pool oracle is written out
as `POrc.ofList` of the recorded answers, which is `POrc.replay` by definition; code that runs a
replay calls `POrc.replay` (`ReachMoves.at_replay`), whose compiled form builds each thread's
oracle once, where the written-out form builds it again at each step. -/
theorem ReachMoves.replay {p : Prog σ μ ε E C R M} {tk : σ → Ticks} (hT : p.TickLocal tk)
    {po : POrc} {k₀ k : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))}
    (h : ReachMoves p po k₀ ms k) (sched : List Nat) :
    ReachMoves p (POrc.ofList (po.record tk k) sched) k₀ ms k :=
  h.orcBelow hT fun _ _ _ hn => (Orc.replay_get_lt hn).symm

/-- **A run without a fault is replayed at the answers its threads read** (`POrc.record`), for a
program whose threads read their oracles at counters of their own, whatever the scheduler's
answers. The pool oracle is written out as `POrc.ofList` of the recorded answers, which is
`POrc.replay` by definition; code that runs a replay calls `POrc.replay` (`Reach.at_replay`),
whose compiled form builds each thread's oracle once, where the written-out form builds it again
at each step. -/
theorem Reach.replay {p : Prog σ μ ε E C R M} {tk : σ → Ticks} (hT : p.TickLocal tk)
    {po : POrc} {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)} (h : Reach p po k₀ L k)
    (sched : List Nat) : Reach p (POrc.ofList (po.record tk k) sched) k₀ L k := by
  obtain ⟨ms, hm, rfl⟩ := h.moves
  exact (hm.replay hT sched).reach

/-- **A run without a fault from admitted controls is replayed at the answers its threads read**,
for a program whose threads read their oracles at counters of their own from the controls `ok`
admits (`Prog.TickLocalOn`). The pool oracle is written out as `POrc.ofList` of the recorded
answers, which is `POrc.replay` by definition; code that runs a replay calls `POrc.replay`
(`Reach.at_replay_on`), whose compiled form builds each thread's oracle once. -/
theorem Reach.replay_on {p : Prog σ μ ε E C R M} {tk : σ → Ticks} {ok : C → Prop}
    (hT : p.TickLocalOn tk ok) {po : POrc} {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)}
    (hk₀ : k₀.CtlOk ok) (h : Reach p po k₀ L k) (sched : List Nat) :
    Reach p (POrc.ofList (po.record tk k) sched) k₀ L k := by
  obtain ⟨ms, hm, rfl⟩ := h.moves
  exact (hm.orcBelow_on hT hk₀ fun _ _ _ hn => (Orc.replay_get_lt hn).symm).reach

/-- **The moves of a run without a fault are replayed at `POrc.replay`** of the answers its
threads read (`ReachMoves.replay` restated at the form that code running a replay calls). -/
theorem ReachMoves.at_replay {p : Prog σ μ ε E C R M} {tk : σ → Ticks} (hT : p.TickLocal tk)
    {po : POrc} {k₀ k : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))}
    (h : ReachMoves p po k₀ ms k) (sched : List Nat) :
    ReachMoves p (po.replay tk k sched) k₀ ms k :=
  h.replay hT sched

/-- **A run without a fault is replayed at `POrc.replay`** of the answers its threads read
(`Reach.replay` restated at the form that code running a replay calls). -/
theorem Reach.at_replay {p : Prog σ μ ε E C R M} {tk : σ → Ticks} (hT : p.TickLocal tk)
    {po : POrc} {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)} (h : Reach p po k₀ L k)
    (sched : List Nat) : Reach p (po.replay tk k sched) k₀ L k :=
  h.replay hT sched

/-- **A run without a fault from admitted controls is replayed at `POrc.replay`** of the answers
its threads read (`Reach.replay_on` restated at the form that code running a replay calls). -/
theorem Reach.at_replay_on {p : Prog σ μ ε E C R M} {tk : σ → Ticks} {ok : C → Prop}
    (hT : p.TickLocalOn tk ok) {po : POrc} {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)}
    (hk₀ : k₀.CtlOk ok) (h : Reach p po k₀ L k) (sched : List Nat) :
    Reach p (po.replay tk k sched) k₀ L k :=
  h.replay_on hT hk₀ sched

end FVM.Concurrency
