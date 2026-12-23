import FVM.Libraries.Concurrency.Pool.Basic

/-!
# Reachability and the scheduler-driven pool step

The runs of the pool of `Pool.Basic` (docs: pool, "Scheduling and the run"): reachability
under every interleaving with the trace emitted on the way (`Reach`), a move ending without and
with a fault (`MoveOk`, `MoveFault`), their inversions (`MoveOk.cases`: a running thread's step, a
join, a wake-up on a condition, the answer to a barrier request, or a detach; `MoveFault.err`: a
thread error comes from a running thread's step; `MoveFault.join`: a join fault comes from a step
that blocks on a join of itself, or from a join's wake-up or a detach on a thread that does not
exist or has been joined or detached already),
and the scheduler-driven pool step (`poolStep`: the oracle's answer `sched n` picks one of the
threads that can move, `Cfg.pick`; with none, the pool stops), its bounded iteration `runN`, whose
outcomes are reachable (`runN_sound`). The unbounded run is `Pool.Run`.

**A thread error stops the pool.** The move that ends in a thread's error is the pool's last
(`onMove`): the other threads are frozen where they are, and the run ends with the faulting
thread's id and error. This is truncation at the error. What follows UB is defined as the
faulting thread continuing arbitrarily, and truncation reports the same UB when the model of runs
is prefix-reachable (`PrefixReachableBy`) by a relation under which the pool's runs with a fault
are closed (`rules_coincide'`; docs: pool, "Truncation and arbitrary continuation"): a model
for which this fails (one that lets two threads each read a write the other makes after its own
read) needs the definition. The reaction to a fault is a parameter of the pool's reachability
(`PostUB`, `PostUB.Reach`, `Pool.PostUB`); `Reach`, `poolStep` and `run` are its `stop` case.
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## Reachability -/

/-- **A move that ends without a fault**: thread `i`'s move from `k` leaves `k'`, emitting `l`.
-/
def MoveOk (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) (i : Tid) (l : List (Ev E M))
    (k' : Cfg σ μ E C R) : Prop :=
  move p po k i = some (.ret l (.ok (), k'))

/-- **A move that ends in a fault**: thread `i`'s move from `k` ends in fault `f`, emitting `l`,
leaving `k'`. -/
def MoveFault (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) (i : Tid) (l : List (Ev E M))
    (f : Fault ε) (k' : Cfg σ μ E C R) : Prop :=
  move p po k i = some (.ret l (.error f, k'))

/-- Reachability under every interleaving, with the trace emitted on the way. -/
inductive Reach (p : Prog σ μ ε E C R M) (po : POrc) :
    Cfg σ μ E C R → List (Ev E M) → Cfg σ μ E C R → Prop where
  /-- every configuration reaches itself, emitting nothing -/
  | refl (k : Cfg σ μ E C R) : Reach p po k [] k
  /-- a reachable configuration, then one move of any thread that does not fault -/
  | tail {k₀ k k' : Cfg σ μ E C R} {l l' : List (Ev E M)} {i : Tid} :
      Reach p po k₀ l k → MoveOk p po k i l' k' → Reach p po k₀ (l ++ l') k'

/-- **The five kinds of move**: a running thread's step that ends without a fault, a blocked
thread's join of a finished thread neither joined nor detached before, a blocked thread's wake-up
on a predicate that holds, the answer to a blocked thread's barrier request or wait, or a blocked
thread's detach of a thread neither joined nor detached before. -/
inductive StepCase (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) (i : Tid) :
    List (Ev E M) → Cfg σ μ E C R → Prop where
  /-- a running thread's step ends without a fault; its events are its own, its memory events,
  then its spawn event -/
  | step {th : Thr σ μ E C R} {c : C} {l : List E} {nx : Next σ μ C R} {s' : σ} :
      k.get i = some th → th.status = .run c →
      (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l (.ok nx, s') →
      nx.fault (ε := ε) i = none →
      StepCase p po k i (tagEv i l ++ tagMem p i k.mem (p.L.get s') ++ nx.evs i th.next)
        (k.after p i th l s' nx)
  /-- a thread blocked on joining `t` resumes with `t`'s result, `t` finished and not joined (nor
  detached: `MoveOk.join_detached` gives that from the move) -/
  | join {th u : Thr σ μ E C R} {t : Tid} {f : R → C} {r : R} :
      k.get i = some th → th.status = .blocked (.join t f) → k.get t = some u →
      u.status = .done r → u.joined = false →
      StepCase p po k i [(i, .join t)] (k.wake i t th u (f r))
  /-- a thread blocked on a predicate that holds of the shared memory resumes, with no event -/
  | wake {th : Thr σ μ E C R} {q : μ → Bool} {c : C} :
      k.get i = some th → th.status = .blocked (.cond q c) → q k.mem = true →
      StepCase p po k i [] (k.unblock i th c)
  /-- a blocked thread's barrier request or wait is answered without a fault (`Cfg.barMove`) -/
  | bar {th : Thr σ μ E C R} {r : BarReq C} {l : List (Ev E M)} {k' : Cfg σ μ E C R} :
      k.get i = some th → th.status = .blocked (.bar r) →
      k.barMove (ε := ε) i th r = some (.ret l (.ok (), k')) → StepCase p po k i l k'
  /-- a thread blocked on a detach of `t` resumes, `t` existing, neither joined nor detached, and
  marked detached -/
  | detach {th u : Thr σ μ E C R} {t : Tid} {c : C} :
      k.get i = some th → th.status = .blocked (.detach t c) → k.get t = some u →
      u.joined = false → u.detached = false →
      StepCase p po k i [(i, .detach t)] (k.detachT i t th u c)

theorem MoveOk.cases {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : MoveOk p po k i l k') : StepCase p po k i l k' := by
  unfold MoveOk move at h
  cases hth : k.get i with
  | none => simp [hth] at h
  | some th =>
    simp only [hth] at h
    cases hst : th.status with
    | done r => simp [hst] at h
    | run c =>
      simp only [hst, Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₁ q =>
        rw [hr] at h
        obtain ⟨res, s'⟩ := q
        cases res with
        | error e => cases h
        | ok nx =>
          simp only [Cfg.answerT, Cfg.answer] at h
          split at h
          · cases h
          · rename_i hf; cases h; exact .step hth hst hr hf
    | blocked w =>
      simp only [hst] at h
      cases w with
      | join t f =>
        simp only [Cfg.resume] at h
        cases hu : k.get t with
        | none => simp [hu] at h
        | some u =>
          simp only [hu] at h
          cases hus : u.status with
          | run _ | blocked _ =>
            simp only [hus] at h
            split at h
            · cases h
            · split at h <;> cases h
          | done r =>
            simp only [hus] at h
            cases hj : u.joined
            · cases hd : u.detached
              · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                cases h; exact .join hth hst hu hus hj
              · simp [hj, hd] at h
            · simp [hj] at h
      | cond q c =>
        simp only [Cfg.resume] at h
        cases hq : q k.mem
        · simp [hq] at h
        · simp only [hq, ↓reduceIte, Option.some.injEq] at h
          cases h; exact .wake hth hst hq
      | bar r => exact .bar hth hst h
      | detach t c =>
        simp only [Cfg.resume] at h
        cases hu : k.get t with
        | none => simp [hu] at h
        | some u =>
          simp only [hu] at h
          cases hj : u.joined
          · cases hd : u.detached
            · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              cases h; exact .detach hth hst hu hj hd
            · simp [hj, hd] at h
          · simp [hj] at h

/-- **A join that does not fault joins a thread not detached** (`StepCase.join` names only that it
was not joined). -/
theorem MoveOk.join_detached {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {i : Tid} {l : List (Ev E M)} (h : MoveOk p po k i l k') {th u : Thr σ μ E C R} {t : Tid}
    {f : R → C} (hth : k.get i = some th) (hst : th.status = .blocked (.join t f))
    (hu : k.get t = some u) : u.detached = false := by
  unfold MoveOk move at h
  simp only [hth, hst, Cfg.resume, hu] at h
  cases hus : u.status with
  | run _ | blocked _ =>
    simp only [hus] at h
    split at h
    · cases h
    · split at h <;> cases h
  | done r => cases hj : u.joined <;> cases hd : u.detached <;> simp_all

theorem Next.fault_join {nx : Next σ μ C R} {i : Tid} {f : Fault ε}
    (h : nx.fault i = some f) : ∃ t, f = .join t .self := by
  cases nx with
  | block w =>
    cases w with
    | join t k =>
      simp only [Next.fault] at h
      split at h
      · cases h; exact ⟨t, rfl⟩
      · cases h
    | cond q c => simp [Next.fault] at h
    | bar r => simp [Next.fault] at h
    | detach t c => simp [Next.fault] at h
  | _ => simp [Next.fault] at h

/-- **A barrier move that faults** faults on the barrier it names, emits its `badBar` event, and
leaves the configuration as it was. -/
theorem Cfg.barMove_err {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {r : BarReq C}
    {l : List (Ev E M)} {f : Fault ε} (h : k.barMove i th r = some (.ret l (.error f, k'))) :
    ∃ b why, f = .bar b why ∧ l = [(i, .badBar b why)] ∧ k' = k := by
  cases r with
  | new n s g => simp [Cfg.barMove] at h
  | arrive b key c opt =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
    | some o =>
      simp only [hb] at h
      cases ha : o.arrive i (opt.arr key) with
      | error why => simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                     obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
      | ok o' => simp [ha] at h
  | phase b n c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp at h
      · split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
        · cases h
  | drop b kd c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
    | some o =>
      simp only [hb] at h
      cases ha : o.drop i with
      | error why => simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                     obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
      | ok o' => simp [ha] at h
  | test b sel g =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
    | some o =>
      simp only [hb] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
      · simp at h
  | free b c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
    | some o =>
      simp only [hb] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
      · simp at h
  | rdv q =>
    cases q with
    | new s g eo => simp [Cfg.barMove, Cfg.rdvMove] at h
    | meet r key ms v kd g =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      cases hb : k.rdv? r with
      | none => simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
      | some o =>
        simp only [hb] at h
        cases ha : o.meet i key ms v with
        | error why => simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                       obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
        | ok p => obtain ⟨o', n⟩ := p; simp [ha] at h
    | gathered r n _ g =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      cases hb : k.rdv? r with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        split at h
        · simp at h
        · split at h
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
          · cases h
    | quit r kd g =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      cases hb : k.rdv? r with
      | none => simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
      | some o =>
        simp only [hb] at h
        cases ha : o.quit i with
        | error why => simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                       obtain ⟨rfl, ⟨⟩, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩
        | ok o' => simp [ha] at h

/-- **A rendezvous move leaves the barriers as they were**, faulting or not. -/
theorem Cfg.rdvMove_bars {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {q : RdvReq C}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.rdvMove i th q = some (.ret l (res, k'))) : k'.bars = k.bars := by
  cases q <;> simp only [Cfg.rdvMove] at h <;> (repeat' split at h) <;> cases h <;> rfl

/-- **A rendezvous move emits one event of the moving thread**: a rendezvous event, or a fault of
the rendezvous it names. -/
theorem Cfg.rdvMove_ev {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {q : RdvReq C}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.rdvMove i th q = some (.ret l (res, k'))) :
    ∃ r, (∃ x, l = [(i, .rdv r x)]) ∨ ∃ why, l = [(i, .badBar r why)] := by
  cases q <;> simp only [Cfg.rdvMove] at h <;> (repeat' split at h) <;> cases h <;>
    first | exact ⟨_, .inl ⟨_, rfl⟩⟩ | exact ⟨_, .inr ⟨_, rfl⟩⟩

/-- **A rendezvous move leaves the memory as it was**, faulting or not. -/
theorem Cfg.rdvMove_mem {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {q : RdvReq C}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.rdvMove i th q = some (.ret l (res, k'))) : k'.mem = k.mem := by
  cases q <;> simp only [Cfg.rdvMove] at h <;> (repeat' split at h) <;> cases h <;> rfl

private theorem find?_map_setRdv (l : List Rdv) (o : Rdv) (r : Tid) :
    (l.map fun u => if u.id = o.id then o else u).find? (·.id == r) =
      if r = o.id then (l.find? (·.id == r)).map fun _ => o else l.find? (·.id == r) := by
  induction l with
  | nil => split <;> rfl
  | cons u l ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons, ih]
    by_cases hu : u.id = o.id
    · rw [ite_eq_left hu]
      by_cases hb : r = o.id
      · subst hb; simp [hu]
      · have h1 : (o.id == r) = false := beq_false_of_ne (Ne.symm hb)
        have h2 : (u.id == r) = false := by rw [hu]; exact h1
        simp only [h1, h2, ite_eq_right hb]
    · rw [ite_eq_right hu]
      by_cases hb : r = o.id
      · have h2 : (u.id == r) = false := beq_false_of_ne (by rw [hb]; exact hu)
        simp only [h2, ite_eq_left hb]
      · simp only [ite_eq_right hb]

/-- **Looking a rendezvous up after an update**: rendezvous `o.id` has the new object, if it
exists; every other rendezvous is unchanged. -/
theorem Cfg.rdv?_setRdv (k : Cfg σ μ E C R) (o : Rdv) (r : Tid) :
    (k.setRdv o).rdv? r = if r = o.id then (k.rdv? r).map fun _ => o else k.rdv? r :=
  find?_map_setRdv k.rdvs o r

/-- **The rendezvous objects after a rendezvous's creation**: those before, then the new one. -/
theorem Cfg.rdv?_createRdv (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (s : Bool) (c : C)
    (eo : Bool) (r : Tid) :
    (k.createRdv i th s c eo).rdv? r = (k.rdv? r).or ([Rdv.mk' th.next s eo].find? (·.id == r)) :=
  List.find?_append

/-- **The answer to a step leaves the rendezvous objects as they were.** -/
theorem Cfg.answer_rdvs {p : Prog σ μ ε E C R M} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l₀ : List E} {x : Except ε (Next σ μ C R) × σ}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.answer p i th l₀ x = .ret l (res, k₁)) :
    k₁.rdvs = k.rdvs := by
  obtain ⟨r, s₁⟩ := x
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; rfl
  | ok nx =>
    simp only [Cfg.answer] at h
    split at h <;> (simp only [T.ret.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; rfl)

/-- A detach keeps the rendezvous objects. -/
@[simp] theorem Cfg.detachT_rdvs (k : Cfg σ μ E C R) (i t : Tid) (th u : Thr σ μ E C R) (c : C) :
    (k.detachT i t th u c).rdvs = k.rdvs := by
  unfold Cfg.detachT; split <;> rfl

/-- The rendezvous found at an id has that id. -/
theorem Cfg.rdv?_id {k : Cfg σ μ E C R} {r : Tid} {o : Rdv} (h : k.rdv? r = some o) : o.id = r := by
  simpa using List.find?_some h

/-- Updating a thread keeps the rendezvous objects. -/
@[simp] theorem Cfg.rdv?_upd (k : Cfg σ μ E C R) (t : Tid) (th : Thr σ μ E C R) (r : Tid) :
    (k.upd t th).rdv? r = k.rdv? r := rfl

/-- **Whether a pool event is a barrier or rendezvous event**: a barrier's creation, an arrival, a
leave, a test, a drop, a free or a barrier fault; or a rendezvous event (`PoolEv.rdv`), answered as a
barrier request is. A rendezvous fault is a barrier fault (`PoolEv.badBar`). -/
def PoolEv.isBarOrRdv {E M : Type} : PoolEv E M → Bool
  | .newBar _ | .arrive _ _ _ _ | .leave _ _ _ | .test _ _ _ _ | .drop _ _ _ | .free _ | .badBar _ _
  | .rdv _ _ => true
  | _ => false

/-- **A barrier move that does not fault** emits one barrier event of the moving thread, leaves
the memory and every other thread as they were, and changes the moving thread's status only, or,
creating a barrier or a rendezvous, also counts the creation, whose id is the thread's next. -/
theorem Cfg.barMove_ok {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {r : BarReq C}
    {l : List (Ev E M)} (h : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k'))) :
    ∃ pe st, l = [(i, pe)] ∧ pe.isBarOrRdv = true ∧ k'.mem = k.mem ∧
      ((∀ b, pe ≠ .newBar b ∧ pe ≠ .rdv b .new) ∧
          k'.thr = (k.upd i { th with status := st }).thr ∨
        (pe = .newBar th.next ∨ pe = .rdv th.next .new) ∧
          k'.thr = (k.upd i { th with kids := th.kids + 1, status := st }).thr) := by
  cases r with
  | new n s f =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨_, _, rfl, rfl, rfl, .inr ⟨.inl rfl, rfl⟩⟩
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
        obtain ⟨rfl, -, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, rfl,
          .inl ⟨fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl⟩⟩
  | phase b n c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, rfl,
          .inl ⟨fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl⟩⟩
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
        obtain ⟨rfl, -, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, rfl,
          .inl ⟨fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl⟩⟩
  | test b sel f =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp at h
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, rfl,
        .inl ⟨fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl⟩⟩
  | free b c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp at h
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, rfl,
        .inl ⟨fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩, rfl⟩⟩
  | rdv q =>
    cases q with
    | new s f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, rfl, .inr ⟨.inr rfl, rfl⟩⟩
    | meet r key ms v kd f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      cases hb : k.rdv? r with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        cases ha : o.meet i key ms v with
        | error why => simp [ha] at h
        | ok p =>
          obtain ⟨o', n⟩ := p
          simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨_, _, rfl, rfl, rfl, .inl ⟨fun _ => ⟨fun h => (by cases h),
            fun h => (by cases h)⟩, rfl⟩⟩
    | gathered r n _ f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      cases hb : k.rdv? r with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨_, _, rfl, rfl, rfl, .inl ⟨fun _ => ⟨fun h => (by cases h),
            fun h => (by cases h)⟩, rfl⟩⟩
        · split at h
          · simp at h
          · cases h
    | quit r kd c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      cases hb : k.rdv? r with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        cases ha : o.quit i with
        | error why => simp [ha] at h
        | ok o' =>
          simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨_, _, rfl, rfl, rfl, .inl ⟨fun _ => ⟨fun h => (by cases h),
            fun h => (by cases h)⟩, rfl⟩⟩

/-- **After a barrier or rendezvous move**, every thread is as it was, runs, or is the moving
thread, waiting at a barrier or for a meeting. -/
theorem Cfg.barMove_ok_status {k k₁ : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    {q : BarReq C} {l : List (Ev E M)} (hth : k.get i = some th)
    (h : k.barMove (ε := ε) i th q = some (.ret l (.ok (), k₁))) {x : Tid} {th₁ : Thr σ μ E C R}
    (hx : k₁.get x = some th₁) :
    k.get x = some th₁ ∨ (∃ c, th₁.status = .run c) ∨
      (x = i ∧ ∃ r, th₁.status = .blocked (.bar r)) := by
  have hid := Cfg.get_id hth
  have upd : ∀ (k₂ : Cfg σ μ E C R) (th' : Thr σ μ E C R), th'.id = i → k₂.get = k.get →
      (k₂.upd i th').get x = some th₁ → k.get x = some th₁ ∨ (x = i ∧ th₁ = th') := by
    intro k₂ th' hid' hk hx'
    rw [Cfg.get_upd _ hid'] at hx'
    split at hx'
    · rename_i hxi
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hx'; exact .inr ⟨hxi, rfl⟩
    · rw [hk] at hx'; exact .inl hx'
  cases q with
  | new n s f =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    rcases upd k _ (by simpa using hid) rfl hx with h | ⟨-, rfl⟩
    · exact .inl h
    · exact .inr (.inl ⟨_, rfl⟩)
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
        rcases upd (k.setBar o') _ (by simpa using hid) rfl hx with h | ⟨hxi, rfl⟩
        · exact .inl h
        · cases hw : opt.wait
          · exact .inr (.inl ⟨c, ArrOpt.after_go hw _ _ _⟩)
          · exact .inr (.inr ⟨hxi, _, ArrOpt.after_wait hw _ _ _⟩)
  | phase b n c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        rcases upd k _ (by simpa using hid) rfl hx with h | ⟨-, rfl⟩
        · exact .inl h
        · exact .inr (.inl ⟨_, rfl⟩)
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
        rcases upd (k.setBar o') _ (by simpa using hid) rfl hx with h | ⟨-, rfl⟩
        · exact .inl h
        · exact .inr (.inl ⟨_, rfl⟩)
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
      rcases upd k _ (by simpa using hid) rfl hx with h | ⟨-, rfl⟩
      · exact .inl h
      · exact .inr (.inl ⟨_, rfl⟩)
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
      rcases upd k _ (by simpa using hid) rfl hx with h | ⟨-, rfl⟩
      · exact .inl h
      · exact .inr (.inl ⟨_, rfl⟩)
  | rdv q =>
    cases q with
    | new s f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      rcases upd k _ (by simpa using hid) rfl hx with h | ⟨-, rfl⟩
      · exact .inl h
      · exact .inr (.inl ⟨_, rfl⟩)
    | meet r key ms v kd f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      cases hb : k.rdv? r with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        cases ha : o.meet i key ms v with
        | error why => simp [ha] at h
        | ok p =>
          obtain ⟨o', n⟩ := p
          simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          rcases upd (k.setRdv o') _ (by simpa using hid) rfl hx with h | ⟨hxi, rfl⟩
          · exact .inl h
          · exact .inr (.inr ⟨hxi, _, rfl⟩)
    | gathered r n _ f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      cases hb : k.rdv? r with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          rcases upd k _ (by simpa using hid) rfl hx with h | ⟨-, rfl⟩
          · exact .inl h
          · exact .inr (.inl ⟨_, rfl⟩)
        · split at h
          · simp at h
          · cases h
    | quit r kd c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h
      cases hb : k.rdv? r with
      | none => simp [hb] at h
      | some o =>
        simp only [hb] at h
        cases ha : o.quit i with
        | error why => simp [ha] at h
        | ok o' =>
          simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          rcases upd (k.setRdv o') _ (by simpa using hid) rfl hx with h | ⟨-, rfl⟩
          · exact .inl h
          · exact .inr (.inl ⟨_, rfl⟩)

/-- **The pool is stuck** exactly when no thread can move by a rule other than the stuck rule. -/
theorem Cfg.stuck_iff (k : Cfg σ μ E C R) :
    k.stuck = true ↔ ∀ t u, k.get t = some u → k.live u.status = false := by
  unfold Cfg.stuck
  rw [List.all_eq_true]
  constructor
  · intro h t u hu
    have := h u (Cfg.get_mem hu)
    rw [show k.get u.id = some u by rw [Cfg.get_id hu]; exact hu] at this
    simpa using this
  · intro h th _
    cases hg : k.get th.id with
    | none => rfl
    | some u => simpa using h _ u hg

theorem Cfg.get_of_thr {k k' : Cfg σ μ E C R} (h : k'.thr = k.thr) (t : Tid) :
    k'.get t = k.get t := by
  simp [Cfg.get, h]

theorem Cfg.has_of_thr {k k' : Cfg σ μ E C R} (h : k'.thr = k.thr) (t : Tid) :
    k'.has t = k.has t := by
  simp [Cfg.has, Cfg.get_of_thr h]

/-- **A thread error comes from a running thread's step** that ended in that error. -/
theorem MoveFault.err {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {e : ε} (h : MoveFault p po k i l (.err e) k') :
    ∃ th c l₁ s', k.get i = some th ∧ th.status = .run c ∧
      (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₁ (.error e, s') := by
  unfold MoveFault move at h
  cases hth : k.get i with
  | none => simp [hth] at h
  | some th =>
    simp only [hth] at h
    cases hst : th.status with
    | done r => simp [hst] at h
    | run c =>
      simp only [hst, Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₁ q =>
        rw [hr] at h
        obtain ⟨res, s'⟩ := q
        cases res with
        | error e' =>
          simp only [Cfg.answerT, Cfg.answer] at h
          cases h; exact ⟨th, c, l₁, s', rfl, hst, hr⟩
        | ok nx =>
          simp only [Cfg.answerT, Cfg.answer] at h
          split at h
          · rename_i f hf
            obtain ⟨t, rfl⟩ := Next.fault_join hf
            cases h
          · cases h
    | blocked w =>
      simp only [hst] at h
      cases w with
      | join t f =>
        simp only [Cfg.resume] at h
        cases hu : k.get t with
        | none => simp [hu] at h
        | some u =>
          simp only [hu] at h
          cases hus : u.status with
          | run _ | blocked _ =>
            simp only [hus] at h
            split at h
            · cases h
            · split at h <;> cases h
          | done r =>
            simp only [hus] at h
            cases hj : u.joined <;> cases hd : u.detached <;> simp [hj, hd] at h
      | cond q c =>
        simp only [Cfg.resume] at h
        cases hq : q k.mem <;> simp [hq] at h
      | bar r =>
        obtain ⟨_, _, hf, -⟩ := Cfg.barMove_err (h : k.barMove i th r = _)
        cases hf
      | detach t c =>
        simp only [Cfg.resume] at h
        cases hu : k.get t with
        | none => simp [hu] at h
        | some u =>
          simp only [hu] at h
          cases hj : u.joined <;> cases hd : u.detached <;> simp [hj, hd] at h

/-- **A step's join fault is a join of the stepping thread itself**: a step's end `nx` that the pool
faults on as a join of `t` (`Next.fault`) blocks on a join of `t`, and `t` is the stepping thread
`i`. -/
theorem Next.fault_eq_some {nx : Next σ μ C R} {i t : Tid} {why : JoinFail}
    (h : nx.fault (ε := ε) i = some (.join t why)) :
    ∃ f, nx = .block (.join t f) ∧ t = i := by
  cases nx with
  | block w =>
    cases w with
    | join t' f =>
      simp only [Next.fault] at h
      split at h
      · cases h; exact ⟨f, rfl, by assumption⟩
      · cases h
    | cond q c => simp [Next.fault] at h
    | bar r => simp [Next.fault] at h
    | detach t c => simp [Next.fault] at h
  | _ => simp [Next.fault] at h

/-- **A join fault** comes from a running thread's step that blocks on a join of itself, or from a
blocked thread's join wake-up or detach on a thread that does not exist or has been joined or
detached already, or a join wake-up on a thread that has not finished while another thread waits
to join it too (`Cfg.joinPending`); either way its last event is the failed join, which `Fault.evs`
adds after a step's events and `Cfg.resume` emits for a wake-up or a detach, and a wake-up or a
detach leaves
the configuration as it was. The failed join's reason is the fault's (`MoveFault.join_why`). -/
theorem MoveFault.join {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {t : Tid} {why : JoinFail} (h : MoveFault p po k i l (.join t why) k') :
    (∃ th c l₁ s' f, k.get i = some th ∧ th.status = .run c ∧
      (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₁ (.ok (.block (.join t f)), s') ∧
      t = i ∧
      l = tagEv i l₁ ++ tagMem p i k.mem (p.L.get s') ++ [(i, .badJoin t .self)] ∧
      k' = k.save p i th l₁ s' th.status) ∨
    (∃ th, k.get i = some th ∧
      ((∃ f, th.status = .blocked (.join t f)) ∨ ∃ c, th.status = .blocked (.detach t c)) ∧
      ((k.get t = none ∧ l = [(i, .badJoin t .absent)]) ∨
        (∃ u, k.get t = some u ∧ u.joined = true ∧ l = [(i, .badJoin t .joined)]) ∨
        (∃ u, k.get t = some u ∧ u.detached = true ∧ l = [(i, .badJoin t .detached)]) ∨
        (∃ u, k.get t = some u ∧ u.detached = false ∧ (∀ r, u.status ≠ .done r) ∧
          k.joinPending t = true ∧ l = [(i, .badJoin t .pending)])) ∧
      k' = k) := by
  unfold MoveFault move at h
  cases hth : k.get i with
  | none => simp [hth] at h
  | some th =>
    simp only [hth] at h
    cases hst : th.status with
    | done r => simp [hst] at h
    | run c =>
      simp only [hst, Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₁ q =>
        rw [hr] at h
        obtain ⟨res, s'⟩ := q
        cases res with
        | error e => simp only [Cfg.answerT, Cfg.answer] at h; cases h
        | ok nx =>
          simp only [Cfg.answerT, Cfg.answer] at h
          split at h
          · rename_i f hf
            cases h
            obtain ⟨g, rfl, hbad⟩ := Next.fault_eq_some hf
            exact .inl ⟨th, c, l₁, s', g, rfl, hst, hr, hbad, rfl, rfl⟩
          · cases h
    | blocked w =>
      simp only [hst] at h
      cases w with
      | join t' f =>
        simp only [Cfg.resume] at h
        cases hu : k.get t' with
        | none =>
          simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq, Except.error.injEq,
            Fault.join.injEq] at h
          obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
          subst hl ht hw hk
          exact .inr ⟨th, rfl, .inl ⟨f, hst⟩, .inl ⟨hu, rfl⟩, rfl⟩
        | some u =>
          simp only [hu] at h
          cases hus : u.status with
          | done r =>
            simp only [hus] at h
            cases hj : u.joined
            · cases hd : u.detached
              · simp [hj, hd] at h
              · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  T.ret.injEq, Prod.mk.injEq, Except.error.injEq, Fault.join.injEq] at h
                obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
                subst hl ht hw hk
                exact .inr ⟨th, rfl, .inl ⟨f, hst⟩, .inr (.inr (.inl ⟨u, hu, hd, rfl⟩)),
                  rfl⟩
            · simp only [hj, ite_true, Option.some.injEq, T.ret.injEq, Prod.mk.injEq,
                Except.error.injEq, Fault.join.injEq] at h
              obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
              subst hl ht hw hk
              exact .inr ⟨th, rfl, .inl ⟨f, hst⟩, .inr (.inl ⟨u, hu, hj, rfl⟩), rfl⟩
          | run _ | blocked _ =>
            simp only [hus] at h
            cases hd : u.detached
            · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
              cases hp : k.joinPending t'
              · simp [hp] at h
              · simp only [hp, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq,
                  Except.error.injEq, Fault.join.injEq] at h
                obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
                subst hl ht hw hk
                have hnd : ∀ r, u.status ≠ .done r := by intro r hr; rw [hus] at hr; cases hr
                exact .inr ⟨th, rfl, .inl ⟨f, hst⟩,
                  .inr (.inr (.inr ⟨u, hu, hd, hnd, hp, rfl⟩)), rfl⟩
            · simp only [hd, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq,
                Except.error.injEq, Fault.join.injEq] at h
              obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
              subst hl ht hw hk
              exact .inr ⟨th, rfl, .inl ⟨f, hst⟩, .inr (.inr (.inl ⟨u, hu, hd, rfl⟩)),
                rfl⟩
      | cond q c =>
        simp only [Cfg.resume] at h
        cases hq : q k.mem <;> simp [hq] at h
      | bar r =>
        obtain ⟨_, _, hf, -⟩ := Cfg.barMove_err (h : k.barMove i th r = _)
        cases hf
      | detach t' c =>
        simp only [Cfg.resume] at h
        cases hu : k.get t' with
        | none =>
          simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq, Except.error.injEq,
            Fault.join.injEq] at h
          obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
          subst hl ht hw hk
          exact .inr ⟨th, rfl, .inr ⟨c, hst⟩, .inl ⟨hu, rfl⟩, rfl⟩
        | some u =>
          simp only [hu] at h
          cases hj : u.joined
          · cases hd : u.detached
            · simp [hj, hd] at h
            · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                T.ret.injEq, Prod.mk.injEq, Except.error.injEq, Fault.join.injEq] at h
              obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
              subst hl ht hw hk
              exact .inr ⟨th, rfl, .inr ⟨c, hst⟩, .inr (.inr (.inl ⟨u, hu, hd, rfl⟩)),
                rfl⟩
          · simp only [hj, ite_true, Option.some.injEq, T.ret.injEq, Prod.mk.injEq,
              Except.error.injEq, Fault.join.injEq] at h
            obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
            subst hl ht hw hk
            exact .inr ⟨th, rfl, .inr ⟨c, hst⟩, .inr (.inl ⟨u, hu, hj, rfl⟩), rfl⟩

/-- **A join fault's reason is its last event's**: a move of thread `i` that faults on a join of `t`
for the reason `why` ends with the failed join `(i, .badJoin t why)`, a step's (whose fault is a
join of itself, `.self`, `Next.fault_eq_some`) as a wake-up's or a detach's (`Cfg.resume`). -/
theorem MoveFault.join_why {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {t : Tid} {why : JoinFail} (h : MoveFault p po k i l (.join t why) k') :
    l.getLast? = some (i, .badJoin t why) := by
  unfold MoveFault move at h
  cases hth : k.get i with
  | none => simp [hth] at h
  | some th =>
    simp only [hth] at h
    cases hst : th.status with
    | done r => simp [hst] at h
    | run c =>
      simp only [hst, Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₁ q =>
        rw [hr] at h
        obtain ⟨res, s'⟩ := q
        cases res with
        | error e => simp only [Cfg.answerT, Cfg.answer] at h; cases h
        | ok nx =>
          simp only [Cfg.answerT, Cfg.answer] at h
          split at h
          · rename_i f hf
            cases h
            obtain ⟨g, rfl, hbad⟩ := Next.fault_eq_some hf
            subst hbad
            simp [Next.fault] at hf
            subst hf
            simp [Fault.evs]
          · cases h
    | blocked w =>
      simp only [hst] at h
      cases w with
      | join t' f =>
        simp only [Cfg.resume] at h
        cases hu : k.get t' with
        | none =>
          simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq, Except.error.injEq,
            Fault.join.injEq] at h
          obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
          subst hl ht hw hk
          rfl
        | some u =>
          simp only [hu] at h
          cases hus : u.status with
          | done r =>
            simp only [hus] at h
            cases hj : u.joined
            · cases hd : u.detached
              · simp [hj, hd] at h
              · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  T.ret.injEq, Prod.mk.injEq, Except.error.injEq, Fault.join.injEq] at h
                obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
                subst hl ht hw hk
                rfl
            · simp only [hj, ite_true, Option.some.injEq, T.ret.injEq, Prod.mk.injEq,
                Except.error.injEq, Fault.join.injEq] at h
              obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
              subst hl ht hw hk
              rfl
          | run _ | blocked _ =>
            simp only [hus] at h
            cases hd : u.detached
            · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
              cases hp : k.joinPending t'
              · simp [hp] at h
              · simp only [hp, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq,
                  Except.error.injEq, Fault.join.injEq] at h
                obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
                subst hl ht hw hk
                rfl
            · simp only [hd, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq,
                Except.error.injEq, Fault.join.injEq] at h
              obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
              subst hl ht hw hk
              rfl
      | cond q c =>
        simp only [Cfg.resume] at h
        cases hq : q k.mem <;> simp [hq] at h
      | bar r =>
        obtain ⟨_, _, hf, -⟩ := Cfg.barMove_err (h : k.barMove i th r = _)
        cases hf
      | detach t' c =>
        simp only [Cfg.resume] at h
        cases hu : k.get t' with
        | none =>
          simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq, Except.error.injEq,
            Fault.join.injEq] at h
          obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
          subst hl ht hw hk
          rfl
        | some u =>
          simp only [hu] at h
          cases hj : u.joined
          · cases hd : u.detached
            · simp [hj, hd] at h
            · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                T.ret.injEq, Prod.mk.injEq, Except.error.injEq, Fault.join.injEq] at h
              obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
              subst hl ht hw hk
              rfl
          · simp only [hj, ite_true, Option.some.injEq, T.ret.injEq, Prod.mk.injEq,
              Except.error.injEq, Fault.join.injEq] at h
            obtain ⟨hl, ⟨ht, hw⟩, hk⟩ := h
            subst hl ht hw hk
            rfl

/-- **A barrier or rendezvous fault** comes from a blocked thread's barrier or rendezvous request
or wait (`Cfg.barMove`): its one event is the fault's, and it leaves the configuration as it was. -/
theorem MoveFault.bar {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {b : Tid} {why : BarFail} (h : MoveFault p po k i l (.bar b why) k') :
    ∃ th r, k.get i = some th ∧ th.status = .blocked (.bar r) ∧
      k.barMove (ε := ε) i th r = some (.ret l (.error (.bar b why), k')) ∧
      l = [(i, .badBar b why)] ∧ k' = k := by
  unfold MoveFault move at h
  cases hth : k.get i with
  | none => simp [hth] at h
  | some th =>
    simp only [hth] at h
    cases hst : th.status with
    | done r => simp [hst] at h
    | run c =>
      simp only [hst, Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₁ q =>
        rw [hr] at h
        obtain ⟨res, s'⟩ := q
        cases res with
        | error e => simp only [Cfg.answerT, Cfg.answer] at h; cases h
        | ok nx =>
          simp only [Cfg.answerT, Cfg.answer] at h
          split at h
          · rename_i f hf
            obtain ⟨t, rfl⟩ := Next.fault_join hf
            cases h
          · cases h
    | blocked w =>
      simp only [hst] at h
      cases w with
      | join t' f =>
        simp only [Cfg.resume] at h
        cases hu : k.get t' with
        | none => simp [hu] at h
        | some u =>
          simp only [hu] at h
          cases hus : u.status with
          | run _ | blocked _ =>
            simp only [hus] at h
            split at h
            · cases h
            · split at h <;> cases h
          | done r =>
            simp only [hus] at h
            cases hj : u.joined <;> cases hd : u.detached <;> simp [hj, hd] at h
      | cond q c =>
        simp only [Cfg.resume] at h
        cases hq : q k.mem <;> simp [hq] at h
      | bar r =>
        have h' : k.barMove i th r = _ := h
        obtain ⟨_, _, hf, hl, rfl⟩ := Cfg.barMove_err h'
        cases hf
        exact ⟨th, r, rfl, hst, h', hl, rfl⟩
      | detach t c =>
        simp only [Cfg.resume] at h
        cases hu : k.get t with
        | none => simp [hu] at h
        | some u =>
          simp only [hu] at h
          cases hj : u.joined <;> cases hd : u.detached <;> simp [hj, hd] at h

theorem Reach.trans {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k₁ k₂ : Cfg σ μ E C R}
    {l₁ l₂ : List (Ev E M)} (h₁ : Reach p po k₀ l₁ k₁) (h₂ : Reach p po k₁ l₂ k₂) :
    Reach p po k₀ (l₁ ++ l₂) k₂ := by
  induction h₂ with
  | refl => simpa using h₁
  | tail _ hs ih => rw [← List.append_assoc]; exact .tail ih hs

theorem Reach.single {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : MoveOk p po k i l k') : Reach p po k l k' := by
  simpa using Reach.tail (.refl k) h

/-! ## The scheduler-driven run -/

/-- How a pool run ends: `.ok ()` when no thread can move (every thread finished, or a deadlock),
or the fault of thread `i`; with the configuration then. -/
abbrev Out (σ μ ε E C R : Type) := Except (Tid × Fault ε) Unit × Cfg σ μ E C R

/-- Where a move by thread `i` leads, from pool step `n`: on; or the end, when no thread can move
any more or with the move's fault. Stopping in the step that leaves no thread able to move keeps a
pool of one thread in lockstep with it (`Pool.Single`). -/
def onMove (n : Nat) (i : Tid) : Except (Fault ε) Unit × Cfg σ μ E C R →
    (Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R
  | (.ok (), k') => if k'.readyList.isEmpty then .inr (.ok (), k') else .inl (n + 1, k')
  | (.error f, k') => .inr (.error (i, f), k')

/-- **Pool step `n`** from `k`: the scheduler's answer `sched n` picks a ready thread, which
moves; with no ready thread the pool stops. -/
def poolStep (p : Prog σ μ ε E C R M) (po : POrc) :
    Nat × Cfg σ μ E C R → T (Ev E M) ((Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R)
  | (n, k) =>
    match k.pick (po.sched n) with
    | none => .ret [] (.inr (.ok (), k))
    | some i =>
      match move p po k i with
      | none => .ret [] (.inr (.ok (), k))
      | some x => onMove n i <$> x

/-- At most `n` pool steps from `x`: still going at a step index and configuration, or ended
(`iterN`, the iteration layer's `n` steps of a loop). -/
abbrev runN (p : Prog σ μ ε E C R M) (po : POrc) :
    Nat → Nat × Cfg σ μ E C R → T (Ev E M) ((Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R) :=
  iterN (poolStep p po)

/-- No pool step: still going at `x`. -/
theorem runN_zero (p : Prog σ μ ε E C R M) (po : POrc) (x : Nat × Cfg σ μ E C R) :
    runN p po 0 x = .ret [] (.inl x) := rfl

/-- One more pool step after the first `n`, unless they ended (`iterN_succ'`). -/
theorem runN_succ (p : Prog σ μ ε E C R M) (po : POrc) (n : Nat) (x : Nat × Cfg σ μ E C R) :
    runN p po (n + 1) x = (runN p po n x >>= fun
      | .inl y => poolStep p po y
      | .inr o => .ret [] (.inr o)) := by
  unfold runN; rw [iterN_succ']; congr 1; funext r; cases r <;> rfl

/-- What a pool-step result says about reachability from `k₀`, reached with `l₀`. -/
def StepResultSound (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) (l₀ : List (Ev E M)) :
    List (Ev E M) → (Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R → Prop
  | l, .inl (_, k) => Reach p po k₀ (l₀ ++ l) k
  | l, .inr (.ok (), k) => Reach p po k₀ (l₀ ++ l) k ∧ k.readyList = []
  | l, .inr (.error (i, f), k') =>
    ∃ k l₁ l₂, Reach p po k₀ l₁ k ∧ MoveFault p po k i l₂ f k' ∧ l₀ ++ l = l₁ ++ l₂

theorem poolStep_sound {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l₀ l : List (Ev E M)} {n : Nat} {r : (Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R}
    (hk : Reach p po k₀ l₀ k) (h : poolStep p po (n, k) = .ret l r) :
    StepResultSound p po k₀ l₀ l r := by
  cases hp : k.pick (po.sched n) with
  | none =>
    simp only [poolStep, hp] at h
    cases h; exact ⟨by simpa using hk, pick_eq_none.mp hp⟩
  | some i =>
    cases hm : move p po k i with
    | none =>
      have := move_isSome p po k i
      rw [hm, pick_ready hp] at this
      cases this
    | some x =>
      simp only [poolStep, hp, hm] at h
      cases x with
      | div s => cases h
      | ret l' q =>
        rw [T.map_ret] at h
        cases h
        obtain ⟨res, k'⟩ := q
        cases res with
        | ok u =>
          simp only [onMove]
          split
          · rename_i he; exact ⟨hk.tail hm, List.isEmpty_iff.mp he⟩
          · exact hk.tail hm
        | error f => exact ⟨k, l₀, _, hk, hm, rfl⟩

theorem StepResultSound.shift {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    {l₀ l : List (Ev E M)} {r : (Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R}
    (h : StepResultSound p po k₀ l₀ l r) : StepResultSound p po k₀ [] (l₀ ++ l) r := by
  rcases r with ⟨_, k⟩ | ⟨⟨⟩ | ⟨i, f⟩, k⟩ <;> simpa [StepResultSound] using h

/-- **Every scheduler-driven outcome is reachable**: a configuration it is at is reached with the
run's trace; a stop is at a reachable configuration where no thread can move; a fault is a
reachable configuration's fault. -/
theorem runN_sound (p : Prog σ μ ε E C R M) (po : POrc) (k₀ : Cfg σ μ E C R) (j : Nat) :
    ∀ n l r, runN p po n (j, k₀) = .ret l r → StepResultSound p po k₀ [] l r := by
  intro n
  induction n with
  | zero => intro l r h; cases h; exact .refl _
  | succ n ih =>
    intro l r h
    rw [runN_succ] at h
    cases hn : runN p po n (j, k₀) with
    | div s => rw [hn] at h; cases h
    | ret l₁ r₁ =>
      rw [hn, T.ret_bind] at h
      have h₁ := ih l₁ r₁ hn
      cases r₁ with
      | inl y =>
        obtain ⟨n', k⟩ := y
        dsimp only at h
        cases hs : poolStep p po (n', k) with
        | div s => rw [hs] at h; cases h
        | ret l₂ r₂ =>
          rw [hs, T.prepend_ret] at h
          cases h
          exact (poolStep_sound (l₀ := l₁) (by simpa [StepResultSound] using h₁) hs).shift
      | inr o =>
        dsimp only at h
        rw [T.prepend_ret] at h
        cases h
        simpa using h₁

end FVM.Concurrency
