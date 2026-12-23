import FVM.Libraries.Concurrency.Pool.Shape

/-!
# What the log before an event says about barriers

The barrier properties of a pool run's log, on the shape of `Pool.Shape` (docs: pool, "The
shape of a run log").

A run of a program that never requests a barrier (`Prog.NoBarReq`), from a start where no thread
waits at one (`Cfg.NoBarWait`), has no barrier event (`NoBar`, `Reach.noBar`,
`PostUB.FaultRun.stop_noBar`); under arbitrary continuation a faulted thread may create a barrier
(`PostUB.Reach.arb_newBar`). A program never requests a barrier when its step function never returns
a barrier request (`Next.NoBarReq`, `Prog.NoBarReq.of_rets`). A run that ends at its first fault
does not end in a barrier fault (`PostUB.FaultRun.stop_not_bar`); under arbitrary continuation, a thread
that has not faulted never waits at a barrier either, so it never faults on one: `Pool.Blind` proves
it (`PostUB.Reach.noBarWait`) and derives from it the condition its closures ask for
(`NoPoolEndAfterUB.of_noBarReq`).

Two more hold under truncation and arbitrary continuation alike. **Arrivals before leaves**: every
run logs each arrival at a phase of a barrier, and each drop during it, before every leave of that
phase and every test that found it completed, which leaves it as a wait does (`ArrivesFirst`,
`PostUB.Reach.arriveInv`, `Reach.arrivesFirst`, `PostUB.FaultRun.arrivesFirst`), from any start;
and each drop before every leave of a later phase too, so before the leaves of the first phase it
counts in (`DropsFirst`, `Reach.dropsFirst`). The invariant (`ArriveInv`) adds to `ArrivesFirst`
and `DropsFirst` that every leave and every true test in the log is of a phase its barrier's object
has completed; it holds because a phase never reopens, a test answers
true only of a completed phase (`Bar.testDone_lt`), an arrival is at the object's current phase, and
a drop at that phase or, by a member that arrived in it, the next one (`Bar.dropPhase`). **Barrier
ids are no thread's**: from a start that agrees with the empty log and whose barriers' ids are fresh
(`Cfg.BarIdsOk`, which the start's configuration meets, `Cfg.init_barIdsOk`), every move keeps no
thread at a barrier's id and no thread's child still to come at a barrier's id or an ancestor of one
(`PostUB.Reach.barIdsOk`), since a spawn and a barrier's creation both take the creator's next id.
So along a run from the start, no thread has a barrier's id (`Cfg.BarIdsOk.get_none`,
`PostUB.Reach.get_none_of_bar`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

variable {k₀ : Cfg σ μ E C R}

/-! ## Programs that make no barrier request -/

section NoBarReq

/-- **A program that makes no barrier or rendezvous request**: no step ends blocked on a barrier
request, of which a rendezvous request is one case (`BarReq.rdv`). -/
def Prog.NoBarReq (p : Prog σ μ ε E C R M) : Prop :=
  ∀ i c o s l nx s', (p.step i c).run o s = .ret l (.ok nx, s') → ∀ q, nx ≠ .block (.bar q)

/-- **A step's end that is no barrier request.** -/
def Next.NoBarReq (nx : Next σ μ C R) : Prop := ∀ q, nx ≠ .block (.bar q)

/-- **A program whose steps return no barrier request never requests a barrier**: what each step
returns on a halting run (`Rets`), at every thread and control, is no barrier request. It reads
the step function only, whatever the program's lens, memory-event hook and classifier. -/
theorem Prog.NoBarReq.of_rets {p : Prog σ μ ε E C R M}
    (h : ∀ i c, Rets Next.NoBarReq (p.step i c)) : p.NoBarReq :=
  fun i c o s l nx s' hr => h i c o s l nx s' hr

/-- **No thread waits at a barrier.** -/
def Cfg.NoBarWait (k : Cfg σ μ E C R) : Prop :=
  ∀ t th, k.get t = some th → ∀ q, th.status ≠ .blocked (.bar q)

theorem Cfg.init_noBarWait (m : μ) (s₀ : σ) (c₀ : C) :
    (Cfg.init (R := R) (E := E) m s₀ c₀).NoBarWait := fun t th h q hq => by
  simp only [Cfg.init, Cfg.get, List.find?_cons, List.find?_nil] at h
  split at h <;> cases h
  cases hq

/-- **A move of a program that never requests a barrier** keeps no thread at a barrier and emits
no barrier event. -/
theorem StepCase.noBar {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (hp : p.NoBarReq) (h : StepCase p po k i l k') (hk : k.NoBarWait) :
    k'.NoBarWait ∧ NoBar l := by
  cases h with
  | @step th c l₁ nx s' hth hst hrun _ =>
    have hnx := hp i c _ _ _ _ _ hrun
    refine ⟨fun t u h q hq => ?_, fun e he => ?_⟩
    · rw [Cfg.get_after p k hth] at h
      split at h
      · cases h
        cases nx with
        | block w => simp only [Next.status, Status.blocked.injEq] at hq; subst hq; exact hnx q rfl
        | _ => simp [Next.status] at hq
      · cases hg : k.get t with
        | some v => rw [hg] at h; cases h; exact hk t _ hg q hq
        | none =>
          rw [hg, Option.none_or] at h
          obtain ⟨-, hm⟩ := Next.find?_child h
          cases nx <;> simp [Next.child] at hm
          subst hm; cases hq
    · rcases List.mem_append.mp he with he | he
      · exact (ownEvs_tag (M := M) p i l₁ k.mem (p.L.get s')).noBar e he
      · cases nx <;> simp [Next.evs] at he; subst he; rfl
  | @join th u t f r hth hst hu hus _ =>
    refine ⟨fun t' v h q hq => ?_, fun e he => ?_⟩
    · rw [Cfg.get_wake k _ hth hu (join_ne hth hst hu hus)] at h
      split at h
      · cases h; cases hq
      · split at h
        · cases h; rw [hus] at hq; cases hq
        · exact hk t' v h q hq
    · simp only [List.mem_singleton] at he; subst he; rfl
  | @wake th q c hth _ _ =>
    refine ⟨fun t' v h q' hq => ?_, fun e he => by cases he⟩
    rw [Cfg.get_unblock k _ hth] at h
    split at h
    · cases h; cases hq
    · exact hk t' v h q' hq
  | @detach th u t c hth hst hu _ _ =>
    refine ⟨fun t' v h q hq => ?_, fun e he => ?_⟩
    · rw [Cfg.get_detachT k _ hth hu] at h
      split at h
      · cases h; cases hq
      · split at h
        · cases h; exact hk t u hu q hq
        · exact hk t' v h q hq
    · simp only [List.mem_singleton] at he; subst he; rfl
  | bar hth hst _ => exact absurd hst (hk _ _ hth _)

/-- **A run of a program that never requests a barrier**, from a start where no thread waits at a
barrier, has no barrier event, and leaves no thread at a barrier. -/
theorem Reach.noBar {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {L : List (Ev E M)} (hp : p.NoBarReq) (h : Reach p po k₀ L k) (h0 : k₀.NoBarWait) :
    k.NoBarWait ∧ NoBar L := by
  induction h with
  | refl => exact ⟨h0, fun _ h => by cases h⟩
  | tail _ hs ih =>
    obtain ⟨hk, hL⟩ := ih
    obtain ⟨hk', hl⟩ := hs.cases.noBar hp hk
    exact ⟨hk', fun e he => (List.mem_append.mp he).elim (hL e) (hl e)⟩

/-- **A move from a configuration where no thread waits at a barrier** (`Cfg.NoBarWait`) **emits
no barrier event**, faulting or not. -/
theorem move_noBar {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} {res : Except (Fault ε) Unit} (hk : k.NoBarWait)
    (hm : move p po k i = some (.ret l (res, k'))) : NoBar l := by
  unfold move at hm
  cases hth : k.get i with
  | none => simp [hth] at hm
  | some th =>
    simp only [hth] at hm
    cases hst : th.status with
    | done r => simp [hst] at hm
    | run c =>
      simp only [hst, Option.some.injEq] at hm
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at hm; cases hm
      | ret l₁ q =>
        rw [hr] at hm
        obtain ⟨r, s'⟩ := q
        exact (answer_badJoins p hm).2
    | blocked w =>
      simp only [hst] at hm
      cases w with
      | bar q => exact absurd hst (hk _ _ hth q)
      | join t f =>
        simp only [Cfg.resume] at hm
        intro e he
        cases hu : k.get t with
        | none =>
          simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -, -⟩ := hm
          simp only [List.mem_singleton] at he; subst he; rfl
        | some u =>
          simp only [hu] at hm
          cases hus : u.status with
          | run _ | blocked _ =>
            simp only [hus] at hm
            split at hm
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, -, -⟩ := hm; simp only [List.mem_singleton] at he; subst he; rfl
            · split at hm
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
                obtain ⟨rfl, -, -⟩ := hm; simp only [List.mem_singleton] at he; subst he; rfl
              · cases hm
          | done v =>
            simp only [hus] at hm
            repeat' split at hm
            all_goals
              (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
               obtain ⟨rfl, -, -⟩ := hm; simp only [List.mem_singleton] at he; subst he; rfl)
      | detach t c =>
        simp only [Cfg.resume] at hm
        intro e he
        repeat' split at hm
        all_goals
          (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
           obtain ⟨rfl, -, -⟩ := hm; simp only [List.mem_singleton] at he; subst he; rfl)
      | cond q c =>
        simp only [Cfg.resume] at hm
        split at hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -, -⟩ := hm
          intro e he; cases he
        · cases hm

/-- **A run of a program that never requests a barrier, ended at its first fault, has no barrier
event**, from a start where no thread waits at a barrier (`Cfg.NoBarWait`). -/
theorem PostUB.FaultRun.stop_noBar {p : Prog σ μ ε E C R M} {po : POrc} {L : List (Ev E M)} {i : Tid}
    {f : Fault ε} (hp : p.NoBarReq) (h : PostUB.FaultRun .stop p po k₀ L i f) (h0 : k₀.NoBarWait) :
    NoBar L := by
  obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
  obtain ⟨hk, hL⟩ := hr.noBar hp h0
  exact fun e he' => (List.mem_append.mp he').elim (hL e) (move_noBar hk he e)

/-- **A run of a program that never requests a barrier, ended at its first fault, does not end in
a barrier fault**, from a start where no thread waits at a barrier: no thread of the run waits at
one (`Reach.noBar`), and a barrier fault is the move of a thread waiting at one
(`MoveFault.bar`). -/
theorem PostUB.FaultRun.stop_not_bar {p : Prog σ μ ε E C R M} {po : POrc} {L : List (Ev E M)} {i b : Tid}
    {why : BarFail} (hp : p.NoBarReq) (h : PostUB.FaultRun .stop p po k₀ L i (.bar b why))
    (h0 : k₀.NoBarWait) : False := by
  obtain ⟨l, k, l', k', hr, he, -⟩ := h
  obtain ⟨th, r, hth, hst, -⟩ := he.bar
  exact (hr.noBar hp h0).1 i th hth r hst

end NoBarReq

/-! ## What arbitrary continuation adds -/

/-- **A faulted thread may create a barrier**: under arbitrary continuation, a thread that has
faulted and not finished may end a step blocked on a barrier creation, which the pool then answers
with a `newBar` event, when the memory-event hook emits nothing for a memory left as it was
(`hext`). The fault must be one `PostUB.Reach .arb` took, so of kind `ub` (`PostUB.Reach.kind_ub`); a
fault of another kind ends the run (`PostUB.FaultRun.arb_end`). So, for every such program with a reachable
fault of kind `ub`, the runs with a fault under `arb` include logs with a barrier event: a
condition on programs that forbids barrier events in their runs under `arb` holds of no program
with a reachable fault of kind `ub` whose hook emits nothing for an unchanged memory. Under the
truncation rule a run ends at its first fault, so a faulted thread adds no event to it. -/
theorem PostUB.Reach.arb_newBar {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : PostUB.Reach .arb p po k₀ L k A) {i : Tid}
    {f : Fault ε} (hi : (i, f) ∈ A) {th : Thr σ μ E C R} (hth : k.get i = some th)
    (hnd : ∀ r, th.status ≠ .done r) (hext : ∀ m, p.ext m m = []) (c : C) :
    ∃ k', PostUB.Reach .arb p po k₀ (L ++ [(i, .newBar th.next)]) k' A := by
  let nx : Next σ μ C R := .block (.bar (.new 1 false (fun _ => c) false))
  have h1 := ArbStep.after (p := p) (po := po) (ε := ε) (l := []) (s' := k.stateOf p th)
    (nx := nx) hth hnd rfl
  have hev : (tagEv i [] ++ tagMem p i k.mem (p.L.get (k.stateOf p th)) ++
      (nx.evs i th.next : List (Ev E M))) = [] := by
    simp [tagEv, tagMem, tagAccs, Cfg.stateOf, p.L.get_set, hext, nx, Next.evs]
  rw [hev] at h1
  have hth₁ := Cfg.get_after p k hth [] (k.stateOf p th) nx i
  simp only [↓reduceIte] at hth₁
  obtain ⟨k₂, hm⟩ : ∃ k₂, move p po (k.after p i th [] (k.stateOf p th) nx) i =
      some (.ret [(i, .newBar th.next)] (.ok (), k₂)) := by
    unfold move
    rw [hth₁]
    exact ⟨_, rfl⟩
  exact ⟨k₂, by simpa using PostUB.Reach.arb (PostUB.Reach.arb h hi h1) hi (ArbStep.move hm)⟩

/-! ## Arrivals before leaves -/

section Arrive

/-- **Every arrival at a phase of a barrier, and every drop logged at it, is logged before every
leave of that phase**: no leave of phase `n` of `b`, and no true test of it (`test b c (some n)`, a
test that found phase `n` completed, which leaves it as a wait for it does), comes before an arrival
at that phase or a drop logged at it, of any kind. A test that selected no completed phase
(`test b c none`) leaves no phase, so it may come before them: a false test, or the true answer
of an odd-parity test at phase `0`, where the language reads the barrier as starting after a
completed phase. -/
def ArrivesFirst (L : List (Ev E M)) : Prop :=
  ∀ A d B b n, L = A ++ d :: B → ((∃ kd nd, d.2 = .arrive b n kd nd) ∨ ∃ kd, d.2 = .drop b n kd) →
    ∀ e ∈ A, ¬ ((∃ q, e.2 = .leave b n q) ∨ ∃ c q, e.2 = .test b c (some n) q)

/-- **Every drop logged at a phase of a barrier is logged before every leave of that phase and of
every later one**: no leave of a phase `m ≥ n` of `b`, and no true test of it, comes before a drop
logged at phase `n` of `b`, of either kind. A synchronising drop precedes the leaves of
the first phase it counts in, which may come after the phase it is logged at (`Graph.barE`), so the
graph's barrier edges follow the log (`SlotsFirst`). -/
def DropsFirst (L : List (Ev E M)) : Prop :=
  ∀ A d B b n kd, L = A ++ d :: B → d.2 = .drop b n kd → ∀ e ∈ A, ∀ m, n ≤ m →
    ¬ ((∃ q, e.2 = .leave b m q) ∨ ∃ c q, e.2 = .test b c (some m) q)

/-- **The log's barrier events against the configuration**: the arrivals and drops come before
the leaves of their phase, a true test counting as a leave, and every leave and every true test is
of a phase that its barrier's object has completed, which is why the next arrival or drop, at the
object's current phase or a later one, cannot be at its phase. -/
structure ArriveInv (k : Cfg σ μ E C R) (L : List (Ev E M)) : Prop where
  /-- the arrivals and drops come before the leaves and true tests of their phase -/
  first : ArrivesFirst L
  /-- the drops come before the leaves and true tests of their phase and of every
  later one -/
  drops : DropsFirst L
  /-- a leave of phase `n` of `b`, or a true test of it, is of a phase `b`'s object has completed -/
  left : ∀ e ∈ L, ∀ b n, ((∃ q, e.2 = .leave b n q) ∨ ∃ c q, e.2 = .test b c (some n) q) →
    ∃ o, k.bar? b = some o ∧ n < o.phase

/-- Where an entry of `L ++ l` lies: in `L`, or in `l`. -/
private theorem split_append {α : Type} {L l A B : List α} {d : α} (h : L ++ l = A ++ d :: B) :
    (∃ B', L = A ++ d :: B') ∨ ∃ A', A = L ++ A' ∧ l = A' ++ d :: B := by
  rcases List.append_eq_append_iff.mp h with ⟨as, hA, hl⟩ | ⟨bs, hL, hdB⟩
  · exact .inr ⟨as, hA, hl⟩
  · cases bs with
    | nil => exact .inr ⟨[], by simp [hL], by simpa using hdB.symm⟩
    | cons x bs =>
      simp only [List.cons_append, List.cons.injEq] at hdB
      obtain ⟨rfl, -⟩ := hdB
      exact .inl ⟨bs, hL⟩

/-- The one entry of a one-entry list. -/
private theorem eq_of_single {α : Type} {x d : α} {A B : List α} (h : [x] = A ++ d :: B) :
    A = [] ∧ d = x ∧ B = [] := by
  cases A with
  | nil => simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.1.symm, h.2.symm⟩
  | cons y A => simp at h

/-- No barrier's phase goes down when the barriers stay. -/
private theorem grow_of_bars {k k' : Cfg σ μ E C R} (h : k'.bars = k.bars) :
    ∀ b o, k.bar? b = some o → ∃ o', k'.bar? b = some o' ∧ o.phase ≤ o'.phase :=
  fun b o ho => ⟨o, by simpa only [Cfg.bar?, h] using ho, Nat.le_refl _⟩

/-- No barrier's phase goes down when one barrier is replaced by an object of no lower phase. -/
private theorem grow_setBar {k : Cfg σ μ E C R} {b : Tid} {o o' : Bar} (ho : k.bar? b = some o)
    (hid : o'.id = b) (hp : o.phase ≤ o'.phase) :
    ∀ b₁ o₁, k.bar? b₁ = some o₁ → ∃ o₂, (k.setBar o').bar? b₁ = some o₂ ∧ o₁.phase ≤ o₂.phase := by
  intro b₁ o₁ h₁
  rw [Cfg.bar?_setBar]
  split
  · rename_i hb
    rw [hid] at hb
    subst hb
    rw [ho] at h₁
    cases h₁
    exact ⟨o', by rw [ho]; rfl, hp⟩
  · exact ⟨o₁, h₁, Nat.le_refl _⟩

/-- **The empty log** meets the invariant against every configuration. -/
theorem ArriveInv.nil (k : Cfg σ μ E C R) : ArriveInv k ([] : List (Ev E M)) :=
  ⟨fun A d B _ _ h => by simp at h, fun A d B _ _ _ h => by simp at h, fun _ h => by cases h⟩

/-- **Events with no arrival, leave, drop or true test keep the invariant**, when no barrier's
phase goes down. -/
theorem ArriveInv.grow {k k' : Cfg σ μ E C R} {L l : List (Ev E M)} (hI : ArriveInv k L)
    (hg : ∀ b o, k.bar? b = some o → ∃ o', k'.bar? b = some o' ∧ o.phase ≤ o'.phase)
    (hl : ∀ e ∈ l, ∀ b n, (∀ kd nd, e.2 ≠ .arrive b n kd nd) ∧ (∀ q, e.2 ≠ .leave b n q) ∧
      (∀ kd, e.2 ≠ .drop b n kd) ∧ ∀ c q, e.2 ≠ .test b c (some n) q) :
    ArriveInv k' (L ++ l) where
  first A d B b n h hd e he := by
    rcases split_append h with ⟨B', hL⟩ | ⟨A', -, hl'⟩
    · exact hI.first A d B' b n hL hd e he
    · have hdl : d ∈ l := by rw [hl']; simp
      rcases hd with ⟨kd, nd, hd⟩ | ⟨kd, hd⟩
      · exact absurd hd ((hl d hdl b n).1 kd nd)
      · exact absurd hd ((hl d hdl b n).2.2.1 kd)
  drops A d B b n kd h hd e he := by
    rcases split_append h with ⟨B', hL⟩ | ⟨A', -, hl'⟩
    · exact hI.drops A d B' b n kd hL hd e he
    · have hdl : d ∈ l := by rw [hl']; simp
      exact absurd hd ((hl d hdl b n).2.2.1 kd)
  left e he b n hle := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨o, ho, hn⟩ := hI.left e he b n hle
      obtain ⟨o', ho', hp⟩ := hg b o ho
      exact ⟨o', ho', by omega⟩
    · rcases hle with ⟨q, hle⟩ | ⟨c, q, hle⟩
      · exact absurd hle ((hl e he b n).2.1 q)
      · exact absurd hle ((hl e he b n).2.2.2 c q)

/-- **An arrival or a drop at the current phase of a barrier, or a later one, keeps the
invariant**, when no barrier's phase goes down: a leave or a true test of that phase in the log
would be of a completed phase. -/
theorem ArriveInv.arrive {k k' : Cfg σ μ E C R} {L : List (Ev E M)} (hI : ArriveInv k L)
    (hg : ∀ b o, k.bar? b = some o → ∃ o', k'.bar? b = some o' ∧ o.phase ≤ o'.phase)
    {i b : Tid} {o : Bar} (ho : k.bar? b = some o) {pe : PoolEv E M} {m : Nat} (hm : o.phase ≤ m)
    (hpe : (∃ kd nd, pe = .arrive b m kd nd) ∨ ∃ kd, pe = .drop b m kd) :
    ArriveInv k' (L ++ [(i, pe)]) where
  first A d B b' n h hd e he := by
    rcases split_append h with ⟨B', hL⟩ | ⟨A', hA, hl'⟩
    · exact hI.first A d B' b' n hL hd e he
    · obtain ⟨rfl, rfl, -⟩ := eq_of_single hl'
      rw [List.append_nil] at hA
      subst hA
      intro hle
      obtain ⟨o₁, ho₁, hn⟩ := hI.left e he b' n hle
      have hb : b' = b ∧ n = m := by
        rcases hpe with ⟨kd, nd, rfl⟩ | ⟨kd, rfl⟩ <;> rcases hd with ⟨kd', nd', hd⟩ | ⟨kd', hd⟩ <;>
          simp only [PoolEv.arrive.injEq, PoolEv.drop.injEq, reduceCtorEq] at hd <;>
          exact ⟨hd.1.symm, hd.2.1.symm⟩
      obtain ⟨rfl, rfl⟩ := hb
      rw [ho] at ho₁
      cases ho₁
      omega
  drops A d B b' n kd h hd e he := by
    rcases split_append h with ⟨B', hL⟩ | ⟨A', hA, hl'⟩
    · exact hI.drops A d B' b' n kd hL hd e he
    · obtain ⟨rfl, rfl, -⟩ := eq_of_single hl'
      rw [List.append_nil] at hA
      subst hA
      intro m' hm' hle
      obtain ⟨o₁, ho₁, hn⟩ := hI.left e he b' m' hle
      have hb : b' = b ∧ n = m := by
        rcases hpe with ⟨kd', nd', rfl⟩ | ⟨kd', rfl⟩ <;>
          simp only [PoolEv.drop.injEq, reduceCtorEq] at hd
        exact ⟨hd.1.symm, hd.2.1.symm⟩
      obtain ⟨rfl, rfl⟩ := hb
      rw [ho] at ho₁
      cases ho₁
      omega
  left e he b' n hle := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨o₁, ho₁, hn⟩ := hI.left e he b' n hle
      obtain ⟨o', ho', hp⟩ := hg b' o₁ ho₁
      exact ⟨o', ho', by omega⟩
    · simp only [List.mem_singleton] at he
      subst he
      rcases hpe with ⟨kd, nd, rfl⟩ | ⟨kd, rfl⟩ <;> rcases hle with ⟨q, hle⟩ | ⟨c, q, hle⟩ <;>
        cases hle

/-- **A leave of a completed phase keeps the invariant**, when the barriers stay as they were. -/
theorem ArriveInv.leave {k k' : Cfg σ μ E C R} {L : List (Ev E M)} (hI : ArriveInv k L)
    (hbars : k'.bars = k.bars) {i b : Tid} {n : Nat} {o : Bar} (ho : k.bar? b = some o)
    (hn : n < o.phase) {q : Option Nat} : ArriveInv k' (L ++ [(i, .leave b n q)]) where
  first A d B b' n' h hd e he := by
    rcases split_append h with ⟨B', hL⟩ | ⟨A', -, hl'⟩
    · exact hI.first A d B' b' n' hL hd e he
    · obtain ⟨-, rfl, -⟩ := eq_of_single hl'
      rcases hd with ⟨kd, nd, hd⟩ | ⟨kd, hd⟩ <;> cases hd
  drops A d B b' n' kd h hd e he := by
    rcases split_append h with ⟨B', hL⟩ | ⟨A', -, hl'⟩
    · exact hI.drops A d B' b' n' kd hL hd e he
    · obtain ⟨-, rfl, -⟩ := eq_of_single hl'
      cases hd
  left e he b' n' hle := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨o₁, ho₁, hn₁⟩ := hI.left e he b' n' hle
      obtain ⟨o', ho', hp⟩ := grow_of_bars hbars b' o₁ ho₁
      exact ⟨o', ho', by omega⟩
    · simp only [List.mem_singleton] at he
      subst he
      rcases hle with ⟨q', hle⟩ | ⟨c, q', hle⟩
      · simp only [PoolEv.leave.injEq] at hle
        obtain ⟨rfl, rfl, -⟩ := hle
        exact ⟨o, by simpa only [Cfg.bar?, hbars] using ho, hn⟩
      · cases hle

/-- **A test keeps the invariant**, when no barrier's phase goes down and its answer, when true,
is a completed phase: a true test is then of a completed phase, as a leave is, and a false one
leaves no phase. -/
theorem ArriveInv.test {k k' : Cfg σ μ E C R} {L : List (Ev E M)} (hI : ArriveInv k L)
    (hg : ∀ b o, k.bar? b = some o → ∃ o', k'.bar? b = some o' ∧ o.phase ≤ o'.phase)
    {i b : Tid} {n : Nat} {r q : Option Nat} {o : Bar}
    (ho : k.bar? b = some o) (hr : ∀ m, r = some m → m < o.phase) :
    ArriveInv k' (L ++ [(i, .test b n r q)]) where
  first A d B b' n' h hd e he := by
    rcases split_append h with ⟨B', hL⟩ | ⟨A', -, hl'⟩
    · exact hI.first A d B' b' n' hL hd e he
    · obtain ⟨-, rfl, -⟩ := eq_of_single hl'
      rcases hd with ⟨kd, nd, hd⟩ | ⟨kd, hd⟩ <;> cases hd
  drops A d B b' n' kd h hd e he := by
    rcases split_append h with ⟨B', hL⟩ | ⟨A', -, hl'⟩
    · exact hI.drops A d B' b' n' kd hL hd e he
    · obtain ⟨-, rfl, -⟩ := eq_of_single hl'
      cases hd
  left e he b' n' hle := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨o₁, ho₁, hn₁⟩ := hI.left e he b' n' hle
      obtain ⟨o', ho', hp⟩ := hg b' o₁ ho₁
      exact ⟨o', ho', by omega⟩
    · simp only [List.mem_singleton] at he
      subst he
      rcases hle with ⟨q', hle⟩ | ⟨c, q', hle⟩
      · cases hle
      · simp only [PoolEv.test.injEq] at hle
        obtain ⟨rfl, -, rfl, -⟩ := hle
        obtain ⟨o', ho', hp⟩ := hg _ o ho
        exact ⟨o', ho', by have := hr _ rfl; omega⟩

/-- **A barrier move keeps the invariant**: an arrival or a drop is at its barrier's current phase,
a leave and a true test are of a completed phase (`Bar.testDone_lt`), a false test, a free and a
fault leave no phase, and no phase goes down. -/
theorem ArriveInv.barMove {k k' : Cfg σ μ E C R} {L l : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} {r : BarReq C} {res : Except (Fault ε) Unit} (hI : ArriveInv k L)
    (hm : k.barMove (ε := ε) (M := M) i th r = some (.ret l (res, k'))) :
    ArriveInv k' (L ++ l) := by
  have bad : ∀ (b : Tid) (why : BarFail), ArriveInv k (L ++ [(i, PoolEv.badBar b why)]) :=
    fun b why => hI.grow (grow_of_bars rfl) (by simp)
  cases r with
  | new n s f =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -, rfl⟩ := hm
    refine hI.grow (fun b o h => ⟨o, ?_, Nat.le_refl _⟩) (by simp)
    simp only [Cfg.bar?, Cfg.create, List.find?_append] at h ⊢
    rw [h]
    rfl
  | arrive b key c opt =>
    simp only [Cfg.barMove] at hm
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact bad _ _
    | some o =>
      simp only [hb] at hm
      cases ha : o.arrive i (opt.arr key) with
      | error why =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact bad _ _
      | ok o' =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        have hp : o.phase ≤ o'.phase := by rcases Bar.arrive_phase ha with h | h <;> omega
        refine hI.arrive (fun b₁ o₁ h₁ => ?_) hb (Nat.le_refl _) (.inl ⟨_, _, rfl⟩)
        exact grow_setBar hb ((Bar.arrive_id ha).trans (Cfg.bar?_id hb)) hp b₁ o₁ h₁
  | phase b n c =>
    simp only [Cfg.barMove] at hm
    cases hb : k.bar? b with
    | none => simp [hb] at hm
    | some o =>
      simp only [hb] at hm
      split at hm
      · rename_i hn
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact ArriveInv.leave (k' := k.unblock i th c) hI rfl hb hn
      · split at hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -, rfl⟩ := hm
          exact bad _ _
        · cases hm
  | test b sel f =>
    simp only [Cfg.barMove] at hm
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact bad _ _
    | some o =>
      simp only [hb] at hm
      split at hm
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact bad _ _
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact ArriveInv.test (k' := (k.setBar (o.observe sel)).unblock i th _) hI
        (grow_setBar hb ((Bar.observe_id o sel).trans (Cfg.bar?_id hb)) (by simp)) hb
        fun _ hm => Bar.testDone_lt hm
  | free b c =>
    simp only [Cfg.barMove] at hm
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact bad _ _
    | some o =>
      simp only [hb] at hm
      split at hm
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact bad _ _
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact hI.grow (k' := (k.setBar { o with freed := true }).unblock i th c)
        (grow_setBar hb (Cfg.bar?_id hb :) (Nat.le_refl _)) (by simp)
  | drop b kd c =>
    simp only [Cfg.barMove] at hm
    cases hb : k.bar? b with
    | none =>
      simp only [hb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, rfl⟩ := hm
      exact bad _ _
    | some o =>
      simp only [hb] at hm
      cases hd : o.drop i with
      | error why =>
        simp only [hd, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        exact bad _ _
      | ok o' =>
        simp only [hd, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, -, rfl⟩ := hm
        have hp : o.phase ≤ o'.phase := by rcases Bar.drop_phase hd with h | h <;> omega
        refine hI.arrive (fun b₁ o₁ h₁ => ?_) hb (o.phase_le_dropPhase i) (.inr ⟨kd, rfl⟩)
        exact grow_setBar hb ((Bar.drop_id hd).trans (Cfg.bar?_id hb)) hp b₁ o₁ h₁
  | rdv q =>
    obtain ⟨r, ⟨x, rfl⟩ | ⟨why, rfl⟩⟩ := Cfg.rdvMove_ev (q := q) hm <;>
      exact hI.grow (grow_of_bars (Cfg.rdvMove_bars (q := q) hm)) (by simp)

/-- **The answer to a step keeps the invariant**: it emits no barrier event and leaves the
barriers as they were. -/
theorem ArriveInv.answer (p : Prog σ μ ε E C R M) {k k' : Cfg σ μ E C R} {L l : List (Ev E M)}
    {i : Tid} {th : Thr σ μ E C R} {l₀ : List E} {x : Except ε (Next σ μ C R) × σ}
    {res : Except (Fault ε) Unit} (hI : ArriveInv k L)
    (ha : k.answer p i th l₀ x = .ret l (res, k')) : ArriveInv k' (L ++ l) := by
  obtain ⟨r, s'⟩ := x
  have hnb := (answer_badJoins p ha).2
  refine hI.grow (grow_of_bars (Cfg.answer_bars ha)) fun e he b n => ?_
  have h := hnb e he
  refine ⟨fun kd nd h' => ?_, fun q h' => ?_, fun kd h' => ?_, fun c q h' => ?_⟩ <;>
    simp [h', PoolEv.isBarOrRdv] at h

/-- **A wake-up keeps the invariant.** -/
theorem ArriveInv.resume {k k' : Cfg σ μ E C R} {L l : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} {w : Wait μ C R} {res : Except (Fault ε) Unit} (hI : ArriveInv k L)
    (hr : k.resume (ε := ε) (M := M) i th w = some (.ret l (res, k'))) :
    ArriveInv k' (L ++ l) := by
  cases w with
  | bar q => exact hI.barMove hr
  | join t f =>
    simp only [Cfg.resume] at hr
    cases hu : k.get t with
    | none =>
      simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -, rfl⟩ := hr
      exact hI.grow (grow_of_bars rfl) (by simp)
    | some u =>
      simp only [hu] at hr
      cases hus : u.status with
      | run _ | blocked _ =>
        simp only [hus] at hr
        split at hr
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, -, rfl⟩ := hr; exact hI.grow (grow_of_bars rfl) (by simp)
        · split at hr
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, -, rfl⟩ := hr; exact hI.grow (grow_of_bars rfl) (by simp)
          · cases hr
      | done v =>
        simp only [hus] at hr
        repeat' split at hr
        all_goals
          (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
           obtain ⟨rfl, -, rfl⟩ := hr; exact hI.grow (grow_of_bars rfl) (by simp))
  | detach t c =>
    simp only [Cfg.resume] at hr
    repeat' split at hr
    all_goals
      (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
       obtain ⟨rfl, -, rfl⟩ := hr; exact hI.grow (grow_of_bars (by simp)) (by simp))
  | cond q c =>
    simp only [Cfg.resume] at hr
    split at hr
    · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -, rfl⟩ := hr
      exact hI.grow (grow_of_bars rfl) (by simp)
    · cases hr

/-- **A move of the pool, faulting or not, keeps the invariant.** -/
theorem ArriveInv.move {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {L l : List (Ev E M)} {i : Tid} {res : Except (Fault ε) Unit} (hI : ArriveInv k L)
    (hm : move p po k i = some (.ret l (res, k'))) : ArriveInv k' (L ++ l) := by
  unfold FVM.Concurrency.move at hm
  cases hth : k.get i with
  | none => simp [hth] at hm
  | some th =>
    simp only [hth] at hm
    cases hst : th.status with
    | done r => simp [hst] at hm
    | run c =>
      simp only [hst, Option.some.injEq] at hm
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at hm; cases hm
      | ret l₁ q =>
        rw [hr] at hm
        exact hI.answer p hm
    | blocked w =>
      simp only [hst] at hm
      exact hI.resume hm

/-- **An arbitrary move keeps the invariant**: it ends a step, which the pool answers, or is a
move of the pool. -/
theorem ArriveInv.arbStep {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {L l : List (Ev E M)} {i : Tid} (hI : ArriveInv k L) (h : ArbStep p po k i l k') :
    ArriveInv k' (L ++ l) := by
  cases h with
  | any _ _ ha => exact hI.answer p ha
  | move hm => exact hI.move hm

/-- **Along every run, under truncation or arbitrary continuation, from any start, the log's
arrivals and drops come before the leaves and true tests of their phase** (`ArriveInv`): a phase
completes no earlier than the move that logs its last arrival or drop, a leave waits for that
completion, a test answers true only of a completed phase, and a phase never reopens. -/
theorem PostUB.Reach.arriveInv {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : PostUB.Reach u p po k₀ L k A) :
    ArriveInv k L := by
  induction h with
  | refl => exact ArriveInv.nil _
  | step _ _ hs ih => exact ih.move hs
  | fault _ _ _ _ he ih => exact ih.move he
  | arb _ _ ha ih => exact ih.arbStep ha

/-- **A run of the pool logs every arrival and every drop before the leaves and true tests of its
phase.** -/
theorem Reach.arrivesFirst {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) : ArrivesFirst L :=
  (h.toPostUB (ε := ε) (u := .stop)).arriveInv.first

/-- **A run of the pool logs every drop before the leaves and true tests of its phase and of every
later one.** Provisional. -/
theorem Reach.dropsFirst {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) : DropsFirst L :=
  (h.toPostUB (ε := ε) (u := .stop)).arriveInv.drops

/-- **A run with a fault logs every arrival and every drop before the leaves and true tests of its
phase**, under truncation or arbitrary continuation. -/
theorem PostUB.FaultRun.arrivesFirst {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc}
    {L : List (Ev E M)} {i : Tid} {f : Fault ε} (h : PostUB.FaultRun u p po k₀ L i f) :
    ArrivesFirst L := by
  cases u with
  | stop =>
    obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
    exact ((hr.toPostUB (u := .stop) (ε := ε)).arriveInv.move he).first
  | arb =>
    obtain ⟨A, hr, -⟩ := h
    cases hr with
    | reach hr => exact hr.arriveInv.first
    | ends hr _ he => exact (hr.arriveInv.move he).first

end Arrive

/-! ## Barrier ids are no thread's -/

section BarIds

/-- **The barriers' ids are fresh against the threads**: no thread has a barrier's id, and no
child a thread has still to create (its `Thr.next` and later) is a barrier's id or one of its
ancestors. With the ids a spawn tree (`Cfg.IdsOk`), every move keeps it (`Cfg.BarIdsOk.move`): a
spawn and a barrier's creation take the creator's next id, which no thread and no barrier has.
So along a run from a configuration that meets it and agrees with the empty log (`ShapeInv`,
which keeps the ids a spawn tree; `PostUB.Reach.barIdsOk`), an id names a thread or a barrier, not
both (`Cfg.BarIdsOk.get_none`). -/
def Cfg.BarIdsOk (k : Cfg σ μ E C R) : Prop :=
  ∀ o ∈ k.bars, ∀ u ∈ k.thr, u.id ≠ o.id ∧ ∀ j, u.kids ≤ j → ¬ u.id.child j <:+ o.id

/-- **No thread has a barrier's id**, when the barrier ids are fresh. -/
theorem Cfg.BarIdsOk.get_none {k : Cfg σ μ E C R} (hb : k.BarIdsOk) {b : Tid} {o : Bar}
    (ho : k.bar? b = some o) : k.get b = none := by
  cases hg : k.get b with
  | none => rfl
  | some u =>
    exact absurd ((Cfg.get_id hg).trans (Cfg.bar?_id ho).symm)
      (hb o (List.mem_of_find?_eq_some ho) u (Cfg.get_mem hg)).1

/-- **The start's configuration meets `Cfg.BarIdsOk`**: it has no barrier. -/
theorem Cfg.init_barIdsOk (m : μ) (s₀ : σ) (c₀ : C) :
    (Cfg.init (R := R) (E := E) m s₀ c₀).BarIdsOk := fun _ ho => by simp [Cfg.init] at ho

/-- **Threads with the same ids and numbers of creations, and barriers with old ids, keep the
barrier ids fresh.** -/
theorem Cfg.BarIdsOk.of_map_eq {k k' : Cfg σ μ E C R} (hb : k.BarIdsOk)
    (h : k'.thr.map (fun u => (u.id, u.kids)) = k.thr.map fun u => (u.id, u.kids))
    (hbars : ∀ o' ∈ k'.bars, ∃ o ∈ k.bars, o'.id = o.id) : k'.BarIdsOk := by
  intro o' ho' u' hu'
  obtain ⟨o, ho, hoid⟩ := hbars o' ho'
  have hm : (u'.id, u'.kids) ∈ k.thr.map fun u => (u.id, u.kids) := by
    rw [← h]; exact List.mem_map.mpr ⟨u', hu', rfl⟩
  obtain ⟨u, hu, huu⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at huu
  rw [hoid, ← huu.1, ← huu.2]
  exact hb o ho u hu

/-- Replacing a barrier by an object of the same id keeps the barriers' ids. -/
private theorem setBar_ids (k : Cfg σ μ E C R) (o : Bar) :
    ∀ o' ∈ (k.setBar o).bars, ∃ o₁ ∈ k.bars, o'.id = o₁.id := by
  intro o' ho'
  simp only [Cfg.setBar, List.mem_map] at ho'
  obtain ⟨u, hu, rfl⟩ := ho'
  refine ⟨u, hu, ?_⟩
  split
  · rename_i h; exact h.symm
  · rfl

/-- **A child or a barrier given the next id of thread `th`** is fresh against the barriers: the
id is no barrier's and an ancestor of none, nor is any of its children. -/
private theorem next_fresh {k : Cfg σ μ E C R} (hb : k.BarIdsOk) {th : Thr σ μ E C R}
    (hthm : th ∈ k.thr) {o : Bar} (ho : o ∈ k.bars) :
    th.next ≠ o.id ∧ ∀ j, ¬ th.next.child j <:+ o.id := by
  have h2 := (hb o ho th hthm).2 th.kids (Nat.le_refl _)
  exact ⟨fun h => h2 (by rw [← h]; exact List.suffix_refl _),
    fun j hs => h2 ((List.suffix_cons _ _).trans hs)⟩

/-- **The end of a step keeps the barrier ids fresh**: a spawned child takes its parent's next
id. -/
theorem Cfg.BarIdsOk.after (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) (hk : k.IdsOk) (hb : k.BarIdsOk) (l₁ : List E)
    (s' : σ) (nx : Next σ μ C R) : (k.after p i th l₁ s' nx).BarIdsOk := by
  have hid := Cfg.get_id hth
  have hthm := Cfg.get_mem hth
  have hkn : th.kids ≤ nx.kids th.kids := by cases nx <;> simp [Next.kids]
  intro o ho v hv
  have hv' : v ∈ (k.save p i { th with kids := nx.kids th.kids } l₁ s'
      (nx.status th.next)).thr ++ nx.child th.next := hv
  have ho' : o ∈ k.bars := ho
  rcases List.mem_append.mp hv' with hv | hv
  · simp only [Cfg.save, Cfg.upd, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨h1, h2⟩ := hb o ho' w hw
    split
    · rename_i hwi
      have hwt : w = th := hk.eq_of_mem hth hw hwi
      subst hwt
      exact ⟨h1, fun j hj => h2 j (Nat.le_trans hkn hj)⟩
    · exact ⟨h1, h2⟩
  · cases nx with
    | spawn c₀ s₀ kk =>
      simp only [Next.child, List.mem_singleton] at hv
      subst hv
      obtain ⟨h1, h2⟩ := next_fresh hb hthm ho'
      exact ⟨h1, fun j _ => h2 j⟩
    | _ => simp [Next.child] at hv

/-- **A barrier's creation keeps the barrier ids fresh**: the barrier takes its creator's next
id, which no thread has (`Cfg.IdsOk.fresh`), and the creator counts it. -/
theorem Cfg.BarIdsOk.create {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th) (hk : k.IdsOk) (hb : k.BarIdsOk) (n : Nat) (s : Bool) (c : C)
    (eo : Bool) : (k.create i th n s c eo).BarIdsOk := by
  have hid := Cfg.get_id hth
  have hthm := Cfg.get_mem hth
  have hfresh := hk.fresh hthm
  intro o ho v hv
  have hv' : v ∈ (k.upd i { th with kids := th.kids + 1, status := .run c }).thr := hv
  have ho' : o ∈ k.bars ++ [Bar.mk' th.next n s eo] := ho
  simp only [Cfg.upd, List.mem_map] at hv'
  obtain ⟨w, hw, rfl⟩ := hv'
  rcases List.mem_append.mp ho' with ho' | ho'
  · obtain ⟨h1, h2⟩ := hb o ho' w hw
    split
    · rename_i hwi
      have hwt : w = th := hk.eq_of_mem hth hw hwi
      subst hwt
      exact ⟨h1, fun j hj => h2 j (by simp only at hj; omega)⟩
    · exact ⟨h1, h2⟩
  · simp only [List.mem_singleton] at ho'
    subst ho'
    have hnext : th.next = i.child th.kids := by rw [Thr.next, hid]
    show _ ≠ th.next ∧ ∀ j, _ ≤ j → ¬ _ <:+ th.next
    split
    · rename_i hwi
      have hwt : w = th := hk.eq_of_mem hth hw hwi
      subst hwt
      refine ⟨fun h => Tid.not_child_suffix_self w.id w.kids ?_, fun j hj hs => ?_⟩
      · rw [Thr.next] at h; rw [← h]; exact List.suffix_refl _
      · simp only [Thr.next] at hs
        rcases suffix_child_child hs with heq | hs'
        · have := (Tid.child_inj.mp heq).2; simp only at hj; omega
        · exact Tid.not_child_suffix_self _ _ hs'
    · rename_i hwi
      refine ⟨fun h => ?_, fun j hj hs => ?_⟩
      · have := Cfg.get_isSome_of_mem hw
        rw [h] at this
        simp [Cfg.has, hfresh] at this
      · rw [hnext] at hs
        rcases suffix_child_child hs with heq | hs'
        · exact hwi (Tid.child_inj.mp heq).1
        · exact hk.2 _ (List.mem_map.mpr ⟨w, hw, rfl⟩) _ (List.mem_map.mpr ⟨th, hthm, rfl⟩) j hj
            (by rw [hid]; exact hs')

/-- **A rendezvous's creation keeps the barrier ids fresh**: the barriers are as they were, and
the creator counts one more child. -/
theorem Cfg.BarIdsOk.createRdv {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th) (hk : k.IdsOk) (hb : k.BarIdsOk) (s : Bool) (c : C)
    (eo : Bool) : (k.createRdv i th s c eo).BarIdsOk := by
  intro o ho v hv
  have hv' : v ∈ (k.upd i { th with kids := th.kids + 1, status := .run c }).thr := hv
  have ho' : o ∈ k.bars := ho
  simp only [Cfg.upd, List.mem_map] at hv'
  obtain ⟨w, hw, rfl⟩ := hv'
  obtain ⟨h1, h2⟩ := hb o ho' w hw
  split
  · rename_i hwi
    have hwt : w = th := hk.eq_of_mem hth hw hwi
    subst hwt
    exact ⟨h1, fun j hj => h2 j (by simp only at hj; omega)⟩
  · exact ⟨h1, h2⟩

/-- **A barrier move keeps the barrier ids fresh**: a creation as above; an arrival, a drop and a
test replace a barrier's object by one of the same id, and every answer changes at most the moving
thread's status; a fault changes nothing. -/
theorem Cfg.BarIdsOk.barMove {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {r : BarReq C}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} (hth : k.get i = some th) (hk : k.IdsOk)
    (hb : k.BarIdsOk) (hm : k.barMove (ε := ε) (M := M) i th r = some (.ret l (res, k'))) :
    k'.BarIdsOk := by
  have hid := Cfg.get_id hth
  have hupd : ∀ (k₁ : Cfg σ μ E C R) (st : Status μ C R), k₁.thr = k.thr →
      (∀ o' ∈ k₁.bars, ∃ o ∈ k.bars, o'.id = o.id) →
      (k₁.upd i { th with status := st }).BarIdsOk := fun k₁ st hthr hbars => by
    refine hb.of_map_eq ?_ hbars
    have := k.map_idk_upd hth hk (th := { th with status := st }) hid rfl
    simpa only [Cfg.upd, hthr] using this
  cases r with
  | new n s f eo =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
    obtain ⟨-, -, rfl⟩ := hm
    exact hb.create hth hk n s _ eo
  | arrive b key c opt =>
    simp only [Cfg.barMove] at hm
    cases hbo : k.bar? b with
    | none =>
      simp only [hbo, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      exact hb
    | some o =>
      simp only [hbo] at hm
      cases ha : o.arrive i (opt.arr key) with
      | error why =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        exact hb
      | ok o' =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        exact hupd _ _ rfl (setBar_ids k o')
  | phase b n c =>
    simp only [Cfg.barMove] at hm
    cases hbo : k.bar? b with
    | none => simp [hbo] at hm
    | some o =>
      simp only [hbo] at hm
      split at hm
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        exact hupd k _ rfl fun o ho => ⟨o, ho, rfl⟩
      · split at hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, -, rfl⟩ := hm
          exact hb
        · cases hm
  | test b sel f =>
    simp only [Cfg.barMove] at hm
    cases hbo : k.bar? b with
    | none =>
      simp only [hbo, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      exact hb
    | some o =>
      simp only [hbo] at hm
      split at hm
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        exact hb
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      exact hupd _ _ rfl (setBar_ids k _)
  | free b c =>
    simp only [Cfg.barMove] at hm
    cases hbo : k.bar? b with
    | none =>
      simp only [hbo, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      exact hb
    | some o =>
      simp only [hbo] at hm
      split at hm
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        exact hb
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      exact hupd _ _ rfl (setBar_ids k _)
  | drop b kd c =>
    simp only [Cfg.barMove] at hm
    cases hbo : k.bar? b with
    | none =>
      simp only [hbo, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      exact hb
    | some o =>
      simp only [hbo] at hm
      cases hd : o.drop i with
      | error why =>
        simp only [hd, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        exact hb
      | ok o' =>
        simp only [hd, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        exact hupd _ _ rfl (setBar_ids k o')
  | rdv q =>
    cases q with
    | new s f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      exact hb.createRdv hth hk s _ eo
    | _ =>
      simp only [Cfg.barMove, Cfg.rdvMove] at hm
      repeat' split at hm
      all_goals first
        | cases hm; done
        | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
           obtain ⟨-, -, rfl⟩ := hm
           first
             | exact hb
             | exact hupd _ _ rfl fun o ho => ⟨o, ho, rfl⟩)

/-- **The answer to a step keeps the barrier ids fresh.** -/
theorem Cfg.BarIdsOk.answer (p : Prog σ μ ε E C R M) {k k' : Cfg σ μ E C R} {l : List (Ev E M)}
    {i : Tid} {th : Thr σ μ E C R} {l₀ : List E} {x : Except ε (Next σ μ C R) × σ}
    {res : Except (Fault ε) Unit} (hth : k.get i = some th) (hk : k.IdsOk) (hb : k.BarIdsOk)
    (ha : k.answer p i th l₀ x = .ret l (res, k')) : k'.BarIdsOk := by
  have hsave : ∀ s' st, (k.save p i th l₀ s' st).BarIdsOk := fun s' st =>
    hb.of_map_eq (k.map_idk_upd hth hk
      (th := { th with st := s', hist := th.hist ++ l₀, status := st })
      (Cfg.get_id hth : th.id = i) rfl) fun o ho => ⟨o, ho, rfl⟩
  obtain ⟨r, s'⟩ := x
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨-, -, rfl⟩ := ha
    exact hsave _ _
  | ok nx =>
    simp only [Cfg.answer] at ha
    split at ha
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨-, -, rfl⟩ := ha
      exact hsave _ _
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨-, -, rfl⟩ := ha
      exact hb.after p hth hk _ _ _

/-- **A wake-up keeps the barrier ids fresh.** -/
theorem Cfg.BarIdsOk.resume {k k' : Cfg σ μ E C R} {l : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} {w : Wait μ C R} {res : Except (Fault ε) Unit} (hth : k.get i = some th)
    (hk : k.IdsOk) (hb : k.BarIdsOk)
    (hr : k.resume (ε := ε) (M := M) i th w = some (.ret l (res, k'))) : k'.BarIdsOk := by
  cases w with
  | bar q => exact hb.barMove hth hk hr
  | join t f =>
    simp only [Cfg.resume] at hr
    cases hu : k.get t with
    | none =>
      simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, -, rfl⟩ := hr
      exact hb
    | some u =>
      simp only [hu] at hr
      cases hus : u.status with
      | run _ | blocked _ =>
        simp only [hus] at hr
        split at hr
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, -, rfl⟩ := hr
          exact hb
        · split at hr
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
            obtain ⟨-, -, rfl⟩ := hr
            exact hb
          · cases hr
      | done v =>
        simp only [hus] at hr
        split at hr
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, -, rfl⟩ := hr
          exact hb
        split at hr
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, -, rfl⟩ := hr
          exact hb
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, -, rfl⟩ := hr
          have h1 := k.map_idk_upd hu hk (th := { u with joined := true })
            (by simpa using Cfg.get_id hu) rfl
          have hk1 : (k.upd t { u with joined := true }).IdsOk := Cfg.IdsOk.of_map_eq h1 hk
          have hth1 : (k.upd t { u with joined := true }).get i =
              some (if i = t then { u with joined := true } else th) := by
            rw [Cfg.get_upd _ (by simpa using Cfg.get_id hu)]
            split
            · subst_vars; simp [hu]
            · exact hth
          have h2 := (k.upd t { u with joined := true }).map_idk_upd hth1 hk1
            (th := { th with status := .run (f v) }) (by simpa using Cfg.get_id hth)
            (by split <;> simp_all)
          exact hb.of_map_eq (h2.trans h1) fun o ho => ⟨o, ho, rfl⟩
  | detach t c =>
    simp only [Cfg.resume] at hr
    cases hu : k.get t with
    | none =>
      simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, -, rfl⟩ := hr
      exact hb
    | some u =>
      simp only [hu] at hr
      split at hr
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, -, rfl⟩ := hr
        exact hb
      split at hr
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, -, rfl⟩ := hr
        exact hb
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, -, rfl⟩ := hr
        exact hb.of_map_eq (k.map_idk_detachT c hth hu hk) fun o ho =>
          ⟨o, by simpa using ho, rfl⟩
  | cond q c =>
    simp only [Cfg.resume] at hr
    split at hr
    · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, -, rfl⟩ := hr
      exact hb.of_map_eq (k.map_idk_upd hth hk (th := { th with status := .run c })
        (Cfg.get_id hth : th.id = i) rfl) fun o ho => ⟨o, ho, rfl⟩
    · cases hr

/-- **A move of the pool, faulting or not, keeps the barrier ids fresh.** -/
theorem Cfg.BarIdsOk.move {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} {res : Except (Fault ε) Unit} (hk : k.IdsOk) (hb : k.BarIdsOk)
    (hm : move p po k i = some (.ret l (res, k'))) : k'.BarIdsOk := by
  unfold FVM.Concurrency.move at hm
  cases hth : k.get i with
  | none => simp [hth] at hm
  | some th =>
    simp only [hth] at hm
    cases hst : th.status with
    | done r => simp [hst] at hm
    | run c =>
      simp only [hst, Option.some.injEq] at hm
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at hm; cases hm
      | ret l₁ q =>
        rw [hr] at hm
        exact hb.answer p hth hk hm
    | blocked w =>
      simp only [hst] at hm
      exact hb.resume hth hk hm

/-- **An arbitrary move keeps the barrier ids fresh.** -/
theorem Cfg.BarIdsOk.arbStep {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} (hk : k.IdsOk) (hb : k.BarIdsOk) (h : ArbStep p po k i l k') :
    k'.BarIdsOk := by
  cases h with
  | any hth _ ha => exact hb.answer p hth hk ha
  | move hm => exact hb.move hk hm

/-- **Along every run, under truncation or arbitrary continuation, the barrier ids stay fresh**,
from a start that agrees with the empty log (which gives the ids a spawn tree all along,
`ShapeInv`) and whose barrier ids are fresh. -/
theorem PostUB.Reach.barIdsOk {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : PostUB.Reach u p po k₀ L k A)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M))) (hb : k₀.BarIdsOk) : k.BarIdsOk := by
  have : ShapeInv k₀ k L ∧ k.BarIdsOk := by
    induction h with
    | refl => exact ⟨h0, hb⟩
    | step _ _ hs ih => exact ⟨(ih.1.moveStep p po hs).1, ih.2.move ih.1.ids hs⟩
    | fault _ _ _ _ he ih => exact ⟨(ih.1.moveStep p po he).1, ih.2.move ih.1.ids he⟩
    | arb _ _ ha ih => exact ⟨(ih.1.arbStep ha).1, ih.2.arbStep ih.1.ids ha⟩
  exact this.2

/-- **Along every run from the start's configuration, no thread has a barrier's id**, under
truncation or arbitrary continuation. -/
theorem PostUB.Reach.get_none_of_bar {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc} {m : μ}
    {s₀ : σ} {c₀ : C} {k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : PostUB.Reach u p po (Cfg.init m s₀ c₀) L k A) {b : Tid} {o : Bar} (ho : k.bar? b = some o) :
    k.get b = none :=
  (h.barIdsOk (Cfg.init_shapeInv m s₀ c₀) (Cfg.init_barIdsOk m s₀ c₀)).get_none ho

end BarIds

end FVM.Concurrency
