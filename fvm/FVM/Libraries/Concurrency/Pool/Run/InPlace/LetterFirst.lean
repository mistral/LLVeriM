import FVM.Libraries.Concurrency.Pool.Run.InPlace
import FVM.Libraries.Concurrency.Pool.LetterFirst

/-!
# The letter-first run in place

The letter-first run (`LetterFirst.step`, `Pool.LetterFirst`) holds the shared memory twice while
a thread's move runs, as the pool step does (`Pool.Run.InPlace`): it keeps its state, which holds
the configuration, across the move, to build the next state from it (`LetterFirst.afterMove`), and
the move runs the thread's step while the configuration still holds the memory and the thread's
language state. Run in the trace layer's fuelled loop (`LetterFirst.runExec`), compiled code then
copies the memory at each step's first write, even when the language's requests update it in
place. This module gives a letter-first run that holds the memory once, `LetterFirst.runExecIn`,
and proves it equal to `LetterFirst.runExec` up to the memory components of the threads' language
states, which neither run reads:

1. **Hollow states** (`LetterFirst.State.hollow`: the configuration hollow, `Cfg.hollow`, and the
   configuration the first fault left, `LetterFirst.FirstFault.hollow`; `LetterFirst.End.hollow`).
   A hollow state offers the scheduler the same threads (`LetterFirst.State.ready_hollow`), is cut
   where the state is (`LetterFirst.State.cutAt_hollow`), and where a move leads from it, the
   move's configuration hollow, is where the move leads, hollowed (`LetterFirst.afterMove_hollow`).
2. **A letter-first step in place** (`LetterFirst.stepIn`): the state taken apart into its fields,
   so that the configuration is held once while the move runs, the move in place (`moveIn`), and
   the next state built from the parts. When the program's memory events depend on the memory
   before the step only through the summary (`p.ext m m' = after (π m) m'`), a step in place from a
   hollow state is the step, hollowed (`LetterFirst.stepIn_hollow`).
3. **The run in place** (`LetterFirst.runExecIn`: the step in place in the fuelled loop, from the
   start hollowed): the executable letter-first run, its states hollowed, with the same observer's
   accumulator for an observer that reads a state as its hollow form does
   (`LetterFirst.runExecIn_eq`). A finished executable letter-first run is the letter-first run
   (`LetterFirst.runExec_done`), and a finished run in place is too, its end hollowed
   (`LetterFirst.runExecIn_done`).

**What stays outside the logic.** No theorem says that the run updates in place: compiled code is
not in the logic. Compiled, a step in place holds the only reference to the memory and to the
thread's language state when the state it was given held the only one, as the pool's run in place
does (`Pool.Run.InPlace`), and when neither the summary `π` nor the observer's summary of a state
keeps any part of the memory: under `π := id`, or an observer that returns the memory, each step
copies it. The first fault keeps the configuration its move left, which shares the memory and every
thread's entry with the state's own: the first step after it that writes the memory copies it once,
and each thread's first step after it can copy its language state likewise, when it updates that
state in place. The tests check the memory's copies as Lean's interpreter runs a pool
(`FVM.Tests.Concurrency.Pool.Run.InPlace.LetterFirst`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## Hollow states -/

/-- **A first fault, hollow**: the configuration its move left, hollow (`Cfg.hollow`). -/
def LetterFirst.FirstFault.hollow (p : Prog σ μ ε E C R M) (blank : μ)
    (f : LetterFirst.FirstFault σ μ ε E C R) : LetterFirst.FirstFault σ μ ε E C R :=
  { f with cfg := f.cfg.hollow p blank }

/-- **A letter-first run's state, hollow**: its configuration hollow, and the configuration its
first fault left. -/
def LetterFirst.State.hollow (p : Prog σ μ ε E C R M) (blank : μ)
    (s : LetterFirst.State σ μ ε E C R) : LetterFirst.State σ μ ε E C R :=
  { s with cfg := s.cfg.hollow p blank,
           first := s.first.map (LetterFirst.FirstFault.hollow p blank) }

/-- **A letter-first run's end, hollow**: its last state hollow. -/
def LetterFirst.End.hollow (p : Prog σ μ ε E C R M) (blank : μ)
    (e : LetterFirst.End σ μ ε E C R) : LetterFirst.End σ μ ε E C R :=
  { e with st := e.st.hollow p blank }

section Hollow

variable (p : Prog σ μ ε E C R M) (blank : μ)

@[simp] theorem LetterFirst.State.hollow_n (s : LetterFirst.State σ μ ε E C R) :
    (s.hollow p blank).n = s.n := rfl

@[simp] theorem LetterFirst.State.hollow_silenced (s : LetterFirst.State σ μ ε E C R) :
    (s.hollow p blank).silenced = s.silenced := rfl

@[simp] theorem LetterFirst.State.hollow_len (s : LetterFirst.State σ μ ε E C R) :
    (s.hollow p blank).len = s.len := rfl

/-- **A hollow state offers the scheduler the same threads.** -/
theorem LetterFirst.State.ready_hollow (s : LetterFirst.State σ μ ε E C R) :
    (s.hollow p blank).ready = s.ready := by
  simp only [LetterFirst.State.ready, LetterFirst.State.hollow, Cfg.readyList_hollow]
  rfl

/-- **A hollow state is cut where the state is.** -/
theorem LetterFirst.State.cutAt_hollow (cap : Option Nat) (s : LetterFirst.State σ μ ε E C R) :
    (s.hollow p blank).cutAt cap = s.cutAt cap := by
  obtain ⟨n, cfg, sil, len, first⟩ := s
  cases cap <;> cases first <;> rfl

/-- Where a move leads does not read the state's configuration: the move's replaces it. -/
theorem LetterFirst.afterMove_cfg (s : LetterFirst.State σ μ ε E C R) (k : Cfg σ μ E C R)
    (i : Tid) (l : List (Ev E M)) (x : Except (Fault ε) Unit × Cfg σ μ E C R) :
    LetterFirst.afterMove p { s with cfg := k } i l x = LetterFirst.afterMove p s i l x := by
  obtain ⟨r, k'⟩ := x
  cases r <;> rfl

/-- **Where a move leads from a hollow state, the move's configuration hollow, is where it leads,
hollowed.** -/
theorem LetterFirst.afterMove_hollow (s : LetterFirst.State σ μ ε E C R) (i : Tid)
    (l : List (Ev E M)) (r : Except (Fault ε) Unit) (k' : Cfg σ μ E C R) :
    LetterFirst.afterMove p (s.hollow p blank) i l (r, k'.hollow p blank) =
      (LetterFirst.afterMove p s i l (r, k')).map (LetterFirst.State.hollow p blank)
        (LetterFirst.End.hollow p blank) := by
  -- a move that goes on, the run ending when no thread that is not silenced can move
  have hg : ∀ s' : LetterFirst.State σ μ ε E C R,
      (if (s'.hollow p blank).ready.isEmpty then Sum.inr ⟨s'.hollow p blank, .ok (), false⟩
        else Sum.inl (s'.hollow p blank) :
          LetterFirst.State σ μ ε E C R ⊕ LetterFirst.End σ μ ε E C R) =
        (if s'.ready.isEmpty then Sum.inr ⟨s', .ok (), false⟩ else Sum.inl s').map
          (LetterFirst.State.hollow p blank) (LetterFirst.End.hollow p blank) := by
    intro s'
    rw [LetterFirst.State.ready_hollow]
    split <;> rfl
  obtain ⟨n, cfg, sil, len, first⟩ := s
  cases r with
  | ok u => exact hg ⟨n + 1, k', sil, len + l.length, first⟩
  | error f =>
    by_cases hk : f.kind p.kind p.poolKinds = .ub
    · simp only [LetterFirst.afterMove, hk, ↓reduceIte]
      cases first with
      | none => exact hg ⟨n + 1, k', (i, f) :: sil, len + l.length,
          some ⟨i, f, len + l.length, k', n + 1⟩⟩
      | some g => exact hg ⟨n + 1, k', (i, f) :: sil, len + l.length, some g⟩
    · simp only [LetterFirst.afterMove, hk, ↓reduceIte]
      rfl

end Hollow

/-! ## A letter-first step in place -/

/-- **One step of the letter-first run in place**: as `LetterFirst.step`, with the state taken
apart into its fields once the scheduler has picked a thread, so that the step holds no other
reference to the configuration while the move runs, the move in place (`moveIn`), and the next
state built from the parts. A thread with no move ends the run, as in `LetterFirst.step`. Equal to
the step, hollowed, from a hollow state (`LetterFirst.stepIn_hollow`). -/
def LetterFirst.stepIn (p : Prog σ μ ε E C R M) (po : POrc) (blank : μ) {P : Type} (π : μ → P)
    (after : P → μ → List M) (cap : Option Nat) (s : LetterFirst.State σ μ ε E C R) :
    T (Ev E M) (LetterFirst.State σ μ ε E C R ⊕ LetterFirst.End σ μ ε E C R) :=
  if s.cutAt cap then .ret [] (.inr ⟨s, .ok (), true⟩) else
  let rdy := s.ready
  match rdy[po.sched s.n % rdy.length]? with
  | none => .ret [] (.inr ⟨s, .ok (), false⟩)
  | some i =>
    match s with
    | ⟨n, cfg, sil, len, first⟩ =>
      match moveIn p po blank π after cfg i with
      | .inl k => .ret [] (.inr ⟨⟨n, k, sil, len, first⟩, .ok (), false⟩)
      | .inr (.ret l (r, k')) =>
        .ret l (LetterFirst.afterMove p ⟨n, k', sil, len, first⟩ i l (r, k'))
      | .inr (.div d) => .div d

/-- A letter-first step's result with its state or end hollow. -/
def LetterFirst.stepHollow (p : Prog σ μ ε E C R M) (blank : μ) :
    T (Ev E M) (LetterFirst.State σ μ ε E C R ⊕ LetterFirst.End σ μ ε E C R) →
      T (Ev E M) (LetterFirst.State σ μ ε E C R ⊕ LetterFirst.End σ μ ε E C R)
  | .ret l x => .ret l (x.map (LetterFirst.State.hollow p blank) (LetterFirst.End.hollow p blank))
  | .div d => .div d

/-- **The letter-first step in place from a hollow state is the step, hollowed**, for a program
whose memory events read the memory before the step through the summary. -/
theorem LetterFirst.stepIn_hollow {p : Prog σ μ ε E C R M} {blank : μ} {P : Type} {π : μ → P}
    {after : P → μ → List M} (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc)
    (cap : Option Nat) (s : LetterFirst.State σ μ ε E C R) :
    LetterFirst.stepIn p po blank π after cap (s.hollow p blank) =
      LetterFirst.stepHollow p blank (LetterFirst.step p po cap s) := by
  obtain ⟨n, cfg, sil, len, first⟩ := s
  simp only [LetterFirst.stepIn, LetterFirst.step, LetterFirst.State.cutAt_hollow,
    LetterFirst.State.ready_hollow, LetterFirst.State.hollow_n]
  by_cases hc : LetterFirst.State.cutAt cap ⟨n, cfg, sil, len, first⟩ = true
  · simp only [hc, ↓reduceIte]
    rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hn
      simp only [hn]
      rfl
    · rename_i i hi
      simp only [hi, LetterFirst.State.hollow]
      rw [moveIn_hollow hx po cfg i]
      cases move p po cfg i with
      | none => rfl
      | some x =>
        cases x with
        | div d => rfl
        | ret l q =>
          obtain ⟨r, k'⟩ := q
          have h := (LetterFirst.afterMove_cfg p
            ((⟨n, cfg, sil, len, first⟩ : LetterFirst.State σ μ ε E C R).hollow p blank)
            (k'.hollow p blank) i l (r, k'.hollow p blank)).trans
            (LetterFirst.afterMove_hollow p blank _ i l r k')
          exact congrArg (T.ret l) h

/-! ## The run in place -/

/-- **The executable letter-first run**: at most `fuel` steps of `LetterFirst.step` from the start,
in the trace layer's fuelled loop, with the observer `tap` folding into `o` the summary `obs s` of
each state `s`, taken before its step, and the events the step emitted. Its end, when it finishes
within its fuel, is the letter-first run's (`LetterFirst.runExec_done`). -/
def LetterFirst.runExec (p : Prog σ μ ε E C R M) (po : POrc) (cap : Option Nat) (fuel : Nat)
    {O Q : Type} (obs : LetterFirst.State σ μ ε E C R → Q) (tap : O → Q → List (Ev E M) → O)
    (o : O) (k : Cfg σ μ E C R) :
    Exec.Halt (Ev E M) (LetterFirst.State σ μ ε E C R) (LetterFirst.End σ μ ε E C R) × O :=
  Exec.loop (LetterFirst.step p po cap) obs tap fuel #[] o (LetterFirst.State.init k)

/-- **The executable letter-first run in place**: at most `fuel` letter-first steps in place
(`LetterFirst.stepIn`) from the start hollowed, in the trace layer's fuelled loop, with the
observer as in `LetterFirst.runExec`. Its events, end and observer's accumulator are those of
`LetterFirst.runExec`, its states hollow (`LetterFirst.runExecIn_eq`), for a program whose memory
events read the memory before a step through the summary `π` (`p.ext m m' = after (π m) m'`) and
an observer that reads a state as its hollow form does. A program with no memory events takes
`π := fun _ => ()` and `after := fun _ _ => []`. Compiled, it updates the memory in place only when
neither the summary `π` nor the observer's summary `obs` keeps any part of the memory: under
`π := id`, or an observer that returns the memory, each step copies it. -/
def LetterFirst.runExecIn (p : Prog σ μ ε E C R M) (po : POrc) (blank : μ) {P : Type}
    (π : μ → P) (after : P → μ → List M) (cap : Option Nat) (fuel : Nat) {O Q : Type}
    (obs : LetterFirst.State σ μ ε E C R → Q) (tap : O → Q → List (Ev E M) → O) (o : O)
    (k : Cfg σ μ E C R) :
    Exec.Halt (Ev E M) (LetterFirst.State σ μ ε E C R) (LetterFirst.End σ μ ε E C R) × O :=
  Exec.loop (LetterFirst.stepIn p po blank π after cap) obs tap fuel #[] o
    ((LetterFirst.State.init k).hollow p blank)

/-- An executable letter-first run's end with its state hollow. -/
def LetterFirst.haltHollow (p : Prog σ μ ε E C R M) (blank : μ) :
    Exec.Halt (Ev E M) (LetterFirst.State σ μ ε E C R) (LetterFirst.End σ μ ε E C R) →
      Exec.Halt (Ev E M) (LetterFirst.State σ μ ε E C R) (LetterFirst.End σ μ ε E C R)
  | .done evs e => .done evs (e.hollow p blank)
  | .outOfFuel evs s => .outOfFuel evs (s.hollow p blank)
  | .stuck evs => .stuck evs

/-- **The fuelled loop of letter-first steps in place from a hollow state** is the loop of
letter-first steps, its end hollowed, with the observer reading each state hollow. -/
theorem LetterFirst.loop_hollow {p : Prog σ μ ε E C R M} {blank : μ} {P : Type} {π : μ → P}
    {after : P → μ → List M} (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc)
    (cap : Option Nat) {O Q : Type} (obs : LetterFirst.State σ μ ε E C R → Q)
    (tap : O → Q → List (Ev E M) → O) :
    ∀ (fuel : Nat) (acc : Array (Ev E M)) (o : O) (s : LetterFirst.State σ μ ε E C R),
      Exec.loop (LetterFirst.stepIn p po blank π after cap) obs tap fuel acc o
          (s.hollow p blank) =
        Prod.map (LetterFirst.haltHollow p blank) id
          (Exec.loop (LetterFirst.step p po cap) (fun s => obs (s.hollow p blank)) tap fuel acc o
            s)
  | 0, _, _, _ => rfl
  | fuel + 1, acc, o, s => by
    simp only [Exec.loop, LetterFirst.stepIn_hollow hx po cap s]
    cases LetterFirst.step p po cap s with
    | div d => rfl
    | ret l y =>
      cases y with
      | inl s' => exact LetterFirst.loop_hollow hx po cap obs tap fuel _ _ s'
      | inr e => rfl

/-- **The letter-first run in place is the executable letter-first run, hollowed**: the same
events and the same end, its states hollow, and the same observer's accumulator, for an observer
that reads a state as its hollow form does (`hobs`), such as one that reads the scheduler's pick,
the step index and the count of events (`LetterFirst.State.ready_hollow`). -/
theorem LetterFirst.runExecIn_eq {p : Prog σ μ ε E C R M} {blank : μ} {P : Type} {π : μ → P}
    {after : P → μ → List M} (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc)
    (cap : Option Nat) (fuel : Nat) {O Q : Type} {obs : LetterFirst.State σ μ ε E C R → Q}
    (hobs : ∀ s, obs (s.hollow p blank) = obs s) (tap : O → Q → List (Ev E M) → O) (o : O)
    (k : Cfg σ μ E C R) :
    LetterFirst.runExecIn p po blank π after cap fuel obs tap o k =
      Prod.map (LetterFirst.haltHollow p blank) id
        (LetterFirst.runExec p po cap fuel obs tap o k) := by
  have h : (fun s => obs (LetterFirst.State.hollow p blank s)) = obs := funext hobs
  unfold LetterFirst.runExecIn LetterFirst.runExec
  rw [LetterFirst.loop_hollow hx po cap obs tap fuel #[] o, h]

/-- **An executable letter-first run that finishes within its fuel is the letter-first run**
(`LetterFirst.run`), with the same events and end, whatever its observer. -/
theorem LetterFirst.runExec_done (p : Prog σ μ ε E C R M) (po : POrc) (cap : Option Nat)
    (fuel : Nat) {O Q : Type} (obs : LetterFirst.State σ μ ε E C R → Q)
    (tap : O → Q → List (Ev E M) → O) (o : O) (k : Cfg σ μ E C R) {out : Array (Ev E M)}
    {e : LetterFirst.End σ μ ε E C R}
    (h : (LetterFirst.runExec p po cap fuel obs tap o k).1 = .done out e) :
    LetterFirst.run p po k cap = .ret out.toList e := by
  unfold LetterFirst.runExec at h
  generalize hl : Exec.loop (LetterFirst.step p po cap) obs tap fuel #[] o
    (LetterFirst.State.init k) = r at h
  obtain ⟨h₁, o'⟩ := r
  subst h
  obtain ⟨t, ht, hi⟩ := Exec.loop_done _ _ _ fuel #[] o _ out e o' hl
  simp only [List.nil_append] at ht
  rw [ht]
  exact hi

/-- **A letter-first run in place that finishes within its fuel is the letter-first run**
(`LetterFirst.run`), with the same events and end, its end hollow, whatever its observer. -/
theorem LetterFirst.runExecIn_done {p : Prog σ μ ε E C R M} {blank : μ} {P : Type} {π : μ → P}
    {after : P → μ → List M} (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc)
    (cap : Option Nat) (fuel : Nat) {O Q : Type} (obs : LetterFirst.State σ μ ε E C R → Q)
    (tap : O → Q → List (Ev E M) → O) (o : O) (k : Cfg σ μ E C R) {out : Array (Ev E M)}
    {e : LetterFirst.End σ μ ε E C R}
    (h : (LetterFirst.runExecIn p po blank π after cap fuel obs tap o k).1 = .done out e) :
    ∃ e', LetterFirst.run p po k cap = .ret out.toList e' ∧ e = e'.hollow p blank := by
  unfold LetterFirst.runExecIn at h
  rw [LetterFirst.loop_hollow hx po cap obs tap fuel #[] o] at h
  cases hr : (LetterFirst.runExec p po cap fuel (fun s => obs (s.hollow p blank)) tap o k).1 with
  | done evs e' =>
    unfold LetterFirst.runExec at hr
    rw [Prod.map_fst, hr] at h
    simp only [LetterFirst.haltHollow, Exec.Halt.done.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e', LetterFirst.runExec_done p po cap fuel _ tap o k hr, rfl⟩
  | outOfFuel evs s =>
    unfold LetterFirst.runExec at hr
    rw [Prod.map_fst, hr] at h
    cases h
  | stuck evs =>
    unfold LetterFirst.runExec at hr
    rw [Prod.map_fst, hr] at h
    cases h

end FVM.Concurrency
