import FVM.Libraries.Concurrency.Pool.Run
import FVM.Libraries.Concurrency.Pool.LetterFirst
import FVM.Libraries.Concurrency.Pool.Readings

/-!
# Each thread's events, read by an automaton with data

A per-thread fact about every log a judgement examines, proved one move at a time. An automaton
with data (`ThreadAuto`) reads one thread's events: its states carry the data (the values a thread
read, the registers they bind), a step reads one event, and a thread's reading starts in one of the
states its automaton gives that thread. It reads a word when some sequence of steps does
(`ThreadAuto.Reads`), and what it reads from a start is prefix-closed
(`ThreadAuto.Accepts.of_prefix`). Some facts about readings hold for any automaton: a property
every step keeps holds along a reading (`ThreadAuto.Reads.inv`), a word whose events each step
within a property is read (`ThreadAuto.Reads.of_inv`), a reading splits at each of its events
(`ThreadAuto.Reads.split`), and an automaton over labels reads a thread's events through a partial
map to labels, an event with no label read in place (`ThreadAuto.comap`).

**The run lemma** (`RunJ.accepts`): for any program, any judge that judges a faulting move by events
of the faulting thread only (`Judge.OfThread`; a judge that keeps only some of the move's events is
one, `Judge.Sub.ofThread`), and an invariant `Inv` of each thread's own part of its entry at an
automaton state that the moves follow (`ThreadAuto.Follows`: a move without a fault from an entry
`Inv i` holds of at `q` emits events read from `q` to some `q'` and leaves the thread at an entry
`Inv i` holds of at `q'`, a thread it creates starts at an entry `Inv` holds of at a start, and a
faulting move's judged events are read from `q`), every thread's events in every log of a run with
silenced threads (`RunJ`) are none or read from one of its starts (`RunJ.accepts`), and each fault
comes at a state the invariant's companion `Ends` places it at (`RunJ.ends_at`). The proof is an
induction on the run, one move at a time, so it holds of a log that stops anywhere, inside a loop
that need not end too: a move's events are all its thread's (`move_tags`), and a move changes no
other thread's own part (`StepCase.other`, `MoveFault.cfg`), so another thread's reading and
invariant stay as they were.

The invariant reads a thread's own part of its entry (`Thr.own`: its id, language state, status,
history and count of creations), not the shared memory and not the marks other threads set on its
entry (joined, detached): an automaton with data reads every value a thread reads as data of its
own, so a per-thread fact needs none of them. The count of creations gives the ids of the threads
a thread creates (`Thr.next`).

**Credits.** An automaton with data keeps letters read in its state, as the finite-memory automata
of M. Kaminski and N. Francez, "Finite-Memory Automata", TCS 134(2), 1994, keep them in registers;
the run lemma proves each thread alone with interference freedom given by the own part, after
S. Owicki and D. Gries, "An Axiomatic Proof Technique for Parallel Programs I", Acta Inform. 6,
1976 (docs: credits, "The pool").
-/

namespace FVM.Concurrency

open FVM FVM.Memory

/-! ## Automata with data over a thread's events -/

/-- **An automaton with data over one thread's events**, of states `Q` over events `α`: the states
in which thread `t`'s reading may start, and a step relation reading one event. The data a thread's
events carry, such as the values it read and the registers they bind, lives in the states. After
the finite-memory automata of Kaminski and Francez (docs: credits, "The pool"). -/
structure ThreadAuto (α Q : Type) where
  /-- the states in which thread `t`'s reading may start -/
  init : Tid → Q → Prop
  /-- reading event `a` from state `q` may lead to state `q'` -/
  step : Q → α → Q → Prop

namespace ThreadAuto

variable {α Q : Type}

/-- **Reading a word**: from `q`, reading the events of `w` one at a time may lead to `q'`. -/
inductive Reads (A : ThreadAuto α Q) : Q → List α → Q → Prop where
  /-- the empty word, read from `q`, stays at `q` -/
  | nil (q : Q) : Reads A q [] q
  /-- one step, then the rest of the word -/
  | cons {q q₁ q₂ : Q} {a : α} {w : List α} : A.step q a q₁ → Reads A q₁ w q₂ →
      Reads A q (a :: w) q₂

/-- **Thread `t`'s automaton reads `w`** from one of `t`'s starts, without getting stuck. -/
def Accepts (A : ThreadAuto α Q) (t : Tid) (w : List α) : Prop :=
  ∃ q₀ q, A.init t q₀ ∧ A.Reads q₀ w q

variable {A : ThreadAuto α Q}

theorem Reads.append {q q₁ q₂ : Q} {w w' : List α} (h : A.Reads q w q₁) (h' : A.Reads q₁ w' q₂) :
    A.Reads q (w ++ w') q₂ := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

theorem Reads.of_append {q q₂ : Q} {w w' : List α} (h : A.Reads q (w ++ w') q₂) :
    ∃ q₁, A.Reads q w q₁ ∧ A.Reads q₁ w' q₂ := by
  induction w generalizing q with
  | nil => exact ⟨q, .nil q, h⟩
  | cons a w ih =>
    cases h with
    | cons hs hr =>
      obtain ⟨q₁, h₁, h₂⟩ := ih hr
      exact ⟨q₁, .cons hs h₁, h₂⟩

theorem reads_singleton {q q' : Q} {a : α} : A.Reads q [a] q' ↔ A.step q a q' := by
  constructor
  · intro h
    cases h with
    | cons hs hr => cases hr; exact hs
  · intro h; exact .cons h (.nil q')

/-- **What an automaton reads from a start is prefix-closed.** -/
theorem Accepts.of_prefix {t : Tid} {w w' : List α} (h : A.Accepts t w') (hp : w <+: w') :
    A.Accepts t w := by
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨q₀, q, hi, hr⟩ := h
  obtain ⟨q₁, h₁, -⟩ := hr.of_append
  exact ⟨q₀, q₁, hi, h₁⟩

/-- **A reading keeps what every step keeps**: a property of states that every step keeps holds at
the end of a reading from a state that has it. -/
theorem Reads.inv {P : Q → Prop} (hs : ∀ q a q', A.step q a q' → P q → P q') {q q' : Q}
    {w : List α} (h : A.Reads q w q') (hp : P q) : P q' := by
  induction h with
  | nil => exact hp
  | cons hst _ ih => exact ih (hs _ _ _ hst hp)

/-- **A word read within a property**: when each event of `w` steps from every state that has `P`
to one that has it, `w` is read from each state that has `P` to one that has it. -/
theorem Reads.of_inv {P : Q → Prop} {w : List α}
    (h : ∀ q, P q → ∀ a ∈ w, ∃ q', A.step q a q' ∧ P q') :
    ∀ {q : Q}, P q → ∃ q', A.Reads q w q' ∧ P q' := by
  induction w with
  | nil => exact fun hp => ⟨_, .nil _, hp⟩
  | cons a w ih =>
    intro q hp
    obtain ⟨q₁, hs, hp₁⟩ := h q hp a List.mem_cons_self
    obtain ⟨q', hr, hp'⟩ := ih (fun q hq b hb => h q hq b (List.mem_cons_of_mem _ hb)) hp₁
    exact ⟨q', .cons hs hr, hp'⟩

/-- **A reading split at one of its events**: the event at index `j` is read by one step, after a
reading of the events before it and before a reading of those after it. -/
theorem Reads.split {q q' : Q} {w : List α} (h : A.Reads q w q') {j : Nat} {a : α}
    (hj : w[j]? = some a) :
    ∃ q₁ q₂, A.Reads q (w.take j) q₁ ∧ A.step q₁ a q₂ ∧ A.Reads q₂ (w.drop (j + 1)) q' := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  have hw : w = w.take j ++ (w[j] :: w.drop (j + 1)) := by
    rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  rw [hw] at h
  obtain ⟨q₁, h₁, h₂⟩ := h.of_append
  cases h₂ with
  | cons hs hr => exact ⟨q₁, _, h₁, hs, hr⟩

/-- **An automaton read through a partial map of events**: an event that `f` maps to `a` is read as
`a`, and one that `f` maps to nothing is a step that stays. A language whose facts are about the
labels of its events, which some events lack, reads its events so. -/
def comap {β : Type} (f : β → Option α) (A : ThreadAuto α Q) : ThreadAuto β Q where
  init := A.init
  step q b q' := match f b with
    | some a => A.step q a q'
    | none => q' = q

theorem reads_comap {β : Type} {f : β → Option α} {q q' : Q} {w : List β} :
    (A.comap f).Reads q w q' ↔ A.Reads q (w.filterMap f) q' := by
  induction w generalizing q with
  | nil =>
    constructor
    · intro h; cases h; exact .nil _
    · intro h; cases h; exact .nil _
  | cons b w ih =>
    cases hb : f b with
    | none =>
      simp only [List.filterMap_cons, hb]
      constructor
      · intro h
        cases h with
        | cons hs hr =>
          simp only [comap, hb] at hs
          subst hs; exact ih.mp hr
      · intro h
        exact .cons (by simp only [comap, hb]) (ih.mpr h)
    | some a =>
      simp only [List.filterMap_cons, hb]
      constructor
      · intro h
        cases h with
        | cons hs hr =>
          simp only [comap, hb] at hs
          exact .cons hs (ih.mp hr)
      · intro h
        cases h with
        | cons hs hr => exact .cons (by simp only [comap, hb]; exact hs) (ih.mpr hr)

theorem accepts_comap {β : Type} {f : β → Option α} {t : Tid} {w : List β} :
    (A.comap f).Accepts t w ↔ A.Accepts t (w.filterMap f) :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => reads_comap

end ThreadAuto

variable {σ μ ε E C R M Q : Type}

/-! ## A thread's events in a log -/

/-- **A thread's events in events all of thread `i`**: all of them, untagged, for `i`; none for
another thread. -/
theorem filterMap_sel_of_tags {l : List (Ev E M)} {i : Tid} (h : ∀ e ∈ l, e.1 = i) (t : Tid) :
    l.filterMap (selThr t) = if t = i then l.map Prod.snd else [] := by
  induction l with
  | nil => split <;> rfl
  | cons e l ih =>
    have he : e.1 = i := h e List.mem_cons_self
    have ih := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    obtain ⟨j, pe⟩ := e
    simp only at he
    subst he
    by_cases ht : t = j
    · subst ht; simp [selThr, ih]
    · simp [selThr, ih, ht, Ne.symm ht]

/-! ## Judges that keep a faulting move's events -/

/-- **A judge that judges a faulting move by events of its thread only**: every event by which `J`
judges a faulting move of thread `i` of the program `p`, at the pool oracle `po`, is `i`'s. What the
run lemma asks of a judge. -/
def Judge.OfThread (J : Judge σ μ ε E C R M) (p : Prog σ μ ε E C R M) (po : POrc) : Prop :=
  ∀ k i f l' l'' k', MoveFault p po k i l' f k' → J k i f l' l'' → ∀ e ∈ l'', e.1 = i

/-- **A judge that keeps only some of a faulting move's events**: every event it judges the move by
is one the move emitted. Every judge of `Pool.LetterFirst` and `Pool.Readings` is one. -/
def Judge.Sub (J : Judge σ μ ε E C R M) : Prop :=
  ∀ k i f l' l'', J k i f l' l'' → ∀ e ∈ l'', e ∈ l'

/-- **A judge that keeps only some of a faulting move's events judges it by its thread's**: every
event of a move is its thread's (`move_tags`). -/
theorem Judge.Sub.ofThread {J : Judge σ μ ε E C R M} (hJ : J.Sub) {p : Prog σ μ ε E C R M}
    {po : POrc} : J.OfThread p po :=
  fun _ _ _ _ _ _ he hj e he' => (move_tags he).2.1 e (hJ _ _ _ _ _ hj e he')

theorem Judge.whole_sub : (Judge.whole : Judge σ μ ε E C R M).Sub := by
  rintro k i f l' l'' rfl e he
  exact he

theorem Judge.keep_sub (keep : Ev E M → Bool) : (Judge.keep keep : Judge σ μ ε E C R M).Sub := by
  rintro k i f l' l'' (rfl | rfl) e he
  · exact he
  · exact (List.mem_filter.mp he).1

theorem Judge.ubAlways_sub (keep drop : Ev E M → Bool) (p : Prog σ μ ε E C R M) (po : POrc) :
    (Judge.ubAlways keep drop p po).Sub := by
  rintro k i f l' l'' (rfl | rfl | ⟨-, rfl⟩) e he
  · exact he
  · exact (List.mem_filter.mp he).1
  · exact (List.mem_filter.mp he).1

theorem Judge.unexec_sub (keep drop : Ev E M → Bool) (p : Prog σ μ ε E C R M) (po : POrc) :
    (Judge.unexec keep drop p po).Sub := by
  rintro k i f l' l'' (⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl⟩) e he
  · exact (List.mem_filter.mp he).1
  · exact (List.mem_filter.mp he).1
  · exact he

theorem Judge.reading_sub (r : Reading) (keep drop : Ev E M → Bool) (p : Prog σ μ ε E C R M)
    (po : POrc) : (Judge.reading r keep drop p po).Sub :=
  Judge.unexec_sub _ _ p po

theorem Judge.fixed_sub (keep drop : Ev E M → Bool) :
    (Judge.fixed keep drop : Judge σ μ ε E C R M).Sub := by
  rintro k i f l' l'' ⟨rfl, -, -⟩ e he
  exact he

/-! ## Other threads across a move -/

/-- **A thread's own part of its entry**: the entry with the marks of a join or a detach cleared,
the only fields another thread's move sets. -/
def Thr.own {σ μ E C R : Type} (th : Thr σ μ E C R) : Thr σ μ E C R :=
  { th with joined := false, detached := false }

@[simp] theorem Thr.own_id (th : Thr σ μ E C R) : th.own.id = th.id := rfl
@[simp] theorem Thr.own_st (th : Thr σ μ E C R) : th.own.st = th.st := rfl
@[simp] theorem Thr.own_status (th : Thr σ μ E C R) : th.own.status = th.status := rfl
@[simp] theorem Thr.own_hist (th : Thr σ μ E C R) : th.own.hist = th.hist := rfl
@[simp] theorem Thr.own_joined (th : Thr σ μ E C R) : th.own.joined = false := rfl
@[simp] theorem Thr.own_detached (th : Thr σ μ E C R) : th.own.detached = false := rfl
@[simp] theorem Thr.own_kids (th : Thr σ μ E C R) : th.own.kids = th.kids := rfl

/-- **A move without a fault changes no other thread's own part** (`Thr.own`): it marks a thread
it joins or detaches, and nothing else of it. -/
theorem StepCase.other {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : StepCase p po k i l k') {t : Tid} (hti : t ≠ i)
    {u : Thr σ μ E C R} (ht : k.get t = some u) :
    ∃ u', k'.get t = some u' ∧ u'.own = u.own := by
  cases h with
  | @step th c l₁ nx s' hth hst _ _ =>
    refine ⟨u, ?_, rfl⟩
    rw [Cfg.get_after p k hth, ite_eq_right hti, ht]; rfl
  | @join th u₀ t₀ f r₀ hth hst hu0 hus0 _ =>
    rw [Cfg.get_wake k _ hth hu0 (join_ne hth hst hu0 hus0), ite_eq_right hti]
    by_cases htt : t = t₀
    · subst htt
      rw [hu0] at ht; cases ht
      exact ⟨{ u with joined := true }, by simp, rfl⟩
    · exact ⟨u, by rw [ite_eq_right htt, ht], rfl⟩
  | @wake th q c hth hst _ =>
    exact ⟨u, by rw [Cfg.get_unblock k _ hth, ite_eq_right hti, ht], rfl⟩
  | @detach th u₀ t₀ c hth hst hu0 _ _ =>
    rw [Cfg.get_detachT k _ hth hu0, ite_eq_right hti]
    by_cases htt : t = t₀
    · subst htt
      rw [hu0] at ht; cases ht
      exact ⟨{ u with detached := true }, by simp, rfl⟩
    · exact ⟨u, by rw [ite_eq_right htt, ht], rfl⟩
  | bar hth hst hb =>
    obtain ⟨pe, st, -, -, -, h⟩ := Cfg.barMove_ok hb
    refine ⟨u, ?_, rfl⟩
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [Cfg.get_of_thr h, Cfg.get_upd_ne _ (by simpa using Cfg.get_id hth) hti, ht]

/-- **A faulting move leaves the configuration as it was, or saves its thread's step**: a thread
error or a join of itself saves the step's state with the thread's status kept (`Cfg.answer`); a
wake-up, a detach or a barrier request that faults changes nothing. -/
theorem MoveFault.cfg {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {f : Fault ε} (h : MoveFault p po k i l f k') :
    k' = k ∨ ∃ th l₁ s', k.get i = some th ∧ k' = k.save p i th l₁ s' th.status := by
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
      | ret l₁ x =>
        rw [hr] at h
        obtain ⟨res, s'⟩ := x
        cases res with
        | error e' =>
          simp only [Cfg.answerT, Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
          exact .inr ⟨th, l₁, s', rfl, h.2.2.symm⟩
        | ok nx =>
          simp only [Cfg.answerT, Cfg.answer] at h
          split at h
          · simp only [T.ret.injEq, Prod.mk.injEq] at h
            exact .inr ⟨th, l₁, s', rfl, h.2.2.symm⟩
          · simp only [T.ret.injEq, Prod.mk.injEq] at h
            exact absurd h.2.1 (by simp)
    | blocked w =>
      simp only [hst] at h
      left
      cases w with
      | join t g =>
        simp only [Cfg.resume] at h
        repeat' (first | split at h | simp only [Option.some.injEq, T.ret.injEq,
          Prod.mk.injEq] at h)
        all_goals first | exact h.2.2.symm | simp_all
      | cond q c =>
        simp only [Cfg.resume] at h
        split at h <;> simp_all
      | bar r =>
        simp only [Cfg.resume] at h
        obtain ⟨-, -, -, -, h'⟩ := Cfg.barMove_err h
        exact h'
      | detach t c =>
        simp only [Cfg.resume] at h
        repeat' (first | split at h | simp only [Option.some.injEq, T.ret.injEq,
          Prod.mk.injEq] at h)
        all_goals first | exact h.2.2.symm | simp_all

/-! ## The run lemma -/

/-- **An invariant of each thread's entry that the automaton follows**, for the program `p` at
the pool oracle `po`, its faulting moves judged by `J`: a proof of each thread alone, after
Owicki and Gries (docs: credits, "The pool"). `Inv i th q`: thread `i`, whose own part
of its entry is `th` (`Thr.own`), has been read so far to state `q`; `Ends i f q`: thread `i` may
stop at state `q` in fault `f` (`fun _ _ _ => True` when the faults need not be placed).
* `step`: a move without a fault of thread `i` from an entry `Inv i` holds of at `q` emits events
  the automaton reads from `q` to some `q'`, and leaves the thread at an entry `Inv i` holds of at
  `q'`;
* `spawn`: a thread such a move creates starts at an entry `Inv` holds of at one of its starts;
* `fault`: a faulting move of such a thread is judged by events the automaton reads from `q` to a
  state `Ends` holds of. -/
structure ThreadAuto.Follows (A : ThreadAuto (PoolEv E M) Q) (J : Judge σ μ ε E C R M)
    (p : Prog σ μ ε E C R M) (po : POrc) (Inv : Tid → Thr σ μ E C R → Q → Prop)
    (Ends : Tid → Fault ε → Q → Prop) : Prop where
  /-- a move without a fault is read, and keeps the invariant -/
  step : ∀ {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {q : Q} {l : List (Ev E M)},
    k.get i = some th → Inv i th.own q → MoveOk p po k i l k' →
    ∃ q', A.Reads q (l.map Prod.snd) q' ∧
      ∀ th', k'.get i = some th' → Inv i th'.own q'
  /-- a thread it creates starts at the invariant, at one of its starts -/
  spawn : ∀ {k k' : Cfg σ μ E C R} {i t : Tid} {th u : Thr σ μ E C R} {q : Q}
    {l : List (Ev E M)}, k.get i = some th → Inv i th.own q → MoveOk p po k i l k' →
    k.get t = none → k'.get t = some u → ∃ q₀, A.init t q₀ ∧ Inv t u.own q₀
  /-- a faulting move's judged events are read, to a state at which the thread may stop in its
  fault -/
  fault : ∀ {k k' : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} {q : Q} {f : Fault ε}
    {l' l'' : List (Ev E M)}, k.get i = some th → Inv i th.own q →
    MoveFault p po k i l' f k' → J k i f l' l'' →
    ∃ q', A.Reads q (l''.map Prod.snd) q' ∧ Ends i f q'

/-- **Every thread's events in a log read**, what the run lemma keeps along a run: a thread that
does not exist at `k` has no event and is not silenced; one that exists has its events read from
one of its starts, to a state at which its entry satisfies `Inv` unless it was silenced, and at
which `Ends` holds of its fault if it was. -/
def ThreadAuto.ReadsLog (A : ThreadAuto (PoolEv E M) Q) (Inv : Tid → Thr σ μ E C R → Q → Prop)
    (Ends : Tid → Fault ε → Q → Prop) (k : Cfg σ μ E C R) (L : List (Ev E M))
    (As : List (Tid × Fault ε)) : Prop :=
  (∀ t, k.get t = none → L.filterMap (selThr t) = [] ∧ ∀ f, (t, f) ∉ As) ∧
    ∀ t u, k.get t = some u → ∃ q₀ q, A.init t q₀ ∧ A.Reads q₀ (L.filterMap (selThr t)) q ∧
      ((∀ f, (t, f) ∉ As) → Inv t u.own q) ∧ ∀ f, (t, f) ∈ As → Ends t f q

section RunLemma

variable {A : ThreadAuto (PoolEv E M) Q} {J : Judge σ μ ε E C R M} {p : Prog σ μ ε E C R M}
  {po : POrc} {Inv : Tid → Thr σ μ E C R → Q → Prop} {Ends : Tid → Fault ε → Q → Prop}
  {k₀ : Cfg σ μ E C R}

/-- **A faulting move, judged, keeps what the run lemma keeps**, its thread silenced. -/
theorem ThreadAuto.ReadsLog.fault (hJ : J.OfThread p po) (hF : A.Follows J p po Inv Ends)
    {L l' l'' : List (Ev E M)} {k k' : Cfg σ μ E C R} {As : List (Tid × Fault ε)} {i : Tid}
    {f : Fault ε} (hg : A.ReadsLog Inv Ends k L As) (hni : ∀ g, (i, g) ∉ As)
    (he : MoveFault p po k i l' f k') (hj : J k i f l' l'') :
    A.ReadsLog Inv Ends k' (L ++ l'') ((i, f) :: As) := by
  obtain ⟨ihn, ihs⟩ := hg
  have htags : ∀ e ∈ l'', e.1 = i := hJ _ _ _ _ _ _ he hj
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp (move_tags he).1
  have hsame : ∀ t, t ≠ i → k'.get t = k.get t := by
    intro t hti
    rcases MoveFault.cfg he with rfl | ⟨th₀, l₁, s', hth₀, rfl⟩
    · rfl
    · exact Cfg.get_save p k hth₀ l₁ s' th₀.status t ▸ ite_eq_right hti
  refine ⟨fun t ht => ?_, fun t u hu => ?_⟩
  · have hti : t ≠ i := by
      rintro rfl
      rcases MoveFault.cfg he with rfl | ⟨th₀, l₁, s', hth₀, rfl⟩
      · rw [hth] at ht; cases ht
      · rw [Cfg.get_save p k hth₀, ite_eq_left rfl] at ht; cases ht
    obtain ⟨hn, hna⟩ := ihn t (hsame t hti ▸ ht)
    refine ⟨?_, fun g hg => ?_⟩
    · rw [List.filterMap_append, hn, filterMap_sel_of_tags htags, ite_eq_right hti]; rfl
    · rcases List.mem_cons.mp hg with hg | hg
      · exact hti (Prod.mk.inj hg).1
      · exact hna g hg
  · rw [List.filterMap_append, filterMap_sel_of_tags htags]
    by_cases hti : t = i
    · subst hti
      obtain ⟨q₀, q, hi, hr, hv, -⟩ := ihs t th hth
      obtain ⟨q', hr', hend⟩ := hF.fault hth (hv hni) he hj
      refine ⟨q₀, q', hi, by rw [ite_eq_left rfl]; exact hr.append hr',
        fun hn => absurd List.mem_cons_self (hn f), fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with hg | hg
      · cases hg; exact hend
      · exact absurd hg (hni g)
    · rw [ite_eq_right hti, List.append_nil]
      rw [hsame t hti] at hu
      obtain ⟨q₀, q, hi, hr, hv, hend⟩ := ihs t u hu
      refine ⟨q₀, q, hi, hr, fun hn => hv fun g hg => hn g (List.mem_cons_of_mem _ hg),
        fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with hg | hg
      · exact absurd (Prod.mk.inj hg).1 hti
      · exact hend g hg

/-- **Along a run with silenced threads, each thread's events are read**
(`ThreadAuto.ReadsLog`). -/
theorem ReachJ.readsLog (hJ : J.OfThread p po) (hF : A.Follows J p po Inv Ends)
    (hinit : ∀ t th, k₀.get t = some th → ∃ q₀, A.init t q₀ ∧ Inv t th.own q₀)
    {L : List (Ev E M)} {k : Cfg σ μ E C R} {As : List (Tid × Fault ε)}
    (h : ReachJ J p po k₀ L k As) : A.ReadsLog Inv Ends k L As := by
  induction h with
  | refl =>
    refine ⟨fun t _ => ⟨rfl, fun _ h => nomatch h⟩, fun t u hu => ?_⟩
    obtain ⟨q₀, hi, hv⟩ := hinit t u hu
    exact ⟨q₀, q₀, hi, .nil q₀, fun _ => hv, fun _ h => nomatch h⟩
  | @step L l k k' i As _ hni hm ih =>
    obtain ⟨ihn, ihs⟩ := ih
    have hc := MoveOk.cases hm
    have htags := (move_tags hm).2.1
    obtain ⟨th, hth⟩ := Cfg.has_iff.mp hc.has
    obtain ⟨qi₀, qi, hii, hri, hvi, -⟩ := ihs i th hth
    refine ⟨fun t ht => ?_, fun t u hu => ?_⟩
    · have hkt : k.get t = none := by
        cases hk : k.get t with
        | none => rfl
        | some u =>
          have := hc.has_mono (Cfg.has_of_get hk)
          rw [Cfg.has, ht] at this; cases this
      have hti : t ≠ i := by rintro rfl; rw [hth] at hkt; cases hkt
      obtain ⟨hn, hna⟩ := ihn t hkt
      refine ⟨?_, hna⟩
      rw [List.filterMap_append, hn, filterMap_sel_of_tags htags, ite_eq_right hti]; rfl
    · rw [List.filterMap_append, filterMap_sel_of_tags htags]
      by_cases hti : t = i
      · subst hti
        obtain ⟨q', hr', hv'⟩ := hF.step hth (hvi hni) hm
        exact ⟨qi₀, q', hii, by rw [ite_eq_left rfl]; exact hri.append hr', fun _ => hv' u hu,
          fun g hg => absurd hg (hni g)⟩
      · rw [ite_eq_right hti, List.append_nil]
        cases hk : k.get t with
        | none =>
          obtain ⟨hn, hna⟩ := ihn t hk
          obtain ⟨q₀, hi, hv⟩ := hF.spawn hth (hvi hni) hm hk hu
          exact ⟨q₀, q₀, hi, by rw [hn]; exact .nil q₀, fun _ => hv,
            fun g hg => absurd hg (hna g)⟩
        | some u₀ =>
          obtain ⟨u', hu', hown⟩ := hc.other hti hk
          rw [hu] at hu'; cases hu'
          obtain ⟨q₀, q, hi, hr, hv, hend⟩ := ihs t u₀ hk
          exact ⟨q₀, q, hi, hr, fun hn => by rw [hown]; exact hv hn, hend⟩
  | fault _ _ hni he hj ih => exact ih.fault hJ hF hni he hj

/-- **Every thread's events in a log of a run with silenced threads**: none, the thread neither
existing nor silenced, or read from one of its starts to a state at which `Ends` holds of each of
its faults. -/
theorem RunJ.reads (hJ : J.OfThread p po) (hF : A.Follows J p po Inv Ends)
    (hinit : ∀ t th, k₀.get t = some th → ∃ q₀, A.init t q₀ ∧ Inv t th.own q₀)
    {L : List (Ev E M)} {As : List (Tid × Fault ε)} (h : RunJ J p po k₀ L As) (t : Tid) :
    (L.filterMap (selThr t) = [] ∧ ∀ f, (t, f) ∉ As) ∨
      ∃ q₀ q, A.init t q₀ ∧ A.Reads q₀ (L.filterMap (selThr t)) q ∧
        ∀ f, (t, f) ∈ As → Ends t f q := by
  have hg : ∃ k, A.ReadsLog Inv Ends k L As := by
    cases h with
    | reach hr => exact ⟨_, hr.readsLog hJ hF hinit⟩
    | ends hr hni he hj => exact ⟨_, (hr.readsLog hJ hF hinit).fault hJ hF hni he hj⟩
  obtain ⟨k, hn, hs⟩ := hg
  cases hk : k.get t with
  | none => exact .inl (hn t hk)
  | some u =>
    obtain ⟨q₀, q, hi, hr, -, hend⟩ := hs t u hk
    exact .inr ⟨q₀, q, hi, hr, hend⟩

/-- **The run lemma**: for a judge that judges a faulting move by events of its thread only
(`Judge.OfThread`, which `Judge.Sub.ofThread` gives) and an invariant the automaton follows
(`ThreadAuto.Follows`) that holds of every thread of the start at one of its starts, every thread's
events in every log of a run with silenced threads (`RunJ`) are none, or read by its automaton from
one of its starts. A log that stops inside a loop that need not end is the log of a run too, so
its threads' events are read. -/
theorem RunJ.accepts (hJ : J.OfThread p po) (hF : A.Follows J p po Inv Ends)
    (hinit : ∀ t th, k₀.get t = some th → ∃ q₀, A.init t q₀ ∧ Inv t th.own q₀)
    {L : List (Ev E M)} {As : List (Tid × Fault ε)} (h : RunJ J p po k₀ L As) (t : Tid) :
    L.filterMap (selThr t) = [] ∨ A.Accepts t (L.filterMap (selThr t)) := by
  rcases h.reads hJ hF hinit t with ⟨hn, -⟩ | ⟨q₀, q, hi, hr, -⟩
  · exact .inl hn
  · exact .inr ⟨q₀, q, hi, hr⟩

/-- **Where a run's faults happen**: each fault `f` of thread `i` in a run with silenced threads
comes after the thread's events in the log are read from one of its starts to a state at which
`Ends i f` holds. -/
theorem RunJ.ends_at (hJ : J.OfThread p po) (hF : A.Follows J p po Inv Ends)
    (hinit : ∀ t th, k₀.get t = some th → ∃ q₀, A.init t q₀ ∧ Inv t th.own q₀)
    {L : List (Ev E M)} {As : List (Tid × Fault ε)} (h : RunJ J p po k₀ L As) {i : Tid}
    {f : Fault ε} (hf : (i, f) ∈ As) :
    ∃ q₀ q, A.init i q₀ ∧ A.Reads q₀ (L.filterMap (selThr i)) q ∧ Ends i f q := by
  rcases h.reads hJ hF hinit i with ⟨-, hna⟩ | ⟨q₀, q, hi, hr, hend⟩
  · exact absurd hf (hna f)
  · exact ⟨q₀, q, hi, hr, hend f hf⟩

end RunLemma

end FVM.Concurrency
