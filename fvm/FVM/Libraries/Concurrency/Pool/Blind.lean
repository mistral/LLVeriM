import FVM.Libraries.Concurrency.Pool.Local
import FVM.Libraries.Concurrency.Pool.Shape.Barrier

/-!
# The pool's runs with a fault are closed under common-thread re-orderings, for blind programs

The closure of the pool's runs under common-thread re-orderings (`SameCommon`, `Pool.Reinterleave`)
for programs blind to the shared memory, on the generic argument of `Pool.Commute` (docs: pool,
"Blind programs").

**Blind programs.** A pool whose memory answers reads is not closed under common-thread
re-orderings: a thread that emits a value another thread stored after its own previous event cannot
emit it before that event (`not_closed`, in `FVM.Tests.Concurrency.Pool.PostUB`, is the plainer
failure under `SameThreads`). The closure holds for programs that do not read the pool's memory
(`Prog.Blind`): a step's outcome, its memory events (`ext`) and a spawned child's state do not
depend on the memory the step starts from, and a step blocks only on constant predicates. A program
whose memory state is trivial is one, whatever its reads return: a read may return a value drawn
from the oracle, and a model of runs judges the log afterwards (docs: pool, "Models of runs"). Two
more conditions: each step emits at most one event (`Prog.OneEvent`; a re-ordering may put another
thread's event between two events of one step), and the memory-event hook can emit any events from
any memory (`Prog.ExtFree`; an arbitrary continuation is then replayed one event per move). The
memory itself is never compared: two configurations agree on a thread when its entries are equal
but for their language states' memory (`Thr.Eqv`, `Pool.Local`) and it has taken the same faults
(`PAgree`).

**The pool as a system of local moves** (`arbSys`; docs: pool, "Systems of local moves"):
states are configurations with the faults taken so far, moves those of arbitrary continuation
(`ArbMove`, `PostUB.Reach .arb`'s three moves). A move depends only on the threads it touches and
leaves the others as they were (`ArbMove.loc`, `ArbMove.frame`): a step reads only its own thread's
entry (a join blocks without looking at the joined thread, `Next.fault`), a wake-up from a join
reads the joined thread, whose join or failed join event it emits, and a `spawn` writes the child,
which its event names. A barrier or rendezvous move reads and writes its thread and the object its
event names (`Cfg.barMove_local`, `Cfg.barMove_frame_bar`), two states agreeing on an id when its
thread entries and its barrier and rendezvous objects agree (`Cfg.Agrees`); the fault of a stuck
pool reads every thread (`Cfg.stuck_congr`) and is about every one, and so is a join's fault for
another join of its thread pending (`Cfg.joinPending_agrees`). Those facts hold for every program
(`Pool.Local`); a blind program's steps make the same move from configurations that agree on what
it touches (`move_local`). In the configurations the system keeps to (`Cfg.WaitsOk`, which the
start's configuration meets), a thread that has not faulted waits only on a constant predicate, and
no thread waits to join itself.

**The closure** (`reinterleaveClosed_sameCommon`): a run with a `ub` fault is a run of the system
(`PostUB.Reach.runs`); it is replayed with one event per move (`ArbMove.normalize`: an arbitrary move
is split, `ArbMove.split`); re-ordered by `MoveSys.reorder`; and read back
(`MoveSys.Runs.reachPostUB`), the fault kept since the end agrees on every thread. A fault of
another kind than `ub` (an exit) ends its run; when it is silent (`Prog.QuietEnds`), the rest of the
run is re-ordered and the faulting move replayed last. An exit that emitted an event would need that
event to be about every thread (it ends them all), so that a common-thread re-ordering keeps it
last; the pool emits none. A join or a barrier fault of another kind (by default, only a breach of a
barrier's exit order; the language's kinds `Prog.poolKinds` say which) does emit its event, about
its thread and the thread or barrier it names only, so a re-ordering may move it before events that
no run then logs after it: the closure asks that no such fault end a run after a `ub` fault
(`NoPoolEndAfterUB`, under the default kinds `NoUnsupportedBarAfterUB`; it always holds when every
join and barrier fault is `ub`, `NoPoolEndAfterUB.of_kinds_ub`). A program whose join faults are
`ub` and that makes no barrier or rendezvous request meets it from a start where no thread waits at
one, since under arbitrary continuation only a faulted thread then waits at a barrier
(`PostUB.Reach.noBarWait`, `NoPoolEndAfterUB.of_noBarReq`). With the closure, truncation and
arbitrary continuation report the same undefined behaviour on every model prefix-reachable by
common-thread re-orderings (`rules_coincide_blind`; docs: pool, "Truncation and arbitrary
continuation").

**Whole moves** (`blockClosed`): re-ordering the run's moves whole (`SameBlocks`,
`MoveSys.reorderB`) needs no bound on the events of a step, so `Prog.OneEvent` is dropped. The runs
that end at their first fault (`StopMoves`: no arbitrary move) are closed under whole-move
re-orderings too (`stopBlockClosed`, `Pool.Replay`).

Programs that read the pool's memory at the keys their events name, and runs re-ordered at
re-labelled oracles, are in `Pool.Keyed`; the runs that end at their first fault, and programs that
read their oracles at counters of their own, in `Pool.Replay`.
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## Blind programs -/

/-- **A program blind to the shared memory**: a step's outcome does not depend on the memory it
starts from. From the same language state with any two memories in its memory component, a step
emits the same events, ends alike but for the memory of a spawned child's state (`Prog.REqv`), in
states equal but for their memory, with the same memory events (`ext`, read off the memories
before and after it). A step that blocks on a predicate blocks on a constant one, so a wake-up
does not read the memory either. A program whose memory state is trivial is one: a read may return
a value drawn from the oracle, whatever was written before, and leave its judgement to a model of
runs. -/
structure Prog.Blind (p : Prog σ μ ε E C R M) : Prop where
  /-- a step's outcome does not depend on the memory -/
  step : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (m m' : μ) (l : List E)
      (r : Except ε (Next σ μ C R)) (s₁ : σ),
    (p.step i c).run o (p.L.set m s) = .ret l (r, s₁) →
    ∃ r' s₁', (p.step i c).run o (p.L.set m' s) = .ret l (r', s₁') ∧ p.REqv r r' ∧
      p.SEq s₁ s₁' ∧ p.ext m (p.L.get s₁) = p.ext m' (p.L.get s₁')
  /-- a step blocks only on constant predicates -/
  cond : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (q : μ → Bool) (c' : C) (s₁ : σ),
    (p.step i c).run o s = .ret l (.ok (.block (.cond q c')), s₁) → ∀ m m', q m = q m'

/-- **The memory-event hook can emit any events from any memory**: some memory after any memory
gives them. An arbitrary continuation (`ArbStep`) can then emit a memory event alone, from any
memory, so its moves can be replayed one event at a time. A hook that reads the events off a log
the memory appends to qualifies, since some memory after any memory appends any events; the hook
that emits nothing qualifies only if there are no memory events (`M` empty). -/
def Prog.ExtFree (p : Prog σ μ ε E C R M) : Prop := ∀ (m : μ) (as : List M), ∃ m', p.ext m m' = as

/-- **Every step, as the pool answers it, emits at most one event**: its own events, its memory
events and its `spawn` or bad `join` together. A common-thread re-ordering may put another thread's
event between two events of one step, which no run then emits. -/
def Prog.OneEvent (p : Prog σ μ ε E C R M) : Prop :=
  ∀ (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (c : C) (o : Orc) (l : List E)
    (r : Except ε (Next σ μ C R)) (s₁ : σ) (l' : List (Ev E M)) (res : Except (Fault ε) Unit)
    (k' : Cfg σ μ E C R),
    (p.step i c).run o (k.stateOf p th) = .ret l (r, s₁) →
    k.answer p i th l (r, s₁) = .ret l' (res, k') → l'.length ≤ 1

/-- **Every step, as the pool answers it, emits events that pass `ok`**: its own events, its memory
events and its `spawn` or bad `join` together, which a re-ordering of whole moves keeps together.
`Prog.OneEvent` is the instance that bounds their number by one. -/
def Prog.EmitsOk (ok : List (Ev E M) → Prop) (p : Prog σ μ ε E C R M) : Prop :=
  ∀ (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (c : C) (o : Orc) (l : List E)
    (r : Except ε (Next σ μ C R)) (s₁ : σ) (l' : List (Ev E M)) (res : Except (Fault ε) Unit)
    (k' : Cfg σ μ E C R),
    (p.step i c).run o (k.stateOf p th) = .ret l (r, s₁) →
    k.answer p i th l (r, s₁) = .ret l' (res, k') → ok l'

/-- **A move depends only on the threads it touches**, for a blind program: from a configuration
whose entries there are equal but for memory, the thread makes the same move, with the same events
and fault, to a configuration whose entries there are equal but for memory. A wake-up on a predicate
reads the memory, so the predicate must be constant (`hc`). -/
theorem move_local {p : Prog σ μ ε E C R M} (hB : p.Blind) {po : POrc} {k k' k₁ : Cfg σ μ E C R}
    {i : Tid} {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : move p po k i = some (.ret l (res, k₁)))
    (hag : ∀ t, Touches i l t → Cfg.Agrees p k k' t)
    (hc : ∀ th q c, k.get i = some th → th.status = .blocked (.cond q c) → ∀ m m', q m = q m') :
    ∃ k₁', move p po k' i = some (.ret l (res, k₁')) ∧
      ∀ t, Touches i l t → Cfg.Agrees p k₁ k₁' t := by
  obtain ⟨k₁', h1, h2, -⟩ := move_local_of (po' := po) (fun _ _ => True)
    (fun th th' c l₀ r s₁ _ _ he _ hr _ => by
      obtain ⟨r', s₁', hr', hrr, hss, hxx⟩ := hB.step i c (po.thr i) th.st k.mem k'.mem l₀ r s₁ hr
      refine ⟨r', s₁', ?_, hrr, hss, hxx, trivial⟩
      rw [show k'.stateOf p th' = p.L.set k'.mem th.st from (he.st k'.mem).symm]
      exact hr') h hag hc
  exact ⟨k₁', h1, h2⟩

/-! ## Arbitrary moves -/

/-- **An arbitrary move leaves the threads it does not touch as they were.** -/
theorem ArbStep.frame {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : ArbStep p po k i l k₁) (t : Tid) (ht : ¬ Touches i l t) :
    k₁.get t = k.get t := by
  cases h with
  | any hth _ ha => exact Cfg.answer_frame hth ha t ht
  | move hm => exact move_frame hm t ht

/-- **An arbitrary move leaves the barriers it does not touch as they were.** -/
theorem ArbStep.frame_bar {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : ArbStep p po k i l k₁) (t : Tid) (ht : ¬ Touches i l t) :
    k₁.bar? t = k.bar? t := by
  cases h with
  | any _ _ ha => simp only [Cfg.bar?, Cfg.answer_bars ha]
  | move hm => exact move_frame_bar hm t ht

/-- **An arbitrary move leaves the rendezvous objects it does not touch as they were.** -/
theorem ArbStep.frame_rdv {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : ArbStep p po k i l k₁) (t : Tid) (ht : ¬ Touches i l t) :
    k₁.rdv? t = k.rdv? t := by
  cases h with
  | any _ _ ha => simp only [Cfg.rdv?, Cfg.answer_rdvs ha]
  | move hm => exact move_frame_rdv hm t ht

/-- **An arbitrary move depends only on the threads it touches**, for a blind program whose
memory-event hook can emit anything from anywhere: an arbitrary end is answered alike from a
configuration whose entries there are equal but for memory, with a final memory chosen to give the
same memory events (`Prog.ExtFree`), and a wake-up on a predicate, which reads the memory, is
replayed as an arbitrary end that resumes the thread. -/
theorem ArbStep.loc {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {k k' k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (h : ArbStep p po k i l k₁)
    (hag : ∀ t, Touches i l t → Cfg.Agrees p k k' t) :
    ∃ k₁', ArbStep p po k' i l k₁' ∧ ∀ t, Touches i l t → Cfg.Agrees p k₁ k₁' t := by
  have hi := (hag i (touches_self i l)).1
  cases h with
  | @any th l₀ s₁ r _ res _ hth hnd ha =>
    rw [hth] at hi
    obtain ⟨th', hth', he⟩ := hi.some_left
    obtain ⟨m₁, hm₁⟩ := hX k'.mem (p.ext k.mem (p.L.get s₁))
    have hx : p.ext k.mem (p.L.get s₁) = p.ext k'.mem (p.L.get (p.L.set m₁ s₁)) := by
      rw [p.L.get_set, hm₁]
    obtain ⟨k₁', ha', hag'⟩ :=
      Cfg.answer_local hth hth' he (Prog.REqv.refl p r) (Prog.SEq.set p m₁ s₁) hx ha hag
    exact ⟨k₁', .any hth' (fun r' h' => hnd r' (he.status.trans h')) ha', hag'⟩
  | move hm =>
    obtain ⟨th, hth⟩ := Cfg.has_iff.mp (move_tags hm).1
    rw [hth] at hi
    obtain ⟨th', hth', he⟩ := hi.some_left
    by_cases hcond : ∃ q c, th.status = .blocked (.cond q c)
    · obtain ⟨q, c, hst⟩ := hcond
      have hm' := hm
      unfold FVM.Concurrency.move at hm'
      rw [hth] at hm'
      dsimp only at hm'
      rw [hst] at hm'
      dsimp only at hm'
      simp only [Cfg.resume] at hm'
      split at hm'
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm'
        obtain ⟨rfl, -, rfl⟩ := hm'
        obtain ⟨m₁, hm₁⟩ := hX k'.mem []
        refine ⟨k'.after p i th' [] (p.L.set m₁ th'.st) (.cont c),
          .any (l := []) (s' := p.L.set m₁ th'.st) (r := .ok (.cont c)) (res := .ok ()) hth'
            (fun r h' => by rw [← he.status, hst] at h'; cases h') ?_, ?_⟩
        · simp [Cfg.answer, Next.fault, Next.evs, tagEv, tagMem, tagAccs, p.L.get_set, hm₁]
        · intro t ht
          rcases ht with rfl | ⟨_, h, _⟩
          · refine ⟨?_, (hag _ (touches_self _ _)).2⟩
            rw [Cfg.get_unblock k c hth, Cfg.get_after p k' hth']
            simp only [↓reduceIte]
            exact .some ⟨he.id, he.st.trans (Prog.SEq.set p m₁ _), rfl, by simp [he.hist],
              he.joined, he.detached, he.kids⟩
          · cases h
      · cases hm'
    · obtain ⟨k₁', hm', hag'⟩ := move_local hB hm hag (fun th₀ q c h hs => by
        rw [hth] at h; cases h; exact absurd ⟨q, c, hs⟩ hcond)
      exact ⟨k₁', .move hm', hag'⟩

/-! ## Moves with the faults taken so far -/

/-- **A move under arbitrary continuation**, from a configuration with the faults taken so far
(`PostUB.Reach .arb`'s three moves): a thread that has not faulted moves without a fault, or takes a
fault of kind `ub`, which is recorded; a thread that has faulted moves arbitrarily. -/
inductive ArbMove (p : Prog σ μ ε E C R M) (po : POrc) :
    Cfg σ μ E C R × List (Tid × Fault ε) → Tid → List (Ev E M) →
      Cfg σ μ E C R × List (Tid × Fault ε) → Prop where
  /-- a move without a fault of a thread that has not faulted -/
  | step {k k' : Cfg σ μ E C R} {A : List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)} :
      (∀ f, (i, f) ∉ A) → MoveOk p po k i l k' → ArbMove p po (k, A) i l (k', A)
  /-- a fault of kind `ub` of a thread that has not faulted, recorded -/
  | fault {k k' : Cfg σ μ E C R} {A : List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)}
      {f : Fault ε} : f.kind p.kind p.poolKinds = .ub → (∀ g, (i, g) ∉ A) →
      MoveFault p po k i l f k' → ArbMove p po (k, A) i l (k', (i, f) :: A)
  /-- an arbitrary move of a thread that has faulted -/
  | arb {k k' : Cfg σ μ E C R} {A : List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)}
      {f : Fault ε} : (i, f) ∈ A → ArbStep p po k i l k' → ArbMove p po (k, A) i l (k', A)

/-- **Two pool states agree on thread `x`**: its entries are equal but for their language states'
memory, so are the barrier objects of id `x` (`Cfg.Agrees`), and it has taken the same faults.
The shared memory is not compared: a blind program does not read it. -/
def PAgree (p : Prog σ μ ε E C R M) (s s' : Cfg σ μ E C R × List (Tid × Fault ε)) (x : Tid) :
    Prop :=
  Cfg.Agrees p s.1 s'.1 x ∧ ∀ f, (x, f) ∈ s.2 ↔ (x, f) ∈ s'.2

/-- **The waits the re-ordering keeps to**: a thread that has not faulted and waits on a predicate
waits on a constant one, so that its wake-up does not read the memory, and no thread waits to join
itself, so that a faulted thread can always emit an event and wait on as before (`ArbMove`'s
replay one event at a time). A configuration in which no thread waits has them. -/
def Cfg.WaitsOk (k : Cfg σ μ E C R) (A : List (Tid × Fault ε)) : Prop :=
  ∀ x th, k.get x = some th →
    (∀ q c, th.status = .blocked (.cond q c) → (∀ f, (x, f) ∉ A) → ∀ m m', q m = q m') ∧
    (∀ t g, th.status = .blocked (.join t g) → t ≠ x)

/-- After the answer to a step, every thread has the status it had or runs, but for the moving
thread, which may be at the status the step's end gives. -/
theorem Cfg.answer_status {p : Prog σ μ ε E C R M} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) {l₀ : List E} {r : Except ε (Next σ μ C R)}
    {s₁ : σ} {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.answer p i th l₀ (r, s₁) = .ret l (res, k₁)) {x : Tid} {th₁ : Thr σ μ E C R}
    (hx : k₁.get x = some th₁) :
    (∃ th₀, k.get x = some th₀ ∧ th₁.status = th₀.status) ∨ (∃ c, th₁.status = .run c) ∨
      (x = i ∧ ∃ nx, r = .ok nx ∧ nx.fault (ε := ε) i = none ∧ th₁.status = nx.status th.next) := by
  have saved : (k.save p i th l₀ s₁ th.status).get x = some th₁ →
      ∃ th₀, k.get x = some th₀ ∧ th₁.status = th₀.status := by
    intro hx
    rw [Cfg.get_save p k hth] at hx
    split at hx
    · rename_i hxi
      subst hxi
      simp only [Option.some.injEq] at hx
      subst hx
      exact ⟨th, hth, rfl⟩
    · exact ⟨th₁, hx, rfl⟩
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact .inl (saved hx)
  | ok nx =>
    simp only [Cfg.answer] at h
    split at h
    · simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact .inl (saved hx)
    · rename_i hf
      simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      rw [Cfg.get_after p k hth] at hx
      split at hx
      · rename_i hxi
        simp only [Option.some.injEq] at hx
        subst hx
        exact .inr (.inr ⟨hxi, nx, rfl, hf, rfl⟩)
      · cases hk : k.get x with
        | some th₀ =>
          rw [hk, Option.some_or, Option.some.injEq] at hx
          subst hx
          exact .inl ⟨th₀, rfl, rfl⟩
        | none =>
          rw [hk, Option.none_or] at hx
          obtain ⟨-, hu⟩ := Next.find?_child hx
          cases nx with
          | spawn c₀ s₀ kk =>
            simp only [Next.child, List.mem_singleton] at hu
            subst hu
            exact .inr (.inl ⟨_, rfl⟩)
          | _ => simp [Next.child] at hu

/-- After a move, every thread has the status it had or runs, but for the moving thread, which may
be at the status its program step's end gives, or, after a barrier move, wait at a barrier. -/
theorem move_status {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} (h : move p po k i = some (.ret l (res, k₁)))
    {x : Tid} {th₁ : Thr σ μ E C R} (hx : k₁.get x = some th₁) :
    (∃ th₀, k.get x = some th₀ ∧ th₁.status = th₀.status) ∨ (∃ c, th₁.status = .run c) ∨
      (x = i ∧ ∃ (th : Thr σ μ E C R) (c : C) (l₀ : List E) (nx : Next σ μ C R) (s₁ : σ),
        k.get i = some th ∧ th.status = .run c ∧
        (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₀ (.ok nx, s₁) ∧
        nx.fault (ε := ε) i = none ∧ th₁.status = nx.status th.next) ∨
      (x = i ∧ (∃ (th : Thr σ μ E C R) (q : BarReq C), k.get i = some th ∧
        th.status = .blocked (.bar q)) ∧ ∃ r, th₁.status = .blocked (.bar r)) := by
  have kept : k₁ = k → (∃ th₀, k.get x = some th₀ ∧ th₁.status = th₀.status) := by
    rintro rfl; exact ⟨th₁, hx, rfl⟩
  unfold move at h
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    dsimp only at h
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | run c =>
      rw [hst] at h
      simp only [Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₀ x =>
        rw [hr] at h
        obtain ⟨r, s₁⟩ := x
        rcases Cfg.answer_status hth h hx with h1 | h2 | ⟨hxi, nx, rfl, hf, hs⟩
        · exact .inl h1
        · exact .inr (.inl h2)
        · exact .inr (.inr (.inl ⟨hxi, th, c, l₀, nx, s₁, rfl, hst, hr, hf, hs⟩))
    | blocked w =>
      rw [hst] at h
      dsimp only at h
      cases w with
      | join u g =>
        simp only [Cfg.resume] at h
        cases hku : k.get u with
        | none =>
          simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          exact .inl (kept h.2.2.symm)
        | some v =>
          simp only [hku] at h
          cases hvs : v.status with
          | done r =>
            simp only [hvs] at h
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              exact .inl (kept h.2.2.symm)
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              exact .inl (kept h.2.2.symm)
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl⟩ := h
              have hiu : i ≠ u := by
                rintro rfl; rw [hth] at hku; cases hku; rw [hst] at hvs; cases hvs
              rw [Cfg.get_wake k _ hth hku hiu] at hx
              split at hx
              · simp only [Option.some.injEq] at hx; subst hx; exact .inr (.inl ⟨_, rfl⟩)
              · split at hx
                · rename_i hxu
                  simp only [Option.some.injEq] at hx; subst hx; subst hxu
                  exact .inl ⟨v, hku, rfl⟩
                · exact .inl ⟨th₁, hx, rfl⟩
          | run _ | blocked _ =>
            simp only [hvs] at h
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              exact .inl (kept h.2.2.symm)
            · split at h
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                exact .inl (kept h.2.2.symm)
              · cases h
      | detach u c =>
        simp only [Cfg.resume] at h
        cases hku : k.get u with
        | none =>
          simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          exact .inl (kept h.2.2.symm)
        | some v =>
          simp only [hku] at h
          split at h
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            exact .inl (kept h.2.2.symm)
          split at h
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            exact .inl (kept h.2.2.symm)
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨-, -, rfl⟩ := h
            rw [Cfg.get_detachT k _ hth hku] at hx
            split at hx
            · simp only [Option.some.injEq] at hx; subst hx; exact .inr (.inl ⟨_, rfl⟩)
            · split at hx
              · rename_i hxu
                simp only [Option.some.injEq] at hx; subst hx; subst hxu
                exact .inl ⟨v, hku, rfl⟩
              · exact .inl ⟨th₁, hx, rfl⟩
      | cond q c =>
        simp only [Cfg.resume] at h
        split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          rw [Cfg.get_unblock k c hth] at hx
          split at hx
          · simp only [Option.some.injEq] at hx; subst hx; exact .inr (.inl ⟨_, rfl⟩)
          · exact .inl ⟨th₁, hx, rfl⟩
        · cases h
      | bar q =>
        have h' : k.barMove i th q = some (.ret l (res, k₁)) := h
        cases res with
        | error f =>
          obtain ⟨b, why, -, -, rfl⟩ := Cfg.barMove_err h'
          exact .inl ⟨th₁, hx, rfl⟩
        | ok u =>
          cases u
          rcases Cfg.barMove_ok_status hth h' hx with h1 | h2 | ⟨hxi, h4⟩
          · exact .inl ⟨th₁, h1, rfl⟩
          · exact .inr (.inl h2)
          · exact .inr (.inr (.inr ⟨hxi, ⟨th, q, rfl, hst⟩, h4⟩))

/-- The waits of an entry whose status is an earlier one's, a running one's, or a step's end's that
does not fault. -/
theorem Cfg.WaitsOk.of_status {k : Cfg σ μ E C R} {A A₁ : List (Tid × Fault ε)}
    (hw : k.WaitsOk A) (hA : ∀ x f, (x, f) ∈ A → (x, f) ∈ A₁) {x : Tid} {th₁ : Thr σ μ E C R}
    (hs : (∃ th₀, k.get x = some th₀ ∧ th₁.status = th₀.status) ∨ (∃ c, th₁.status = .run c) ∨
      (∃ (n : Tid) (nx : Next σ μ C R), th₁.status = nx.status n ∧ nx.fault (ε := ε) x = none ∧
        ∀ q c, nx = .block (.cond q c) → (∀ f, (x, f) ∉ A₁) → ∀ m m', q m = q m') ∨
      (∃ r, th₁.status = .blocked (.bar r))) :
    (∀ q c, th₁.status = .blocked (.cond q c) → (∀ f, (x, f) ∉ A₁) → ∀ m m', q m = q m') ∧
    (∀ t g, th₁.status = .blocked (.join t g) → t ≠ x) := by
  rcases hs with ⟨th₀, h₀, hst⟩ | ⟨c, hst⟩ | ⟨n, nx, hst, hf, hc⟩ | ⟨r, hst⟩
  · obtain ⟨hc, hj⟩ := hw x th₀ h₀
    exact ⟨fun q c h hn => hc q c (hst ▸ h) (fun f hf => hn f (hA x f hf)),
      fun t g h => hj t g (hst ▸ h)⟩
  · rw [hst]; exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  · rw [hst]
    cases nx with
    | block w =>
      cases w with
      | join t g =>
        refine ⟨fun _ _ h => (by cases h), fun t' g' h => ?_⟩
        simp only [Next.status, Status.blocked.injEq, Wait.join.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro htx
        simp [Next.fault, htx] at hf
      | cond q c =>
        refine ⟨fun q' c' h hn => ?_, fun _ _ h => (by cases h)⟩
        simp only [Next.status, Status.blocked.injEq, Wait.cond.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hc q c rfl hn
      | bar r => exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      | detach t c => exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
    | _ => exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  · rw [hst]; exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- **A move keeps the waits the re-ordering keeps to**, for a program that blocks only on
constant predicates (`Prog.Blind.cond`; `Prog.KeyBlind.cond`, `Pool.Keyed`). -/
theorem ArbMove.waitsOk_of {p : Prog σ μ ε E C R M}
    (hcond : ∀ (i : Tid) (c : C) (o : Orc) (s : σ) (l : List E) (q : μ → Bool) (c' : C) (s₁ : σ),
      (p.step i c).run o s = .ret l (.ok (.block (.cond q c')), s₁) → ∀ m m', q m = q m')
    {po : POrc} {s s₁ : Cfg σ μ E C R × List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)}
    (hw : s.1.WaitsOk s.2) (h : ArbMove p po s i l s₁) : s₁.1.WaitsOk s₁.2 := by
  -- the status a move gives, from a program step
  have prog : ∀ {k k₁ : Cfg σ μ E C R} {A A₁ : List (Tid × Fault ε)} {res : Except (Fault ε) Unit},
      k.WaitsOk A → (∀ x f, (x, f) ∈ A → (x, f) ∈ A₁) →
      move p po k i = some (.ret l (res, k₁)) → k₁.WaitsOk A₁ := by
    intro k k₁ A A₁ res hw hA hm x th₁ hx
    refine hw.of_status hA ?_
    rcases move_status hm hx with
      h1 | h2 | ⟨rfl, th, c, l₀, nx, s₁, -, -, hr, hf, hs⟩ | ⟨-, -, h4⟩
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr (.inl ⟨_, nx, hs, hf, fun q c' hnx _ => by
        subst hnx; exact hcond _ _ _ _ _ q c' s₁ hr⟩))
    · exact .inr (.inr (.inr h4))
  obtain ⟨k, A⟩ := s
  cases h with
  | step _ hs => exact prog hw (fun _ _ h => h) hs
  | fault _ _ he => exact prog hw (fun _ _ h => List.mem_cons_of_mem _ h) he
  | arb hf ha =>
    cases ha with
    | any hth _ ha =>
      intro x th₁ hx
      refine hw.of_status (fun _ _ h => h) ?_
      rcases Cfg.answer_status hth ha hx with h1 | h2 | ⟨rfl, nx, rfl, hf', hs⟩
      · exact .inl h1
      · exact .inr (.inl h2)
      · exact .inr (.inr (.inl ⟨_, nx, hs, hf', fun _ _ _ hn => absurd hf (hn _)⟩))
    | move hm => exact prog hw (fun _ _ h => h) hm

/-- **A move keeps the waits the re-ordering keeps to**, for a blind program. -/
theorem ArbMove.waitsOk {p : Prog σ μ ε E C R M} (hB : p.Blind) {po : POrc}
    {s s₁ : Cfg σ μ E C R × List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)}
    (hw : s.1.WaitsOk s.2) (h : ArbMove p po s i l s₁) : s₁.1.WaitsOk s₁.2 :=
  h.waitsOk_of hB.cond hw

/-- A configuration that agrees on every thread with one that keeps to the waits keeps to them. -/
theorem Cfg.WaitsOk.agree {p : Prog σ μ ε E C R M} {s s' : Cfg σ μ E C R × List (Tid × Fault ε)}
    (hw : s.1.WaitsOk s.2) (hag : ∀ x, PAgree p s s' x) : s'.1.WaitsOk s'.2 := by
  intro x th' hx
  have h := (hag x).1.1
  rw [hx] at h
  obtain ⟨th, hth, he⟩ := h.symm.some_left
  obtain ⟨hc, hj⟩ := hw x th hth
  exact ⟨fun q c hst hn => hc q c (he.status ▸ hst) (fun f hf => hn f (((hag x).2 f).mp hf)),
    fun t g hst => hj t g (he.status ▸ hst)⟩

theorem ArbMove.tags {p : Prog σ μ ε E C R M} {po : POrc}
    {s s₁ : Cfg σ μ E C R × List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)}
    (h : ArbMove p po s i l s₁) : ∀ e ∈ l, e.1 = i := by
  cases h with
  | step _ hs => exact (move_tags hs).2.1
  | fault _ _ he => exact (move_tags he).2.1
  | arb _ ha => exact ha.tags.2.1

/-- **A move leaves the threads it does not touch as they were**, faults included. -/
theorem ArbMove.frame {p : Prog σ μ ε E C R M} {po : POrc}
    {s s₁ : Cfg σ μ E C R × List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)}
    (h : ArbMove p po s i l s₁) (x : Tid) (hx : ¬ Touches i l x) : PAgree p s₁ s x := by
  have hxi : x ≠ i := fun e => hx (e ▸ touches_self i l)
  cases h with
  | step _ hs =>
    exact ⟨⟨by rw [move_frame hs x hx]; exact Thr.OEqv.refl p _, move_frame_bar hs x hx,
      move_frame_rdv hs x hx⟩, fun _ => Iff.rfl⟩
  | fault _ _ he =>
    exact ⟨⟨by rw [move_frame he x hx]; exact Thr.OEqv.refl p _, move_frame_bar he x hx,
      move_frame_rdv he x hx⟩, fun g => by simp [hxi]⟩
  | arb _ ha =>
    exact ⟨⟨by rw [ha.frame x hx]; exact Thr.OEqv.refl p _, ha.frame_bar x hx, ha.frame_rdv x hx⟩,
      fun _ => Iff.rfl⟩

/-- **A move depends only on the threads it touches**, faults included, for a blind program whose
memory-event hook can emit anything from anywhere, from a configuration that keeps to the waits. -/
theorem ArbMove.loc {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {s s₁ s' : Cfg σ μ E C R × List (Tid × Fault ε)} {i : Tid} {l : List (Ev E M)}
    (hw : s.1.WaitsOk s.2) (h : ArbMove p po s i l s₁)
    (hag : ∀ x, Touches i l x → PAgree p s s' x) :
    ∃ s₁', ArbMove p po s' i l s₁' ∧ ∀ x, Touches i l x → PAgree p s₁ s₁' x := by
  obtain ⟨k', A'⟩ := s'
  have hagk : ∀ t, Touches i l t → Cfg.Agrees p s.1 k' t := fun t ht => (hag t ht).1
  have hfi : ∀ f, (i, f) ∈ s.2 ↔ (i, f) ∈ A' := (hag i (touches_self i l)).2
  obtain ⟨k, A⟩ := s
  cases h with
  | step hnf hs =>
    obtain ⟨k₁', hs', hag'⟩ :=
      move_local hB hs hagk (fun th q c hth hst => (hw i th hth).1 q c hst hnf)
    exact ⟨(k₁', A'), .step (fun f hf => hnf f ((hfi f).mpr hf)) hs',
      fun x hx => ⟨hag' x hx, (hag x hx).2⟩⟩
  | @fault _ _ _ _ _ f hk hnf he =>
    obtain ⟨k₁', he', hag'⟩ :=
      move_local hB he hagk (fun th q c hth hst => (hw i th hth).1 q c hst hnf)
    refine ⟨(k₁', (i, f) :: A'), .fault hk (fun g hg => hnf g ((hfi g).mpr hg)) he',
      fun x hx => ⟨hag' x hx, fun g => ?_⟩⟩
    simp only [List.mem_cons, (hag x hx).2 g]
  | @arb _ _ _ _ _ f hf ha =>
    obtain ⟨k₁', ha', hag'⟩ := ha.loc hB hX hagk
    exact ⟨(k₁', A'), .arb ((hfi f).mp hf) ha', fun x hx => ⟨hag' x hx, (hag x hx).2⟩⟩

/-- **The pool under arbitrary continuation, as a system of local moves**, for a blind program
whose memory-event hook can emit anything from anywhere: states are configurations with the faults
taken so far, agreeing on a thread when its entries are equal but for memory and its faults the
same, keeping to the waits (`Cfg.WaitsOk`). -/
def arbSys (p : Prog σ μ ε E C R M) (po : POrc) (hB : p.Blind) (hX : p.ExtFree) :
    MoveSys (Cfg σ μ E C R × List (Tid × Fault ε)) E M where
  step := ArbMove p po
  agree := PAgree p
  inv s := s.1.WaitsOk s.2
  agree_refl _ _ := ⟨Cfg.Agrees.refl p _ _, fun _ => Iff.rfl⟩
  agree_symm h := ⟨h.1.symm, fun f => (h.2 f).symm⟩
  agree_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, fun f => (h₁.2 f).trans (h₂.2 f)⟩
  inv_step hw h := h.waitsOk hB hw
  inv_agree hw h := hw.agree h
  tags h := h.tags
  frame h := h.frame
  loc hw h hag := h.loc hB hX hw hag

/-! ## Runs of arbitrary continuation as runs of the move system -/

/-- **A run of `PostUB.Reach .arb` is a run of the move system** from the start with no fault. -/
theorem PostUB.Reach.runs {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : PostUB.Reach .arb p po k₀ L k A) :
    ∃ ms, (arbSys p po hB hX).Runs (k₀, []) ms (k, A) ∧ logOf ms = L := by
  induction h with
  | refl => exact ⟨[], .nil _, rfl⟩
  | step _ hnf hs ih =>
    obtain ⟨ms, hr, hl⟩ := ih
    exact ⟨ms ++ [(_, _)], hr.append (.cons (ArbMove.step hnf hs) (.nil _)), by simp [hl]⟩
  | fault _ hk _ hnf he ih =>
    obtain ⟨ms, hr, hl⟩ := ih
    exact ⟨ms ++ [(_, _)], hr.append (.cons (ArbMove.fault hk hnf he) (.nil _)), by simp [hl]⟩
  | arb _ hf ha ih =>
    obtain ⟨ms, hr, hl⟩ := ih
    exact ⟨ms ++ [(_, _)], hr.append (.cons (ArbMove.arb hf ha) (.nil _)), by simp [hl]⟩

/-- **A run of the move system continues a run of `PostUB.Reach .arb`.** -/
theorem MoveSys.Runs.reachPostUB {p : Prog σ μ ε E C R M} {hB : p.Blind} {hX : p.ExtFree}
    {po : POrc} {k₀ : Cfg σ μ E C R} {s t : Cfg σ μ E C R × List (Tid × Fault ε)}
    {ms : List (Tid × List (Ev E M))} (h : (arbSys p po hB hX).Runs s ms t) :
    ∀ {L₀ : List (Ev E M)}, PostUB.Reach .arb p po k₀ L₀ s.1 s.2 →
      PostUB.Reach .arb p po k₀ (L₀ ++ logOf ms) t.1 t.2 := by
  induction h with
  | nil => intro L₀ h; simpa using h
  | cons hs _ ih =>
    intro L₀ h₀
    rw [logOf_cons, ← List.append_assoc]
    apply ih
    cases hs with
    | step hnf hs => exact .step h₀ hnf hs
    | fault hk hnf he => exact .fault rfl hk h₀ hnf he
    | arb hf ha => exact .arb h₀ hf ha

/-! ## What a move emits -/

/-- **A move of a program whose steps emit events that pass `ok` emits events that pass `ok`**,
when every list of at most one event does: a step, as the pool answers it, by hypothesis, and a
wake-up its `join`, a failed join or a barrier event, or nothing. -/
theorem Prog.EmitsOk.move {p : Prog σ μ ε E C R M} {ok : List (Ev E M) → Prop} (h : p.EmitsOk ok)
    (h1 : ∀ l : List (Ev E M), l.length ≤ 1 → ok l) {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (hm : FVM.Concurrency.move p po k i = some (.ret l (res, k₁))) : ok l := by
  unfold FVM.Concurrency.move at hm
  cases hth : k.get i with
  | none => rw [hth] at hm; cases hm
  | some th =>
    rw [hth] at hm
    dsimp only at hm
    cases hst : th.status with
    | done r => rw [hst] at hm; cases hm
    | run c =>
      rw [hst] at hm
      simp only [Option.some.injEq] at hm
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at hm; cases hm
      | ret l₀ x =>
        rw [hr] at hm
        obtain ⟨r, s₁⟩ := x
        exact h k i th c (po.thr i) l₀ r s₁ l res k₁ hr hm
    | blocked w =>
      rw [hst] at hm
      dsimp only at hm
      refine h1 l ?_
      cases w with
      | join u g => obtain ⟨pe, hl, -⟩ := Cfg.resume_join_evs hm; rw [hl]; simp
      | detach u c => obtain ⟨pe, hl, -⟩ := Cfg.resume_detach_evs hm; rw [hl]; simp
      | cond q c =>
        simp only [Cfg.resume] at hm
        split at hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -, -⟩ := hm; simp
        · cases hm
      | bar q =>
        have h' : k.barMove i th q = some (.ret l (res, k₁)) := hm
        cases res with
        | error f => obtain ⟨b, why, -, rfl, -⟩ := Cfg.barMove_err h'; simp
        | ok u => cases u; obtain ⟨pe, st, rfl, -⟩ := Cfg.barMove_ok h'; simp

/-- **A move of a program whose steps emit at most one event emits at most one event**
(`Prog.EmitsOk.move`). -/
theorem Prog.OneEvent.move {p : Prog σ μ ε E C R M} (h1 : p.OneEvent) {po : POrc}
    {k k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (hm : FVM.Concurrency.move p po k i = some (.ret l (res, k₁))) : l.length ≤ 1 :=
  Prog.EmitsOk.move (ok := fun l => l.length ≤ 1) h1 (fun _ h => h) hm

/-- **Replaying a step's end after its events**: the end of a step from entry `th` after own
events `l₀`, and from an entry `th'` that differs from it, its own events `l₀'` appended, only by
memory, in a configuration whose other threads are `k`'s, emits the same last events `X` (its
`spawn` or bad `join`, at most one), after their own and memory events, and leaves configurations
that agree on every thread. -/
theorem Cfg.answer_replay {p : Prog σ μ ε E C R M} {k k' k₁ : Cfg σ μ E C R} {i : Tid}
    {th th' : Thr σ μ E C R} (hth : k.get i = some th) (hth' : k'.get i = some th')
    {l₀ l₀' : List E}
    (he : Thr.Eqv p { th with hist := th.hist ++ l₀ } { th' with hist := th'.hist ++ l₀' })
    (hother : ∀ x, x ≠ i → k'.get x = k.get x) {r : Except ε (Next σ μ C R)} {s₁ s₁' : σ}
    (hs : p.SEq s₁ s₁') {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.answer p i th l₀ (r, s₁) = .ret l (res, k₁)) :
    ∃ (X : List (Ev E M)) (k₁' : Cfg σ μ E C R),
      k'.answer p i th' l₀' (r, s₁') =
        .ret (tagEv i l₀' ++ tagMem p i k'.mem (p.L.get s₁') ++ X) (res, k₁') ∧
      l = tagEv i l₀ ++ tagMem p i k.mem (p.L.get s₁) ++ X ∧ X.length ≤ 1 ∧
      ∀ x, Thr.OEqv p (k₁.get x) (k₁'.get x) := by
  have hnext : th.next = th'.next := by
    simp [Thr.next, show th.id = th'.id from he.id, show th.kids = th'.kids from he.kids]
  have saved : ∀ x, Thr.OEqv p ((k.save p i th l₀ s₁ th.status).get x)
      ((k'.save p i th' l₀' s₁' th'.status).get x) := by
    intro x
    rw [Cfg.get_save p k hth, Cfg.get_save p k' hth']
    split
    · exact .some ⟨he.id, hs, he.status, he.hist, he.joined, he.detached, he.kids⟩
    · rename_i hxi; rw [hother x hxi]; exact Thr.OEqv.refl p _
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], _, ⟨by simp, rfl, rfl⟩, by simp, by simp, saved⟩
  | ok nx =>
    simp only [Cfg.answer] at h ⊢
    split at h
    · rename_i f hf
      simp only [T.ret.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨f.evs i, _, ⟨rfl, rfl, rfl⟩, rfl, by cases f <;> simp [Fault.evs], saved⟩
    · rename_i hf
      simp only [T.ret.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨nx.evs i th.next, _, ⟨by rw [hnext], rfl, rfl⟩, rfl,
        by cases nx <;> simp [Next.evs], ?_⟩
      intro x
      rw [Cfg.get_after p k hth, Cfg.get_after p k' hth']
      split
      · exact .some ⟨he.id, hs, by rw [hnext], he.hist, he.joined, he.detached, by
          simp only [show th.kids = th'.kids from he.kids]⟩
      · rename_i hxi; rw [hother x hxi, hnext]; exact Thr.OEqv.refl p _

/-- **A thread that has faulted can emit any own and memory events and wait on as before**: an
arbitrary end that keeps its status (`cont` at its control, or `block` on its wait, which is no
join of itself), after those events, in a state whose memory gives those memory events. -/
theorem ArbStep.neutral {p : Prog σ μ ε E C R M} (hX : p.ExtFree) {po : POrc}
    {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th)
    (hnd : ∀ r, th.status ≠ .done r) (hns : ∀ t g, th.status = .blocked (.join t g) → t ≠ i)
    (l₀ : List E) (as : List M) :
    ∃ k' th', ArbStep p po k i (tagEv i l₀ ++ tagAccs i as) k' ∧ k'.get i = some th' ∧
      Thr.Eqv p { th with hist := th.hist ++ l₀ } th' ∧ (∀ x, x ≠ i → k'.get x = k.get x) ∧
      k'.bars = k.bars ∧ k'.rdvs = k.rdvs := by
  obtain ⟨m₁, hm₁⟩ := hX k.mem as
  obtain ⟨nx, hst, hkids, hev, hf, hch⟩ : ∃ nx : Next σ μ C R, nx.status th.next = th.status ∧
      nx.kids th.kids = th.kids ∧ (nx.evs i th.next : List (Ev E M)) = [] ∧
      nx.fault (ε := ε) i = none ∧ (nx.child (E := E) th.next) = [] := by
    cases hs : th.status with
    | run c => exact ⟨.cont c, rfl, rfl, rfl, rfl, rfl⟩
    | done r => exact absurd hs (hnd r)
    | blocked w =>
      cases w with
      | join t g => exact ⟨.block (.join t g), rfl, rfl, rfl, by simp [Next.fault, hns t g hs], rfl⟩
      | cond q c => exact ⟨.block (.cond q c), rfl, rfl, rfl, rfl, rfl⟩
      | bar r => exact ⟨.block (.bar r), rfl, rfl, rfl, rfl, rfl⟩
      | detach t c => exact ⟨.block (.detach t c), rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨k.after p i th l₀ (p.L.set m₁ th.st) nx,
    Thr.mk th.id (p.L.set m₁ th.st) (nx.status th.next) (th.hist ++ l₀) th.joined th.detached
      (nx.kids th.kids),
    .any (l := l₀) (s' := p.L.set m₁ th.st) (r := .ok nx) (res := .ok ()) hth hnd ?_, ?_,
    ⟨rfl, Prog.SEq.set p m₁ th.st, hst.symm, rfl, rfl, rfl, hkids.symm⟩, ?_⟩
  · simp [Cfg.answer, hf, hev, tagMem, p.L.get_set, hm₁]
  · rw [Cfg.get_after p k hth]; simp
  · exact ⟨fun x hx => by rw [Cfg.get_after p k hth, hch]; simp [hx], rfl, rfl⟩

theorem flatten_map_single {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map fun x => [f x]).flatten = l.map f
  | [] => rfl
  | _ :: l => by simp [flatten_map_single f l]

/-- **A thread that has faulted emits a sequence of own and memory events, a move each**, waiting
on as before, its history extended by its own events, the other threads untouched. -/
theorem ArbMove.emit {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {i : Tid} {f : Fault ε} :
    ∀ (its : List (List E × List M)) {k : Cfg σ μ E C R} {A : List (Tid × Fault ε)}
      {th : Thr σ μ E C R}, (∀ it ∈ its, it.1.length + it.2.length ≤ 1) → (i, f) ∈ A →
      k.get i = some th → (∀ r, th.status ≠ .done r) →
      (∀ t g, th.status = .blocked (.join t g) → t ≠ i) →
      ∃ ms k' th', (arbSys p po hB hX).Runs (k, A) ms (k', A) ∧
        logOf ms = (its.map fun it => tagEv i it.1 ++ tagAccs i it.2).flatten ∧
        (∀ mv ∈ ms, mv.2.length ≤ 1) ∧ k'.get i = some th' ∧
        Thr.Eqv p { th with hist := th.hist ++ (its.map Prod.fst).flatten } th' ∧
        (∀ x, x ≠ i → k'.get x = k.get x) ∧ k'.bars = k.bars ∧ k'.rdvs = k.rdvs
  | [], k, A, th, _, _, hth, _, _ =>
    ⟨[], k, th, .nil _, rfl, by simp, hth, ⟨rfl, Prog.SEq.refl p _, rfl, by simp, rfl, rfl, rfl⟩,
      fun _ _ => rfl, rfl, rfl⟩
  | it :: its, k, A, th, hlen, hf, hth, hnd, hns => by
    obtain ⟨k₁, th₁, ha, hth₁, he₁, ho₁, hb₁, hd₁⟩ :=
      ArbStep.neutral (po := po) hX hth hnd hns it.1 it.2
    have hst₁ : th₁.status = th.status := he₁.status.symm
    obtain ⟨ms, k', th', hr, hl, hn, hth', he', ho', hb', hd'⟩ := ArbMove.emit hB hX its
      (fun it h => hlen it (List.mem_cons_of_mem _ h)) hf hth₁ (fun r h => hnd r (hst₁ ▸ h))
      (fun t g h => hns t g (hst₁ ▸ h))
    refine ⟨(i, tagEv i it.1 ++ tagAccs i it.2) :: ms, k', th', .cons (ArbMove.arb hf ha) hr,
      by simp [hl], ?_, hth', ?_, fun x hx => (ho' x hx).trans (ho₁ x hx), hb'.trans hb₁,
      hd'.trans hd₁⟩
    · intro mv hmv
      rcases List.mem_cons.mp hmv with rfl | hmv
      · simpa [tagEv, tagAccs] using hlen it (List.mem_cons_self ..)
      · exact hn mv hmv
    · have hh : th'.hist = (th.hist ++ it.1) ++ (its.map Prod.fst).flatten := by
        rw [← he'.hist, ← he₁.hist]
      exact ⟨he₁.id.trans he'.id, he₁.st.trans he'.st, he₁.status.trans he'.status,
        by simp [hh], he₁.joined.trans he'.joined, he₁.detached.trans he'.detached,
        he₁.kids.trans he'.kids⟩

theorem own_items_fst (l₀ : List E) :
    ((l₀.map fun e => (([e] : List E), ([] : List M))).map Prod.fst).flatten = l₀ := by
  induction l₀ <;> simp_all

theorem mem_items_fst (as : List M) :
    ((as.map fun a => (([] : List E), [a])).map Prod.fst).flatten = [] := by
  induction as <;> simp_all

theorem own_items_log (i : Tid) (l₀ : List E) :
    ((l₀.map fun e => (([e] : List E), ([] : List M))).map
      fun it => tagEv i it.1 ++ tagAccs i it.2).flatten = (tagEv i l₀ : List (Ev E M)) := by
  induction l₀ <;> simp_all [tagEv, tagAccs]

theorem mem_items_log (i : Tid) (as : List M) :
    ((as.map fun a => (([] : List E), [a])).map
      fun it => tagEv i it.1 ++ tagAccs i it.2).flatten = (tagAccs i as : List (Ev E M)) := by
  induction as <;> simp_all [tagEv, tagAccs]

/-- **An arbitrary move of a thread that has faulted is replayed one event per move**: its own
events, then its memory events, then its end, which emits at most one event (its `spawn` or bad
`join`), ending in a configuration that agrees with the move's on every thread. -/
theorem ArbMove.split {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {k k₁ : Cfg σ μ E C R} {A : List (Tid × Fault ε)} {i : Tid} {f : Fault ε} (hf : (i, f) ∈ A)
    (hw : k.WaitsOk A) {l : List (Ev E M)} {th : Thr σ μ E C R} (hth : k.get i = some th)
    (hnd : ∀ r, th.status ≠ .done r) {l₀ : List E} {r : Except ε (Next σ μ C R)} {s₁ : σ}
    {res : Except (Fault ε) Unit} (ha : k.answer p i th l₀ (r, s₁) = .ret l (res, k₁)) :
    ∃ ms k₁', (arbSys p po hB hX).Runs (k, A) ms (k₁', A) ∧ logOf ms = l ∧
      (∀ mv ∈ ms, mv.2.length ≤ 1) ∧ ∀ x, Cfg.Agrees p k₁ k₁' x := by
  let as := p.ext k.mem (p.L.get s₁)
  let its : List (List E × List M) := l₀.map (fun e => ([e], [])) ++ as.map (fun a => ([], [a]))
  have hlen : ∀ it ∈ its, it.1.length + it.2.length ≤ 1 := by
    intro it hit
    simp only [its, List.mem_append, List.mem_map] at hit
    rcases hit with ⟨e, -, rfl⟩ | ⟨a, -, rfl⟩ <;> simp
  obtain ⟨ms, kn, thn, hr, hl, hn, hthn, he, ho, hbn, hdn⟩ :=
    ArbMove.emit (po := po) hB hX its hlen
    hf hth hnd (hw i th hth).2
  have hfst : (its.map Prod.fst).flatten = l₀ := by
    simp only [its, List.map_append, List.flatten_append, own_items_fst, mem_items_fst,
      List.append_nil]
  have hlog : (its.map fun it => tagEv i it.1 ++ tagAccs i it.2).flatten =
      tagEv i l₀ ++ tagAccs (E := E) i as := by
    simp only [its, List.map_append, List.flatten_append, own_items_log, mem_items_log]
  rw [hfst] at he
  obtain ⟨m₀, hm₀⟩ := hX kn.mem []
  have he' : Thr.Eqv p { th with hist := th.hist ++ l₀ } { thn with hist := thn.hist ++ [] } :=
    ⟨he.id, he.st, he.status, by simp [← he.hist], he.joined, he.detached, he.kids⟩
  obtain ⟨X, k₁', ha', hl', hX1, hag⟩ := Cfg.answer_replay hth hthn he' ho
    (Prog.SEq.set p m₀ s₁) ha
  have ha'' : kn.answer p i thn [] (r, p.L.set m₀ s₁) = .ret X (res, k₁') := by
    rw [ha']; simp [tagEv, tagMem, tagAccs, p.L.get_set, hm₀]
  have hndn : ∀ r, thn.status ≠ .done r := fun r h => hnd r (he.status.trans h)
  refine ⟨ms ++ [(i, X)], k₁', hr.append (.cons (ArbMove.arb hf (.any hthn hndn ha'')) (.nil _)),
    ?_, ?_, fun x => ⟨hag x, ?_⟩⟩
  · rw [logOf_append, hl, hlog, hl']; simp [tagMem, as]
  · intro mv hmv
    rcases List.mem_append.mp hmv with hmv | hmv
    · exact hn mv hmv
    · rw [List.mem_singleton] at hmv; subst hmv; exact hX1
  · simp only [Cfg.bar?, Cfg.rdv?, Cfg.answer_bars ha, Cfg.answer_bars ha'', hbn,
      Cfg.answer_rdvs ha, Cfg.answer_rdvs ha'', hdn, and_self]

/-- **A run is replayed with one event per move**, for a program whose steps emit at most one
event each: arbitrary moves are split (`ArbMove.split`), and the rest of the run replayed from the
configuration the split ends in (`MoveSys.Runs.sim`). -/
theorem ArbMove.normalize {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree)
    (h1 : p.OneEvent) {po : POrc} {s t : Cfg σ μ E C R × List (Tid × Fault ε)}
    {ms : List (Tid × List (Ev E M))} (hw : s.1.WaitsOk s.2)
    (h : (arbSys p po hB hX).Runs s ms t) :
    ∃ ms' t', (arbSys p po hB hX).Runs s ms' t' ∧ logOf ms' = logOf ms ∧
      (∀ mv ∈ ms', mv.2.length ≤ 1) ∧ (arbSys p po hB hX).Eqv t t' := by
  induction h with
  | nil s => exact ⟨[], s, .nil _, rfl, by simp, MoveSys.Eqv.refl _⟩
  | @cons s s₁ s₂ i l ms hs _ ih =>
    obtain ⟨ms₀, s₁', h₀, hl₀, hn₀, e₀⟩ : ∃ ms₀ s₁', (arbSys p po hB hX).Runs s ms₀ s₁' ∧
        logOf ms₀ = l ∧ (∀ mv ∈ ms₀, mv.2.length ≤ 1) ∧ (arbSys p po hB hX).Eqv s₁ s₁' := by
      have one : l.length ≤ 1 → ∃ ms₀ s₁', (arbSys p po hB hX).Runs s ms₀ s₁' ∧
          logOf ms₀ = l ∧ (∀ mv ∈ ms₀, mv.2.length ≤ 1) ∧ (arbSys p po hB hX).Eqv s₁ s₁' :=
        fun hl => ⟨[(i, l)], s₁, .cons hs (.nil _), by simp, by simpa using hl, MoveSys.Eqv.refl _⟩
      obtain ⟨k, A⟩ := s
      cases hs with
      | step _ hps => exact one (h1.move hps)
      | fault _ _ hpe => exact one (h1.move hpe)
      | arb hf ha =>
        cases ha with
        | move hm => exact one (h1.move hm)
        | any hth hnd ha =>
          obtain ⟨ms₀, k₁', h₀, hl₀, hn₀, hag⟩ := ArbMove.split hB hX hf hw hth hnd ha
          exact ⟨ms₀, (k₁', A), h₀, hl₀, hn₀, fun x => ⟨hag x, fun _ => Iff.rfl⟩⟩
    obtain ⟨ms', t', h', hl', hn', e'⟩ := ih ((arbSys p po hB hX).inv_step hw hs)
    obtain ⟨t'', h'', e''⟩ := h'.sim ((arbSys p po hB hX).inv_step hw hs) e₀
    refine ⟨ms₀ ++ ms', t'', h₀.append h'', by simp [hl₀, hl'], ?_, e'.trans e''⟩
    intro mv hmv
    rcases List.mem_append.mp hmv with hmv | hmv
    · exact hn₀ mv hmv
    · exact hn' mv hmv

/-! ## The closure -/

/-- With every thread error of kind `ub` (the default of `Prog.kind`), every fault is, but a join
or a barrier fault that the program's kinds (`Prog.poolKinds`) make another kind: the form of
`Fault.kind_eq_ub_iff` under the default thread classifier. Under the default kinds of the pool's
faults too, every fault is `ub` but one against a barrier's exit order
(`BarFail.defaultKind_eq_ub_iff`). -/
theorem Fault.kind_ub {p : Prog σ μ ε E C R M} (hk : ∀ e, p.kind e = .ub) :
    ∀ f : Fault ε, ((∀ e, f ≠ .err e) → f.kind p.kind p.poolKinds = .ub) →
      f.kind p.kind p.poolKinds = .ub := by
  intro f hx
  cases f with
  | err e => exact hk e
  | _ => exact hx fun _ he => by cases he

/-- A configuration in which no thread waits keeps to the waits. -/
theorem Cfg.waitsOk_of_running {k : Cfg σ μ E C R}
    (h : ∀ x th, k.get x = some th → ∀ w, th.status ≠ .blocked w)
    (A : List (Tid × Fault ε)) : k.WaitsOk A :=
  fun x th hx => ⟨fun _ _ hs => absurd hs (h x th hx _), fun _ _ hs => absurd hs (h x th hx _)⟩

/-- The start's configuration keeps to the waits. -/
theorem Cfg.init_waitsOk (m : μ) (s₀ : σ) (c₀ : C) (A : List (Tid × Fault ε)) :
    (Cfg.init (R := R) (E := E) m s₀ c₀).WaitsOk A := by
  refine Cfg.waitsOk_of_running (fun x th hx w hs => ?_) A
  have hm := Cfg.get_mem hx
  simp only [Cfg.init, List.mem_singleton] at hm
  subst hm; cases hs

/-- **A program whose thread errors other than undefined behaviour are silent**: a step that ends in
an error of a kind other than `ub` (an exit, a trap), as the pool answers it, emits no event. Such a
fault ends its run (`PostUB.FaultRun.arb_end`), and, emitting nothing, it stays last in every common-thread
re-ordering of the run. A join or a barrier fault of another kind (by default, only one against a
barrier's exit order) emits its event; `NoPoolEndAfterUB` keeps it out of the runs the closures
re-order. -/
def Prog.QuietEnds (p : Prog σ μ ε E C R M) : Prop :=
  ∀ (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (c : C) (o : Orc) (l : List E) (e : ε)
    (s₁ : σ) (l' : List (Ev E M)) (res : Except (Fault ε) Unit) (k' : Cfg σ μ E C R),
    (p.step i c).run o (k.stateOf p th) = .ret l (.error e, s₁) → p.kind e ≠ .ub →
    k.answer p i th l (.error e, s₁) = .ret l' (res, k') → l' = []

/-- A fault of a kind other than `ub` of such a program emits no event, but for a join or a
barrier fault, which `hx` excludes: one of kind `ub` is not of another kind, and one of another
kind emits its event. -/
theorem Prog.QuietEnds.moveFault {p : Prog σ μ ε E C R M} (hq : p.QuietEnds) {po : POrc}
    {k k' : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} {f : Fault ε}
    (h : MoveFault p po k i l f k') (hk : f.kind p.kind p.poolKinds ≠ .ub)
    (hx : (∀ e, f ≠ .err e) → f.kind p.kind p.poolKinds = .ub) : l = [] := by
  cases f with
  | join t => exact absurd (hx fun _ he => by cases he) hk
  | bar b why => exact absurd (hx fun _ he => by cases he) hk
  | err e =>
    obtain ⟨th, c, l₁, s', hth, hst, hr⟩ := MoveFault.err h
    unfold MoveFault FVM.Concurrency.move at h
    rw [hth] at h
    dsimp only at h
    rw [hst] at h
    simp only [Option.some.injEq, hr, Cfg.answerT] at h
    exact hq k i th c (po.thr i) l₁ e s' l _ k' hr hk h

/-- **A common-thread re-ordering of a run of arbitrary continuation is such a run**, with the
faults it has, for a blind program with one event per step and a free hook, from a configuration
that keeps to the waits: the configuration reached agrees on every thread. -/
theorem PostUB.Reach.reorder {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree)
    (h1 : p.OneEvent) {po : POrc} {k₀ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε)))
    {L : List (Ev E M)} {k : Cfg σ μ E C R} {A : List (Tid × Fault ε)}
    (hr : PostUB.Reach .arb p po k₀ L k A) {L' : List (Ev E M)} (hsc : SameCommon L L') :
    ∃ k' A', PostUB.Reach .arb p po k₀ L' k' A' ∧ k.WaitsOk A ∧ ∀ x, PAgree p (k, A) (k', A') x := by
  obtain ⟨ms, hms, hl⟩ := PostUB.Reach.runs hB hX hr
  obtain ⟨ms₁, t₁, h₁, hl₁, hn₁, e₁⟩ := ArbMove.normalize hB hX h1 hw hms
  obtain ⟨ms₂, t₂, h₂, hl₂, e₂⟩ := MoveSys.reorder L' hw h₁ hn₁ (by rw [hl₁, hl]; exact hsc)
  have hr₂ := h₂.reachPostUB (k₀ := k₀) (L₀ := []) .refl
  rw [List.nil_append, hl₂] at hr₂
  exact ⟨t₂.1, t₂.2, hr₂, hms.inv hw, e₁.trans e₂⟩

/-! ## Programs that request no barrier or rendezvous -/

/-- **Under arbitrary continuation, a thread that has not faulted never waits at a barrier**, for a
program that makes no barrier or rendezvous request, from a start where no thread waits at one: only
a faulted thread's arbitrary moves block on a barrier request, and a thread they spawn runs the
program. -/
theorem PostUB.Reach.noBarWait {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (hp : p.NoBarReq)
    (h : PostUB.Reach .arb p po k₀ L k A) (h0 : k₀.NoBarWait) :
    ∀ t th, k.get t = some th → (∀ g, (t, g) ∉ A) → ∀ q, th.status ≠ .blocked (.bar q) := by
  -- the end of a program step is no barrier request
  have hend : ∀ {i : Tid} {c : C} {o : Orc} {s : σ} {l₀ : List E} {nx : Next σ μ C R} {s₁ : σ}
      (n : Tid) (q : BarReq C), (p.step i c).run o s = .ret l₀ (.ok nx, s₁) →
      nx.status n ≠ .blocked (.bar q) := by
    intro i c o s l₀ nx s₁ n q hr hq
    cases nx with
    | block w => cases hq; exact hp _ _ _ _ _ _ _ hr q rfl
    | _ => cases hq
  induction h with
  | refl => exact fun t th ht _ => h0 t th ht
  | step _ _ hs ih =>
    intro t th₁ ht hn q hq
    rcases move_status hs ht with ⟨th₀, h₀, hst⟩ | ⟨c, hst⟩ |
      ⟨-, th, c, l₀, nx, s₁, -, -, hr, -, hst⟩ | ⟨rfl, ⟨th, r, hth, hst⟩, -⟩
    · exact ih t th₀ h₀ hn q (hst ▸ hq)
    · rw [hst] at hq; cases hq
    · rw [hst] at hq; exact hend _ q hr hq
    · exact ih _ th hth hn r hst
  | @fault _ _ _ _ i f B _ _ _ _ he ih =>
    intro t th₁ ht hn q hq
    have hti : t ≠ i := by rintro rfl; exact hn f (List.mem_cons_self ..)
    have hnA : ∀ g, (t, g) ∉ B := fun g hg => hn g (List.mem_cons_of_mem _ hg)
    rcases move_status he ht with ⟨th₀, h₀, hst⟩ | ⟨c, hst⟩ | ⟨hti', -⟩ | ⟨hti', -⟩
    · exact ih t th₀ h₀ hnA q (hst ▸ hq)
    · rw [hst] at hq; cases hq
    · exact hti hti'
    · exact hti hti'
  | @arb _ _ _ _ i f _ _ hi ha ih =>
    intro t th₁ ht hn q hq
    have hti : t ≠ i := by rintro rfl; exact hn f hi
    cases ha with
    | any hth _ ha =>
      rcases Cfg.answer_status hth ha ht with ⟨th₀, h₀, hst⟩ | ⟨c, hst⟩ | ⟨hti', -⟩
      · exact ih t th₀ h₀ hn q (hst ▸ hq)
      · rw [hst] at hq; cases hq
      · exact hti hti'
    | move hm =>
      rcases move_status hm ht with ⟨th₀, h₀, hst⟩ | ⟨c, hst⟩ | ⟨hti', -⟩ | ⟨hti', -⟩
      · exact ih t th₀ h₀ hn q (hst ▸ hq)
      · rw [hst] at hq; cases hq
      · exact hti hti'
      · exact hti hti'

/-- **A program whose join faults are `ub` and that makes no barrier or rendezvous request has no
fault of the pool's that ends a run after a `ub` fault** (`NoPoolEndAfterUB`), whatever its barrier
faults' kinds, from a start where no thread waits at a barrier: a barrier fault is the move of a
thread waiting at a barrier (`MoveFault.bar`), and under arbitrary continuation only a faulted
thread waits at one (`PostUB.Reach.noBarWait`). The default kinds make a join fault `ub` whatever
its reason (`JoinFail.defaultKind`). -/
theorem NoPoolEndAfterUB.of_noBarReq {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
    (hp : p.NoBarReq) (hj : ∀ why, p.poolKinds.join why = .ub) (h0 : k₀.NoBarWait) :
    NoPoolEndAfterUB p po k₀ := by
  intro l k A i l' f k' hr _ hi hne hk he
  cases f with
  | err e => exact hne e rfl
  | join _ why => exact hk (hj why)
  | bar b why =>
    obtain ⟨th, r, hth, hst, -⟩ := he.bar
    exact hr.noBarWait hp h0 i th hth hi r hst

/-- **A `ub` fault among the faults of a run whose last fault is of another kind is an earlier
one**, so the earlier faults are not none, as `NoPoolEndAfterUB` asks before the closures apply
it. -/
theorem ne_nil_of_ub {κ : ε → ErrKind} {π : PoolKinds} {i j : Tid} {f g : Fault ε}
    {A : List (Tid × Fault ε)} (hf : f.kind κ π = .ub) (hg : ¬ g.kind κ π = .ub)
    (h : (i, f) ∈ (j, g) :: A) : A ≠ [] := by
  rintro rfl
  obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
  exact hg hf

/-- **The pool's runs with a `ub` fault are closed under common-thread re-orderings**, for a program
blind to the shared memory (`Prog.Blind`), whose steps emit at most one event each
(`Prog.OneEvent`), whose memory-event hook can emit anything from anywhere (`Prog.ExtFree`), and
whose thread errors other than undefined behaviour are silent (`Prog.QuietEnds`): such a fault (an
exit) ends its run, and is replayed last. From a configuration that keeps to the waits
(`Cfg.WaitsOk`, the start's does), whose runs have no join or barrier fault of a kind other than
`ub` after a `ub` fault (`NoPoolEndAfterUB`; under the default kinds, no fault against a barrier's
exit order): such a fault ends its run with an event, which a re-ordering may move before
others. -/
theorem reinterleaveClosed_sameCommon {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree)
    (h1 : p.OneEvent) (hq : p.QuietEnds) {po : POrc} {k₀ : Cfg σ μ E C R}
    (hw : k₀.WaitsOk ([] : List (Tid × Fault ε))) (hxo : NoPoolEndAfterUB p po k₀) :
    ReinterleaveClosed (ε := ε) SameCommon p po k₀ := by
  intro L L' i f hf hrun hsc
  obtain ⟨A, har, hiA⟩ := hrun
  cases har with
  | reach hr =>
    obtain ⟨k', A', hr', -, he⟩ := PostUB.Reach.reorder hB hX h1 hw hr hsc
    exact ⟨i, f, hf, A', .reach hr', ((he i).2 f).mp hiA⟩
  | @ends l l' k k₁ A₀ j g hr hnf he =>
    by_cases hg : g.kind p.kind p.poolKinds = .ub
    · obtain ⟨k', A', hr', -, hag⟩ := PostUB.Reach.reorder hB hX h1 hw (.fault rfl hg hr hnf he) hsc
      exact ⟨i, f, hf, A', .reach hr', ((hag i).2 f).mp hiA⟩
    · have hl' : l' = [] := hq.moveFault he hg fun hne =>
        (hxo l k A₀ j l' g k₁ hr (ne_nil_of_ub hf hg hiA) hnf hne hg he).elim
      subst hl'
      rw [List.append_nil] at hsc
      obtain ⟨k', A', hr', hwk, hag⟩ := PostUB.Reach.reorder hB hX h1 hw hr hsc
      -- the faulting move, from the configuration the re-ordering reaches
      have hagj : ∀ t, Touches j ([] : List (Ev E M)) t → Cfg.Agrees p k k' t :=
        fun t _ => (hag t).1
      obtain ⟨k₁', he', -⟩ := move_local hB he hagj
        (fun th q c hth hst => (hwk j th hth).1 q c hst hnf)
      have hnf' : ∀ g', (j, g') ∉ A' := fun g' h => hnf g' (((hag j).2 g').mpr h)
      have hmem : (i, f) ∈ (j, g) :: A' := by
        rcases List.mem_cons.mp hiA with h | h
        · exact h ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (((hag i).2 f).mp h)
      refine ⟨i, f, hf, (j, g) :: A', ?_, hmem⟩
      have := ArbRun.ends hr' hnf' he'
      rwa [List.append_nil] at this

/-- **Truncation and arbitrary continuation report the same undefined behaviour** on a model
prefix-reachable by common-thread re-orderings, for a program as in
`reinterleaveClosed_sameCommon`. -/
theorem rules_coincide_blind {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree)
    (h1 : p.OneEvent) (hq : p.QuietEnds) {po : POrc} {k₀ : Cfg σ μ E C R}
    (hw : k₀.WaitsOk ([] : List (Tid × Fault ε))) (hxo : NoPoolEndAfterUB p po k₀)
    {Mdl : RunModel (Ev E M)} (hM : PrefixReachableBy SameCommon fun L => Mdl (.fin L)) :
    PostUB.Reports (ε := ε) .stop Mdl p po k₀ ↔ PostUB.Reports (ε := ε) .arb Mdl p po k₀ :=
  rules_coincide' hM (reinterleaveClosed_sameCommon hB hX h1 hq hw hxo)

/-! ## Re-ordering whole moves -/

/-- **A run of arbitrary continuation re-ordered by whole moves**: its moves (`ms`, whose log is the
run's), every re-ordering of which that keeps each thread's order of the moves touching it
(`SameBlocks`) is a run with the faults it has, for a blind program with a free hook, from a
configuration that keeps to the waits; the configuration reached agrees on every thread. No bound
on the events a step emits (`Prog.OneEvent` is not needed): the moves are moved whole. -/
theorem PostUB.Reach.reorderB {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) {po : POrc}
    {k₀ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε))) {L : List (Ev E M)}
    {k : Cfg σ μ E C R} {A : List (Tid × Fault ε)} (hr : PostUB.Reach .arb p po k₀ L k A) :
    ∃ ms, (arbSys p po hB hX).Runs (k₀, []) ms (k, A) ∧ logOf ms = L ∧
      ∀ ms', SameBlocks ms ms' → ∃ k' A', PostUB.Reach .arb p po k₀ (logOf ms') k' A' ∧ k.WaitsOk A ∧
        ∀ x, PAgree p (k, A) (k', A') x := by
  obtain ⟨ms, hms, hl⟩ := PostUB.Reach.runs hB hX hr
  refine ⟨ms, hms, hl, fun ms' hs => ?_⟩
  obtain ⟨t₂, h₂, e₂⟩ := MoveSys.reorderB ms' hw hms hs
  have hr₂ := h₂.reachPostUB (k₀ := k₀) (L₀ := []) .refl
  rw [List.nil_append] at hr₂
  exact ⟨t₂.1, t₂.2, hr₂, hms.inv hw, e₂⟩

/-- **The pool's runs with a `ub` fault are closed under re-orderings of their moves**
(`BlockClosed`), for a blind program with a free hook whose thread errors other than undefined
behaviour are silent, from a configuration that keeps to the waits, whose runs have no join or
barrier fault of a kind other than `ub` after a `ub` fault (`NoPoolEndAfterUB`). The decomposition
is the run's moves, those of a run of the move system (`arbSys`); a silent fault that ends the run
is replayed last. The common-thread form (`reinterleaveClosed_sameCommon`) also needs one event per
step. -/
theorem blockClosed {p : Prog σ μ ε E C R M} (hB : p.Blind) (hX : p.ExtFree) (hq : p.QuietEnds)
    {po : POrc} {k₀ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε)))
    (hxo : NoPoolEndAfterUB p po k₀) :
    BlockClosed (ε := ε) (fun ms => ∃ t, (arbSys p po hB hX).Runs (k₀, []) ms t) p po k₀ := by
  intro L i f hf hrun
  obtain ⟨A, har, hiA⟩ := hrun
  cases har with
  | reach hr =>
    obtain ⟨ms, hms, hl, hcl⟩ := PostUB.Reach.reorderB hB hX hw hr
    refine ⟨ms, hl, ⟨_, hms⟩, fun ms' hs => ?_⟩
    obtain ⟨k', A', hr', -, he⟩ := hcl ms' hs
    exact ⟨i, f, hf, A', .reach hr', ((he i).2 f).mp hiA⟩
  | @ends l l' k k₁ A₀ j g hr hnf he =>
    by_cases hg : g.kind p.kind p.poolKinds = .ub
    · obtain ⟨ms, hms, hl, hcl⟩ := PostUB.Reach.reorderB hB hX hw (.fault rfl hg hr hnf he)
      refine ⟨ms, hl, ⟨_, hms⟩, fun ms' hs => ?_⟩
      obtain ⟨k', A', hr', -, hag⟩ := hcl ms' hs
      exact ⟨i, f, hf, A', .reach hr', ((hag i).2 f).mp hiA⟩
    · have hl' : l' = [] := hq.moveFault he hg fun hne =>
        (hxo l k A₀ j l' g k₁ hr (ne_nil_of_ub hf hg hiA) hnf hne hg he).elim
      subst hl'
      obtain ⟨ms, hms, hl, hcl⟩ := PostUB.Reach.reorderB hB hX hw hr
      refine ⟨ms, by rw [hl, List.append_nil], ⟨_, hms⟩, fun ms' hs => ?_⟩
      obtain ⟨k', A', hr', hwk, hag⟩ := hcl ms' hs
      -- the faulting move, from the configuration the re-ordering reaches
      have hagj : ∀ t, Touches j ([] : List (Ev E M)) t → Cfg.Agrees p k k' t :=
        fun t _ => (hag t).1
      obtain ⟨k₁', he', -⟩ := move_local hB he hagj
        (fun th q c hth hst => (hwk j th hth).1 q c hst hnf)
      have hnf' : ∀ g', (j, g') ∉ A' := fun g' h => hnf g' (((hag j).2 g').mpr h)
      have hmem : (i, f) ∈ (j, g) :: A' := by
        rcases List.mem_cons.mp hiA with h | h
        · exact h ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (((hag i).2 f).mp h)
      refine ⟨i, f, hf, (j, g) :: A', ?_, hmem⟩
      have := ArbRun.ends hr' hnf' he'
      rwa [List.append_nil] at this

end FVM.Concurrency
