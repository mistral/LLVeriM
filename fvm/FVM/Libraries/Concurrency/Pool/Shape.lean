import FVM.Core.Effects.Rets
import FVM.Libraries.Concurrency.Pool.PostUB
import FVM.Libraries.Concurrency.Pool.Run.Ids

/-!
# What the log before an event says about it

The pool answers each request from its configuration, and the parts of the configuration that
spawn, join and failed-join events depend on (which threads exist, which are joined or detached)
are read off the log before the event. So every event of a run is what the log before it allows
(`LogShape`, `EvOk`; docs: pool, "The shape of a run log"):

* an event of thread `i` comes after `i` was created (at the start or by a `spawn` event) and
  before any join of `i` (a joined thread has finished and never moves again) (`TagOk`);
* a `spawn t` creates a thread that the start and the log before it do not have;
* a `join t` is good after the log before it (`JoinOk`), and so is a `detach t` (`DetachOk`);
* a failed join fails for its reason after the log before it (`JoinFail.Holds`), except that a
  join that faults because another thread waits to join the same thread (`JoinFail.pending`) reads
  the other threads' waits, which no event shows: for it the log shows only that the thread was
  created and not detached.

This holds of every run of the pool from a configuration that agrees with the empty log
(`ShapeInv k₀ k₀ []`, as the start's does, `Cfg.init_shapeInv`), under truncation and under
arbitrary continuation alike (`PostUB.Reach.shape`, `PostUB.FaultRun.shape`, `PostUB.FaultRun.shape_init`): a
faulted thread's arbitrary moves end their steps in any way, but the pool answers them, so a faulted
thread too spawns fresh threads and joins as the configuration allows. The proof is an invariant of
the configuration against the log (`ShapeInv`: the threads that exist, those joined and those
detached are the ones the log says, a joined thread has finished, the ids form a spawn tree), kept
by every answer to a step, whatever its end (`ShapeInv.answer`), and by every wake-up
(`ShapeInv.resume`).

Four properties of logs are proved under truncation only. A run that ends at its first fault has
at most one failed join (`PostUB.FaultRun.stop_badJoins`), so no two failed joins of one thread for one
reason by two threads (`FailOnce`, `PostUB.FaultRun.stop_failOnce`), and it is the run's last entry
(`FailLast`, `PostUB.FaultRun.stop_failLast`); a run of a program that never
requests a barrier has no barrier event (`NoBar`, in `Pool.Shape.Barrier`); a run of a program
that never requests a detach (`Prog.NoDetachReq`), from a start with no thread detached or blocked
on a detach (`Cfg.NoDetach`), has no detach event and no failed join of a detached thread
(`NoDetach`, `Reach.noDetach`, `PostUB.FaultRun.stop_noDetach`); a run of a program whose spawns all
order (`Prog.SyncSpawns`) has no spawn of kind `unsync` (`SyncSpawns`, `Reach.syncSpawns`,
`PostUB.FaultRun.stop_syncSpawns`).

The two conditions on programs, `Prog.NoDetachReq` and `Prog.SyncSpawns`, are on the program's
step function alone: a program never requests a detach when its step never returns a detach
request (`Next.NoDetachReq`, `Prog.NoDetachReq.of_rets`), and its spawns all order when its step
never returns a spawn of kind `unsync` (`Next.NoUnsyncSpawn`, `Prog.SyncSpawns.of_rets`), each read
off what the step returns on its halting runs (`Rets`), whatever the program's lens, memory events
and classifier.

What the log says about barriers is in `Pool.Shape.Barrier`.
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## The shape -/

/-- **Thread `i` may emit an event after the log `L₀` from `k₀`**: it exists (at the start or by a
`spawn` event of `L₀`) and has not been joined (a joined thread has finished). -/
def TagOk (k₀ : Cfg σ μ E C R) (L₀ : List (Ev E M)) (i : Tid) : Prop :=
  (k₀.has i = true ∨ ∃ u kd, (u, PoolEv.spawn i kd) ∈ L₀) ∧
    ¬ (k₀.joinedB i = true ∨ ∃ u, (u, PoolEv.join i) ∈ L₀)

/-- **What the log `L₀` from `k₀` says of thread `i`'s pool event**: a `spawn` creates a thread
neither the start nor the log has; a join is good (`JoinOk`); a detach is good (`DetachOk`); a
failed join fails for its reason (`JoinFail.Holds`); nothing for the other events. The detach's
condition is `DetachOk`'s, written out so that unfolding `PeOk` shows it. -/
def PeOk (k₀ : Cfg σ μ E C R) (L₀ : List (Ev E M)) (i : Tid) : PoolEv E M → Prop
  | .spawn t _ => ¬ (k₀.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ L₀)
  | .join t => JoinOk k₀ L₀ i t
  | .detach t => (k₀.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ L₀) ∧
      ¬ (k₀.joinedB t = true ∨ ∃ u, (u, PoolEv.join t) ∈ L₀) ∧
      ¬ (k₀.detachedB t = true ∨ ∃ u, (u, PoolEv.detach t) ∈ L₀)
  | .badJoin t why => JoinFail.Holds k₀ L₀ i t why
  | _ => True

/-- **An event is what the log `L₀` before it allows**, from `k₀`: its thread may move
(`TagOk`), and its pool event is right (`PeOk`). -/
def EvOk (k₀ : Cfg σ μ E C R) (L₀ : List (Ev E M)) (e : Ev E M) : Prop :=
  TagOk k₀ L₀ e.1 ∧ PeOk k₀ L₀ e.1 e.2

/-- **Every event of the log is what the log before it allows**, from `k₀`. -/
def LogShape (k₀ : Cfg σ μ E C R) (L : List (Ev E M)) : Prop :=
  ∀ A e B, L = A ++ e :: B → EvOk k₀ A e

/-- The events `l` appended to `L` are each what the log before them allows. -/
def NewOk (k₀ : Cfg σ μ E C R) (L l : List (Ev E M)) : Prop :=
  ∀ A e B, l = A ++ e :: B → EvOk k₀ (L ++ A) e

theorem LogShape.nil (k₀ : Cfg σ μ E C R) : LogShape k₀ ([] : List (Ev E M)) := by
  intro A e B h
  cases A <;> cases h

theorem LogShape.append {k₀ : Cfg σ μ E C R} {L l : List (Ev E M)} (hL : LogShape k₀ L)
    (hl : NewOk k₀ L l) : LogShape k₀ (L ++ l) := by
  intro A e B h
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, hB⟩ | ⟨c', rfl, hc⟩
  · exact hl a' e B hB
  · cases c' with
    | nil => simpa using hl [] e B (by simpa using hc.symm)
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact hL A e c'' rfl

/-- The shape of a prefix. -/
theorem LogShape.of_append {k₀ : Cfg σ μ E C R} {L l : List (Ev E M)} (h : LogShape k₀ (L ++ l)) :
    LogShape k₀ L := fun A e B hL => h A e (B ++ l) (by rw [hL]; simp)

/-- **A detach of a log with the pool's shape is good after the log before it** (`DetachOk`). -/
theorem LogShape.detachOk {k₀ : Cfg σ μ E C R} {L A B : List (Ev E M)} {j t : Tid}
    (h : LogShape k₀ L) (hL : L = A ++ (j, .detach t) :: B) : DetachOk k₀ A t :=
  (h A _ B hL).2

/-- Appending events with no join of `i` keeps `i` able to move. -/
theorem TagOk.append {k₀ : Cfg σ μ E C R} {L A : List (Ev E M)} {i : Tid} (h : TagOk k₀ L i)
    (hA : ∀ u, (u, PoolEv.join i) ∉ A) : TagOk k₀ (L ++ A) i := by
  refine ⟨h.1.imp id fun ⟨u, kd, hu⟩ => ⟨u, kd, List.mem_append_left _ hu⟩,
    fun hc => h.2 ?_⟩
  rcases hc with hc | ⟨u, hu⟩
  · exact .inl hc
  · rcases List.mem_append.mp hu with hu | hu
    · exact .inr ⟨u, hu⟩
    · exact absurd hu (hA u)

/-! ## The invariant -/

/-- **The configuration agrees with the log from `k₀`**: the threads that exist are the start's
and those the log spawned, the threads joined are the start's and those the log joined, the
threads detached are the start's and those the log detached, a joined thread has finished, and the
ids form a spawn tree (so a spawn's id is fresh). -/
structure ShapeInv (k₀ k : Cfg σ μ E C R) (L : List (Ev E M)) : Prop where
  /-- the threads that exist -/
  has : ∀ t, k.has t = true ↔ k₀.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ L
  /-- the threads joined -/
  joined : ∀ t, k.joinedB t = true ↔ k₀.joinedB t = true ∨ ∃ u, (u, PoolEv.join t) ∈ L
  /-- the threads detached -/
  detached : ∀ t, k.detachedB t = true ↔ k₀.detachedB t = true ∨ ∃ u, (u, PoolEv.detach t) ∈ L
  /-- a joined thread has finished -/
  done : ∀ t th, k.get t = some th → th.joined = true → ∃ r, th.status = .done r
  /-- the ids form a spawn tree -/
  ids : k.IdsOk

/-- **A start whose ids form a spawn tree and whose joined threads have finished** agrees with
the empty log. -/
theorem ShapeInv.start {k₀ : Cfg σ μ E C R} (hk : k₀.IdsOk)
    (hd : ∀ t th, k₀.get t = some th → th.joined = true → ∃ r, th.status = .done r) :
    ShapeInv k₀ k₀ ([] : List (Ev E M)) :=
  ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, hd, hk⟩

/-- The start's configuration agrees with the empty log. -/
theorem Cfg.init_shapeInv (m : μ) (s₀ : σ) (c₀ : C) :
    ShapeInv (Cfg.init (R := R) (E := E) m s₀ c₀) (Cfg.init m s₀ c₀) ([] : List (Ev E M)) :=
  ShapeInv.start (Cfg.init_idsOk m s₀ c₀) fun t th h hj => by
    simp only [Cfg.init, Cfg.get, List.find?_cons, List.find?_nil] at h
    split at h <;> cases h
    cases hj

/-- No thread of the start's configuration is joined. -/
theorem Cfg.init_joinedB (m : μ) (s₀ : σ) (c₀ : C) (t : Tid) :
    (Cfg.init (R := R) (E := E) m s₀ c₀).joinedB t = false := by
  simp only [Cfg.joinedB, Cfg.init, Cfg.get, List.find?_cons, List.find?_nil]
  split <;> rfl

variable {k₀ : Cfg σ μ E C R}

/-- **A thread that has not finished is not joined.** -/
theorem ShapeInv.not_joined {k : Cfg σ μ E C R} {L : List (Ev E M)} (hI : ShapeInv k₀ k L)
    {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th) (hnd : ∀ r, th.status ≠ .done r) :
    th.joined = false := by
  cases hj : th.joined with
  | false => rfl
  | true => obtain ⟨r, hr⟩ := hI.done i th hth hj; exact absurd hr (hnd r)

/-- **A thread that has not finished may move.** -/
theorem ShapeInv.tagOk {k : Cfg σ μ E C R} {L : List (Ev E M)} (hI : ShapeInv k₀ k L)
    {i : Tid} {th : Thr σ μ E C R} (hth : k.get i = some th) (hnd : ∀ r, th.status ≠ .done r) :
    TagOk k₀ L i :=
  ⟨(hI.has i).mp (Cfg.has_of_get hth), fun h => by
    have := (hI.joined i).mpr h
    simp [Cfg.joinedB, hth, hI.not_joined hth hnd] at this⟩

/-- A configuration with the same threads, after events that spawn, join and detach nothing,
agrees with the longer log. -/
theorem ShapeInv.same {k k' : Cfg σ μ E C R} {L l : List (Ev E M)} (hI : ShapeInv k₀ k L)
    (hg : ∀ t, k'.get t = k.get t) (hids : k'.IdsOk)
    (hs : ∀ u t kd, (u, PoolEv.spawn t kd) ∉ l) (hj : ∀ u t, (u, PoolEv.join t) ∉ l)
    (hdt : ∀ u t, (u, PoolEv.detach t) ∉ l) :
    ShapeInv k₀ k' (L ++ l) where
  has t := by
    rw [show k'.has t = k.has t by simp [Cfg.has, hg], hI.has t]
    simp [hs]
  joined t := by
    rw [show k'.joinedB t = k.joinedB t by simp [Cfg.joinedB, hg], hI.joined t]
    simp [hj]
  detached t := by
    rw [show k'.detachedB t = k.detachedB t by simp [Cfg.detachedB, hg], hI.detached t]
    simp [hdt]
  done t th h := hI.done t th (by rw [← hg]; exact h)
  ids := hids

/-! ## Own events -/

/-- **Events of thread `i` of its own**: its trace events and its memory events. -/
def OwnEvs (i : Tid) (l : List (Ev E M)) : Prop :=
  ∀ e ∈ l, e.1 = i ∧ ((∃ x, e.2 = .ev x) ∨ ∃ a, e.2 = .mem a)

theorem ownEvs_tag (p : Prog σ μ ε E C R M) (i : Tid) (l : List E) (m m' : μ) :
    OwnEvs i (tagEv i l ++ tagMem p i m m' : List (Ev E M)) := by
  intro e he
  simp only [tagEv, tagMem, tagAccs, List.mem_append, List.mem_map] at he
  rcases he with ⟨x, -, rfl⟩ | ⟨a, -, rfl⟩
  · exact ⟨rfl, .inl ⟨x, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨a, rfl⟩⟩

theorem OwnEvs.no_spawn {i : Tid} {l : List (Ev E M)} (h : OwnEvs i l) (u t : Tid)
    (kd : DropKind) : (u, PoolEv.spawn t kd) ∉ l := fun hm => by
  rcases (h _ hm).2 with ⟨x, hx⟩ | ⟨a, ha⟩
  · simp at hx
  · simp at ha

theorem OwnEvs.no_join {i : Tid} {l : List (Ev E M)} (h : OwnEvs i l) (u t : Tid) :
    (u, PoolEv.join t) ∉ l := fun hm => by
  rcases (h _ hm).2 with ⟨x, hx⟩ | ⟨a, ha⟩
  · simp at hx
  · simp at ha

/-- A thread's own events detach no thread. -/
theorem OwnEvs.no_detach {i : Tid} {l : List (Ev E M)} (h : OwnEvs i l) (u t : Tid) :
    (u, PoolEv.detach t) ∉ l := fun hm => by
  rcases (h _ hm).2 with ⟨x, hx⟩ | ⟨a, ha⟩
  · simp at hx
  · simp at ha

/-- **Own events, then at most one pool event of the thread** that is right after them, are each
what the log before them allows, when the thread may move. -/
theorem newOk_own {L l₁ : List (Ev E M)} {i : Tid} (htag : TagOk k₀ L i) (h1 : OwnEvs i l₁)
    {X : List (Ev E M)}
    (hX : X = [] ∨ ∃ pe, X = [(i, pe)] ∧ PeOk k₀ (L ++ l₁) i pe) : NewOk k₀ L (l₁ ++ X) := by
  have hall : ∀ A, (∀ a ∈ A, a ∈ l₁) → TagOk k₀ (L ++ A) i := fun A hA =>
    htag.append fun u hu => h1.no_join u i (hA _ hu)
  -- the last pool event
  have last : ∀ A e B, X = A ++ e :: B → EvOk k₀ (L ++ (l₁ ++ A)) e := by
    intro A e B hx
    rcases hX with rfl | ⟨pe, rfl, hpe⟩
    · cases A <;> cases hx
    · cases A with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hx
        obtain ⟨rfl, -⟩ := hx
        exact ⟨by simpa using hall l₁ fun _ h => h, by simpa using hpe⟩
      | cons a A => cases A <;> simp at hx
  intro A e B h
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, hB⟩ | ⟨c', hl, hc⟩
  · simpa [List.append_assoc] using last a' e B hB
  · cases c' with
    | nil =>
      have := last [] e B (by simpa using hc.symm)
      simp only [List.append_nil] at hl
      subst hl
      simpa using this
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      have hel : e ∈ l₁ := by rw [hl]; simp
      obtain ⟨hei, hown⟩ := h1 e hel
      refine ⟨hei ▸ hall A fun a ha => by rw [hl]; exact List.mem_append_left _ ha, ?_⟩
      obtain ⟨j, pe⟩ := e
      rcases hown with ⟨x, hx⟩ | ⟨a, ha⟩
      · simp only at hx; subst hx; trivial
      · simp only at ha; subst ha; trivial

/-! ## The answer to a step -/

/-- **Saving a step's events and state** keeps the threads as they were. -/
theorem ShapeInv.save (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {L l : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} (hI : ShapeInv k₀ k L) (hth : k.get i = some th) (l₀ : List E) (s' : σ)
    (hs : ∀ u t kd, (u, PoolEv.spawn t kd) ∉ l) (hj : ∀ u t, (u, PoolEv.join t) ∉ l)
    (hdt : ∀ u t, (u, PoolEv.detach t) ∉ l) :
    ShapeInv k₀ (k.save p i th l₀ s' th.status) (L ++ l) := by
  have hg : ∀ t, (k.save p i th l₀ s' th.status).get t =
      if t = i then some { th with st := s', hist := th.hist ++ l₀, status := th.status }
      else k.get t := Cfg.get_save p k hth l₀ s' th.status
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t u h hu => ?_, ?_⟩
  · have hh : (k.save p i th l₀ s' th.status).has t = k.has t := by
      simp only [Cfg.has, hg]; split <;> simp_all
    rw [hh, hI.has t]
    simp [hs]
  · rw [show (k.save p i th l₀ s' th.status).joinedB t = k.joinedB t by
      simp only [Cfg.joinedB, hg]; split <;> simp_all, hI.joined t]
    simp [hj]
  · rw [show (k.save p i th l₀ s' th.status).detachedB t = k.detachedB t by
      simp only [Cfg.detachedB, hg]; split <;> simp_all, hI.detached t]
    simp [hdt]
  · rw [hg] at h
    split at h
    · rename_i hti; subst hti; cases h; exact hI.done _ th hth hu
    · exact hI.done t u h hu
  · exact Cfg.IdsOk.of_map_eq (k.map_idk_upd hth hI.ids (by simpa using Cfg.get_id hth) rfl) hI.ids

/-- After a step that ends: the threads that exist. -/
theorem after_has_iff (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th) (l₁ : List E) (s' : σ) (nx : Next σ μ C R) (t : Tid) :
    (k.after p i th l₁ s' nx).has t = true ↔
      k.has t = true ∨ ∃ u kd, (u, PoolEv.spawn t kd) ∈ (nx.evs i th.next : List (Ev E M)) := by
  unfold Cfg.has
  rw [Cfg.get_after p k hth]
  by_cases hti : t = i
  · subst hti; simp [hth]
  · rw [ite_eq_right hti]
    constructor
    · intro hs
      cases hg : k.get t with
      | some v => exact .inl (by simp)
      | none =>
        rw [hg] at hs
        simp only [Option.none_or, Option.isSome_iff_exists] at hs
        obtain ⟨u, hu⟩ := hs
        obtain ⟨rfl, hm⟩ := Next.find?_child hu
        cases nx with
        | spawn c₀ s₀ f kd => exact .inr ⟨i, kd, by simp [Next.evs]⟩
        | _ => simp [Next.child] at hm
    · rintro (hs | ⟨u, kd, hu⟩)
      · cases hg : k.get t with
        | some v => simp
        | none => rw [hg] at hs; cases hs
      · cases nx <;> simp [Next.evs] at hu
        obtain ⟨rfl, rfl, -⟩ := hu
        cases hg : k.get th.next <;> simp [Next.child]

/-- After a step that ends: the threads joined. -/
theorem after_joinedB (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th) (l₁ : List E) (s' : σ) (nx : Next σ μ C R) (t : Tid) :
    (k.after p i th l₁ s' nx).joinedB t = k.joinedB t := by
  unfold Cfg.joinedB
  rw [Cfg.get_after p k hth]
  by_cases hti : t = i
  · subst hti; simp [hth]
  · rw [ite_eq_right hti]
    cases hg : k.get t with
    | some v => rfl
    | none =>
      cases hc : (nx.child (E := E) th.next).find? (·.id == t) with
      | none => rfl
      | some u => simp [(Next.child_hist (Next.find?_child hc).2).2.2]

/-- After a step that ends: the threads detached. -/
theorem after_detachedB (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) (l₁ : List E) (s' : σ) (nx : Next σ μ C R)
    (t : Tid) : (k.after p i th l₁ s' nx).detachedB t = k.detachedB t := by
  unfold Cfg.detachedB
  rw [Cfg.get_after p k hth]
  by_cases hti : t = i
  · subst hti; simp [hth]
  · rw [ite_eq_right hti]
    cases hg : k.get t with
    | some v => rfl
    | none =>
      cases hc : (nx.child (E := E) th.next).find? (·.id == t) with
      | none => rfl
      | some u => simp [Next.child_detached (Next.find?_child hc).2]

/-- **After a step that ends, the ids still form a spawn tree**: a spawn's child gets the parent's
next id, which is fresh. -/
theorem Cfg.IdsOk.after (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) (hk : k.IdsOk) (l₁ : List E) (s' : σ)
    (nx : Next σ μ C R) : (k.after p i th l₁ s' nx).IdsOk := by
  have hid := Cfg.get_id hth
  have hthm := Cfg.get_mem hth
  have hupd := k.map_idk_upd hth hk
    (th := { th with kids := th.kids, st := s', hist := th.hist ++ l₁,
                     status := nx.status th.next }) hid rfl
  cases nx with
  | spawn c₀ s₀ kk kd =>
    have hmap : (k.after p i th l₁ s' (.spawn c₀ s₀ kk kd)).thr.map (fun v => (v.id, v.kids)) =
        (k.thr.map fun v => if v.id = i then (v.id, v.kids + 1) else (v.id, v.kids)) ++
          [(th.next, 0)] := by
      simp only [Cfg.after, Cfg.save, Cfg.upd, List.map_append, List.map_map, Next.child,
        List.map_cons, List.map_nil, Next.kids]
      congr 1
      apply List.map_congr_left
      intro v hv
      simp only [Function.comp_apply]
      split
      · rename_i hvi
        have := hk.eq_of_mem hth hv hvi
        subst this
        simp [hvi]
      · rfl
    have hfresh := hk.fresh hthm
    obtain ⟨hnd, htree⟩ := hk
    unfold Cfg.IdsOk TreeOk
    rw [hmap]
    have hfst : ((k.thr.map fun v => if v.id = i then (v.id, v.kids + 1) else (v.id, v.kids)).map
        Prod.fst) = k.thr.map Thr.id := by
      simp only [List.map_map]; apply List.map_congr_left; intro v _
      simp only [Function.comp_apply]; split <;> rfl
    have hnd' : (k.thr.map Thr.id).Nodup := by simpa [List.map_map, Function.comp_def] using hnd
    have hnotin : th.next ∉ k.thr.map Thr.id := by
      intro hm
      obtain ⟨v, hv, hvid⟩ := List.mem_map.mp hm
      have := Cfg.get_isSome_of_mem hv
      rw [hvid] at this
      simp [Cfg.has, hfresh] at this
    refine ⟨?_, ?_⟩
    · rw [List.map_append, hfst]
      exact List.nodup_append.mpr ⟨hnd', by simp, by
        intro a ha b hb; simp at hb; subst hb; exact fun h => hnotin (h ▸ ha)⟩
    · have old : ∀ a ∈ (k.thr.map fun v => if v.id = i then (v.id, v.kids + 1) else (v.id, v.kids)),
          ∃ v ∈ k.thr, a.1 = v.id ∧ v.kids ≤ a.2 ∧ (v.id = i → a.2 = v.kids + 1) := by
        intro a ha
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
        refine ⟨v, hv, ?_⟩
        by_cases hvi : v.id = i
        · simp [hvi]
        · simp [hvi]
      have hthid : th.next = i.child th.kids := by rw [Thr.next, hid]
      have hk' : k.IdsOk := ⟨hnd, htree⟩
      intro a ha b hb j hj hsuf
      rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨v, hv, hva, hvle, -⟩ := old a ha
        obtain ⟨w, hw, hwb, -, -⟩ := old b hb
        rw [hva] at hsuf; rw [hwb] at hsuf
        exact htree _ (List.mem_map.mpr ⟨v, hv, rfl⟩) _ (List.mem_map.mpr ⟨w, hw, rfl⟩) j
          (Nat.le_trans hvle hj) hsuf
      · obtain ⟨v, hv, hva, hvle, hvi⟩ := old a ha
        simp only [List.mem_singleton] at hb; subst hb
        rw [hva, hthid] at hsuf
        rcases suffix_child_child hsuf with heq | hsuf'
        · obtain ⟨hvid, hjk⟩ := Tid.child_inj.mp heq
          have hv' : v = th := hk'.eq_of_mem hth hv hvid
          subst hv'
          have := hvi hvid
          omega
        · exact htree _ (List.mem_map.mpr ⟨v, hv, rfl⟩) _ (List.mem_map.mpr ⟨th, hthm, rfl⟩) j
            (Nat.le_trans hvle hj) (by rw [hid]; exact hsuf')
      · simp only [List.mem_singleton] at ha; subst ha
        obtain ⟨w, hw, hwb, -, -⟩ := old b hb
        simp only at hsuf
        rw [hwb] at hsuf
        have : th.next <:+ w.id := (List.suffix_cons _ _).trans hsuf
        exact htree _ (List.mem_map.mpr ⟨th, hthm, rfl⟩) _ (List.mem_map.mpr ⟨w, hw, rfl⟩) th.kids
          (Nat.le_refl _) this
      · simp only [List.mem_singleton] at ha hb; subst ha hb
        exact Tid.not_child_suffix_self _ _ hsuf
  | cont _ =>
    exact Cfg.IdsOk.of_map_eq (by simpa [Cfg.after, Cfg.save, Next.child, Next.kids] using hupd) hk
  | done _ =>
    exact Cfg.IdsOk.of_map_eq (by simpa [Cfg.after, Cfg.save, Next.child, Next.kids] using hupd) hk
  | block _ =>
    exact Cfg.IdsOk.of_map_eq (by simpa [Cfg.after, Cfg.save, Next.child, Next.kids] using hupd) hk

/-- **A step that ends** (`Cfg.after`) keeps the invariant: a spawn's child is fresh and not
joined, and the stepping thread, which had not finished, is not joined. -/
theorem ShapeInv.after (p : Prog σ μ ε E C R M) {k : Cfg σ μ E C R} {L l₁ : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} (hI : ShapeInv k₀ k L) (hth : k.get i = some th)
    (hnd : ∀ r, th.status ≠ .done r) (h1 : OwnEvs i l₁) (l₀ : List E) (s' : σ)
    (nx : Next σ μ C R) :
    ShapeInv k₀ (k.after p i th l₀ s' nx) (L ++ (l₁ ++ nx.evs i th.next)) := by
  have hnj := hI.not_joined hth hnd
  have hnoJ : ∀ u t, (u, PoolEv.join t) ∉ (nx.evs i th.next : List (Ev E M)) := by
    intro u t h; cases nx <;> simp [Next.evs] at h
  have hnoD : ∀ u t, (u, PoolEv.detach t) ∉ (nx.evs i th.next : List (Ev E M)) := by
    intro u t h; cases nx <;> simp [Next.evs] at h
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t u h hu => ?_,
    Cfg.IdsOk.after p hth hI.ids l₀ s' nx⟩
  · rw [after_has_iff p hth, hI.has t]
    simp only [List.mem_append]
    constructor
    · rintro ((h | ⟨u, kd, hu⟩) | ⟨u, kd, hu⟩)
      · exact .inl h
      · exact .inr ⟨u, kd, .inl hu⟩
      · exact .inr ⟨u, kd, .inr (.inr hu)⟩
    · rintro (h | ⟨u, kd, hu | hu | hu⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨u, kd, hu⟩)
      · exact absurd hu (h1.no_spawn u t kd)
      · exact .inr ⟨u, kd, hu⟩
  · rw [after_joinedB p hth, hI.joined t]
    simp only [List.mem_append]
    constructor
    · rintro (h | ⟨u, hu⟩)
      · exact .inl h
      · exact .inr ⟨u, .inl hu⟩
    · rintro (h | ⟨u, hu | hu | hu⟩)
      · exact .inl h
      · exact .inr ⟨u, hu⟩
      · exact absurd hu (h1.no_join u t)
      · exact absurd hu (hnoJ u t)
  · rw [after_detachedB p hth, hI.detached t]
    simp only [List.mem_append]
    constructor
    · rintro (h | ⟨u, hu⟩)
      · exact .inl h
      · exact .inr ⟨u, .inl hu⟩
    · rintro (h | ⟨u, hu | hu | hu⟩)
      · exact .inl h
      · exact .inr ⟨u, hu⟩
      · exact absurd hu (h1.no_detach u t)
      · exact absurd hu (hnoD u t)
  · rw [Cfg.get_after p k hth] at h
    split at h
    · cases h; simp [hnj] at hu
    · cases hg : k.get t with
      | some v =>
        rw [hg] at h; cases h
        exact hI.done t _ hg hu
      | none =>
        rw [hg, Option.none_or] at h
        simp [(Next.child_hist (Next.find?_child h).2).2.2] at hu

/-- **The answer to a step of a thread that has not finished**, whatever the step's end (an error,
a self-join, or any `Next`), keeps the invariant, and its events are what the log allows. This
covers a running thread's step and a faulted thread's arbitrary move alike. -/
theorem ShapeInv.answer (p : Prog σ μ ε E C R M) {k k' : Cfg σ μ E C R} {L l : List (Ev E M)}
    {i : Tid} {th : Thr σ μ E C R} {l₀ : List E} {r : Except ε (Next σ μ C R)} {s' : σ}
    {res : Except (Fault ε) Unit} (hI : ShapeInv k₀ k L) (hth : k.get i = some th)
    (hnd : ∀ r, th.status ≠ .done r) (ha : k.answer p i th l₀ (r, s') = .ret l (res, k')) :
    ShapeInv k₀ k' (L ++ l) ∧ NewOk k₀ L l := by
  have htag := hI.tagOk hth hnd
  have h1 := ownEvs_tag (M := M) p i l₀ k.mem (p.L.get s')
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, rfl⟩ := ha
    refine ⟨hI.save p hth l₀ s' h1.no_spawn h1.no_join h1.no_detach, ?_⟩
    simpa using newOk_own (X := []) htag h1 (.inl rfl)
  | ok nx =>
    simp only [Cfg.answer] at ha
    split at ha
    · rename_i f hf
      obtain ⟨t, rfl⟩ := Next.fault_join hf
      obtain ⟨g, rfl, rfl⟩ := Next.fault_eq_some hf
      simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, rfl⟩ := ha
      have hX :
          (Fault.evs (ε := ε) (E := E) (M := M) t (.join t .self)) = [(t, .badJoin t .self)] :=
        rfl
      rw [hX]
      refine ⟨hI.save p hth l₀ s' (fun u v kd hm => ?_) (fun u v hm => ?_) (fun u v hm => ?_),
        newOk_own htag h1 (.inr ⟨_, rfl, rfl⟩)⟩
      · rcases List.mem_append.mp hm with hm | hm
        · exact h1.no_spawn u v _ hm
        · simp at hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact h1.no_join u v hm
        · simp at hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact h1.no_detach u v hm
        · simp at hm
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, rfl⟩ := ha
      refine ⟨hI.after p hth hnd h1 l₀ s' nx, newOk_own htag h1 ?_⟩
      cases nx with
      | spawn c₀ s₀ kk kd =>
        refine .inr ⟨_, rfl, fun hc => ?_⟩
        have hf := hI.ids.fresh (Cfg.get_mem hth)
        rcases hc with hc | ⟨u, kd', hu⟩
        · have := (hI.has th.next).mpr (.inl hc)
          simp [Cfg.has, hf] at this
        · rcases List.mem_append.mp hu with hu | hu
          · have := (hI.has th.next).mpr (.inr ⟨u, kd', hu⟩)
            simp [Cfg.has, hf] at this
          · exact h1.no_spawn u _ _ hu
      | cont _ => exact .inl rfl
      | done _ => exact .inl rfl
      | block _ => exact .inl rfl


/-! ## The wake-up of a blocked thread -/

/-- **A move of the pool that does not fault** keeps the invariant, given that its configuration's
joined threads have finished. -/
theorem ShapeInv.of_step {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {L l : List (Ev E M)} {i : Tid} (hI : ShapeInv k₀ k L) (hs : StepCase p po k i l k')
    (hd : ∀ t th, k'.get t = some th → th.joined = true → ∃ r, th.status = .done r) :
    ShapeInv k₀ k' (L ++ l) where
  has t := by
    rw [hs.has_iff t, hI.has t]
    simp only [List.mem_append]
    constructor
    · rintro ((h | ⟨u, kd, hu⟩) | ⟨u, kd, hu⟩)
      · exact .inl h
      · exact .inr ⟨u, kd, .inl hu⟩
      · exact .inr ⟨u, kd, .inr hu⟩
    · rintro (h | ⟨u, kd, hu | hu⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨u, kd, hu⟩)
      · exact .inr ⟨u, kd, hu⟩
  joined t := by
    rw [hs.joined_iff t, hI.joined t]
    simp only [List.mem_append]
    constructor
    · rintro ((h | ⟨u, hu⟩) | ⟨u, hu⟩)
      · exact .inl h
      · exact .inr ⟨u, .inl hu⟩
      · exact .inr ⟨u, .inr hu⟩
    · rintro (h | ⟨u, hu | hu⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨u, hu⟩)
      · exact .inr ⟨u, hu⟩
  detached t := by
    rw [hs.detached_iff t, hI.detached t]
    simp only [List.mem_append]
    constructor
    · rintro ((h | ⟨u, hu⟩) | ⟨u, hu⟩)
      · exact .inl h
      · exact .inr ⟨u, .inl hu⟩
      · exact .inr ⟨u, .inr hu⟩
    · rintro (h | ⟨u, hu | hu⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨u, hu⟩)
      · exact .inr ⟨u, hu⟩
  done := hd
  ids := hs.idsOk hI.ids

/-- A barrier event says nothing of the log. -/
theorem peOk_bar {L₀ : List (Ev E M)} {i : Tid} {pe : PoolEv E M} (h : pe.isBarOrRdv = true) :
    PeOk k₀ L₀ i pe := by
  cases pe <;> simp [PoolEv.isBarOrRdv] at h <;> trivial

/-- **A wake-up** keeps the invariant, and its event is what the log allows: a join of a finished
thread not joined is good; a failed join fails for its reason (for a pending join, the log shows
the thread created and not detached); a barrier move changes no thread but the moving one. -/
theorem ShapeInv.resume (p : Prog σ μ ε E C R M) (po : POrc) {k k' : Cfg σ μ E C R}
    {L l : List (Ev E M)} {i : Tid} {th : Thr σ μ E C R} {w : Wait μ C R}
    {res : Except (Fault ε) Unit} (hI : ShapeInv k₀ k L) (hth : k.get i = some th)
    (hst : th.status = .blocked w)
    (hr : k.resume (ε := ε) (M := M) i th w = some (.ret l (res, k'))) :
    ShapeInv k₀ k' (L ++ l) ∧ NewOk k₀ L l := by
  have hnd : ∀ r, th.status ≠ .done r := fun r h => by rw [hst] at h; cases h
  have htag := hI.tagOk hth hnd
  have hnj := hI.not_joined hth hnd
  have hid : th.id = i := Cfg.get_id hth
  -- a single event of `i`, with what the log says of it
  have single : ∀ pe, PeOk k₀ L i pe → NewOk k₀ L [(i, pe)] := fun pe hpe A e B h => by
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨by simpa using htag, by simpa using hpe⟩
    | cons a A => cases A <;> simp at h
  -- the moving thread's entry replaced, its joined flag kept
  have upd_done : ∀ (th' : Thr σ μ E C R), th'.id = i → th'.joined = th.joined → ∀ t v,
      (k.upd i th').get t = some v → v.joined = true → ∃ r, v.status = .done r := by
    intro th' hid' hj' t v h hv
    rw [Cfg.get_upd _ hid' t] at h
    split at h
    · rw [hth] at h; cases h; rw [hj', hnj] at hv; cases hv
    · exact hI.done t v h hv
  cases w with
  | join t f =>
    simp only [Cfg.resume] at hr
    cases hu : k.get t with
    | none =>
      simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -, rfl⟩ := hr
      refine ⟨hI.same (fun _ => rfl) hI.ids (by simp) (by simp) (by simp),
        single _ fun hc => ?_⟩
      have := (hI.has t).mpr hc
      simp [Cfg.has, hu] at this
    | some u =>
      simp only [hu] at hr
      cases hus : u.status with
      | run _ | blocked _ =>
        simp only [hus] at hr
        cases hd : u.detached
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hr
          cases hp : k.joinPending t
          · simp [hp] at hr
          · simp only [hp, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, -, rfl⟩ := hr
            refine ⟨hI.same (fun _ => rfl) hI.ids (by simp) (by simp) (by simp),
              single _ ⟨(hI.has t).mp (Cfg.has_of_get hu), fun hc => ?_⟩⟩
            have := (hI.detached t).mpr hc
            simp [Cfg.detachedB, hu, hd] at this
        · simp only [hd, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, -, rfl⟩ := hr
          refine ⟨hI.same (fun _ => rfl) hI.ids (by simp) (by simp) (by simp), single _ ?_⟩
          exact (hI.detached t).mp (by simp [Cfg.detachedB, hu, hd])
      | done v =>
        simp only [hus] at hr
        cases hj : u.joined
        · cases hd : u.detached
          · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
              Prod.mk.injEq] at hr
            obtain ⟨rfl, -, rfl⟩ := hr
            have hit := join_ne hth hst hu hus
            have hs : StepCase p po k i [(i, .join t)] (k.wake i t th u (f v)) :=
              .join hth hst hu hus hj
            refine ⟨hI.of_step hs fun t' v' h hv => ?_, single _ ⟨Ne.symm hit,
              (hI.has t).mp (Cfg.has_of_get hu), fun hc => ?_, fun hc => ?_⟩⟩
            · rw [Cfg.get_wake k _ hth hu hit] at h
              split at h
              · cases h; simp [hnj] at hv
              · split at h
                · cases h; exact ⟨v, hus⟩
                · exact hI.done t' v' h hv
            · have := (hI.joined t).mpr hc
              simp [Cfg.joinedB, hu, hj] at this
            · have := (hI.detached t).mpr hc
              simp [Cfg.detachedB, hu, hd] at this
          · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
              Prod.mk.injEq] at hr
            obtain ⟨rfl, -, rfl⟩ := hr
            refine ⟨hI.same (fun _ => rfl) hI.ids (by simp) (by simp) (by simp), single _ ?_⟩
            exact (hI.detached t).mp (by simp [Cfg.detachedB, hu, hd])
        · simp only [hj, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, -, rfl⟩ := hr
          refine ⟨hI.same (fun _ => rfl) hI.ids (by simp) (by simp) (by simp), single _ ?_⟩
          exact (hI.joined t).mp (by simp [Cfg.joinedB, hu, hj])
  | detach t c =>
    simp only [Cfg.resume] at hr
    cases hu : k.get t with
    | none =>
      simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -, rfl⟩ := hr
      refine ⟨hI.same (fun _ => rfl) hI.ids (by simp) (by simp) (by simp), single _ fun hc => ?_⟩
      have := (hI.has t).mpr hc
      simp [Cfg.has, hu] at this
    | some u =>
      simp only [hu] at hr
      cases hj : u.joined
      · cases hd : u.detached
        · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
            Prod.mk.injEq] at hr
          obtain ⟨rfl, -, rfl⟩ := hr
          refine ⟨hI.of_step (.detach (p := p) (po := po) hth hst hu hj hd) fun t' v' h hv => ?_,
            single _ ⟨(hI.has t).mp (Cfg.has_of_get hu), fun hc => ?_, fun hc => ?_⟩⟩
          · rw [Cfg.get_detachT k _ hth hu] at h
            split at h
            · cases h; simp [hnj] at hv
            · split at h
              · cases h; simp [hj] at hv
              · exact hI.done t' v' h hv
          · have := (hI.joined t).mpr hc
            simp [Cfg.joinedB, hu, hj] at this
          · have := (hI.detached t).mpr hc
            simp [Cfg.detachedB, hu, hd] at this
        · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
            Prod.mk.injEq] at hr
          obtain ⟨rfl, -, rfl⟩ := hr
          refine ⟨hI.same (fun _ => rfl) hI.ids (by simp) (by simp) (by simp), single _ ?_⟩
          exact (hI.detached t).mp (by simp [Cfg.detachedB, hu, hd])
      · simp only [hj, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, -, rfl⟩ := hr
        refine ⟨hI.same (fun _ => rfl) hI.ids (by simp) (by simp) (by simp), single _ ?_⟩
        exact (hI.joined t).mp (by simp [Cfg.joinedB, hu, hj])
  | cond q c =>
    simp only [Cfg.resume] at hr
    cases hq : q k.mem
    · simp [hq] at hr
    · simp only [hq, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -, rfl⟩ := hr
      refine ⟨hI.of_step (.wake (p := p) (po := po) hth hst hq) fun t' v' h hv => ?_,
        fun A e B h => by cases A <;> cases h⟩
      rw [Cfg.get_unblock k _ hth] at h
      split at h
      · cases h; simp [hnj] at hv
      · exact hI.done t' v' h hv
  | bar q =>
    have hb : k.barMove (ε := ε) (M := M) i th q = some (.ret l (res, k')) := hr
    cases res with
    | error f =>
      obtain ⟨b, why, rfl, rfl, rfl⟩ := Cfg.barMove_err hb
      exact ⟨hI.same (fun _ => rfl) hI.ids (by simp) (by simp) (by simp), single _ trivial⟩
    | ok u =>
      obtain ⟨pe, st, rfl, hpe, -, hk⟩ := Cfg.barMove_ok hb
      refine ⟨hI.of_step (.bar (p := p) (po := po) hth hst hb) fun t' v' h hv => ?_,
        single _ (peOk_bar hpe)⟩
      rcases hk with ⟨-, hk⟩ | ⟨-, hk⟩ <;> rw [Cfg.get_of_thr hk] at h
      · exact upd_done { th with status := st } hid rfl t' v' h hv
      · exact upd_done { th with kids := th.kids + 1, status := st } hid rfl t' v' h hv

/-! ## Moves and runs -/

/-- **A move of the pool**, faulting or not, keeps the invariant, and its events are what the log
allows. -/
theorem ShapeInv.moveStep (p : Prog σ μ ε E C R M) (po : POrc) {k k' : Cfg σ μ E C R}
    {L l : List (Ev E M)} {i : Tid} {res : Except (Fault ε) Unit} (hI : ShapeInv k₀ k L)
    (hm : move p po k i = some (.ret l (res, k'))) : ShapeInv k₀ k' (L ++ l) ∧ NewOk k₀ L l := by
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
        exact hI.answer p hth (fun r h => by rw [hst] at h; cases h) hm
    | blocked w =>
      simp only [hst] at hm
      exact hI.resume p po hth hst hm

/-- **An arbitrary move** keeps the invariant, and its events are what the log allows. -/
theorem ShapeInv.arbStep {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {L l : List (Ev E M)} {i : Tid} (hI : ShapeInv k₀ k L) (h : ArbStep p po k i l k') :
    ShapeInv k₀ k' (L ++ l) ∧ NewOk k₀ L l := by
  cases h with
  | any hth hnd ha => exact hI.answer p hth hnd ha
  | move hm => exact hI.moveStep p po hm

/-- **The shape of the pool's runs**: along every run from a configuration that agrees with the
empty log, under truncation or arbitrary continuation, the configuration agrees with the log, and
every event of the log is what the log before it allows. -/
theorem PostUB.Reach.shape {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {L : List (Ev E M)} {A : List (Tid × Fault ε)} (h : PostUB.Reach u p po k₀ L k A)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M))) : ShapeInv k₀ k L ∧ LogShape k₀ L := by
  induction h with
  | refl => exact ⟨h0, LogShape.nil _⟩
  | step _ _ hs ih =>
    obtain ⟨hI, hL⟩ := ih
    obtain ⟨hI', hn⟩ := hI.moveStep p po hs
    exact ⟨hI', hL.append hn⟩
  | fault _ _ _ _ he ih =>
    obtain ⟨hI, hL⟩ := ih
    obtain ⟨hI', hn⟩ := hI.moveStep p po he
    exact ⟨hI', hL.append hn⟩
  | arb _ _ ha ih =>
    obtain ⟨hI, hL⟩ := ih
    obtain ⟨hI', hn⟩ := hI.arbStep ha
    exact ⟨hI', hL.append hn⟩

/-- **The shape of a run with a fault**, from a configuration that agrees with the empty log,
under truncation or arbitrary continuation: every event of its log is what the log before it
allows. -/
theorem PostUB.FaultRun.shape {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc} {L : List (Ev E M)}
    {i : Tid} {f : Fault ε} (h : PostUB.FaultRun u p po k₀ L i f)
    (h0 : ShapeInv k₀ k₀ ([] : List (Ev E M))) : LogShape k₀ L := by
  cases u with
  | stop =>
    obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
    obtain ⟨hI, hL⟩ := (hr.toPostUB (u := .stop) (ε := ε)).shape h0
    exact hL.append (hI.moveStep p po he).2
  | arb =>
    obtain ⟨A, hr, -⟩ := h
    cases hr with
    | reach hr => exact (hr.shape h0).2
    | ends hr _ he =>
      obtain ⟨hI, hL⟩ := hr.shape h0
      exact hL.append (hI.moveStep p po he).2

/-- **The shape of a run with a fault from the start's configuration.** -/
theorem PostUB.FaultRun.shape_init {u : PostUB} {p : Prog σ μ ε E C R M} {po : POrc} {m : μ} {s₀ : σ}
    {c₀ : C} {L : List (Ev E M)} {i : Tid} {f : Fault ε}
    (h : PostUB.FaultRun u p po (Cfg.init m s₀ c₀) L i f) : LogShape (Cfg.init (R := R) m s₀ c₀) L :=
  h.shape (Cfg.init_shapeInv m s₀ c₀)

/-! ## Four properties of logs -/

section Class

variable {E M : Type}

/-- **No two failed joins of one thread for one reason by two threads**: of two failed joins of
one thread, both because it did not exist, both because it was joined or both because it was
detached, the earlier and the later are by one thread. -/
def FailOnce (L : List (Ev E M)) : Prop :=
  ∀ A d B e C t why, L = A ++ d :: B ++ e :: C → d.2 = .badJoin t why → e.2 = .badJoin t why →
    why ≠ .self → d.1 = e.1

/-- **No barrier event.** -/
def NoBar (L : List (Ev E M)) : Prop := ∀ e ∈ L, e.2.isBarOrRdv = false

/-- **Every spawn of the log orders**: no spawn of the log is of kind `unsync`. -/
def SyncSpawns (L : List (Ev E M)) : Prop := ∀ e ∈ L, ∀ t, e.2 ≠ .spawn t .unsync

/-- A spawn of a log whose spawns all order is of kind `sync`. -/
theorem SyncSpawns.sync {L : List (Ev E M)} (h : SyncSpawns L) {u t : Tid} {kd : DropKind}
    (he : (u, PoolEv.spawn t kd) ∈ L) : kd = .sync := by
  cases kd
  · rfl
  · exact absurd rfl (h _ he t)

/-- Whether a pool event is a failed join. -/
def PoolEv.isBadJoin : PoolEv E M → Bool
  | .badJoin _ _ => true
  | _ => false

/-- The number of failed joins of a log. -/
def badJoins (l : List (Ev E M)) : Nat := l.countP fun e => e.2.isBadJoin

@[simp] theorem badJoins_nil : badJoins ([] : List (Ev E M)) = 0 := rfl

@[simp] theorem badJoins_append (l₁ l₂ : List (Ev E M)) :
    badJoins (l₁ ++ l₂) = badJoins l₁ + badJoins l₂ := List.countP_append ..

@[simp] theorem badJoins_cons (e : Ev E M) (l : List (Ev E M)) :
    badJoins (e :: l) = badJoins l + if e.2.isBadJoin then 1 else 0 := List.countP_cons ..

/-- **A log with at most one failed join has no two for one reason.** -/
theorem failOnce_of_badJoins {L : List (Ev E M)} (h : badJoins L ≤ 1) : FailOnce L := by
  intro A d B e C t why hL hd he _
  exfalso
  rw [hL] at h
  simp only [badJoins_append, badJoins_cons, hd, he, PoolEv.isBadJoin, ↓reduceIte] at h
  omega

end Class

/-! ## Runs that end at their first fault -/

section Stop

theorem OwnEvs.badJoins {i : Tid} {l : List (Ev E M)} (h : OwnEvs i l) : badJoins l = 0 :=
  List.countP_eq_zero.mpr fun e he => by
    rcases (h e he).2 with ⟨x, hx⟩ | ⟨a, ha⟩
    · simp [hx, PoolEv.isBadJoin]
    · simp [ha, PoolEv.isBadJoin]

theorem OwnEvs.noBar {i : Tid} {l : List (Ev E M)} (h : OwnEvs i l) : NoBar l := fun e he => by
  rcases (h e he).2 with ⟨x, hx⟩ | ⟨a, ha⟩
  · simp [hx, PoolEv.isBarOrRdv]
  · simp [ha, PoolEv.isBarOrRdv]

/-- **The answer to a step emits at most one failed join, and none when it does not fault**, and
no barrier event. -/
theorem answer_badJoins (p : Prog σ μ ε E C R M) {k k' : Cfg σ μ E C R} {l : List (Ev E M)}
    {i : Tid} {th : Thr σ μ E C R} {l₀ : List E} {r : Except ε (Next σ μ C R)} {s' : σ}
    {res : Except (Fault ε) Unit} (ha : k.answer p i th l₀ (r, s') = .ret l (res, k')) :
    (badJoins l ≤ 1 ∧ (res = .ok () → badJoins l = 0)) ∧ NoBar l := by
  have h1 := ownEvs_tag (M := M) p i l₀ k.mem (p.L.get s')
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    exact ⟨⟨by simp [h1.badJoins], fun h => by cases h⟩, h1.noBar⟩
  | ok nx =>
    simp only [Cfg.answer] at ha
    split at ha
    · rename_i f hf
      obtain ⟨t, rfl⟩ := Next.fault_join hf
      simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      refine ⟨⟨?_, fun h => by cases h⟩, fun e he => ?_⟩
      · rw [badJoins_append, h1.badJoins]; simp [Fault.evs, PoolEv.isBadJoin]
      · rcases List.mem_append.mp he with he | he
        · exact h1.noBar e he
        · simp only [Fault.evs, List.mem_singleton] at he; subst he; rfl
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      have hX : badJoins (nx.evs i th.next : List (Ev E M)) = 0 ∧
          NoBar (nx.evs i th.next : List (Ev E M)) := by
        cases nx <;> simp [Next.evs, NoBar, PoolEv.isBadJoin, PoolEv.isBarOrRdv]
      refine ⟨⟨?_, fun _ => ?_⟩, fun e he => ?_⟩
      · rw [badJoins_append, h1.badJoins, hX.1]; decide
      · rw [badJoins_append, h1.badJoins, hX.1]
      · rcases List.mem_append.mp he with he | he
        · exact h1.noBar e he
        · exact hX.2 e he

/-- **A wake-up emits at most one failed join, and none when it does not fault.** -/
theorem resume_badJoins {k k' : Cfg σ μ E C R} {l : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} {w : Wait μ C R} {res : Except (Fault ε) Unit}
    (hr : k.resume (ε := ε) (M := M) i th w = some (.ret l (res, k'))) :
    badJoins l ≤ 1 ∧ (res = .ok () → badJoins l = 0) := by
  cases w with
  | join t f =>
    simp only [Cfg.resume] at hr
    cases hu : k.get t with
    | none =>
      simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      exact ⟨by simp [PoolEv.isBadJoin], fun h => by cases h⟩
    | some u =>
      simp only [hu] at hr
      cases hus : u.status with
      | run _ | blocked _ =>
        simp only [hus] at hr
        split at hr
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl, rfl⟩ := hr
          exact ⟨by simp [PoolEv.isBadJoin], fun h => by cases h⟩
        · split at hr
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl, rfl⟩ := hr
            exact ⟨by simp [PoolEv.isBadJoin], fun h => by cases h⟩
          · cases hr
      | done v =>
        simp only [hus] at hr
        cases hj : u.joined
        · cases hd : u.detached
          · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
              Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl, rfl⟩ := hr
            exact ⟨by simp [PoolEv.isBadJoin], fun _ => by simp [PoolEv.isBadJoin]⟩
          · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
              Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl, rfl⟩ := hr
            exact ⟨by simp [PoolEv.isBadJoin], fun h => by cases h⟩
        · simp only [hj, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl, rfl⟩ := hr
          exact ⟨by simp [PoolEv.isBadJoin], fun h => by cases h⟩
  | detach t c =>
    simp only [Cfg.resume] at hr
    cases hu : k.get t with
    | none =>
      simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      exact ⟨by simp [PoolEv.isBadJoin], fun h => by cases h⟩
    | some u =>
      simp only [hu] at hr
      cases hj : u.joined
      · cases hd : u.detached
        · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
            Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl, rfl⟩ := hr
          exact ⟨by simp [PoolEv.isBadJoin], fun _ => by simp [PoolEv.isBadJoin]⟩
        · simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
            Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl, rfl⟩ := hr
          exact ⟨by simp [PoolEv.isBadJoin], fun h => by cases h⟩
      · simp only [hj, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        exact ⟨by simp [PoolEv.isBadJoin], fun h => by cases h⟩
  | cond q c =>
    simp only [Cfg.resume] at hr
    cases hq : q k.mem
    · simp [hq] at hr
    · simp only [hq, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      exact ⟨by simp, fun _ => by simp⟩
  | bar q =>
    have hb : k.barMove (ε := ε) (M := M) i th q = some (.ret l (res, k')) := hr
    cases res with
    | error f =>
      obtain ⟨b, why, rfl, rfl, rfl⟩ := Cfg.barMove_err hb
      exact ⟨by simp [PoolEv.isBadJoin], fun h => by cases h⟩
    | ok u =>
      obtain ⟨pe, st, rfl, hpe, -⟩ := Cfg.barMove_ok hb
      have : pe.isBadJoin = false := by cases pe <;> simp_all [PoolEv.isBarOrRdv, PoolEv.isBadJoin]
      exact ⟨by simp [this], fun _ => by simp [this]⟩

/-- **A move emits at most one failed join, and none when it does not fault.** -/
theorem move_badJoins {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} {res : Except (Fault ε) Unit}
    (hm : move p po k i = some (.ret l (res, k'))) :
    badJoins l ≤ 1 ∧ (res = .ok () → badJoins l = 0) := by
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
        exact (answer_badJoins p hm).1
    | blocked w =>
      simp only [hst] at hm
      exact resume_badJoins hm

/-- **A run without a fault has no failed join.** -/
theorem Reach.badJoins {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {L : List (Ev E M)} (h : Reach p po k₀ L k) : badJoins L = 0 := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [badJoins_append, ih, (move_badJoins hs).2 rfl]

/-- **A run that ends at its first fault has at most one failed join**: every failed join is a
fault, so the run's only one is its last move's. -/
theorem PostUB.FaultRun.stop_badJoins {p : Prog σ μ ε E C R M} {po : POrc} {L : List (Ev E M)}
    {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .stop p po k₀ L i f) : badJoins L ≤ 1 := by
  obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
  rw [badJoins_append, hr.badJoins]
  simpa using (move_badJoins he).1

/-- **A run that ends at its first fault has no two failed joins of one thread for one reason by
two threads** (`FailOnce`): it has at most one failed join (`PostUB.FaultRun.stop_badJoins`). -/
theorem PostUB.FaultRun.stop_failOnce {p : Prog σ μ ε E C R M} {po : POrc} {L : List (Ev E M)}
    {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .stop p po k₀ L i f) : FailOnce L :=
  failOnce_of_badJoins h.stop_badJoins

/-- **A failed join, if the log has one, is its last entry.** -/
def FailLast (L : List (Ev E M)) : Prop :=
  ∀ A e B, L = A ++ e :: B → e.2.isBadJoin = true → B = []

/-- A log of at most one entry has its failed join last. -/
theorem failLast_of_length {X : List (Ev E M)} (h : X.length ≤ 1) : FailLast X := by
  intro A e B hX _
  have := congrArg List.length hX
  simp only [List.length_append, List.length_cons] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- **Events with no failed join before a log with its failed join last** keep it last. -/
theorem FailLast.append_left {P X : List (Ev E M)} (hP : badJoins P = 0) (hX : FailLast X) :
    FailLast (P ++ X) := by
  intro A e B h he
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, hB⟩ | ⟨c', rfl, hc⟩
  · exact hX a' e B hB he
  · cases c' with
    | nil => exact hX [] e B (by simpa using hc.symm) he
    | cons d c'' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      exfalso
      rw [badJoins_append, badJoins_cons, he] at hP
      simp at hP

/-- **The answer to a step has its failed join, if any, last**: its own and memory events come
first. -/
theorem answer_failLast (p : Prog σ μ ε E C R M) {k k' : Cfg σ μ E C R} {l : List (Ev E M)}
    {i : Tid} {th : Thr σ μ E C R} {l₀ : List E} {r : Except ε (Next σ μ C R)} {s' : σ}
    {res : Except (Fault ε) Unit} (ha : k.answer p i th l₀ (r, s') = .ret l (res, k')) :
    FailLast l := by
  have h1 := (ownEvs_tag (M := M) p i l₀ k.mem (p.L.get s')).badJoins
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    simpa using FailLast.append_left h1 (failLast_of_length (X := []) (by simp))
  | ok nx =>
    simp only [Cfg.answer] at ha
    split at ha
    · rename_i f _
      simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      exact FailLast.append_left h1 (failLast_of_length (by cases f <;> simp [Fault.evs]))
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      exact FailLast.append_left h1 (failLast_of_length (by cases nx <;> simp [Next.evs]))

/-- **A wake-up emits at most one event.** -/
theorem Cfg.resume_length {k k' : Cfg σ μ E C R} {l : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} {w : Wait μ C R} {res : Except (Fault ε) Unit}
    (hr : k.resume (ε := ε) (M := M) i th w = some (.ret l (res, k'))) : l.length ≤ 1 := by
  cases w with
  | bar q =>
    have hb : k.barMove (ε := ε) (M := M) i th q = some (.ret l (res, k')) := hr
    cases res with
    | error f => obtain ⟨b, why, -, rfl, -⟩ := Cfg.barMove_err hb; simp
    | ok u => obtain ⟨pe, st, rfl, -⟩ := Cfg.barMove_ok hb; simp
  | _ =>
    simp only [Cfg.resume] at hr
    repeat' split at hr
    all_goals first
      | (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
         obtain ⟨rfl, -, -⟩ := hr; simp)
      | cases hr

/-- **A move has its failed join, if any, last.** -/
theorem move_failLast {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} {res : Except (Fault ε) Unit}
    (hm : move p po k i = some (.ret l (res, k'))) : FailLast l := by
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
        exact answer_failLast p hm
    | blocked w =>
      simp only [hst] at hm
      exact failLast_of_length (Cfg.resume_length hm)

/-- **A run that ends at its first fault has its failed join, if any, as its last entry**: a run
without a fault has none (`Reach.badJoins`), and the faulting move's comes after its own and memory
events. -/
theorem PostUB.FaultRun.stop_failLast {p : Prog σ μ ε E C R M} {po : POrc} {L : List (Ev E M)}
    {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .stop p po k₀ L i f) : FailLast L := by
  obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
  exact FailLast.append_left hr.badJoins (move_failLast he)

end Stop

/-! ## Programs that never detach -/

section NoDetach

/-- **A program that never requests a detach**: no step ends blocked on one. -/
def Prog.NoDetachReq (p : Prog σ μ ε E C R M) : Prop :=
  ∀ i c o s l nx s', (p.step i c).run o s = .ret l (.ok nx, s') →
    ∀ t c', nx ≠ .block (.detach t c')

/-- **A step's end that is no detach request.** -/
def Next.NoDetachReq (nx : Next σ μ C R) : Prop := ∀ t c, nx ≠ .block (.detach t c)

/-- **A program whose steps return no detach request never requests a detach**: what each step
returns on a halting run (`Rets`), at every thread and control, is no detach request. It reads the
step function only, whatever the program's lens, memory-event hook and classifier. -/
theorem Prog.NoDetachReq.of_rets {p : Prog σ μ ε E C R M}
    (h : ∀ i c, Rets Next.NoDetachReq (p.step i c)) : p.NoDetachReq :=
  fun i c o s l nx s' hr => h i c o s l nx s' hr

/-- **No thread is detached or blocked on a detach.** -/
def Cfg.NoDetach (k : Cfg σ μ E C R) : Prop :=
  ∀ t th, k.get t = some th → th.detached = false ∧ ∀ u c, th.status ≠ .blocked (.detach u c)

/-- **No detach event, and no failed join of a detached thread.** -/
def NoDetach (L : List (Ev E M)) : Prop :=
  ∀ e ∈ L, ∀ t, e.2 ≠ .detach t ∧ e.2 ≠ .badJoin t .detached

/-- The start's configuration has no detached thread and none blocked on a detach. -/
theorem Cfg.init_noDetach (m : μ) (s₀ : σ) (c₀ : C) :
    (Cfg.init (R := R) (E := E) m s₀ c₀).NoDetach := fun t th h => by
  simp only [Cfg.init, Cfg.get, List.find?_cons, List.find?_nil] at h
  split at h <;> cases h
  exact ⟨rfl, fun _ _ h => by cases h⟩

/-- **A move of a program that never requests a detach** keeps no thread detached or blocked on
a detach, and emits no detach event. -/
theorem StepCase.noDetach {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (hp : p.NoDetachReq) (h : StepCase p po k i l k') (hk : k.NoDetach) :
    k'.NoDetach ∧ NoDetach l := by
  cases h with
  | @step th c l₁ nx s' hth hst hrun _ =>
    have hnx := hp i c _ _ _ _ _ hrun
    refine ⟨fun t u h => ?_, fun e he t => ?_⟩
    · rw [Cfg.get_after p k hth] at h
      split at h
      · cases h
        refine ⟨(hk i th hth).1, fun u' c' hq => ?_⟩
        cases nx with
        | block w =>
          simp only [Next.status, Status.blocked.injEq] at hq; subst hq; exact hnx u' c' rfl
        | _ => simp [Next.status] at hq
      · cases hg : k.get t with
        | some v => rw [hg] at h; cases h; exact hk t _ hg
        | none =>
          rw [hg, Option.none_or] at h
          obtain ⟨-, hm⟩ := Next.find?_child h
          cases nx <;> simp [Next.child] at hm
          subst hm; exact ⟨rfl, fun _ _ h => by cases h⟩
    · simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map] at he
      rcases he with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | he
      · simp
      · simp
      · cases nx <;> simp [Next.evs] at he; subst he; simp
  | @join th u t f r hth hst hu hus _ =>
    refine ⟨fun t' v h => ?_, fun e he t'' => ?_⟩
    · rw [Cfg.get_wake k _ hth hu (join_ne hth hst hu hus)] at h
      split at h
      · cases h; exact ⟨(hk i th hth).1, fun _ _ h => by cases h⟩
      · split at h
        · cases h; exact hk t u hu
        · exact hk t' v h
    · simp only [List.mem_singleton] at he; subst he; simp
  | @wake th q c hth _ _ =>
    refine ⟨fun t' v h => ?_, fun e he => by cases he⟩
    rw [Cfg.get_unblock k _ hth] at h
    split at h
    · cases h; exact ⟨(hk i th hth).1, fun _ _ h => by cases h⟩
    · exact hk t' v h
  | detach hth hst => exact absurd hst ((hk _ _ hth).2 _ _)
  | @bar th r l' k'' hth hst hb =>
    obtain ⟨pe, st, rfl, hpe, -, hthr⟩ := Cfg.barMove_ok hb
    have hid := Cfg.get_id hth
    refine ⟨fun t v h => ⟨?_, fun u c hv => ?_⟩, fun e he t => ?_⟩
    · rcases hthr with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
        rw [Cfg.get_of_thr h2, Cfg.get_upd _ (by simpa using hid)] at h <;> split at h
      all_goals first
        | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact (hk i th hth).1)
        | exact (hk t v h).1
    · rcases Cfg.barMove_ok_status hth hb h with h' | ⟨c', hc⟩ | ⟨-, r', hr⟩
      · exact (hk t v h').2 u c hv
      · rw [hc] at hv; cases hv
      · rw [hr] at hv; cases hv
    · simp only [List.mem_singleton] at he; subst he
      constructor <;> (intro h; simp only at h; subst h; simp [PoolEv.isBarOrRdv] at hpe)

/-- **A run of a program that never requests a detach**, from a start with no thread detached or
blocked on a detach, keeps them so and has no detach event. -/
theorem Reach.noDetach {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R}
    {L : List (Ev E M)} (hp : p.NoDetachReq) (h : Reach p po k₀ L k) (h0 : k₀.NoDetach) :
    k.NoDetach ∧ NoDetach L := by
  induction h with
  | refl => exact ⟨h0, fun _ h => by cases h⟩
  | tail _ hs ih =>
    obtain ⟨hk, hL⟩ := ih
    obtain ⟨hk', hl⟩ := hs.cases.noDetach hp hk
    exact ⟨hk', fun e he => (List.mem_append.mp he).elim (hL e) (hl e)⟩

/-- **A move from a configuration with no thread detached or blocked on a detach** emits no detach
event and no failed join of a detached thread, faulting or not. -/
theorem move_noDetach {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} {res : Except (Fault ε) Unit} (hk : k.NoDetach)
    (hm : move p po k i = some (.ret l (res, k'))) : NoDetach l := by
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
        have own : NoDetach (tagEv i l₁ ++ tagMem p i k.mem (p.L.get s') : List (Ev E M)) :=
          fun e he t => by
            rcases ((ownEvs_tag (M := M) p i l₁ k.mem (p.L.get s')) e he).2 with
              ⟨x, hx⟩ | ⟨a, ha⟩ <;> simp [*]
        cases r with
        | error e =>
          simp only [Cfg.answerT, Cfg.answer, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -, -⟩ := hm
          exact own
        | ok nx =>
          simp only [Cfg.answerT, Cfg.answer] at hm
          split at hm
          · rename_i f hf
            obtain ⟨t, rfl⟩ := Next.fault_join hf
            obtain ⟨g, rfl, rfl⟩ := Next.fault_eq_some hf
            simp only [T.ret.injEq, Prod.mk.injEq] at hm
            obtain ⟨rfl, -, -⟩ := hm
            intro e he u
            rcases List.mem_append.mp he with he | he
            · exact own e he u
            · simp only [Fault.evs, List.mem_singleton] at he; subst he; simp
          · simp only [T.ret.injEq, Prod.mk.injEq] at hm
            obtain ⟨rfl, -, -⟩ := hm
            intro e he u
            rcases List.mem_append.mp he with he | he
            · exact own e he u
            · cases nx <;> simp [Next.evs] at he; subst he; simp
    | blocked w =>
      simp only [hst] at hm
      cases w with
      | detach t c => exact absurd hst ((hk _ _ hth).2 _ _)
      | bar q =>
        have hb : k.barMove (ε := ε) (M := M) i th q = some (.ret l (res, k')) := hm
        cases res with
        | error f =>
          obtain ⟨b, why, rfl, rfl, -⟩ := Cfg.barMove_err hb
          intro e he u; simp only [List.mem_singleton] at he; subst he; simp
        | ok u =>
          obtain ⟨pe, st, rfl, hpe, -⟩ := Cfg.barMove_ok hb
          intro e he t; simp only [List.mem_singleton] at he; subst he
          constructor <;> (intro h; simp only at h; subst h; simp [PoolEv.isBarOrRdv] at hpe)
      | cond q c =>
        simp only [Cfg.resume] at hm
        split at hm
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -, -⟩ := hm
          intro e he; cases he
        · cases hm
      | join t f =>
        simp only [Cfg.resume] at hm
        intro e he t'
        cases hu : k.get t with
        | none =>
          simp only [hu, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, -, -⟩ := hm
          simp only [List.mem_singleton] at he; subst he; simp
        | some u =>
          have hud := (hk t u hu).1
          simp only [hu] at hm
          cases hus : u.status with
          | run _ | blocked _ =>
            simp only [hus, hud, Bool.false_eq_true, ↓reduceIte] at hm
            split at hm
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, -, -⟩ := hm
              simp only [List.mem_singleton] at he; subst he; simp
            · cases hm
          | done v =>
            simp only [hus, hud, Bool.false_eq_true, ↓reduceIte] at hm
            split at hm <;>
              (simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
               obtain ⟨rfl, -, -⟩ := hm
               simp only [List.mem_singleton] at he; subst he; simp)

/-- **A run of a program that never requests a detach, ended at its first fault, has no detach
event and no failed join of a detached thread**, from a start with no thread detached or blocked
on a detach. -/
theorem PostUB.FaultRun.stop_noDetach {p : Prog σ μ ε E C R M} {po : POrc} {L : List (Ev E M)}
    {i : Tid} {f : Fault ε} (hp : p.NoDetachReq) (h : PostUB.FaultRun .stop p po k₀ L i f)
    (h0 : k₀.NoDetach) : NoDetach L := by
  obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
  obtain ⟨hk, hL⟩ := hr.noDetach hp h0
  exact fun e he' => (List.mem_append.mp he').elim (hL e) (move_noDetach hk he e)

end NoDetach

/-! ## Programs whose spawns all order -/

section SyncSpawns

/-- **A program whose spawns all order**: no step ends in a spawn of kind `unsync`. -/
def Prog.SyncSpawns (p : Prog σ μ ε E C R M) : Prop :=
  ∀ i c o s l c₀ s₀ k s', (p.step i c).run o s ≠ .ret l (.ok (.spawn c₀ s₀ k .unsync), s')

/-- **A step's end that is no spawn of kind `unsync`**: a spawn that orders, or no spawn. -/
def Next.NoUnsyncSpawn (nx : Next σ μ C R) : Prop := ∀ c₀ s₀ k, nx ≠ .spawn c₀ s₀ k .unsync

/-- **A program whose steps return no spawn of kind `unsync` has spawns that all order**: what
each step returns on a halting run (`Rets`), at every thread and control, is no such spawn. It
reads the step function only, whatever the program's lens, memory-event hook and classifier. -/
theorem Prog.SyncSpawns.of_rets {p : Prog σ μ ε E C R M}
    (h : ∀ i c, Rets Next.NoUnsyncSpawn (p.step i c)) : p.SyncSpawns :=
  fun i c o s l c₀ s₀ k s' hr => h i c o s l _ s' hr c₀ s₀ k rfl

/-- **The answer to a step of a program whose spawns all order** emits no spawn of kind
`unsync`. -/
theorem answer_syncSpawns {p : Prog σ μ ε E C R M} (hp : p.SyncSpawns) {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} {i : Tid} {th : Thr σ μ E C R} {c : C} {o : Orc} {s : σ} {l₀ : List E}
    {r : Except ε (Next σ μ C R)} {s' : σ} {res : Except (Fault ε) Unit}
    (hr : (p.step i c).run o s = .ret l₀ (r, s'))
    (ha : k.answer p i th l₀ (r, s') = .ret l (res, k')) : SyncSpawns l := by
  have h1 := ownEvs_tag (M := M) p i l₀ k.mem (p.L.get s')
  have own : SyncSpawns (tagEv i l₀ ++ tagMem p i k.mem (p.L.get s') : List (Ev E M)) :=
    fun e he t h => h1.no_spawn e.1 t _ (by rw [← h]; exact he)
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    exact own
  | ok nx =>
    simp only [Cfg.answer] at ha
    split at ha
    · rename_i f hf
      obtain ⟨t, rfl⟩ := Next.fault_join hf
      simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      intro e he u hu
      rcases List.mem_append.mp he with he | he
      · exact own e he u hu
      · simp only [Fault.evs, List.mem_singleton] at he; subst he; cases hu
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      intro e he u hu
      rcases List.mem_append.mp he with he | he
      · exact own e he u hu
      · cases nx with
        | spawn c₀ s₀ f kd =>
          simp only [Next.evs, List.mem_singleton] at he; subst he
          cases hu; exact hp i c o s l₀ c₀ s₀ f s' hr
        | _ => simp [Next.evs] at he

/-- **A wake-up emits no spawn.** -/
theorem resume_syncSpawns {k k' : Cfg σ μ E C R} {l : List (Ev E M)} {i : Tid}
    {th : Thr σ μ E C R} {w : Wait μ C R} {res : Except (Fault ε) Unit}
    (hr : k.resume (ε := ε) (M := M) i th w = some (.ret l (res, k'))) : SyncSpawns l := by
  cases w with
  | join t f =>
    simp only [Cfg.resume] at hr
    intro e he u hu
    cases hg : k.get t with
    | none =>
      simp only [hg, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -, -⟩ := hr
      simp only [List.mem_singleton] at he; subst he; cases hu
    | some v =>
      simp only [hg] at hr
      cases hus : v.status with
      | run _ | blocked _ =>
        simp only [hus] at hr
        split at hr
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, -, -⟩ := hr
          simp only [List.mem_singleton] at he; subst he; cases hu
        · split at hr
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, -, -⟩ := hr
            simp only [List.mem_singleton] at he; subst he; cases hu
          · cases hr
      | done x =>
        simp only [hus] at hr
        repeat' split at hr
        all_goals
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, -, -⟩ := hr
          simp only [List.mem_singleton] at he; subst he; cases hu
  | detach t c =>
    simp only [Cfg.resume] at hr
    intro e he u hu
    cases hg : k.get t with
    | none =>
      simp only [hg, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -, -⟩ := hr
      simp only [List.mem_singleton] at he; subst he; cases hu
    | some v =>
      simp only [hg] at hr
      repeat' split at hr
      all_goals
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, -, -⟩ := hr
        simp only [List.mem_singleton] at he; subst he; cases hu
  | cond q c =>
    simp only [Cfg.resume] at hr
    split at hr
    · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -, -⟩ := hr
      intro e he; cases he
    · cases hr
  | bar q =>
    have hb : k.barMove (ε := ε) (M := M) i th q = some (.ret l (res, k')) := hr
    intro e he u hu
    cases res with
    | error f =>
      obtain ⟨b, why, -, rfl, -⟩ := Cfg.barMove_err hb
      simp only [List.mem_singleton] at he; subst he; cases hu
    | ok u' =>
      obtain ⟨pe, st, rfl, hpe, -⟩ := Cfg.barMove_ok hb
      simp only [List.mem_singleton] at he; subst he
      simp only at hu; subst hu; cases hpe

/-- **A move of a program whose spawns all order** emits no spawn of kind `unsync`, faulting or
not. -/
theorem move_syncSpawns {p : Prog σ μ ε E C R M} (hp : p.SyncSpawns) {po : POrc}
    {k k' : Cfg σ μ E C R} {l : List (Ev E M)} {i : Tid} {res : Except (Fault ε) Unit}
    (hm : move p po k i = some (.ret l (res, k'))) : SyncSpawns l := by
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
        exact answer_syncSpawns hp hr hm
    | blocked w =>
      simp only [hst] at hm
      exact resume_syncSpawns hm

/-- **A run of a program whose spawns all order** has no spawn of kind `unsync`. -/
theorem Reach.syncSpawns {p : Prog σ μ ε E C R M} (hp : p.SyncSpawns) {po : POrc}
    {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)} (h : Reach p po k₀ L k) : SyncSpawns L := by
  induction h with
  | refl => intro e he; cases he
  | tail _ hs ih =>
    exact fun e he => (List.mem_append.mp he).elim (ih e) (move_syncSpawns hp hs e)

/-- **A run of a program whose spawns all order, ended at its first fault**, has no spawn of kind
`unsync`. -/
theorem PostUB.FaultRun.stop_syncSpawns {p : Prog σ μ ε E C R M} (hp : p.SyncSpawns) {po : POrc}
    {L : List (Ev E M)} {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .stop p po k₀ L i f) :
    SyncSpawns L := by
  obtain ⟨l, k, l', k', hr, he, rfl⟩ := h
  exact fun e he' => (List.mem_append.mp he').elim (hr.syncSpawns hp e) (move_syncSpawns hp he e)

end SyncSpawns

end FVM.Concurrency
