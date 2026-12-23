import FVM.Libraries.SyncObjects.Atomics
import FVM.Libraries.Concurrency.Pool.Basic
import FVM.Core.Choice.Decoders
import FVM.Core.Effects.Rets
import FVM.Core.Effects.TickRead
import FVM.Core.Effects.Fixes

/-!
# The wait queue: waiting until a word changes, and waking the waiters

A thread that waits until a word in shared memory changes, without spinning, reads the word,
compares it with the value it expects and, when they are equal, sleeps in the word's queue until
another thread wakes it. The object serves three families of instances by its parameters
(`QueueParams`): WebAssembly's `memory.atomic.wait32`, `wait64` and `notify`
(`QueueParams.ordered`), the futex's `FUTEX_WAIT` and `FUTEX_WAKE`, and C++20's atomic waits and
notifications (`QueueParams.loose`).

* **The parameters** (`QueueParams`): whether a notify wakes the oldest waiters first or any of
  them (`fifo`); whether a waiter may leave its queue without a notify, a spurious wake-up
  (`spurious`); whether the queue events of one word are chained by happens-before (`sync`); and
  whether a wait whose read finds another value is one of them (`syncOnMismatch`). Whether one
  wait may end by a timeout is the wait's own (`timed`).
* **The state** (`QueueState`): per key, the waiters, oldest first; the threads a notify has
  dequeued and that have not resumed; the threads whose current wait is timed. It is no word of
  memory: a queue with removals from its middle is no word that one access changes. It lives in the
  instance's shared memory, which the instance reads and writes for the protocol (`QueueOps`).
* **The specification** (`QueueStep`): the queues' transitions, and what they guarantee: a notify
  that wakes oldest first, asked for `n`, wakes the `min n len` oldest (`QueueStep.notify_fifo`),
  and one that wakes fewer than asked leaves the queue empty (`QueueStep.notify_fifo_lt`); in any
  order the count is the same (`QueueStep.notify_any_count`); without spurious wake-ups a waiter
  leaves its queue only by a notify or by its own timed leave (`QueueStep.leave_only`); no
  transition puts a thread in two places (`QueueStep.wf`).
* **The protocol** (`WaitQueue.wait`, `WaitQueue.resume`, `WaitQueue.notify`). A wait is two steps.
  The first reads the word and, when it holds the expected value, enqueues the thread and blocks it
  until a notify dequeues it (`WaitQueue.wakeCond`), or at once when the wait may end without one
  (a timed wait, or spurious wake-ups allowed): the read and the enqueue are one step, so no notify
  falls between them. The second, once the pool resumes the thread, returns woken, or leaves the
  queue and returns as timed out or spuriously woken (`WaitEnd`). A notify dequeues up to `n`
  waiters, every one with no count, and returns how many it woke; in any order, the notifier's
  oracle chooses which (`WaitQueue.pick`).
* **Where the ghost updates fall** (`QueueOps.SyncSpec`, `QueueOps.PlainSpec`,
  `WaitQueue.wait_run_sync`): what an instance may prove of its read and ghost updates, and what
  a wait's first step then runs as.
* **What a step ends in, and reads of the oracles** (`*_rets`, `*_tickRead`), as for the library's
  other protocols, and **which keys it changes** (`*_keeps`): a notify and a wait's second step
  keep the waiters of every key but their word's, when the instance's operations do what
  `QueueOps.KeepSpec` says and, for the second step, so does its return.

**Synchronisation.** With `sync`, each queue event (an enqueueing wait, a notify, a woken thread's
resumption, a leave) is a sequentially consistent update of a ghost word of its key, which the
instance makes (`QueueOps.ghost`), so the queue events of one key are chained by happens-before in
run order, as WebAssembly's are. The enqueueing wait's read sits between two ghost updates, one
before it and one after. A wait whose read finds another value enters no queue: with
`syncOnMismatch` its read sits between two ghost updates all the same, a queue event for the order
that changes no queue; without, it makes none. Only the instance can place an update before a read
whose value decides whether there is one, so the wait's read is the instance's (`QueueOps.load`),
and an instance may prove that it places them so (`QueueOps.SyncSpec`, which also makes each ghost
update a sequentially consistent addition of `0` to its key's own word); under it, a wait's first
step runs as the bracketed read and the entry into the queue, as the bracketed read and the return
(with `syncOnMismatch`), or as the plain load and the return (`WaitQueue.wait_run_sync`, the one
theorem that takes it). Without `sync`, the queue's steps make no access beyond the wait's
read, its plain load (`QueueOps.PlainSpec`): a relaxed update would still synchronise, through
fences, in the clock pass (`Memory.Races`), and the futex and C++20 give their queues no
happens-before.

**Credits.** The queue's rules are those of WebAssembly's threads proposal (one queue per address,
woken oldest first; a wait's read and its suspension one event; queue events ordered by
happens-before), whose waits in the web embedding are ECMAScript's `Atomics.wait` (ECMA-262,
§25.4.3.14 DoWait: a wait's read inside the waiter list's critical section, which a wait that
finds another value also enters and leaves; §25.4.3.6 EnterCriticalSection: each entry
synchronises with the last leave), of the futex (`FUTEX_WAIT` and `FUTEX_WAKE`: any order,
spurious wake-ups) and of C++20's atomic waiting and notifying operations ([atomics.wait])
(docs: credits, "Synchronisation objects").
-/

namespace FVM.SyncObjects

open FVM FVM.Concurrency
open FVM.Memory.WeakModels (C11Ord)

/-! ## The parameters and the state -/

/-- **What an instance chooses**: the queue's rules. -/
structure QueueParams where
  /-- a notify wakes the oldest waiters first (`true`), or any of them (`false`) -/
  fifo : Bool
  /-- a waiter may leave its queue without a notify, its wait returning as left -/
  spurious : Bool
  /-- each queue event is a ghost update of its key (`QueueOps.ghost`), so the queue events of one
  key are chained by happens-before in run order -/
  sync : Bool
  /-- with `sync`, whether a wait whose read finds another value is a queue event too, which changes
  no queue: its read sits between two ghost updates of its key, as an enqueueing wait's does
  (`false`: it makes none). The instance's choice, which its read (`QueueOps.load`) makes: no step
  of the protocol reads the field. -/
  syncOnMismatch : Bool
  deriving DecidableEq, Repr

namespace QueueParams

/-- Oldest first, no spurious wake-up, chained, every wait a queue event: WebAssembly's queue. In
the web embedding a wait is ECMAScript's `Atomics.wait`, whose DoWait (ECMA-262, §25.4.3.14)
reads the word inside the critical section of the address's waiter list and, when the word holds
another value, leaves it and returns "not-equal"; entering that critical section synchronises with
the last leave of it (§25.4.3.6, §25.4.3.7), so a wait that finds another value is ordered after
the earlier queue events of its address (`syncOnMismatch`). -/
def ordered : QueueParams :=
  { fifo := true, spurious := false, sync := true, syncOnMismatch := true }

/-- Any order, spurious wake-ups, no happens-before: the futex's and C++20's queues. -/
def loose : QueueParams :=
  { fifo := false, spurious := true, sync := false, syncOnMismatch := false }

end QueueParams

/-- **The queues' state**, over keys `K` (an instance's word addresses): per key the waiters,
oldest first; the threads a notify has dequeued that have not resumed; the threads whose current
wait is timed. -/
structure QueueState (K : Type) where
  /-- the waiters at each key, oldest first -/
  waiters : K → List Tid
  /-- dequeued by a notify, not yet resumed -/
  woken : List Tid := []
  /-- the threads whose current wait may end by a timeout -/
  timed : List Tid := []

namespace QueueState

variable {K : Type} [DecidableEq K]

/-- No waiter at any key. -/
def empty : QueueState K := { waiters := fun _ => [] }

/-- Thread `t` waits at no key and has not been dequeued. -/
def Idle (s : QueueState K) (t : Tid) : Prop := (∀ k, t ∉ s.waiters k) ∧ t ∉ s.woken

/-- Thread `t` enters the queue at `k`, last; its wait is timed when `tm`. -/
def enq (s : QueueState K) (k : K) (t : Tid) (tm : Bool) : QueueState K where
  waiters k' := if k' = k then s.waiters k ++ [t] else s.waiters k'
  woken := s.woken
  timed := if tm then t :: s.timed else s.timed

/-- A notify at `k` asked for `n` waiters that takes the waiters there in the order `q` (the queue
itself, or a permutation of it) dequeues the first `n` of `q`. -/
def deq (s : QueueState K) (k : K) (q : List Tid) (n : Nat) : QueueState K where
  waiters k' := if k' = k then q.drop n else s.waiters k'
  woken := s.woken ++ q.take n
  timed := s.timed

/-- Thread `t` leaves the queue at `k` without a notify, and its wait is over. -/
def leave (s : QueueState K) (k : K) (t : Tid) : QueueState K where
  waiters k' := if k' = k then (s.waiters k).erase t else s.waiters k'
  woken := s.woken
  timed := s.timed.erase t

/-- Thread `t`, dequeued, resumes, and its wait is over. -/
def unwake (s : QueueState K) (t : Tid) : QueueState K where
  waiters := s.waiters
  woken := s.woken.erase t
  timed := s.timed.erase t

/-- **A thread is in at most one place**: no key's queue holds a thread twice, nor do the dequeued
threads; no thread is both queued and dequeued; no thread is queued at two keys. -/
def Wf (s : QueueState K) : Prop :=
  (∀ k, (s.waiters k).Nodup) ∧ s.woken.Nodup ∧ (∀ k t, t ∈ s.waiters k → t ∉ s.woken) ∧
    ∀ k k' t, t ∈ s.waiters k → t ∈ s.waiters k' → k = k'

/-! The changes of the state keep the waiters of every key but their own: the frame of the steps
that make them (`WaitQueue.notify_keeps`). -/

theorem enq_waiters_of_ne (s : QueueState K) {k₀ k : K} (t : Tid) (tm : Bool) (h : k ≠ k₀) :
    (s.enq k₀ t tm).waiters k = s.waiters k := by
  simp only [enq, h, ite_false]

theorem deq_waiters_of_ne (s : QueueState K) {k₀ k : K} (q : List Tid) (c : Nat) (h : k ≠ k₀) :
    (s.deq k₀ q c).waiters k = s.waiters k := by
  simp only [deq, h, ite_false]

theorem leave_waiters_of_ne (s : QueueState K) {k₀ k : K} (t : Tid) (h : k ≠ k₀) :
    (s.leave k₀ t).waiters k = s.waiters k := by
  simp only [leave, h, ite_false]

omit [DecidableEq K] in
theorem unwake_waiters (s : QueueState K) (t : Tid) : (s.unwake t).waiters = s.waiters := rfl

end QueueState

/-! ## The specification: the queues' transitions -/

/-- **A queue event**, one per transition. -/
inductive QueueEv (K : Type) where
  /-- thread `t` enters the queue at `k`; its wait is timed when `tm` -/
  | wait (k : K) (t : Tid) (tm : Bool)
  /-- a notify at `k`, asked for `n` waiters, woke `m` -/
  | notify (k : K) (n m : Nat)
  /-- thread `t`, dequeued by a notify, resumes -/
  | resume (t : Tid)
  /-- thread `t` leaves the queue at `k` without a notify: a timeout, or a spurious wake-up -/
  | leave (k : K) (t : Tid)

variable {K : Type} [DecidableEq K]

/-- **The transitions of the queues** under parameters `pr`. -/
inductive QueueStep (pr : QueueParams) : QueueState K → QueueEv K → QueueState K → Prop where
  /-- a wait whose read found the expected value enqueues its thread, which waits nowhere -/
  | wait (s : QueueState K) (k : K) (t : Tid) (tm : Bool) :
      s.Idle t → QueueStep pr s (.wait k t tm) (s.enq k t tm)
  /-- oldest first: a notify asked for `n` dequeues the `n` oldest, or all -/
  | notifyFifo (s : QueueState K) (k : K) (n : Nat) :
      pr.fifo = true →
      QueueStep pr s (.notify k n (min n (s.waiters k).length)) (s.deq k (s.waiters k) n)
  /-- any order: a notify dequeues `n` waiters, or all, in an order of its choice -/
  | notifyAny (s : QueueState K) (k : K) (n : Nat) (q : List Tid) :
      pr.fifo = false → q.Perm (s.waiters k) →
      QueueStep pr s (.notify k n (min n q.length)) (s.deq k q n)
  /-- a dequeued thread resumes -/
  | resume (s : QueueState K) (t : Tid) :
      t ∈ s.woken → QueueStep pr s (.resume t) (s.unwake t)
  /-- a waiter leaves without a notify, when its wait is timed or spurious wake-ups are allowed -/
  | leave (s : QueueState K) (k : K) (t : Tid) :
      t ∈ s.waiters k → (pr.spurious = true ∨ t ∈ s.timed) →
      QueueStep pr s (.leave k t) (s.leave k t)

/-- **A notify that wakes oldest first**, asked for `n`, wakes `m = min n len`: it dequeues exactly
the first `n` waiters (oldest first), as many as it wakes, and leaves the others queued in order. -/
theorem QueueStep.notify_fifo {pr : QueueParams} {s s' : QueueState K} {k : K} {n m : Nat}
    (hP : pr.fifo = true) (h : QueueStep pr s (.notify k n m) s') :
    m = min n (s.waiters k).length ∧ s'.waiters k = (s.waiters k).drop n ∧
      s'.woken = s.woken ++ (s.waiters k).take n ∧ ((s.waiters k).take n).length = m := by
  cases h
  · simp [QueueState.deq, List.length_take]
  · rename_i hf _
    simp [hP] at hf

/-- **A notify that wakes oldest first and wakes fewer than asked leaves the queue empty**: a
notify wakes as many as it can. -/
theorem QueueStep.notify_fifo_lt {pr : QueueParams} {s s' : QueueState K} {k : K} {n m : Nat}
    (hP : pr.fifo = true) (h : QueueStep pr s (.notify k n m) s') (hm : m < n) :
    s'.waiters k = [] := by
  obtain ⟨hn', hq, -, -⟩ := QueueStep.notify_fifo hP h
  rw [hq]
  apply List.drop_eq_nil_of_le
  omega

/-- **A notify that wakes in any order**, asked for `n`, wakes `m = min n len` too, and dequeues
the first `n` of a permutation of the queue. -/
theorem QueueStep.notify_any_count {pr : QueueParams} {s s' : QueueState K} {k : K} {n m : Nat}
    (hP : pr.fifo = false) (h : QueueStep pr s (.notify k n m) s') :
    m = min n (s.waiters k).length ∧
      ∃ q : List Tid, q.Perm (s.waiters k) ∧ s'.woken = s.woken ++ q.take n := by
  cases h
  · rename_i hf
    simp [hP] at hf
  · rename_i q _ hq
    exact ⟨by rw [hq.length_eq], q, hq, rfl⟩

/-- **Without spurious wake-ups, a waiter leaves its queue only by a notify there, or by its own
leave, which its timed wait allows.** -/
theorem QueueStep.leave_only {pr : QueueParams} {s s' : QueueState K} {e : QueueEv K} {k : K}
    {t : Tid} (hP : pr.spurious = false) (h : QueueStep pr s e s') (hin : t ∈ s.waiters k)
    (hout : t ∉ s'.waiters k) :
    (∃ n m, e = .notify k n m) ∨ (e = .leave k t ∧ t ∈ s.timed) := by
  cases h with
  | wait k' u tm _ =>
    exfalso
    simp only [QueueState.enq] at hout
    split at hout
    · subst_vars
      exact hout (List.mem_append_left _ hin)
    · exact hout hin
  | notifyFifo k' n _ =>
    by_cases hk : k = k'
    · subst hk
      exact .inl ⟨n, _, rfl⟩
    · exfalso
      simp only [QueueState.deq, hk, ite_false] at hout
      exact hout hin
  | notifyAny k' n q _ _ =>
    by_cases hk : k = k'
    · subst hk
      exact .inl ⟨n, _, rfl⟩
    · exfalso
      simp only [QueueState.deq, hk, ite_false] at hout
      exact hout hin
  | resume u _ => exact absurd hin hout
  | leave k' u _ hs =>
    by_cases hk : k = k'
    · subst hk
      by_cases ht : t = u
      · subst ht
        refine .inr ⟨rfl, ?_⟩
        rcases hs with hs | hs
        · simp [hP] at hs
        · exact hs
      · exfalso
        simp only [QueueState.leave, ite_true] at hout
        exact hout ((List.mem_erase_of_ne ht).mpr hin)
    · exfalso
      simp only [QueueState.leave, hk, ite_false] at hout
      exact hout hin

/-- **No transition puts a thread in two places** (`QueueState.Wf`). -/
theorem QueueStep.wf {pr : QueueParams} {s s' : QueueState K} {e : QueueEv K}
    (h : QueueStep pr s e s') (hs : s.Wf) : s'.Wf := by
  obtain ⟨hnd, hwn, hdis, hone⟩ := hs
  cases h with
  | wait k t tm hi =>
    refine ⟨fun k' => ?_, hwn, fun k' u hu => ?_, fun k₁ k₂ u h₁ h₂ => ?_⟩
    · simp only [QueueState.enq]
      split
      · subst_vars
        exact List.nodup_append.mpr ⟨hnd k', by simp,
          fun a ha b hb => by simp at hb; subst hb; exact fun e => hi.1 k' (e ▸ ha)⟩
      · exact hnd k'
    · simp only [QueueState.enq] at hu ⊢
      split at hu
      · rcases List.mem_append.mp hu with hu | hu
        · exact hdis _ _ hu
        · simp at hu; subst hu; exact hi.2
      · exact hdis _ _ hu
    · simp only [QueueState.enq] at h₁ h₂
      have m₁ : u ∈ s.waiters k₁ ∨ (k₁ = k ∧ u = t) := by
        split at h₁
        · subst_vars
          rcases List.mem_append.mp h₁ with h | h
          · exact .inl h
          · simp at h; exact .inr ⟨rfl, h⟩
        · exact .inl h₁
      have m₂ : u ∈ s.waiters k₂ ∨ (k₂ = k ∧ u = t) := by
        split at h₂
        · subst_vars
          rcases List.mem_append.mp h₂ with h | h
          · exact .inl h
          · simp at h; exact .inr ⟨rfl, h⟩
        · exact .inl h₂
      rcases m₁ with m₁ | ⟨e₁, f₁⟩ <;> rcases m₂ with m₂ | ⟨e₂, f₂⟩
      · exact hone _ _ _ m₁ m₂
      · exact absurd (f₂ ▸ m₁) (hi.1 _)
      · exact absurd (f₁ ▸ m₂) (hi.1 _)
      · exact e₁.trans e₂.symm
  | notifyFifo k c _ =>
    exact deq_wf (List.Perm.refl _) hnd hwn hdis hone
  | notifyAny k c q _ hq =>
    exact deq_wf hq hnd hwn hdis hone
  | resume t _ =>
    exact ⟨hnd, hwn.erase t, fun k u hu hw => hdis k u hu (List.mem_of_mem_erase hw), hone⟩
  | leave k t _ _ =>
    refine ⟨fun k' => ?_, hwn, fun k' u hu => ?_, fun k₁ k₂ u h₁ h₂ => ?_⟩
    · simp only [QueueState.leave]
      split
      · subst_vars; exact (hnd _).erase t
      · exact hnd k'
    · simp only [QueueState.leave] at hu ⊢
      split at hu
      · exact hdis _ _ (List.mem_of_mem_erase hu)
      · exact hdis _ _ hu
    · simp only [QueueState.leave] at h₁ h₂
      have m₁ : u ∈ s.waiters k₁ := by
        split at h₁
        · subst_vars; exact List.mem_of_mem_erase h₁
        · exact h₁
      have m₂ : u ∈ s.waiters k₂ := by
        split at h₂
        · subst_vars; exact List.mem_of_mem_erase h₂
        · exact h₂
      exact hone _ _ _ m₁ m₂
where
  /-- A notify's dequeue keeps a thread in at most one place. -/
  deq_wf {s : QueueState K} {k : K} {q : List Tid} {c : Nat} (hq : q.Perm (s.waiters k))
      (hnd : ∀ k, (s.waiters k).Nodup) (hwn : s.woken.Nodup)
      (hdis : ∀ k t, t ∈ s.waiters k → t ∉ s.woken)
      (hone : ∀ k k' t, t ∈ s.waiters k → t ∈ s.waiters k' → k = k') :
      (s.deq k q c).Wf := by
    have hqn : q.Nodup := hq.nodup_iff.mpr (hnd k)
    have hqm : ∀ u, u ∈ q → u ∈ s.waiters k := fun u hu => hq.mem_iff.mp hu
    have htd : ∀ u, u ∈ q.take c → u ∉ q.drop c := fun u h₁ h₂ =>
      (List.nodup_append.mp (by rw [List.take_append_drop]; exact hqn)).2.2 u h₁ u h₂ rfl
    refine ⟨fun k' => ?_, ?_, fun k' u hu => ?_, fun k₁ k₂ u h₁ h₂ => ?_⟩
    · simp only [QueueState.deq]
      split
      · exact hqn.sublist (List.drop_sublist _ _)
      · exact hnd k'
    · simp only [QueueState.deq]
      refine List.nodup_append.mpr ⟨hwn, hqn.sublist (List.take_sublist _ _), ?_⟩
      intro a ha b hb e
      subst e
      exact hdis k a (hqm a (List.mem_of_mem_take hb)) ha
    · simp only [QueueState.deq] at hu ⊢
      intro hw
      rcases List.mem_append.mp hw with hw | hw
      · split at hu
        · exact hdis k u (hqm u (List.mem_of_mem_drop hu)) hw
        · exact hdis k' u hu hw
      · split at hu
        · exact htd u hw hu
        · rename_i hk
          exact hk (hone _ _ _ hu (hqm u (List.mem_of_mem_take hw)))
    · simp only [QueueState.deq] at h₁ h₂
      have m : ∀ k', u ∈ (if k' = k then q.drop c else s.waiters k') → u ∈ s.waiters k' := by
        intro k' h
        split at h
        · subst_vars; exact hqm u (List.mem_of_mem_drop h)
        · exact h
      exact hone _ _ _ (m k₁ h₁) (m k₂ h₂)

/-! ## What an instance supplies, and the protocol -/

/-- **What an instance supplies to run the wait queue**, in FVM's semantic monad over errors `ε`,
state `σ` and events `E`, with shared memory `μ` (where the queues live), pointers `P` and keys
`K`. -/
structure QueueOps (ε σ E μ P K : Type) where
  /-- the key of the queue of the word at a pointer: its address, say, so that waits of two widths
  at one address share a queue. **Required** of the keys of condition variables
  (`Cond.queueRules`): the queue at a condition variable's key holds only that variable's waiters,
  since a signal wakes any waiter of the queue, and a destruction or a wait with another mutex that
  finds a waiter there is undefined behaviour (`Cond.blocked`, `Cond.clashCounter`). -/
  key : P → K
  /-- the queues, as the step finds them in the shared memory, read without an access -/
  get : SemM ε σ E (QueueState K)
  /-- replace the queues in the shared memory, without an access -/
  set : QueueState K → SemM ε σ E Unit
  /-- the queues in a shared memory, for the conditions blocked waiters wait on -/
  stateAt : μ → QueueState K
  /-- **the ghost update of a key's queue** (`QueueParams.sync`): a sequentially consistent
  read-modify-write of a word that only the queue events of the key touch (`QueueOps.SyncSpec`) -/
  ghost : K → SemM ε σ E Unit
  /-- **the wait's read** of the `w`-bit word at a pointer, at an ordering, which the wait compares
  with the expected value `x`: the word read. With `QueueParams.sync`, a read that finds `x` sits
  between two ghost updates of the word's key, and one that finds another value too with
  `QueueParams.syncOnMismatch`, none without (`QueueOps.SyncSpec`); without `sync`, it is the
  instance's load (`QueueOps.PlainSpec`) -/
  load : (w : Nat) → P → C11Ord → BitVec w → SemM ε σ E (BitVec w)

/-- **A queue event's ghost update** at key `k`, when the parameters ask for one
(`QueueParams.sync`); otherwise nothing. -/
def QueueOps.ghostIf {ε σ E μ P K : Type} (Q : QueueOps ε σ E μ P K) (pr : QueueParams)
    (k : K) : SemM ε σ E Unit :=
  if pr.sync then Q.ghost k else pure ()

/-- **The wait's read through the instance's accesses**, with no ghost update: the read of a queue
without `QueueParams.sync`. -/
def QueueOps.loadOf {ε σ E μ P V : Type} (A : Atomics ε σ E μ P V) (w : Nat) (q : P) (o : C11Ord)
    (_x : BitVec w) : SemM ε σ E (BitVec w) := do
  A.int w (← A.acc (.load w q o))

/-! ## Where the ghost updates fall: what an instance proves of its read

The ghost updates order the queue events only if they fall where the queue's rules say: around a
wait's read when it finds the expected value, and, with `QueueParams.syncOnMismatch`, whatever it
finds. The protocol cannot place them, since the first comes before the read whose value decides
it, so the instance's read does, and an instance may prove that it does (`QueueOps.SyncSpec`,
which `WaitQueue.wait_run_sync` takes): its read runs, at every oracle and state, either as the
bracketed read (`QueueOps.bracketed`), which finds the expected value unless `syncOnMismatch`
holds, or, without it, as its plain load, which does not. Without `QueueParams.sync`, its read is
its plain load (`QueueOps.PlainSpec`). -/

/-- **A run ends with the value `x`**. -/
def RunsTo {ε σ E α : Type} (t : FVM.T E (Except ε α × σ)) (x : α) : Prop :=
  ∃ l s', t = .ret l (.ok x, s')

/-- **The bracketed read**: a ghost update of the word's key, the instance's load, a ghost update
of the key again; the value loaded. -/
def QueueOps.bracketed {ε σ E μ P V K : Type} (Q : QueueOps ε σ E μ P K) (A : Atomics ε σ E μ P V)
    (w : Nat) (q : P) (o : C11Ord) (x : BitVec w) : SemM ε σ E (BitVec w) := do
  Q.ghost (Q.key q)
  let v ← QueueOps.loadOf A w q o x
  Q.ghost (Q.key q)
  return v

/-- **What an instance may prove of its ghost updates and its read** under `QueueParams.sync`,
with its accesses `A`, a ghost word `gw k` per key `k`, and `mis` its
`QueueParams.syncOnMismatch`: each ghost update is a sequentially consistent read-modify-write of
its key's ghost word, adding `0`, through the instance's own accesses; two keys have two ghost
words; and the wait's read runs, at every oracle and state, as the bracketed read when that finds
the expected value `x` or when `mis`, and otherwise as the plain load, which does not find `x`.
What it cannot state, since it is a fact of the language's programs, is that no access that they
make touches a ghost word. -/
structure QueueOps.SyncSpec {ε σ E μ P V K : Type} (Q : QueueOps ε σ E μ P K)
    (A : Atomics ε σ E μ P V) (gw : K → P) (mis : Bool) : Prop where
  /-- a ghost update is the key's ghost word updated by adding `0`, sequentially consistent -/
  ghost_eq : ∀ k, Q.ghost k = (do let _ ← A.acc (.rmw .add 32 (gw k) 0 .seqCst); pure ())
  /-- two keys, two ghost words -/
  ghost_inj : ∀ k k', gw k = gw k' → k = k'
  /-- the wait's read: bracketed when it finds the expected value, and always when `mis` -/
  load_run : ∀ w q o x (orc : Orc) (s : σ),
    ((Q.load w q o x).run orc s = (Q.bracketed A w q o x).run orc s ∧
        (mis = true ∨ RunsTo ((Q.bracketed A w q o x).run orc s) x)) ∨
      (mis = false ∧ (Q.load w q o x).run orc s = (QueueOps.loadOf A w q o x).run orc s ∧
        ¬ RunsTo ((QueueOps.loadOf A w q o x).run orc s) x)

/-- **What an instance may prove of its read without `QueueParams.sync`**: it is its plain load,
with no ghost update. -/
def QueueOps.PlainSpec {ε σ E μ P V K : Type} (Q : QueueOps ε σ E μ P K)
    (A : Atomics ε σ E μ P V) : Prop :=
  ∀ w q o x, Q.load w q o x = QueueOps.loadOf A w q o x

/-- **How a wait ends**. -/
inductive WaitEnd where
  /-- the word did not hold the expected value: the thread did not wait -/
  | notEqual
  /-- a notify dequeued the thread -/
  | woken
  /-- the thread left the queue without a notify: its timed wait timed out, or a spurious
  wake-up -/
  | left
  deriving DecidableEq, Repr

namespace WaitQueue

variable {ε σ E μ P σ' C R : Type}

/-- **A waiter's wake-up condition**, thread `i` whose wait is timed when `timed`: a notify has
dequeued it, or its wait may end without one (timed, or spurious wake-ups allowed). -/
def wakeCond (Q : QueueOps ε σ E μ P K) (pr : QueueParams) (i : Tid) (timed : Bool) : μ → Bool :=
  fun m => decide (i ∈ (Q.stateAt m).woken) || timed || pr.spurious

/-- **A wait's first step**, thread `i`, on the `w`-bit word at `q`, read at ordering `o`, expecting
`x`, timed when `timed`: the read (`QueueOps.load`); another value, the wait returns
(`ret .notEqual`); the expected value, the thread enters the word's queue and blocks until its
wake-up condition holds (`wakeCond`), then resumes at `resume`, whose step is `WaitQueue.resume`.
The read and the enqueue are one step, so no notify falls between them. -/
def wait (Q : QueueOps ε σ E μ P K) (pr : QueueParams) (i : Tid) (w : Nat) (q : P) (o : C11Ord)
    (x : BitVec w) (timed : Bool) (resume : C) (ret : WaitEnd → SemM ε σ E (Next σ' μ C R)) :
    SemM ε σ E (Next σ' μ C R) := do
  let v ← Q.load w q o x
  if v != x then ret .notEqual
  else
    Q.set ((← Q.get).enq (Q.key q) i timed)
    return .block (.cond (wakeCond Q pr i timed) resume)

/-- **A wait's second step**, once the pool has resumed thread `i`, waiting on the word at `q`:
dequeued by a notify, it resumes (`ret .woken`); otherwise, when its wait may end without a notify,
it leaves the queue (`ret .left`); with `sync`, each is a ghost update of the word's key. Neither,
it blocks again, to resume at `retry`, the control of this step. -/
def resume (Q : QueueOps ε σ E μ P K) (pr : QueueParams) (i : Tid) (q : P) (timed : Bool)
    (retry : C) (ret : WaitEnd → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  let s ← Q.get
  if i ∈ s.woken then
    Q.ghostIf pr (Q.key q)
    Q.set (s.unwake i)
    ret .woken
  else if timed || pr.spurious then
    Q.ghostIf pr (Q.key q)
    Q.set (s.leave (Q.key q) i)
    ret .left
  else return .block (.cond (wakeCond Q pr i timed) retry)

/-- **Waiters in an order the thread's oracle chooses**, for a notify asked for `n`: `n` times, an
internal choice picks one of the waiters left (`decFin`), and the waiters never picked follow in
their order. -/
def pick [HasTicks σ] : Nat → List Tid → SemM ε σ E (List Tid)
  | 0, l => pure l
  | _ + 1, [] => pure []
  | n + 1, t :: ts => do
    let j := decFin (ts.length + 1) (Nat.succ_pos _) (← chooseInt)
    let l := t :: ts
    return l[j.1]'j.2 :: (← pick n (l.take j.1 ++ l.drop (j.1 + 1)))

/-- **The order in which a notify takes the waiters `ws`**, asked for `n`: as they are, oldest
first (`QueueParams.fifo`), or as the thread's oracle chooses (`pick`). -/
def order [HasTicks σ] (pr : QueueParams) (n : Nat) (ws : List Tid) : SemM ε σ E (List Tid) :=
  if pr.fifo then pure ws else pick n ws

/-- **A notify** at the word at `q`, asked for `n?` waiters (`none`: every one), the count
`Cond.signal` names the same way: with `sync`, a ghost update of the word's key; then it dequeues
`n` waiters, or all if fewer wait, oldest first or in an order the thread's oracle chooses
(`order`), and returns how many it woke, `m = min n len` (the queue event's `QueueEv.notify k n m`).
It never blocks and takes one step. -/
def notify [HasTicks σ] (Q : QueueOps ε σ E μ P K) (pr : QueueParams) (q : P)
    (n? : Option Nat) : SemM ε σ E Nat := do
  Q.ghostIf pr (Q.key q)
  let s ← Q.get
  let ws := s.waiters (Q.key q)
  let n := n?.getD ws.length
  Q.set (s.deq (Q.key q) (← order pr n ws) n)
  return min n ws.length

/-! ## What a step ends in, and reads of the oracles -/

/-- **A wake-up condition that reads the shared memory only through `stateAt`**: two memories with
the same queues give it the same value. -/
def _root_.FVM.SyncObjects.QueueOps.Wake (Q : QueueOps ε σ E μ P K) (p : μ → Bool) : Prop :=
  ∀ m m', Q.stateAt m = Q.stateAt m' → p m = p m'

omit [DecidableEq K] in
theorem wakeCond_wake (Q : QueueOps ε σ E μ P K) (pr : QueueParams) (i : Tid) (timed : Bool) :
    Q.Wake (wakeCond Q pr i timed) := by
  intro m m' h
  simp only [wakeCond, h]

omit [DecidableEq K] in
/-- **A waiter's wake-up condition holds** exactly when a notify has dequeued it, or its wait may
end without one. -/
theorem wakeCond_eq_true (Q : QueueOps ε σ E μ P K) (pr : QueueParams) (i : Tid) (timed : Bool)
    (m : μ) : wakeCond Q pr i timed m = true ↔
      i ∈ (Q.stateAt m).woken ∨ timed = true ∨ pr.spurious = true := by
  simp [wakeCond, Bool.or_eq_true, or_assoc]

omit [DecidableEq K] in
/-- **The pool moves a blocked waiter exactly when its wake-up condition holds** of the shared
memory (`Cfg.resume` of its `Wait.cond`). -/
theorem resume_isSome_iff {ε' E' M : Type} (Q : QueueOps ε σ E μ P K) (pr : QueueParams)
    (cfg : Cfg σ μ E' C R) (i : Tid) (th : Thr σ μ E' C R) (timed : Bool) (c : C) :
    (cfg.resume (ε := ε') (M := M) i th (.cond (wakeCond Q pr i timed) c)).isSome = true ↔
      i ∈ (Q.stateAt cfg.mem).woken ∨ timed = true ∨ pr.spurious = true := by
  rw [← wakeCond_eq_true]
  simp only [Cfg.resume]
  split <;> simp_all

variable {Q : QueueOps ε σ E μ P K} {pr : QueueParams} {Pn : Next σ' μ C R → Prop}
  {ret : WaitEnd → SemM ε σ E (Next σ' μ C R)}

/-- A wait's first step whose read runs as `Rd` and finds the expected value: `Rd`, then the entry
into the queue and the block. -/
private theorem wait_run_found {w : Nat} {Rd : SemM ε σ E (BitVec w)} {i : Tid} {q : P}
    {o : C11Ord} {x : BitVec w} {timed : Bool} {resume : C} {orc : Orc} {s : σ}
    (he : (Q.load w q o x).run orc s = Rd.run orc s) (hr : RunsTo (Rd.run orc s) x) :
    (wait Q pr i w q o x timed resume ret).run orc s =
      (Rd >>= fun _ => do
        Q.set ((← Q.get).enq (Q.key q) i timed)
        return (.block (.cond (wakeCond Q pr i timed) resume) : Next σ' μ C R)).run orc s := by
  obtain ⟨l, s', hr⟩ := hr
  unfold wait
  rw [SemM.run_bind, SemM.run_bind, he, hr]
  simp only [T.ret_bind, bne_self_eq_false, Bool.false_eq_true, ite_false]

/-- A wait's first step whose read runs as `Rd` and does not find the expected value: `Rd`, then
the return as not equal. -/
private theorem wait_run_other {w : Nat} {Rd : SemM ε σ E (BitVec w)} {i : Tid} {q : P}
    {o : C11Ord} {x : BitVec w} {timed : Bool} {resume : C} {orc : Orc} {s : σ}
    (he : (Q.load w q o x).run orc s = Rd.run orc s) (hn : ¬ RunsTo (Rd.run orc s) x) :
    (wait Q pr i w q o x timed resume ret).run orc s =
      (Rd >>= fun _ => ret .notEqual).run orc s := by
  unfold wait
  rw [SemM.run_bind, SemM.run_bind, he]
  cases h : Rd.run orc s with
  | div d => rfl
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | error e => rfl
    | ok v =>
      have hv : v ≠ x := fun e => hn ⟨l, s', by rw [h, e]⟩
      simp only [T.ret_bind, bne_iff_ne, ne_eq, hv, not_false_eq_true, ite_true]

/-- **A wait's first step, where its ghost updates fall**, under `QueueOps.SyncSpec` with `mis` the
queue's `QueueParams.syncOnMismatch`: at every oracle and state, it runs as the bracketed read,
which finds the expected value, then the entry into the queue and the block; as the bracketed read,
which does not, then the return as not equal, only when `mis`; or as the plain load, which does
not, then the return as not equal, only without `mis`. -/
theorem wait_run_sync {V : Type} {A : Atomics ε σ E μ P V} {gw : K → P} {mis : Bool}
    (hS : QueueOps.SyncSpec Q A gw mis) (i : Tid) (w : Nat) (q : P) (o : C11Ord) (x : BitVec w)
    (timed : Bool) (resume : C) (orc : Orc) (s : σ) :
    ((wait Q pr i w q o x timed resume ret).run orc s =
        (Q.bracketed A w q o x >>= fun _ => do
          Q.set ((← Q.get).enq (Q.key q) i timed)
          return (.block (.cond (wakeCond Q pr i timed) resume) : Next σ' μ C R)).run orc s ∧
        RunsTo ((Q.bracketed A w q o x).run orc s) x) ∨
      ((wait Q pr i w q o x timed resume ret).run orc s =
        (Q.bracketed A w q o x >>= fun _ => ret .notEqual).run orc s ∧
        mis = true ∧ ¬ RunsTo ((Q.bracketed A w q o x).run orc s) x) ∨
      ((wait Q pr i w q o x timed resume ret).run orc s =
        (QueueOps.loadOf A w q o x >>= fun _ => ret .notEqual).run orc s ∧
        mis = false ∧ ¬ RunsTo ((QueueOps.loadOf A w q o x).run orc s) x) := by
  rcases hS.load_run w q o x orc s with ⟨he, hm⟩ | ⟨hm, he, hn⟩
  · by_cases hr : RunsTo ((Q.bracketed A w q o x).run orc s) x
    · exact .inl ⟨wait_run_found he hr, hr⟩
    · have hm' : mis = true := hm.resolve_right hr
      exact .inr (.inl ⟨wait_run_other he hr, hm', hr⟩)
  · exact .inr (.inr ⟨wait_run_other he hn, hm, hn⟩)

/-- **What a wait's first step ends in**: it blocks on a condition read through `stateAt` and
resumes at `resume`, or returns as `ret .notEqual` does. -/
theorem wait_rets {i : Tid} {w : Nat} {q : P} {o : C11Ord} {x : BitVec w} {timed : Bool}
    {resume : C} (hb : ∀ p, Q.Wake p → Pn (.block (.cond p resume)))
    (hr : Rets Pn (ret .notEqual)) : Rets Pn (wait Q pr i w q o x timed resume ret) := by
  unfold wait
  refine Rets.bind fun v => ?_
  split
  · exact hr
  · exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure (hb _ (wakeCond_wake Q pr i timed))

/-- **What a wait's second step ends in**: it returns as `ret .woken` or `ret .left` does, the
latter only when its wait may end without a notify, or blocks again on a condition read through
`stateAt` and resumes at `retry`. -/
theorem resume_rets {i : Tid} {q : P} {timed : Bool} {retry : C}
    (hb : ∀ p, Q.Wake p → Pn (.block (.cond p retry)))
    (hr : ∀ e, (e = .left → (timed || pr.spurious) = true) → Rets Pn (ret e)) :
    Rets Pn (resume Q pr i q timed retry ret) := by
  unfold resume
  refine Rets.bind fun s => ?_
  split
  · exact Rets.bind fun _ => Rets.bind fun _ => hr .woken fun h => nomatch h
  · split
    · rename_i h
      exact Rets.bind fun _ => Rets.bind fun _ => hr .left fun _ => h
    · exact Rets.pure (hb _ (wakeCond_wake Q pr i timed))

/-- **The instance's queue operations read their oracles only at the counters** (`TickRead`). -/
class _root_.FVM.SyncObjects.QueueOps.TickReads [HasTicks σ] (Q : QueueOps ε σ E μ P K) : Prop where
  /-- reading the queues -/
  get : TickRead Q.get
  /-- replacing them -/
  set : ∀ s, TickRead (Q.set s)
  /-- each ghost update -/
  ghost : ∀ k, TickRead (Q.ghost k)
  /-- each wait's read -/
  load : ∀ w q o x, TickRead (Q.load w q o x)

section TickRead

variable [HasTicks σ] [hQ : QueueOps.TickReads Q]

omit [DecidableEq K] in
/-- `pick` reads its oracle only at the counter. -/
theorem pick_tickRead : ∀ (n : Nat) (l : List Tid), TickRead (pick n l : SemM ε σ E (List Tid))
  | 0, _ => TickRead.pure _
  | _ + 1, [] => TickRead.pure _
  | n + 1, _ :: _ => by
    unfold pick
    exact TickRead.bind (fun s => TickReadAt.choose _ s) fun _ =>
      TickRead.bind (pick_tickRead n _) fun _ => TickRead.pure _

theorem wait_tickRead {i : Tid} {w : Nat} {q : P} {o : C11Ord} {x : BitVec w} {timed : Bool}
    {resume : C} (hr : TickRead (ret .notEqual)) :
    TickRead (wait Q pr i w q o x timed resume ret) := by
  unfold wait
  refine TickRead.bind (hQ.load _ _ _ _) fun _ => ?_
  split
  · exact hr
  · exact TickRead.bind hQ.get fun _ => TickRead.bind (hQ.set _) fun _ => TickRead.pure _

omit [DecidableEq K] hQ in
theorem ghostIf_tickRead {k : K} (hs : TickRead (Q.ghost k)) :
    TickRead (Q.ghostIf pr k) := by
  unfold QueueOps.ghostIf
  split
  · exact hs
  · exact TickRead.pure _

omit [DecidableEq K] hQ in
theorem order_tickRead {n : Nat} {ws : List Tid} :
    TickRead (order pr n ws : SemM ε σ E (List Tid)) := by
  unfold order
  split
  · exact TickRead.pure _
  · exact pick_tickRead _ _

theorem resume_tickRead {i : Tid} {q : P} {timed : Bool} {retry : C}
    (hr : ∀ e, TickRead (ret e)) : TickRead (resume Q pr i q timed retry ret) := by
  unfold resume
  refine TickRead.bind hQ.get fun _ => ?_
  split
  · exact TickRead.bind (ghostIf_tickRead (hQ.ghost _)) fun _ =>
      TickRead.bind (hQ.set _) fun _ => hr _
  · split
    · exact TickRead.bind (ghostIf_tickRead (hQ.ghost _)) fun _ =>
        TickRead.bind (hQ.set _) fun _ => hr _
    · exact TickRead.pure _

theorem notify_tickRead {q : P} {n? : Option Nat} : TickRead (notify Q pr q n?) := by
  unfold notify
  exact TickRead.bind (ghostIf_tickRead (hQ.ghost _)) fun _ => TickRead.bind hQ.get fun _ =>
    TickRead.bind order_tickRead fun _ => TickRead.bind (hQ.set _) fun _ => TickRead.pure _

end TickRead

end WaitQueue

/-! ## Which keys a step changes

A notify and a wait's second step change the queues only at the key of their word: every other
key keeps its waiters (`WaitQueue.notify_keeps`, `WaitQueue.resume_keeps`). So at these steps an
instance whose queues need a finite form, such as one that lists the keys with waiters, loses no
waiter when a replacement keeps the waiters of the listed keys and of the step's key. A wait's first
step enters the queue at its word's key alone, which no theorem states. The theorems take what the
instance's operations do to the queues that a state's shared memory holds
(`QueueOps.KeepSpec`). -/

section Keeps

variable {ε σ E μ P σ' C R : Type}

/-- **What the queue operations do to the queues of a state**, those of its shared memory `mem s`
(`QueueOps.stateAt`), for the theorems on which keys a step changes (`WaitQueue.notify_keeps`):
reading the queues returns them and changes nothing; a replacement keeps the waiters of a key at
which it leaves them as they were; a ghost update keeps the queues, and so does the advance of one
of the thread's counters, which an internal choice makes. A replacement need not give every key
the waiters it is given: an instance that lists the keys with waiters, and keeps at a replacement
the waiters of the listed keys and of the keys a step names, meets the second law, since a key it
does not list has none. -/
structure QueueOps.KeepSpec [HasTicks σ] (Q : QueueOps ε σ E μ P K) (mem : σ → μ) : Prop where
  /-- reading the queues: those of the state, which it keeps -/
  get_run : ∀ o s, Q.get.run o s = .ret [] (.ok (Q.stateAt (mem s)), s)
  /-- a replacement keeps the waiters of a key at which it leaves them as they were -/
  set : ∀ (qs : QueueState K) (k : K),
    FixesFrom (fun s => (Q.stateAt (mem s)).waiters k) (qs.waiters k) (Q.set qs)
  /-- a ghost update keeps the queues -/
  ghost : ∀ k, Fixes (fun s => Q.stateAt (mem s)) (Q.ghost k)
  /-- the advance of a counter keeps the queues -/
  bump : ∀ s kd, Q.stateAt (mem (HasTicks.bump s kd)) = Q.stateAt (mem s)

namespace QueueOps.KeepSpec

variable [HasTicks σ] {Q : QueueOps ε σ E μ P K} {mem : σ → μ}

omit [DecidableEq K] in
/-- Reading the queues names those of the state, whose waiters at `k` are `v`. -/
theorem get_bind (hQ : Q.KeepSpec mem) {α : Type} {k : K} {v : List Tid}
    {g : QueueState K → SemM ε σ E α}
    (hg : ∀ qs, qs.waiters k = v → FixesFrom (fun s => (Q.stateAt (mem s)).waiters k) v (g qs)) :
    FixesFrom (fun s => (Q.stateAt (mem s)).waiters k) v (Q.get >>= g) := by
  intro o s l r s' hv h
  rw [SemM.run_bind, hQ.get_run] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  exact hg _ hv o s l r s' hv h

omit [DecidableEq K] in
/-- Reading the queues keeps the state, so every function of it. -/
theorem get (hQ : Q.KeepSpec mem) {β : Type} (f : σ → β) : Fixes f Q.get :=
  Fixes.of_run fun o s l r s' h => by
    rw [hQ.get_run] at h
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    rw [h.2.2]

omit [DecidableEq K] in
/-- A replacement by queues whose waiters at `k` are `v`. -/
theorem set_of (hQ : Q.KeepSpec mem) {qs : QueueState K} {k : K} {v : List Tid}
    (h : qs.waiters k = v) : FixesFrom (fun s => (Q.stateAt (mem s)).waiters k) v (Q.set qs) :=
  h ▸ hQ.set qs k

omit [DecidableEq K] in
/-- A queue event's ghost update keeps the queues. -/
theorem ghostIf (hQ : Q.KeepSpec mem) (pr : QueueParams) (k : K) :
    Fixes (fun s => Q.stateAt (mem s)) (Q.ghostIf pr k) := by
  unfold QueueOps.ghostIf
  split
  · exact hQ.ghost k
  · exact Fixes.pure' _

end QueueOps.KeepSpec

namespace WaitQueue

variable [HasTicks σ] {β : Type} {f : σ → β}

omit [DecidableEq K] in
/-- Waiters in an order the thread's oracle chooses: the state changes only in its counters. -/
theorem pick_keeps (hf : ∀ s, f (HasTicks.bump s .int) = f s) :
    ∀ (n : Nat) (l : List Tid), Fixes f (pick n l : SemM ε σ E (List Tid))
  | 0, _ => Fixes.pure' _
  | _ + 1, [] => Fixes.pure' _
  | n + 1, _ :: _ => by
    unfold pick
    exact (Fixes.choose' hf).bind fun _ => (pick_keeps hf n _).bind fun _ => Fixes.pure' _

omit [DecidableEq K] in
theorem order_keeps (hf : ∀ s, f (HasTicks.bump s .int) = f s) (pr : QueueParams) (n : Nat)
    (ws : List Tid) : Fixes f (order pr n ws : SemM ε σ E (List Tid)) := by
  unfold order
  split
  · exact Fixes.pure' _
  · exact pick_keeps hf n ws

variable {Q : QueueOps ε σ E μ P K} {mem : σ → μ} {pr : QueueParams}

/-- **A notify keeps the waiters of every key but its word's.** -/
theorem notify_keeps (hQ : Q.KeepSpec mem) {q : P} {n? : Option Nat} {k : K} (hk : k ≠ Q.key q) :
    Fixes (fun s => (Q.stateAt (mem s)).waiters k) (notify Q pr q n?) := by
  refine FixesFrom.to_fixes fun v => ?_
  unfold notify
  refine FixesFrom.bind (.of_fixes ((hQ.ghostIf pr _).comp (·.waiters k))) fun _ => ?_
  refine hQ.get_bind fun s hs => ?_
  refine FixesFrom.bind (.of_fixes (order_keeps (f := fun st => (Q.stateAt (mem st)).waiters k)
    (fun st => by rw [hQ.bump]) _ _ _)) fun l => ?_
  refine FixesFrom.bind (hQ.set_of ?_) fun _ => .of_fixes (Fixes.pure' _)
  rw [QueueState.deq_waiters_of_ne _ _ _ hk, hs]

/-- **A wait's second step keeps the waiters of every key but its word's**, when its return
does. -/
theorem resume_keeps (hQ : Q.KeepSpec mem) {i : Tid} {q : P} {timed : Bool} {retry : C}
    {ret : WaitEnd → SemM ε σ E (Next σ' μ C R)} {k : K} (hk : k ≠ Q.key q)
    (hr : ∀ e, Fixes (fun s => (Q.stateAt (mem s)).waiters k) (ret e)) :
    Fixes (fun s => (Q.stateAt (mem s)).waiters k) (resume Q pr i q timed retry ret) := by
  refine FixesFrom.to_fixes fun v => ?_
  unfold resume
  refine hQ.get_bind fun s hs => ?_
  split
  · refine FixesFrom.bind (.of_fixes ((hQ.ghostIf pr _).comp (·.waiters k))) fun _ => ?_
    exact FixesFrom.bind (hQ.set_of hs) fun _ => .of_fixes (hr _)
  · split
    · refine FixesFrom.bind (.of_fixes ((hQ.ghostIf pr _).comp (·.waiters k))) fun _ => ?_
      refine FixesFrom.bind (hQ.set_of ?_) fun _ => .of_fixes (hr _)
      rw [QueueState.leave_waiters_of_ne _ _ hk, hs]
    · exact .of_fixes (Fixes.pure' _)

end WaitQueue

end Keeps

end FVM.SyncObjects
