import FVM.Tests.SyncObjects.Toy

/-!
# The mutex's kinds on the toy instance (`FVM/Libraries/SyncObjects/Mutex.lean`)

The toy instance of `FVM.Tests.SyncObjects.Toy`, whose accesses give each mutex a kind (`AK`), every
interleaving explored, with each kind's verdicts pinned (`MutexKind`):
* **a relock**: UB for the default type; for a normal mutex and one that checks no owner, the
  thread blocked with the mutex held, here for good, since no other thread releases it: no fault,
  and no thread able to move, a deadlock;
  for an error-checking one, its `EDEADLK`, the thread going on with the mutex held;
* **an unlock by a thread that does not hold the mutex**, free or held by another thread: UB for the
  default and normal kinds; `EPERM` for an error-checking one, which leaves the mutex as it was, and
  UB on a destroyed one; for one that checks no owner, glibc's answer: `0`, the owner field cleared
  and the count of holders one fewer, so that a later destruction of the free mutex returns `EBUSY`
  and leaves it usable, until an initialisation, and a destruction of it once locked again
  returns `0`; a destruction of a locked one, `EBUSY` while glibc's count is not `0`; UB on a
  destroyed one (a named deviation: glibc answers `EINVAL`);
* **glibc's owner assertion**: a release by a thread that does not hold a mutex that checks no
  owner, whose clear comes before another call's record of the owner and whose exchange comes
  after that call's compare-exchange, lets the next lock find the owner field set, and the program
  aborts on some interleaving;
* **a trylock by the holder**: `EBUSY` under every kind;
* **correct use**: two threads incrementing a counter under the mutex, and a waiter beside a
  signaller, end as under the default kind;
* **kinds per mutex**: a normal and an error-checking mutex in one thread, each relock answered by
  its own mutex's kind;
* **a condition wait by a thread that does not hold the mutex** (`Cond.waitStatus`): for an
  error-checking mutex, free or held by another thread, `EPERM` at once, with nothing counted or
  recorded and the mutex left as it was, and UB on a destroyed one; for one that checks no owner,
  the wait runs, as glibc's, and its retake leaves the count of holders as it was, so that the
  thread's unlock after it leaves the count one below and a destruction returns `EBUSY`; a wait that
  finds the condition variable bound to another mutex, beside one that checks no owner, outside the
  model; UB at the release for the default and normal kinds; a wait on an error-checking mutex, or
  one that checks no owner, that the thread holds goes on, releases the mutex and blocks in the
  queue;
* **the default kind** (`MutexKind.posixDefault`), given explicitly, ends every interleaving as
  the toy does; the toy's accesses meet the default-equivalence lemmas' hypothesis by `rfl`
  (`Mutex.lockThen_posixDefault`, …), and an instance that keeps the default kind has nothing to
  prove of it for the oracles.
-/

open FVM.SyncObjects

namespace FVM.Tests.SyncObjects.Mutex

open FVM FVM.Concurrency
open FVM.Tests.SyncObjects.Toy

/-- An error-checking mutex, with Linux's `EDEADLK` (`35`) and `EPERM` (`1`). -/
def errorcheck : MutexKind := .errorcheck 35 1

/-- **The toy's accesses with the kind `κ q` for the mutex at `q`.** -/
def AK (κ : Nat → MutexKind) : SyncOps Err St Nat Mem Nat (Nat × Bool) :=
  { A with mutexKind := fun q => pure (κ q), checksNoOwner := fun q => pure (κ q == .unchecked) }

/-- **A thread's step with the mutexes' kinds `κ`**: the toy's step on `AK κ` (`Toy.stepWith`). -/
def stepK (κ : Nat → MutexKind) (i : Tid) (c : Ctl) : M (Next St Mem Ctl Nat) := stepWith (AK κ) i c

/-- The toy program with the mutexes' kinds `κ`. -/
def progK (κ : Nat → MutexKind) : Prog St Mem Err Nat Ctl Nat Unit := { L, step := stepK κ }

/-- The toy program with every mutex of the kind `k`. -/
def progOf (k : MutexKind) : Prog St Mem Err Nat Ctl Nat Unit := progK fun _ => k

/-- The report of a relock of the default type. -/
def relockUB : Option (Fault Err) :=
  some (.err (.ub "pthread_mutex_lock: the calling thread holds the mutex already"))

/-- The report of an unlock by a thread that does not hold a mutex of the default or normal kind. -/
def unheldUB : Option (Fault Err) :=
  some (.err (.ub "pthread_mutex_unlock: the calling thread does not hold the mutex"))

/-- The report of glibc's failed owner assertion at a lock. -/
def ownerAbort : Option (Fault Err) :=
  some (.err (.abort "pthread_mutex_lock: glibc's assertion that the mutex has no owner fails"))

/-- The report of a wait that finds the condition variable bound to another mutex, its own one that
checks no owner. -/
def bindOut : Option (Fault Err) :=
  some (.err (.unsupported "pthread_cond_wait: a condition variable bound to another mutex, or \
    not yet to this one, which checks no owner: a wait by a thread that does not hold it may run \
    before the first waiter records the name"))

/-! ## A relock

The mutex at `0`, its lock word at `0`; the main thread's owner word is `1`. -/

-- The default type: UB.
#guard (explore 10 (start [[.lock 0, .lock 0]]) (progOf .posixDefault)).all fun (_, f, _) =>
  f == relockUB

-- A normal mutex: the thread blocks for good, the mutex held; the run has no fault, and no thread
-- can move, so the pool stops, a deadlock.
#guard explore 10 (start [[.lock 0, .lock 0]]) (progOf .normal) ==
  [([none], none, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
#guard ends (progOf .normal) (start [[.lock 0, .lock 0]]) [0, 0] ==
  some ([none], none, true, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])
-- Beside a thread that finishes: the relocker alone stays blocked, in every interleaving.
#guard (explore 20 (start [[.lock 0, .lock 0], [.load 5]]) (progOf .normal)).all fun (rs, f, _) =>
  rs == [none, some 0] && f.isNone

-- An error-checking mutex: `EDEADLK` (`35`), the thread goes on, the mutex still held.
#guard explore 10 (start [[.lock 0, .lock 0]]) (progOf errorcheck) ==
  [([some 35], none, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

-- A mutex that checks no owner (glibc's adaptive type): as a normal mutex, the thread blocks for
-- good, the mutex held, alone beside a thread that finishes too.
#guard explore 10 (start [[.lock 0, .lock 0]]) (progOf .unchecked) ==
  [([none], none, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
#guard (explore 20 (start [[.lock 0, .lock 0], [.load 5]]) (progOf .unchecked)).all
  fun (rs, f, _) => rs == [none, some 0] && f.isNone

/-! ## An unlock by a thread that does not hold the mutex -/

-- A free mutex: UB for the default and normal kinds; `EPERM` (`1`) for an error-checking one, the
-- mutex still free.
#guard (explore 10 (start [[.unlock 0]]) (progOf .posixDefault)).all fun (_, f, _) => f == unheldUB
#guard (explore 10 (start [[.unlock 0]]) (progOf .normal)).all fun (_, f, _) => f == unheldUB
#guard explore 10 (start [[.unlock 0]]) (progOf errorcheck) ==
  [([some 1], none, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

-- A mutex that another thread may hold: UB in every interleaving for the default and normal kinds;
-- for an error-checking one, `EPERM` in every interleaving, and the mutex stays the holder's, its
-- owner word `1`.
#guard (explore 20 (start [[.lock 0], [.unlock 0]]) (progOf .posixDefault)).all fun (_, f, _) =>
  f == unheldUB
#guard (explore 20 (start [[.lock 0], [.unlock 0]]) (progOf .normal)).all fun (_, f, _) =>
  f == unheldUB
#guard (explore 20 (start [[.lock 0], [.unlock 0]]) (progOf errorcheck)).all fun (rs, f, ws) =>
  rs == [some 0, some 1] && f.isNone && ws[0]? == some 1

-- The holder's unlock of an error-checking mutex: `0`, the mutex free.
#guard explore 10 (start [[.lock 0, .unlock 0]]) (progOf errorcheck) ==
  [([some 0], none, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

-- A destroyed error-checking mutex: UB.
#guard (explore 10 (start [[.destroy 0, .unlock 0]]) (progOf errorcheck)).all fun (_, f, _) =>
  f == some (.err (.ub "pthread_mutex_unlock: a destroyed mutex"))

-- A mutex that checks no owner, free: glibc's answer, `0`, the mutex still free, its count of
-- holders (at `11`) one below, `2 ^ 32 - 1`, and its owner field (at `10`) `0`.
#guard explore 10 (start [[.unlock 0]]) (progOf .unchecked) ==
  [([some 0], none, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
#guard explore 10 (start [[.unlock 0, .load 11]]) (progOf .unchecked) ==
  [([some 4294967295], none, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
#guard explore 10 (start [[.unlock 0, .load 10]]) (progOf .unchecked) ==
  [([some 0], none, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
-- A lock records the owner word (`1`) and counts one holder.
#guard explore 10 (start [[.lock 0, .load 10]]) (progOf .unchecked) ==
  [([some 1], none, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
#guard explore 10 (start [[.lock 0, .load 11]]) (progOf .unchecked) ==
  [([some 1], none, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
-- The destruction after it: `EBUSY` (`16`), the mutex left usable, as glibc leaves it; a lock
-- then takes it. An initialisation zeroes the count, and the destruction then returns `0`.
#guard explore 10 (start [[.unlock 0, .destroy 0]]) (progOf .unchecked) ==
  [([some 16], none, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
#guard explore 20 (start [[.unlock 0, .destroy 0, .lock 0]]) (progOf .unchecked) ==
  [([some 0], none, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
#guard explore 20 (start [[.unlock 0, .mutexInit 0, .destroy 0]]) (progOf .unchecked) ==
  [([some 0], none, [4294967295, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
-- Held by another thread: no fault in any interleaving, each call `0`.
#guard (explore 30 (start [[.lock 0], [.unlock 0]]) (progOf .unchecked)).all fun (rs, f, _) =>
  rs == [some 0, some 0] && f.isNone
-- A destroyed one: UB, the deviation (glibc answers `EINVAL`). A destruction of a locked one, as
-- glibc's: `EBUSY` while the count is not `0`, the mutex still held; once a misuse has brought the
-- count of the locked mutex to `0` (an unlock of the free mutex, then a lock), destroyed, `0`.
#guard (explore 20 (start [[.destroy 0, .unlock 0]]) (progOf .unchecked)).all fun (_, f, _) =>
  f == some (.err (.ub "pthread_mutex_unlock: a destroyed mutex"))
#guard explore 20 (start [[.lock 0, .destroy 0]]) (progOf .unchecked) ==
  [([some 16], none, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
#guard explore 30 (start [[.unlock 0, .lock 0, .destroy 0]]) (progOf .unchecked) ==
  [([some 0], none, [4294967295, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
-- A destruction while a holder's condition wait uses it: `EBUSY` where the wait has counted its
-- lock, on some interleaving.
#guard (explore 60 (start [[.lock 1, .wait 3 1], [.destroy 1]]) (progOf .unchecked)).any
  fun (rs, f, _) => f.isNone && rs[1]? == some (some 16)
-- Its holder's unlock: `0`, the mutex free, the count back to `0`.
#guard explore 20 (start [[.lock 0, .unlock 0, .load 11]]) (progOf .unchecked) ==
  [([some 0], none, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

/-! ## glibc's owner assertion

A trylock takes the lock word, and before it records itself another thread's unlock clears the
owner field and frees the word; the trylock then records itself, and the other thread's lock takes
the free word and finds the owner field set: the program aborts. Other interleavings end without a
fault. -/

#guard (explore 40 (start [[.trylock 0], [.unlock 0, .lock 0]]) (progOf .unchecked)).any
  fun (_, f, _) => f == ownerAbort
#guard (explore 40 (start [[.trylock 0], [.unlock 0, .lock 0]]) (progOf .unchecked)).any
  fun (_, f, _) => f.isNone
#guard (explore 40 (start [[.trylock 0], [.unlock 0, .lock 0]]) (progOf .unchecked)).all
  fun (_, f, _) => f.isNone || f == ownerAbort

/-! ## A trylock by the holder: `EBUSY` (`16`) under every kind -/

#guard [MutexKind.posixDefault, .normal, errorcheck, .unchecked].all fun k =>
  explore 10 (start [[.lock 0, .trylock 0]]) (progOf k) ==
    [([some 16], none, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

/-! ## Correct use, under every kind -/

-- Mutual exclusion: every interleaving ends with both threads done and the counter at `2`.
#guard [MutexKind.posixDefault, .normal, errorcheck, .unchecked].all fun k =>
  (explore 40 (start [incr, incr]) (progOf k)).all fun (rs, f, ws) =>
    rs.all Option.isSome && f.isNone && ws[5]? == some 2 && ws[0]? == some 0

-- A waiter and a signaller: every interleaving ends, the flag set, the mutex free, no waiter left.
#guard [MutexKind.posixDefault, .normal, errorcheck, .unchecked].all fun k =>
  (explore 70 (start [waiter, signaller]) (progOf k)).all fun (rs, f, ws) =>
    rs.all Option.isSome && f.isNone && ws[7]? == some 1 && ws[1]? == some 0 && ws[4]? == some 0

/-! ## Kinds per mutex

A normal mutex at `0` and an error-checking one at `2` (past the first's count of users, at `1`),
each relock answered by its own mutex's kind. -/

/-- The mutex at `2` error-checking, every other normal. -/
def mixed : Nat → MutexKind := fun q => if q = 2 then errorcheck else .normal

#guard explore 10 (start [[.lock 0, .lock 2, .lock 2]]) (progK mixed) ==
  [([some 35], none, [1, 0, 1, 0, 0, 0, 0, 0, 0, 0])]
#guard explore 10 (start [[.lock 2, .lock 0, .lock 0]]) (progK mixed) ==
  [([none], none, [1, 0, 1, 0, 0, 0, 0, 0, 0, 0])]

/-! ## A condition wait by a thread that does not hold the mutex

The condition variable at `3` (its count of waiters at `4`, the name of its mutex at `5`, its
waiter's record at `8`) and the mutex at `1` (its count of users at `2`). An error-checking
mutex's wait checks the lock word at its first step (`Cond.waitStatus`); the default and normal
kinds find the misuse at the release, UB. -/

-- A free error-checking mutex: `EPERM` (`1`) at once; nothing counted or recorded, every word `0`.
#guard explore 10 (start [[.wait 3 1]]) (progOf errorcheck) ==
  [([some 1], none, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

-- One that another thread may hold: `EPERM` in every interleaving, the mutex the holder's (its
-- owner word `1`), and no waiter counted.
#guard (explore 20 (start [[.lock 1], [.wait 3 1]]) (progOf errorcheck)).all fun (rs, f, ws) =>
  rs == [some 0, some 1] && f.isNone && ws == [0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

-- A destroyed error-checking mutex: UB.
#guard (explore 10 (start [[.destroy 1, .wait 3 1]]) (progOf errorcheck)).all fun (_, f, _) =>
  f == some (.err (.ub "pthread_cond_wait: a destroyed mutex"))

-- A mutex that checks no owner, free: the wait runs, as glibc's. With no signal, the thread blocks
-- in the queue, counted, the mutex free, as a holder's wait leaves it.
#guard explore 20 (start [[.wait 3 1]]) (progOf .unchecked) ==
  [([none], none, [0, 0, 1, 0, 1, 1, 0, 0, 0, 0])]
-- With a signal that wakes it: it returns `0` holding the mutex, its retake uncounted, so its
-- unlock leaves the count one below and the destruction after it returns `EBUSY`; where the signal
-- comes before the wait blocks, it stays blocked. No fault in any interleaving.
#guard (explore 60 (start [[.wait 3 1, .unlock 1, .destroy 1], [.signal 3]])
    (progOf .unchecked)).all fun (rs, f, _) =>
  f.isNone && (rs.head? == some none || rs.head? == some (some 16))
#guard (explore 60 (start [[.wait 3 1, .unlock 1, .destroy 1], [.signal 3]])
    (progOf .unchecked)).any fun (rs, _, _) => rs.head? == some (some 16)
-- Held by another thread: the wait releases it; no fault in any interleaving.
#guard (explore 40 (start [[.lock 1], [.wait 3 1]]) (progOf .unchecked)).all fun (_, f, _) =>
  f.isNone
-- A destroyed one: UB at the wait's release.
#guard (explore 20 (start [[.destroy 1, .wait 3 1]]) (progOf .unchecked)).all fun (_, f, _) =>
  f == some (.err (.ub "pthread_mutex_unlock: a destroyed mutex"))
#guard explore 20 (start [[.lock 1, .wait 3 1]]) (progOf .unchecked) ==
  [([none], none, [0, 0, 1, 0, 1, 1, 0, 0, 0, 0])]
-- A wait with the mutex at `0`, which checks no owner, on a condition variable bound to the mutex
-- at `1`, of the default kind, by a waiter blocked on it: outside the model, where the default
-- kind's clash verdicts would say UB.
#guard (explore 40 (start [[.lock 1, .wait 3 1], [.wait 3 0]])
    (progK fun q => if q = 0 then .unchecked else .posixDefault)).any fun (_, f, _) =>
  f == bindOut

-- The default and normal kinds: UB at the wait's release, its owner check.
#guard [MutexKind.posixDefault, .normal].all fun k =>
  (explore 20 (start [[.wait 3 1]]) (progOf k)).all fun (_, f, _) => f == unheldUB

-- An error-checking mutex the thread holds: the wait goes on. With no signal, the thread blocks in
-- the queue for good, the mutex released, the thread counted among the mutex's users and the
-- waiters, its mutex's name `1` and its record `0` in the condition variable.
#guard explore 20 (start [[.lock 1, .wait 3 1]]) (progOf errorcheck) ==
  [([none], none, [0, 0, 1, 0, 1, 1, 0, 0, 0, 0])]

/-! ## A type the language gives no kind

A language whose `mutexKind` refuses a type it does not model, as glibc's recursive one, answers
`SyncOps.checksNoOwner` for it: the destruction of such a mutex, free, takes the steps of every
other kind and returns `0`, as glibc's does (`nptl/pthread_mutex_destroy.c:31-41`). With the
answer read off the kind, FVM's default, the destruction is refused. The mutex at `0`. -/

/-- The report of a kind the toy refuses. -/
def noKind : Option (Fault Err) := some (.err (.unsupported "a type the toy does not model"))

/-- **The toy's accesses with the mutex at `0` of a type they give no kind**: its kind refused,
and whether it checks no owner answered (`ask`), or read off the kind. -/
def AR (ask : Bool) : SyncOps Err St Nat Mem Nat (Nat × Bool) :=
  let kind (q : Nat) : M MutexKind :=
    if q = 0 then throw (SyncErr.unsupported "a type the toy does not model") else pure .posixDefault
  { A with
    mutexKind := kind
    checksNoOwner := fun q => if ask then pure false else do return (← kind q) == .unchecked }

/-- The toy program on `AR ask`. -/
def progR (ask : Bool) : Prog St Mem Err Nat Ctl Nat Unit := { L, step := stepWith (AR ask) }

-- A free static mutex of that type, all its words zero: destroyed, `0`, its lock word marked.
#guard explore 10 (start [[.destroy 0]]) (progR true) ==
  [([some 0], none, [4294967295, 0, 0, 0, 0, 0, 0, 0, 0, 0])]
-- Asked through its kind: refused.
#guard (explore 10 (start [[.destroy 0]]) (progR false)).all fun (_, f, _) => f == noKind

/-! ## The default kind -/

-- Given explicitly, it ends every interleaving as the toy does.
#guard [[incr, incr], [[.lock 0, .lock 0]], [[.lock 0], [.unlock 0]], [[.lock 0, .trylock 0]],
    [waiter, signaller], [[.wait 3 1]], [[.lock 1], [.wait 3 1]], [[.lock 1, .wait 3 1]]].all
  fun codes => explore 70 (start codes) (progOf .posixDefault) == explore 70 (start codes)

-- The toy's accesses keep the default kind, so the lemmas that equate it with the calls of one
-- kind apply by `rfl`.
example (w old : BitVec 32) (ok : Bool) (q : Nat) (ret : BitVec 32 → M (Next St Mem Ctl Nat))
    (retry : Ctl) :
    Mutex.lockThen A w q old ok ret retry =
      if ok then ret 0
      else if old == w then
        throw (SyncErr.ub "pthread_mutex_lock: the calling thread holds the mutex already")
      else if old == destroyedWord then throw (SyncErr.ub "pthread_mutex_lock: a destroyed mutex")
      else return .block (.cond (fun h => A.wordAt 32 h q != some old.toNat) retry) :=
  Mutex.lockThen_posixDefault rfl w old ok ret retry

example (i : Tid) (q : Nat) (k : SyncStep Nat → Ctl) (ret : BitVec 32 → M (Next St Mem Ctl Nat)) :
    Mutex.unlockStatus A Lay i q k ret = (do Mutex.unlock A i q; ret 0) :=
  Mutex.unlockStatus_posixDefault rfl Lay i k ret
example (i : Tid) (q : Nat) (ret : BitVec 32 → M (Next St Mem Ctl Nat)) (retry taken : Ctl) :
    Mutex.lockByKind A i q ret retry taken = Mutex.lock A i q ret retry :=
  Mutex.lockByKind_posixDefault rfl i ret retry taken

example (i : Tid) (c q : Nat) (k : SyncStep Nat → Ctl)
    (ret : BitVec 32 → M (Next St Mem Ctl Nat)) :
    Cond.waitStatus A Lay i c q k ret = Cond.wait A Lay c q k :=
  Cond.waitStatus_posixDefault rfl Lay i c k ret

/-- Accesses that read nothing, each a return; a thread's owner code is its id's (`Tid.enc`), and
every mutex is of the default kind. -/
def A0 : SyncOps Err St Nat Mem Nat Nat where
  acc _ := pure 0
  int w v := pure (BitVec.ofNat w v)
  casRes w v := pure (BitVec.ofNat w v, true)
  wordAt _ _ _ := none
  tag _ := pure 0
  owner t := t.enc

-- An instance that keeps the default kind proves nothing of it for the oracles: the field
-- `SyncOps.TickReads.mutexKind` has a default proof.
example : SyncOps.TickReads A0 where
  acc _ := TickRead.pure _
  int _ _ := TickRead.pure _
  casRes _ _ := TickRead.pure _
  tag _ := TickRead.pure _

end FVM.Tests.SyncObjects.Mutex
