import FVM.Libraries.SyncObjects.Owner
import FVM.Libraries.SyncObjects.Step
import FVM.Libraries.Concurrency.Pool.Basic

/-!
# The mutex (POSIX `pthread_mutex_t`, of the kind the language gives each mutex)

The mutex is its lock word, the object's first `32`-bit word: `0` when free, the holder's
`ownerWord` while a thread holds it, `destroyedWord` once destroyed; beside it, in the same `64`-bit
word, the count of the condition waits that use it (`Layout.users`, `Cond.use`). Every step makes
one access: an operation is one step, a compare-exchange retried after a block, or (a destruction)
two steps; a mutex that checks no owner takes more (*A mutex that checks no owner*).

* `Mutex.init` stores `0` in the `64`-bit word at the object (a plain store), which zeroes the lock
  word and, by the layout's requirement on `Layout.users`, the count of users; for a mutex that
  checks no owner, a second step zeroes glibc's owner field and count of holders
  (`Mutex.initFields`).
* `Mutex.destroy` asks whether the mutex checks no owner (`SyncOps.checksNoOwner`, with no
  access), then exchanges the lock word with `destroyedWord` (`Mutex.mark`, `relaxed`: POSIX gives
  a destruction no synchronisation); the next step reads the count of users with a
  read-modify-write that adds `0` (`Mutex.checkUsers`, `relaxed`). A mutex that checks no owner
  first reads glibc's count of holders, and then either returns `EBUSY` or marks the lock word and
  returns `0` (`Mutex.markUnchecked`), whatever the word held (*A mutex that checks no owner*).
* `Mutex.lock` is a compare-exchange from `0` to the thread's owner word (`acquire` on success
  and failure). On failure the thread blocks until the word is no longer the one it read (the
  owner released it, or something else happened to it), then retries (`Mutex.lockThen`). A spin
  would repeat the compare-exchange, a further access each time; where the word never changes
  again, the thread stays blocked, a deadlock, and the run stops once no thread can move. A
  compare-exchange that reads the thread's own word is a relock, which the mutex's kind decides
  (`Mutex.relock`).
* `Mutex.trylock` is the compare-exchange once (`acquire`, `relaxed` on failure), `EBUSY` when
  held, by the thread itself too, under every kind.
* `Mutex.unlock` exchanges the word with `0` (`release`), whose result is the owner check
  (`Mutex.unlockCheck`): one access, so the check reads the word the release replaces.
  `Mutex.unlockStatus`, the call that returns a status, reads the mutex's kind first: the default
  and normal kinds release as `Mutex.unlock` does, an error-checking mutex by a compare-exchange
  from the thread's owner word to `0`, which writes nothing unless the thread holds the mutex, and a
  mutex that checks no owner as glibc does, with no check (*A mutex that checks no owner*).
* `Mutex.lockByKind`, the lock a language calls, reads the mutex's kind first: `Mutex.lock` at
  every kind but the one that checks no owner (`Mutex.lockByKind_of_ne`).

**The kind** (`MutexKind`, `SyncOps.mutexKind`) is the language's, per mutex, as POSIX sets a
mutex's type when it initialises it (`pthread_mutexattr_settype`); it decides the two misuses that
POSIX's types answer differently. A relock is UB for the default type, blocks for good for a normal
mutex, which detects no deadlock, and returns `EDEADLK` for an error-checking one; an unlock by a
thread that does not hold the mutex is UB for the first two and returns `EPERM` for the third. For
the default type both are the cases marked † in `pthread_mutex_lock`'s table for a mutex that is not
robust, undefined unless the type behaves as one of "the three other standard mutex types", which
answer the relock with a deadlock, an error or a recursive lock, and the unlock with an error or,
for a normal mutex, undefined behaviour: UB covers each of these answers. glibc's adaptive type,
which POSIX does not name, checks no owner (`MutexKind.unchecked`), and its calls are glibc's but
for the two deviations that *A mutex that checks no owner* names: its relock blocks until another
thread releases the word; its unlock by a thread that does not hold it, and such a condition wait, release the mutex, with
glibc's effects on its owner field and its count of holders; its destruction reads that count alone.
The kind is read with no access, only where a step needs it, so it never adds an access to a step.
FVM's default gives every mutex POSIX's default type (`SyncOps.defaultMutexKind`). Every kind has the default
robustness (`PTHREAD_MUTEX_STALLED`, not robust); the recursive type is not a kind. The kind also
decides a condition wait by a thread that does not hold the mutex: UB at the wait's release for the
first two kinds, and `EPERM` for an error-checking mutex, as `pthread_cond_wait` returns it, at a
step of its own, a load of the lock word, before the wait begins (`Cond.waitStatus`); for a mutex
that checks no owner, the wait runs, as glibc's, where POSIX leaves it undefined (*A mutex that
checks no owner*).

**A mutex that checks no owner** (`MutexKind.unchecked`, glibc 2.35's adaptive type) keeps glibc's
two fields beside the lock word: the owner field (`Layout.owner`) and the count of holders
(`Layout.holders`, unsigned), each read and written by a `relaxed` access of its own step, in the
order of Ubuntu 22.04's build of glibc 2.35, where glibc makes plain accesses:
* a lock takes the lock word as `Mutex.lock` does, then loads the owner field and aborts the
  program when it is set (`Mutex.ownerCheck`, `SyncErr.abort`: glibc's assertion), stores its owner
  word there (`Mutex.ownerSet`), and adds one to the count, a load and a store
  (`Mutex.holdersRead`, `Mutex.holdersWrite`); a trylock adds one to the count, then stores its
  owner word, without the check;
* an unlock, by any thread, takes one from the count, stores `0` in the owner field
  (`Mutex.ownerClear`), then releases the lock word by an exchange (`Mutex.unlockRelease`), with no
  check;
* a condition wait clears the owner field before its release (`Cond.clear`), and its retake checks
  and sets it as a lock does, with no change to the count (`nptl/pthread_mutex_cond_lock.c:20`);
* a destruction reads the count alone (`nptl/pthread_mutex_destroy.c:31-41`): not `0`, the call
  returns `EBUSY` and writes nothing; `0`, it marks the lock word (`Mutex.markUnchecked`) and
  returns `0`, whether the mutex is locked or a condition wait uses it.
So an unlock by a thread that does not hold the mutex leaves the count of a free mutex one below its
holders, and a later destruction of the free mutex answers `EBUSY`, while the next lock brings the
count of the locked mutex to `0` and a destruction then destroys it; a release whose clear comes
before another call's record of the owner, and whose exchange comes after that call's
compare-exchange, lets the next lock find the owner field set and abort; two threads that both
believe they hold the mutex may lose an update of the count. A thread that ends holding the mutex
leaves it held, as in glibc without robustness. **Deviation**: a use of a destroyed mutex of this
kind is UB, as for every kind, where glibc answers `EINVAL` and leaves the mutex as it is (its
destruction marks the kind field every call reads first, `nptl/pthread_mutex_destroy.c:36-39`,
`nptl/pthread_mutex_lock.c:84-86, 600-602`, and its comment calls such a use undefined); FVM marks
the lock word instead, so a thread blocked on a locked mutex that is destroyed wakes and meets the
mark, where in glibc it stays blocked.

The kind deviates from POSIX in one place, where it follows glibc: a condition wait by a thread that
does not hold the mutex runs, where `pthread_cond_wait` leaves it undefined for every mutex but an
error-checking or robust one, and a destruction of a locked mutex, or of one that a condition wait
of another thread uses, answers `EBUSY` while its count of holders is not `0` and `0`, destroying
the mutex, while it is `0`, where POSIX leaves them undefined. It deviates from glibc in two: any
use of a destroyed mutex is UB, where glibc answers `EINVAL`, and `0` to a second destruction; and
a condition wait whose check of the binding finds another mutex's name, or none yet, is outside the
model (`Cond.bind`), where glibc runs it.

**Undefined behaviour**, among the misuses POSIX leaves undefined: locking a mutex the thread holds
and unlocking one it does not hold (a free one included), as its kind says; destroying a locked
mutex, destroying one that a condition wait of another thread uses, and using a destroyed one
(`pthread_mutex_destroy`), except that a mutex that checks no owner answers the first two as glibc
does. A condition wait uses the mutex from its `Cond.use`, before it releases
the mutex, to its `Cond.unuse`, after it has retaken it; in between, the mutex's count of users is
not `0`, and a destruction finds it (`Mutex.checkUsers`). A condition wait releases the mutex with
`Mutex.unlock`, so a wait by a thread that does not hold a mutex of the default or normal kind is
UB at its release. A thread whose owner word does not fit is outside the model (`ownerWord?`).

**What it loses** (each undefined in POSIX, defined by the protocol alone; an instance that notes
its calls in a registry of initialised objects, `SyncOps.note` and `noted`, decides all but the
third by the object's address, `FVM/Libraries/SyncObjects/Registry.lean`, except an object never
initialised by a call whose words are all zero, which its reading of such an object decides, a copy
written over a live mutex, which passes as that mutex, and an initialisation between the two steps
of a destruction of a mutex that a wait uses, after which the destruction's check of the users
passes too):
* initialising a mutex that is initialised, free and unused: its words are already `0`, as in
  zeroed memory and as an all-zeros static initialiser leaves them;
* initialising a mutex that a thread holds, or that a condition wait uses, on the runs that do not
  reach the later step that finds it: the initialisation reads nothing, so it is UB only when the
  holder unlocks it without having taken it again (the word is no longer its owner word), or when
  a waiter, having retaken it, leaves its users (`Cond.unuse`: the count is `0`). A holder that
  never unlocks (`lock; init; ret`) or first locks the zeroed mutex again
  (`lock; init; lock; unlock`), the holder of an error-checking mutex, whose unlock or condition
  wait then returns `EPERM` (`unlockStatus`, `Cond.waitStatus`), and a waiter that never resumes,
  mask it. With spurious wake-ups
  some run resumes every waiter whose mutex can be taken;
* destroying a mutex another thread is trying to lock, when that thread is blocked and the holder
  has released the mutex: UB when the blocked thread retries (the word is `destroyedWord`), not
  when the run ends before it does;
* using memory never initialised as a mutex: its words are taken at face value, decoded as the
  instance decodes any value (`Atomics.int`, `SyncOps.casRes`);
* using a copy of a mutex, which acts as a mutex of its own (POSIX XSH 2.9.9: "The effect of
  referring to a copy of the object when locking, unlocking, or destroying it is undefined");
* using a destroyed mutex whose words a program wrote since: a destruction leaves `destroyedWord`,
  which a use finds, and a write over it hides it.

Each operation takes the instance's operations (`SyncOps`), and goes on as its caller says: `retry`
the control a blocked lock resumes at, `k` the control of a call's next step, `ret` the call's
return with its status.

**Credits.** The mutex is POSIX's `pthread_mutex_t` with its default, normal and error-checking
types, and its undefined behaviour POSIX's; the kind that checks no owner is glibc 2.35's adaptive
type, its owner field and count of holders glibc's (docs: credits, "Synchronisation objects").
-/

namespace FVM.SyncObjects

open FVM FVM.Concurrency

namespace Mutex

variable {ε σ E μ P V σ' C R : Type} [SyncErr ε]

/-- `pthread_mutex_init` of the mutex at `q`: one plain `64`-bit store of `0` at `q`, which zeroes
the lock word and, because the layout puts the count of users inside that word (the requirement on
`Layout.users`), the count; the call returns `0`, except for a mutex that checks no owner
(`MutexKind.unchecked`, the kind read after the store), whose next step zeroes glibc's two fields
(`k` of `mutexFields`, `initFields`). -/
def init (A : SyncOps ε σ E μ P V) (q : P) (k : SyncStep P → C)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.store 64 q 0 none)
  match ← A.mutexKind q with
  | .unchecked => return .cont (k (.mutexFields q))
  | _ => ret 0

/-- **`pthread_mutex_init`'s second step, for a mutex that checks no owner**: one plain `64`-bit
store of `0` at its owner field, which zeroes the field and, because the layout puts the count of
holders inside that word (the requirement on `Layout.holders`), the count, as glibc's initialisation
zeroes the whole object (`nptl/pthread_mutex_init.c:89`); the call returns `0`. -/
def initFields (A : SyncOps ε σ E μ P V) (L : Layout P) (q : P)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.store 64 (L.owner q) 0 none)
  ret 0

/-- **`pthread_mutex_destroy`, the lock word** (`name`: the call's name in this step's messages)
of the mutex at `q`: exchanged with `destroyedWord` (`relaxed`: POSIX gives a destruction no
synchronisation). Destroyed already, or locked: UB, where glibc answers `0` for a mutex
that checks no owner, whose count of holders was `0`. The next step checks the count of users (`k`
of `mutexUsers`). -/
def mark (A : SyncOps ε σ E μ P V) (name : String) (q : P) (k : SyncStep P → C) :
    SemM ε σ E (Next σ' μ C R) := do
  let old ← A.int 32 (← A.acc (.rmw .xchg 32 q destroyedWord .relaxed))
  if old == destroyedWord then throw (SyncErr.ub s!"{name}: destroyed already")
  if old != 0 then throw (SyncErr.ub s!"{name}: a locked mutex")
  return .cont (k (.mutexUsers q))

/-- **`pthread_mutex_destroy`'s first step** (`name`: the call's name in this step's messages) of
the mutex at `q`: the lock word (`mark`), except for a mutex that checks no owner, which the
destruction asks first, with no access (`SyncOps.checksNoOwner`, not the kind: every other kind,
and a type the language gives no kind, such as glibc's recursive one, which glibc destroys as any
other, `nptl/pthread_mutex_destroy.c:31-41`, take the same steps), and whose first step reads
glibc's count of holders (`relaxed`), the only field glibc's destruction reads
(`nptl/pthread_mutex_destroy.c:31-34`): not `0`, the call returns `EBUSY` (`ret`), the mutex left
as it was, usable, whether it is locked or a condition wait uses it; `0`, the next step marks the
lock word (`k` of `mutexMark`, `markUnchecked`). -/
def destroy (A : SyncOps ε σ E μ P V) (L : Layout P) (name : String) (q : P)
    (k : SyncStep P → C) (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) :
    SemM ε σ E (Next σ' μ C R) := do
  if ← A.checksNoOwner q then
    let n ← A.int 32 (← A.acc (.load 32 (L.holders q) .relaxed))
    if n == 0 then return .cont (k (.mutexMark q)) else ret L.ebusy
  else mark A name q k

/-- **The mark of a destruction of a mutex that checks no owner**, which found its count of holders
`0`: the lock word exchanged with `destroyedWord` (`relaxed`), and the call returns
`0`, whatever the word held and whatever condition waits use the mutex, as glibc destroys it
(`nptl/pthread_mutex_destroy.c:31-41`). Destroyed already: UB, the deviation every use of a
destroyed mutex of this kind is (`MutexKind.unchecked`). -/
def markUnchecked (A : SyncOps ε σ E μ P V) (q : P)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  let old ← A.int 32 (← A.acc (.rmw .xchg 32 q destroyedWord .relaxed))
  if old == destroyedWord then throw (SyncErr.ub "pthread_mutex_destroy: destroyed already")
  ret 0

/-- **`pthread_mutex_destroy`, the count of users** of the mutex at `q`, once its lock word is
marked (`destroy`): a read-modify-write that adds `0` (`relaxed`); a condition wait uses the mutex
(the count is not `0`): UB. No wait by a holder of the mutex can begin or end between the two steps,
since it must hold the mutex to change the count. The read needs no synchronisation to see a
waiter's `Cond.use`: the
waiter adds itself before it releases the mutex, and `destroy`, finding the mutex free, read the
lock word after that release along `po ∪ rf`; the count's updates are read-modify-writes, so on a
graph whose `po ∪ rf` is acyclic this one comes after the waiter's in the count's modification
order (before it, the updates from this one to the waiter's, each reading the one before, would
close a cycle). Under a model that admits load buffering a run may read the count before the
waiter's addition; the run that reads it after is UB. The call returns `0`. -/
def checkUsers (A : SyncOps ε σ E μ P V) (L : Layout P) (q : P)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  let n ← A.int 32 (← A.acc (.rmw .add 32 (L.users q) 0 .relaxed))
  if n != 0 then
    throw (SyncErr.ub "pthread_mutex_destroy: a mutex that a condition wait uses")
  ret 0

/-- **A lock that found the mutex at `q` held**, its word `old`: the thread blocks until the word
is no longer `old`, then retries at `retry`. -/
def blockOn (A : SyncOps ε σ E μ P V) (q : P) (old : BitVec 32) (retry : C) : Next σ' μ C R :=
  .block (.cond (fun h => A.wordAt 32 h q != some old.toNat) retry)

/-- **A relock**: a lock of the mutex at `q` whose compare-exchange read `w`, the thread's own owner
word, as the mutex's kind decides it (`SyncOps.mutexKind`, which a lock reads here only): UB for the
default type; for a normal mutex, which detects no deadlock, a block as on a mutex another thread
holds, which only the thread itself could end, short of a misuse such as an initialisation of the
held mutex, so a deadlock; for one that checks no owner, the same block, which another thread's
unlock or condition wait ends, as glibc's futex wait ends at any unlock
(`nptl/pthread_mutex_lock.c:145`), and for good when none comes; for an error-checking mutex, its
`EDEADLK`
(`ret`). A condition wait's
retake of its mutex (`SyncStep.relock`), after the wait released it, reads the thread's own word
only after a write over the lock word during the wait, a misuse; the wait then goes on as the word
says, holding the mutex, unless the kind makes the relock UB or a deadlock. -/
def relock (A : SyncOps ε σ E μ P V) (q : P) (w : BitVec 32)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) (retry : C) : SemM ε σ E (Next σ' μ C R) := do
  match ← A.mutexKind q with
  | .posixDefault =>
    throw (SyncErr.ub "pthread_mutex_lock: the calling thread holds the mutex already")
  | .normal | .unchecked => return blockOn A q w retry
  | .errorcheck edeadlk _ => ret edeadlk

/-- **What a lock does after its compare-exchange** of the word at `q` read `old` (`ok`: it wrote
the owner word `w`): taken, the call returns `0` (`ret`); the word is the thread's own, a relock,
which the mutex's kind decides (`relock`); a destroyed mutex, UB; held by another thread, the thread
blocks until the word is no longer `old`, then retries at `retry` (`blockOn`). -/
def lockThen (A : SyncOps ε σ E μ P V) (w : BitVec 32) (q : P) (old : BitVec 32) (ok : Bool)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) (retry : C) : SemM ε σ E (Next σ' μ C R) :=
  if ok then ret 0
  else if old == w then relock A q w ret retry
  else if old == destroyedWord then throw (SyncErr.ub "pthread_mutex_lock: a destroyed mutex")
  else return blockOn A q old retry

/-- **Take the mutex at `q`**, thread `i`: a compare-exchange of the lock word from `0` to the
thread's owner word, `acquire` (one access); taken, the call returns `0` (`ret`). On failure the
thread blocks until the word is no longer the one it read, then retries at `retry`; a relock is the
mutex's kind's (`lockThen`). -/
def lock (A : SyncOps ε σ E μ P V) (i : Tid) (q : P) (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R))
    (retry : C) : SemM ε σ E (Next σ' μ C R) := do
  let w ← ownerWord? (A.owner i)
  let (old, ok) ← A.casRes 32 (← A.acc (.cas 32 q 0 w .acquire .acquire))
  lockThen A w q old ok ret retry

/-- **`pthread_mutex_lock` of the mutex at `q`, by its kind**, thread `i`, read first
(`SyncOps.mutexKind`): `lock` (`lockByKind_of_ne`), except for a mutex that checks no owner, whose
compare-exchange, the same access, goes on at `taken` once it has taken the lock word (its owner
check, `ownerCheck`, in the next step), and otherwise as `lock` does (`lockThen`). -/
def lockByKind (A : SyncOps ε σ E μ P V) (i : Tid) (q : P)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) (retry taken : C) :
    SemM ε σ E (Next σ' μ C R) := do
  match ← A.mutexKind q with
  | .unchecked =>
    let w ← ownerWord? (A.owner i)
    let (old, ok) ← A.casRes 32 (← A.acc (.cas 32 q 0 w .acquire .acquire))
    if ok then return .cont taken else lockThen A w q old ok ret retry
  | _ => lock A i q ret retry

/-- **The owner check of a lock that has taken a mutex that checks no owner**, or of a condition
wait's retake of it (`m`): glibc's owner field, a load (`relaxed`), which glibc asserts is `0`
(`nptl/pthread_mutex_lock.c:155`): set, the assertion fails and the program aborts
(`SyncErr.abort`); `0`, the next step records the owner (`k` of `ownerSet`). The field
is set on a lock word just taken where a release cleared it before another call's record and freed
the word after that call's compare-exchange. -/
def ownerCheck (A : SyncOps ε σ E μ P V) (L : Layout P) (q : P) (m : MutexCall P)
    (k : SyncStep P → C) : SemM ε σ E (Next σ' μ C R) := do
  let o ← A.int 32 (← A.acc (.load 32 (L.owner q) .relaxed))
  if o != 0 then
    let call := match m with | .retake _ => "pthread_cond_wait" | _ => "pthread_mutex_lock"
    throw (SyncErr.abort s!"{call}: glibc's assertion that the mutex has no owner fails")
  return .cont (k (.ownerSet q m))

/-- **The owner's record**, thread `i`, by a lock, a trylock or a condition wait's retake (`m`) of a
mutex that checks no owner: its owner word stored in glibc's owner field (`relaxed`; glibc stores
its thread id, `nptl/pthread_mutex_lock.c:170`). A lock then adds one to the count of
holders (`k` of `holdersRead`); a trylock, which has counted itself already, returns `0`; a retake
adds nothing (glibc's `NO_INCR`, `nptl/pthread_mutex_cond_lock.c:20`), and the wait goes on to
leave the mutex's users (`k` of `condUnuse`). -/
def ownerSet (A : SyncOps ε σ E μ P V) (L : Layout P) (i : Tid) (q : P) (m : MutexCall P)
    (k : SyncStep P → C) (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) :
    SemM ε σ E (Next σ' μ C R) := do
  let w ← ownerWord? (A.owner i)
  let _ ← A.acc (.store 32 (L.owner q) w (some .relaxed))
  match m with
  | .lock => return .cont (k (.holdersRead q .lock))
  | .retake c => return .cont (k (.condUnuse c q))
  | _ => ret 0

/-- **An addition to glibc's count of holders, its load** (`relaxed`), by a lock or a trylock (`m`):
glibc's `++`, one memory add without `lock` as compiled, a read-modify-write that is not atomic,
which another thread's write can split, so a load and a store here; unsigned, `2 ^ 32 - 1` plus one
is `0`. The next step stores it (`k` of `holdersWrite`). -/
def holdersRead (A : SyncOps ε σ E μ P V) (L : Layout P) (q : P) (m : MutexCall P)
    (k : SyncStep P → C) : SemM ε σ E (Next σ' μ C R) := do
  let n ← A.int 32 (← A.acc (.load 32 (L.holders q) .relaxed))
  return .cont (k (.holdersWrite q (n + 1) m))

/-- **An update of glibc's count of holders, its store** of `n` (`relaxed`), going on as the call
`m` does, in the order of Ubuntu 22.04's build of glibc 2.35: a lock returns `0`; a trylock records
its owner (`k` of `ownerSet`); an unlock clears the owner field (`k` of `ownerClear`). -/
def holdersWrite (A : SyncOps ε σ E μ P V) (L : Layout P) (q : P) (n : BitVec 32) (m : MutexCall P)
    (k : SyncStep P → C) (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) :
    SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.store 32 (L.holders q) n (some .relaxed))
  match m with
  | .trylock => return .cont (k (.ownerSet q .trylock))
  | .unlock => return .cont (k (.ownerClear q))
  | _ => ret 0

/-- **An unlock's clear of glibc's owner field** (`relaxed`), once it has stored its count; the
next step releases the lock word (`k` of `unlockRelease`). -/
def ownerClear (A : SyncOps ε σ E μ P V) (L : Layout P) (q : P) (k : SyncStep P → C) :
    SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.store 32 (L.owner q) 0 (some .relaxed))
  return .cont (k (.unlockRelease q))

/-- `pthread_mutex_trylock` of the mutex at `q`, thread `i`: the compare-exchange once (`acquire`,
`relaxed` on failure); taken, the call returns `0`, except for a mutex that checks no owner (the
kind read then), which counts itself, then records its owner, at the next steps, with no owner check
(`k` of `holdersRead`; `nptl/pthread_mutex_trylock.c:72-81`); destroyed, UB; held, by the thread
itself too, `EBUSY`, under every kind (`MutexKind`). -/
def trylock (A : SyncOps ε σ E μ P V) (L : Layout P) (i : Tid) (q : P) (k : SyncStep P → C)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  let w ← ownerWord? (A.owner i)
  let (old, ok) ← A.casRes 32 (← A.acc (.cas 32 q 0 w .acquire .relaxed))
  if ok then
    match ← A.mutexKind q with
    | .unchecked => return .cont (k (.holdersRead q .trylock))
    | _ => ret 0
  else if old == destroyedWord then throw (SyncErr.ub "pthread_mutex_trylock: a destroyed mutex")
  else ret L.ebusy

/-- **The owner check of a release** that read `old`: UB unless it is the thread's word `w`. -/
def unlockCheck {ε σ E : Type} [SyncErr ε] (w old : BitVec 32) : SemM ε σ E Unit :=
  unless old == w do
    throw (SyncErr.ub "pthread_mutex_unlock: the calling thread does not hold the mutex")

/-- **Release the mutex at `q`**, thread `i`: an exchange of the lock word with `0`, `release` (one
access), whose result is the owner check (`unlockCheck`), so any release by a thread that does not
hold the mutex is UB, under every kind. It ends no step: a condition wait releases its mutex so,
then blocks or, at a spurious wake-up, goes on (`Cond.release`), and `unlockStatus` releases so at
the default and normal kinds. -/
def unlock (A : SyncOps ε σ E μ P V) (i : Tid) (q : P) : SemM ε σ E Unit := do
  let w ← ownerWord? (A.owner i)
  unlockCheck w (← A.int 32 (← A.acc (.rmw .xchg 32 q 0 .release)))

/-- **The release of a mutex that checks no owner** at `q`: an exchange of the lock word with `0`
(`release`), as glibc's unlock makes it (`lll_unlock`, `sysdeps/nptl/lowlevellock.h:145-158`), with
no owner check; a destroyed mutex, UB, as under every kind, where glibc answers `EINVAL`.
A condition wait's release makes it too (`Cond.release`). -/
def releaseWord {ε σ E μ P V : Type} [SyncErr ε] (A : SyncOps ε σ E μ P V) (q : P) :
    SemM ε σ E Unit := do
  let old ← A.int 32 (← A.acc (.rmw .xchg 32 q 0 .release))
  if old == destroyedWord then throw (SyncErr.ub "pthread_mutex_unlock: a destroyed mutex")

/-- **The last step of an unlock of a mutex that checks no owner**: its release (`releaseWord`),
then the call returns `0`. -/
def unlockRelease (A : SyncOps ε σ E μ P V) (q : P) (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) :
    SemM ε σ E (Next σ' μ C R) := do
  releaseWord A q
  ret 0

/-- **`pthread_mutex_unlock` of the mutex at `q`, by its kind**, thread `i`, returning the call's
status (`ret`). The mutex's kind is read first (`SyncOps.mutexKind`), since it chooses the access.
The default and normal kinds release as `unlock` does, whose owner check makes any other release
UB, and return `0`. An error-checking mutex is released by a compare-exchange from the thread's
owner word to `0` (`release`; `relaxed` when it fails, as a failed trylock), which writes nothing
unless the thread holds the mutex: held by it, the call returns `0`; destroyed, UB; free or held by
another thread, its `EPERM`, the mutex left as it was. A mutex that checks no owner is released by
glibc's unlock, four steps with no owner check (`nptl/pthread_mutex_unlock.c:61-72, 92-94`), in
the order of Ubuntu 22.04's build: the count of holders less one, a load and a store (`k` of
`holdersWrite`), then a `relaxed` store of `0` in the owner field (`ownerClear`), then the release
(`unlockRelease`), which returns `0` and is UB only on a destroyed mutex. -/
def unlockStatus (A : SyncOps ε σ E μ P V) (L : Layout P) (i : Tid) (q : P) (k : SyncStep P → C)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  match ← A.mutexKind q with
  | .posixDefault | .normal =>
    unlock A i q
    ret 0
  | .errorcheck _ eperm =>
    let w ← ownerWord? (A.owner i)
    let (old, ok) ← A.casRes 32 (← A.acc (.cas 32 q w 0 .release .relaxed))
    if ok then ret 0
    else if old == destroyedWord then
      throw (SyncErr.ub "pthread_mutex_unlock: a destroyed mutex")
    else ret eperm
  | .unchecked =>
    let n ← A.int 32 (← A.acc (.load 32 (L.holders q) .relaxed))
    return .cont (k (.holdersWrite q (n - 1) .unlock))

/-! ## POSIX's default type

Under POSIX's default type, which FVM's default gives every mutex (`SyncOps.defaultMutexKind`), the calls
are those of a mutex of one kind: a relock is UB, and the call that returns a status is the
release, then `0`. -/

section Default

variable {A : SyncOps ε σ E μ P V} {q : P}

/-- **At the default kind, a lock after its compare-exchange is the one kind's**: taken, `0`; a
relock, UB; a destroyed mutex, UB; held by another thread, a block. -/
theorem lockThen_posixDefault (hA : A.mutexKind q = pure .posixDefault) (w : BitVec 32)
    (old : BitVec 32) (ok : Bool) (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) (retry : C) :
    lockThen A w q old ok ret retry =
      if ok then ret 0
      else if old == w then
        throw (SyncErr.ub "pthread_mutex_lock: the calling thread holds the mutex already")
      else if old == destroyedWord then throw (SyncErr.ub "pthread_mutex_lock: a destroyed mutex")
      else return .block (.cond (fun h => A.wordAt 32 h q != some old.toNat) retry) := by
  simp only [lockThen, relock, blockOn, hA, pure_bind]

/-- **At the default and normal kinds, the unlock that returns a status is the release, then `0`**:
its owner check makes any other release UB. -/
theorem unlockStatus_of_unlock {κ : MutexKind} (hA : A.mutexKind q = pure κ)
    (hκ : κ = .posixDefault ∨ κ = .normal) (L : Layout P) (i : Tid) (k : SyncStep P → C)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) :
    unlockStatus A L i q k ret = (do unlock A i q; ret 0) := by
  rcases hκ with rfl | rfl <;> simp only [unlockStatus, hA, pure_bind]

/-- **At the default kind, the unlock that returns a status is the release, then `0`.** -/
theorem unlockStatus_posixDefault (hA : A.mutexKind q = pure .posixDefault) (L : Layout P)
    (i : Tid) (k : SyncStep P → C) (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) :
    unlockStatus A L i q k ret = (do unlock A i q; ret 0) :=
  unlockStatus_of_unlock hA (.inl rfl) L i k ret

/-- **At every kind but the one that checks no owner, the lock by kind is `lock`.** Provisional. -/
theorem lockByKind_of_ne {κ : MutexKind} (hA : A.mutexKind q = pure κ) (hκ : κ ≠ .unchecked)
    (i : Tid) (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) (retry taken : C) :
    lockByKind A i q ret retry taken = lock A i q ret retry := by
  cases κ with
  | unchecked => exact absurd rfl hκ
  | _ => simp only [lockByKind, hA, pure_bind]

/-- **At the default kind, the lock by kind is `lock`.** Provisional. -/
theorem lockByKind_posixDefault (hA : A.mutexKind q = pure .posixDefault) (i : Tid)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) (retry taken : C) :
    lockByKind A i q ret retry taken = lock A i q ret retry :=
  lockByKind_of_ne hA (by decide) i ret retry taken

end Default

end Mutex

end FVM.SyncObjects
