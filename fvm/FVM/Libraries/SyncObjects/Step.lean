import FVM.Libraries.SyncObjects.Ops

/-!
# A blocking call between two of its steps

A call that makes several accesses (a lock retried after a block, a destruction, a condition
variable's initialisation, a condition wait, a guard's acquisition) makes one per pool step; between
two steps the thread's control holds where the call is (`SyncStep`). The instance keeps it in its
own control, beside whatever else the call needs to return (a call frame, for instance).
-/

namespace FVM.SyncObjects

/-- **Which call of a mutex that checks no owner a step of glibc's fields belongs to**
(`MutexKind.unchecked`): it decides where the step goes on. -/
inductive MutexCall (P : Type) where
  /-- `pthread_mutex_lock` -/
  | lock
  /-- `pthread_mutex_trylock` -/
  | trylock
  /-- `pthread_mutex_unlock` -/
  | unlock
  /-- a condition wait's retake of the mutex, on the condition variable `c` -/
  | retake (c : P)

/-- **A blocking call between two of its steps**, each making one access to shared memory, over
pointers `P`. -/
inductive SyncStep (P : Type) where
  /-- take the mutex at `q` (`Mutex.lockByKind`), retried after a block -/
  | lock (q : P)
  /-- a destruction of the mutex at `q`, which has marked its lock word: check that no condition
  wait uses it, and return (`Mutex.checkUsers`) -/
  | mutexUsers (q : P)
  /-- an initialisation of a mutex that checks no owner at `q`, which has zeroed its
  lock word: zero glibc's owner field and count of holders, and return (`Mutex.initFields`) -/
  | mutexFields (q : P)
  /-- a destruction of a mutex that checks no owner at `q`, which found glibc's count
  of holders `0`: mark its lock word, and return (`Mutex.markUnchecked`) -/
  | mutexMark (q : P)
  /-- a lock (`MutexCall.lock`) of a mutex that checks no owner at `q`, or a condition
  wait's retake of it, which has taken the lock word: check glibc's owner field
  (`Mutex.ownerCheck`) -/
  | ownerCheck (q : P) (m : MutexCall P)
  /-- such a lock or retake once its check has passed, or a trylock once it has
  counted itself: record the owner (`Mutex.ownerSet`) -/
  | ownerSet (q : P) (m : MutexCall P)
  /-- a lock or a trylock of a mutex that checks no owner at `q`: load glibc's count
  of holders, to add one (`Mutex.holdersRead`) -/
  | holdersRead (q : P) (m : MutexCall P)
  /-- a call of such a mutex that has loaded the count, a lock, a trylock or an
  unlock (`m`): store the count `n`, one more, or one less for an unlock, and go on as the call
  does (`Mutex.holdersWrite`) -/
  | holdersWrite (q : P) (n : BitVec 32) (m : MutexCall P)
  /-- an unlock of a mutex that checks no owner at `q`, which has stored its count:
  clear glibc's owner field (`Mutex.ownerClear`) -/
  | ownerClear (q : P)
  /-- such an unlock, once it has cleared the owner field: release the lock word, and
  return (`Mutex.unlockRelease`) -/
  | unlockRelease (q : P)
  /-- a condition wait on `c` with an error-checking mutex at `q`, which has found that the thread
  holds the mutex (`Cond.waitStatus`): count itself among the waiters (`Cond.wait`) -/
  | condWait (c q : P)
  /-- a condition wait on `c` with the mutex at `q`, which has counted itself among the waiters
  (`first`: it found none counted): read the counter (`Cond.read`) -/
  | condRead (c q : P) (first : Bool)
  /-- then bind the condition to the mutex, the first waiter, or check that it is bound to it
  (`Cond.bind`) -/
  | condBind (c q : P) (v : BitVec 32) (first : Bool)
  /-- then record the counter its wait began at (`Cond.mark`) -/
  | condMark (c q : P) (v : BitVec 32)
  /-- a wait that found the condition bound to another mutex, its wait begun at counter `v`: read
  the latest waiter's record (`Cond.clash`) -/
  | condClash (c : P) (v : BitVec 32)
  /-- then read the counter and decide by the record `r` against `v` and the counter
  (`Cond.clashCounter`) -/
  | condClashCounter (c : P) (v r : BitVec 32)
  /-- then count itself among the mutex's users (`Cond.use`) -/
  | condUse (c q : P) (v : BitVec 32)
  /-- a condition wait with a mutex that checks no owner, which has counted itself
  among its users: clear glibc's owner field (`Cond.clear`) -/
  | condClear (c q : P) (v : BitVec 32)
  /-- then release the mutex and block in the condition variable's queue (`Cond.release`) -/
  | condUnlock (c q : P) (v : BitVec 32)
  /-- a waiter blocked in the condition variable's queue, once a signal has woken it: resume from
  the queue and retake the mutex (`Cond.wake`) -/
  | condWake (c q : P)
  /-- a waiter woken spuriously, its wait begun at counter `v`: withdraw its record (`Cond.spur`),
  then retake the mutex -/
  | condSpur (c q : P) (v : BitVec 32)
  /-- then retake the mutex as `Mutex.lockByKind` does; also the retry of a relock that blocked
  (`Cond.wake`) -/
  | relock (c q : P)
  /-- then leave the mutex's users (`Cond.unuse`) -/
  | condUnuse (c q : P)
  /-- then leave the waiters, and return (`Cond.leave`) -/
  | condLeave (c : P)
  /-- an initialisation of the condition variable at `c`, which has zeroed its counter and its
  count: withdraw its record, and return (`Cond.initRecord`) -/
  | condInitRecord (c : P)
  /-- a destruction of the condition variable at `c`, which has marked its count of waiters and
  found none counted: mark its counter, and return (`Cond.destroyCounter`) -/
  | condCounter (c : P)
  /-- a destruction of the condition variable at `c`, which has marked its count of waiters and
  found threads counted: mark its counter (`Cond.destroyBusy`) -/
  | condBusy (c : P)
  /-- then decide by the latest waiter's record against the counter `old` it read
  (`Cond.blocked`) -/
  | condBlocked (c : P) (old : BitVec 32)
  /-- a guard's acquisition about to read the done byte (`Guard.check`) -/
  | guardCheck (g : P)
  /-- or to claim the guard with the thread's owner word (`Guard.claim`) -/
  | guardClaim (g : P)

end FVM.SyncObjects
