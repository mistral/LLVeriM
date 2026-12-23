import FVM.Libraries.SyncObjects.Atomics
import FVM.Libraries.Concurrency.Pool.Tid

/-!
# POSIX's and the C ABI's objects: what an instance supplies

The objects of POSIX threads (the mutex, the condition variable) and the C++ ABI's one-time
initialisation guard are protocols over the atomic operations (`Atomics`,
`FVM/Libraries/SyncObjects/Atomics.lean`, which this module re-exports). For them an instance also
supplies (`SyncOps`):

* **Compare-exchange results** (`SyncOps.casRes`): the value a compare-exchange read and whether it
  wrote, decoded from the access's raw value only where the protocol uses it.
* **Wake-up reads** (`SyncOps.wordAt`): the word at a pointer read without an access, for the
  conditions a blocked thread waits on; `none` when there is no word there, so that a condition on
  it holds and the retried access meets the fault.
* **Names** (`SyncOps.tag`): an object's name as an integer, which a condition variable records
  for the mutex its waiters use.
* **Owner codes** (`SyncOps.owner`): the code of a thread in owner words, the language's own
  numbering, with no default.
* **Notes** (`SyncOps.note`, optional): what a call does to an object (`Note`: an initialisation,
  a use, a destruction), noted in a registry of initialised objects that the instance keeps, for
  the misuses an object's words cannot tell (`FVM/Libraries/SyncObjects/Registry.lean`). FVM's
  default keeps no registry (`SyncOps.defaultNote`).
* **Mutex kinds** (`SyncOps.mutexKind`, optional): the kind of each mutex (`MutexKind`), which
  decides what a relock, and an unlock or a condition wait by a thread that does not hold the
  mutex, do. FVM's default gives every mutex POSIX's default type (`SyncOps.defaultMutexKind`).
  A destruction asks only whether the mutex checks no owner (`SyncOps.checksNoOwner`, optional,
  read off the kind by default), which a language may answer for a type it gives no kind.
* **The layout** (`Layout`): where the instance's ABI puts the fields the protocols use beside an
  object's first word, and its `EBUSY`.
-/

namespace FVM.SyncObjects

open FVM FVM.Concurrency

/-- **The kinds of object a registry of initialised objects tells apart**
(`FVM/Libraries/SyncObjects/Registry.lean`): the mutex and the condition variable. -/
inductive ObjKind where
  /-- a mutex (`FVM/Libraries/SyncObjects/Mutex.lean`) -/
  | mutex
  /-- a condition variable (`FVM/Libraries/SyncObjects/Cond.lean`) -/
  | cond
  deriving DecidableEq, Repr, Inhabited

/-- **What a call does to an object**, as a registry of initialised objects notes it: initialises
it, uses it (a lock, an unlock, a wait, a signal), or destroys it. -/
inductive Note where
  /-- an initialisation -/
  | init
  /-- a use -/
  | use
  /-- a destruction -/
  | destroy
  deriving DecidableEq, Repr, Inhabited

/-- **What a registry of initialised objects saw of an object**, when the note is not undefined
behaviour (`Registry.note`). -/
inductive Seen where
  /-- it decided: an object it holds, or an initialisation of one it does not hold whose words are
  not all zero -/
  | known
  /-- an object it did not hold, whose words are all zero: a use or a destruction takes it as
  initialised statically, an initialisation as not; the instance's reading of such an object
  decides what follows (`noted`) -/
  | zero
  /-- it cannot tell, for the reason given: outside the model after the step's undefined behaviour
  (`noted`) -/
  | unknown (why : String)
  deriving DecidableEq, Repr

/-- **The kind of a mutex**: what a relock, and an unlock or a condition wait by a thread that does
not hold the mutex, do, as POSIX's mutex types that are not robust answer them
(`pthread_mutex_lock`'s table, set by `pthread_mutexattr_settype`, and `pthread_cond_wait`'s
`EPERM`), and as glibc runs its adaptive type, which POSIX does not name (`unchecked`). The
language gives each mutex's kind (`SyncOps.mutexKind`); FVM's default is `posixDefault` for every
mutex (`SyncOps.defaultMutexKind`). A trylock by the holder answers `EBUSY` under every kind
(`Mutex.trylock`), as POSIX's trylock does on a mutex "currently locked (by any thread, including
the current thread)". -/
inductive MutexKind where
  /-- POSIX's default type (`PTHREAD_MUTEX_DEFAULT`): a relock and such an unlock are undefined
  behaviour, which covers every answer POSIX allows the type, and so is such a wait. Named for
  POSIX, not for FVM's default reading (`SyncOps.defaultMutexKind`), which gives it to every mutex. -/
  | posixDefault
  /-- `PTHREAD_MUTEX_NORMAL`, which detects no deadlock: a relock blocks as on a mutex another
  thread holds, for good, since only the thread itself could release it, short of a misuse such as
  an initialisation of the held mutex; such an unlock, and such a wait, are undefined behaviour -/
  | normal
  /-- `PTHREAD_MUTEX_ERRORCHECK`: a relock returns `edeadlk`, and such an unlock, of a free mutex
  too, returns `eperm` and leaves the mutex as it was, as does such a wait, before it begins
  (`Cond.waitStatus`); the two error numbers, POSIX's `EDEADLK` and `EPERM`, are the instance's -/
  | errorcheck (edeadlk eperm : BitVec 32)
  /-- a mutex that checks no owner, as glibc 2.35 runs its adaptive type
  (`PTHREAD_MUTEX_ADAPTIVE_NP`, `PTHREAD_ADAPTIVE_MUTEX_INITIALIZER_NP`), an extension that POSIX
  does not name: glibc 2.35's answers, where POSIX leaves a use undefined and glibc answers too,
  but for two deviations from glibc, named here. glibc runs its normal type with the same unlock, trylock and condition wait
  (`nptl/pthread_mutex_unlock.c:57-72, 92-94`, `nptl/pthread_mutex_trylock.c:69-81`), and with a
  lock that differs only by the adaptive type's spin before it blocks
  (`nptl/pthread_mutex_lock.c:136-153`), so a language may give glibc's normal type this kind too,
  where POSIX's table leaves an unlock by a thread that does not own a normal mutex undefined: such
  a language reads glibc's code instead. `normal` stays POSIX's reading of that type.

  Beside the lock word, the kind uses glibc's two fields (`Layout.owner`, `Layout.holders`): the
  **owner field**, which a lock asserts clear once it has taken the lock word and then sets, and
  which every release clears (`nptl/pthread_mutex_lock.c:155, 170`,
  `nptl/pthread_mutex_unlock.c:62`); and the **count of holders**, unsigned, which a lock and a
  trylock add one to, an unlock takes one from, and `pthread_mutex_destroy` reads
  (`nptl/pthread_mutex_lock.c:171-172`, `nptl/pthread_mutex_destroy.c:31-34`). glibc reads and
  writes both with plain accesses, and its `++` and `--` with one memory add or subtract without
  `lock`, a read-modify-write that is not atomic, which another thread's write can split. The
  protocols make each access a `relaxed` access of its own step, an update a load and a store, in
  the order Ubuntu 22.04's build of glibc 2.35 (`libc6` `2.35-0ubuntu3`, amd64) runs them, which in
  the unlock and the trylock puts the count before the owner field, the source the other way.

  Every call is glibc's but for two deviations, named below: this kind is glibc's adaptive type as
  glibc's code runs it, so where POSIX leaves a use undefined and glibc answers, FVM gives glibc's
  answer. A relock blocks until another thread's unlock or condition wait releases the lock word, as glibc's
  futex wait ends at any unlock (`nptl/pthread_mutex_lock.c:145`), and for good when none comes. An
  unlock by a thread that does not hold the mutex, free or held by another thread, releases it and
  returns `0`, with no check, as glibc does where POSIX's table, which names four types only, is
  silent. A condition wait by such a thread runs as glibc's does, its release clearing the owner
  field and leaving the count, its retake asserting and setting the owner field and leaving the
  count (`nptl/pthread_cond_wait.c:419, 607`, `nptl/pthread_mutex_cond_lock.c:20`), where POSIX's
  `pthread_cond_wait` leaves a wait by a thread that does not hold the mutex undefined for every
  mutex but an error-checking or robust one, this type included. A destruction reads the count
  alone: not `0`, it returns `EBUSY` and writes nothing; `0`, it destroys the mutex and returns
  `0`, whether the mutex is locked or a condition wait uses it
  (`nptl/pthread_mutex_destroy.c:31-41`), where POSIX leaves the destruction of a locked mutex, or
  of one that a condition wait of another thread uses, undefined (a holder's lock or wait counts,
  a wait by a thread that does not hold the mutex does not). So a free mutex's count left one below
  its holders by such an unlock makes a destruction of it return `EBUSY` and leave it usable, and
  the next lock brings the count of the locked mutex to `0`, so that a destruction destroys it; a
  release whose clear comes before another call's record of the owner, and whose exchange comes
  after that call's compare-exchange, sets the owner field on a free lock word, and the next lock
  to take the word aborts the program (`SyncErr.abort`, `Mutex.ownerCheck`); two threads that both
  believe they hold the mutex may lose an update of the count.

  The two deviations from glibc. Any use of a destroyed mutex is undefined behaviour, as for every
  kind, where glibc answers `EINVAL` at a lock, a trylock, an unlock or a condition wait's release,
  and `0` at a second destruction: its destruction marks the kind field, which every call reads
  first (`nptl/pthread_mutex_destroy.c:36-39`, `nptl/pthread_mutex_lock.c:84-86, 600-602`,
  `nptl/pthread_mutex_unlock.c:355-357`), and its comment calls such a use undefined. FVM marks the
  lock word instead, so a thread blocked on a locked mutex that is destroyed wakes and meets the
  mark, where in glibc it stays blocked. And a condition wait whose check of the condition
  variable's binding finds another mutex's name, or none yet, ends outside the model (`Cond.bind`),
  where glibc, whose condition variable records no mutex, runs it. -/
  | unchecked
  deriving DecidableEq, Repr

/-- **FVM's default for the notes** (`SyncOps.note`): no registry of initialised objects; every note
answers `none`, and the protocols take an object's words at face value. -/
def SyncOps.defaultNote {ε σ E P : Type} :
    String → Note → ObjKind → P → SemM ε σ E (Option Seen) :=
  fun _ _ _ _ => pure none

/-- **FVM's default for the mutex kinds** (`SyncOps.mutexKind`): POSIX's default type for every
mutex, under which the calls are the library's with one kind (`Mutex.lockThen_posixDefault`,
`Mutex.unlockStatus_posixDefault`, `Cond.waitStatus_posixDefault`). -/
def SyncOps.defaultMutexKind {ε σ E P : Type} : P → SemM ε σ E MutexKind :=
  fun _ => pure .posixDefault

/-- **What an instance supplies to run POSIX's and the C ABI's objects**: the atomic operations
(`Atomics`), and, for the objects, a compare-exchange's result, the wake-up reads, the objects'
names, the owner code of a thread, the notes on a registry of initialised objects and the mutex
kinds. -/
structure SyncOps (ε σ E μ P V : Type) extends Atomics ε σ E μ P V where
  /-- the value a compare-exchange read, and whether it wrote -/
  casRes (w : Nat) : V → SemM ε σ E (BitVec w × Bool)
  /-- the `w`-bit word at a pointer of the shared memory, read without an access: `none` when there
  is none -/
  wordAt (w : Nat) : μ → P → Option Nat
  /-- the name of the object at a pointer: two objects have one name only if they are one -/
  tag : P → SemM ε σ E (BitVec 64)
  /-- **the code of a thread in owner words**: a mutex's lock word and a guard's claim hold
  `ownerWord (owner i)` while thread `i` holds them (`ownerWord?`). The language numbers its
  threads as it chooses, by a function of the id: the code of the id (`Tid.enc`), which runs out at
  a depth of seven, or a numbering that spends fewer bits per level. Two threads with one code are
  one owner to the protocols (a relock, an unlock's owner check); a code that does not fit is
  outside the model (`ownerWord?`). No default: the numbering is the language's. -/
  owner : Tid → Nat
  /-- **note what a call (named by the first argument) does to the object at a pointer**, in the
  instance's registry of initialised objects (`FVM/Libraries/SyncObjects/Registry.lean`): the
  registry's undefined behaviour thrown, else what it saw; `none` when the instance keeps no
  registry, whose protocols then take the object's words at face value. FVM's default keeps none
  (`SyncOps.defaultNote`). -/
  note : String → Note → ObjKind → P → SemM ε σ E (Option Seen) := SyncOps.defaultNote
  /-- **the kind of the mutex at a pointer** (`MutexKind`), read with no access where a step needs
  it: at a lock that finds the thread's own owner word (`Mutex.relock`), before the access of a lock
  by kind, an unlock that returns a status or the first access of a condition wait
  (`Mutex.lockByKind`, `Mutex.unlockStatus`, `Cond.waitStatus`), after the access
  of an initialisation or a trylock that took the mutex (`Mutex.init`, `Mutex.trylock`), and in a
  condition wait's steps that use the mutex (`Cond.bind`, `Cond.use`, `Cond.release`). FVM's
  default gives every mutex POSIX's default type (`SyncOps.defaultMutexKind`). -/
  mutexKind : P → SemM ε σ E MutexKind := SyncOps.defaultMutexKind
  /-- **whether the mutex at a pointer checks no owner** (`MutexKind.unchecked`), read with no
  access where a step needs only that: a destruction (`Mutex.destroy`), whose steps are those of
  every other kind. A language may answer it for a mutex of a type it gives no kind, such as glibc's
  recursive type, whose destruction is the common one (`false`), where its `mutexKind` refuses the
  type. FVM's default reads the kind (`mutexKind`); an instance made by `{ B with mutexKind := … }`
  keeps `B`'s answer here, so it sets both. -/
  checksNoOwner : P → SemM ε σ E Bool := fun q => do return (← mutexKind q) == .unchecked

/-- **A `SyncOps` as its atomic operations** (`SyncOps.toAtomics`), where Lean inserts coercions:
a declaration typed `Atomics`, or `(A : Atomics …)` written out. Unification does not insert it at
an argument such as `QueueOps.loadOf A`: write `QueueOps.loadOf A.toAtomics`, or
`QueueOps.loadOf (A : Atomics …)`. -/
instance {ε σ E μ P V : Type} : CoeOut (SyncOps ε σ E μ P V) (Atomics ε σ E μ P V) :=
  ⟨SyncOps.toAtomics⟩

/-- **Where an instance's ABI puts the fields** the protocols use beside an object's first word
(the mutex's lock word, the condition variable's counter, the guard's done byte), and its error
number for a mutex held. An instance's layout meets the requirements stated on `waiters`,
`users` and `holders`. -/
structure Layout (P : Type) where
  /-- a guard's claim: the `32`-bit owner word of the thread initialising its object -/
  claim : P → P
  /-- a condition variable's `32`-bit count of waiting threads. **Required**: it lies inside the
  `64`-bit word at the object's first word, beside the counter, so that an initialisation's one
  `64`-bit store of `0` at the object (`Cond.init`) zeroes it too. -/
  waiters : P → P
  /-- the `64`-bit name of the mutex a condition variable's waiters use -/
  bound : P → P
  /-- a mutex's `32`-bit count of the condition waits that use it. **Required**: it lies inside
  the `64`-bit word at the object's first word, beside the lock word, so that `Mutex.init`'s one
  `64`-bit store of `0` at the object zeroes it too. -/
  users : P → P
  /-- a mutex's `32`-bit owner field, glibc's (`MutexKind.unchecked`): `0`, or the
  owner word of the thread that took the mutex last, which only a mutex that checks no owner reads
  or writes -/
  owner : P → P
  /-- a mutex's `32`-bit count of holders, glibc's (`MutexKind.unchecked`), unsigned,
  which only a mutex that checks no owner reads or writes. **Required**: it lies inside the `64`-bit
  word at the owner field, so that one `64`-bit store of `0` there zeroes both
  (`Mutex.initFields`), as glibc's initialisation zeroes the whole object
  (`nptl/pthread_mutex_init.c:89`); glibc's x86-64 layout puts them at the object's bytes `8` and
  `12`. -/
  holders : P → P
  /-- `EBUSY`: `trylock` of a mutex held, and a destruction of a mutex that checks no owner whose
  count of holders is not `0` (`Mutex.destroy`) -/
  ebusy : BitVec 32
  /-- a condition variable's `32`-bit record of the counter at which the latest waiter's wait began
  (`Cond.mark`), or `1` (`Cond.withdrawn`) once a waiter of that value woke spuriously
  (`Cond.spur`) or an initialisation withdrew it (`Cond.initRecord`): what tells a waiter blocked,
  or about to block (`Cond.clash`, `Cond.blocked`) -/
  marked : P → P

end FVM.SyncObjects
