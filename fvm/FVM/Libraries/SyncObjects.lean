import FVM.Libraries.SyncObjects.Atomics
import FVM.Libraries.SyncObjects.Ops
import FVM.Libraries.SyncObjects.Registry
import FVM.Libraries.SyncObjects.Owner
import FVM.Libraries.SyncObjects.Lock
import FVM.Libraries.SyncObjects.Step
import FVM.Libraries.SyncObjects.Mutex
import FVM.Libraries.SyncObjects.Cond
import FVM.Libraries.SyncObjects.Guard
import FVM.Libraries.SyncObjects.Run
import FVM.Libraries.SyncObjects.Logic
import FVM.Libraries.SyncObjects.WaitQueue
import FVM.Libraries.SyncObjects.QueueLogic
import FVM.Libraries.SyncObjects.QueueRaces
import FVM.Libraries.SyncObjects.Allocator
import FVM.Libraries.SyncObjects.Unfold

/-!
# SyncObjects: synchronisation objects over atomic operations

A library over the core's effects and memory layers, the concurrency libraries `Concurrency.Pool`
and `Concurrency.PoolLogic`, the Memory library `Memory.WeakModels` for C11's orderings, the Memory
library `Memory.Races` for its clock pass, in which the wait queue's ghost updates order the queue
events, and the Memory library `Memory.Binding` for its judgement of address reuse; the core does
not import it. It holds the blocking synchronisation objects of POSIX threads (the mutex, of three
of POSIX's types and glibc's adaptive type, and the condition variable), the C++ ABI's guard of
one-time initialisation (Itanium C++ ABI §3.3.3), and a wait queue for waiting until a word changes
(WebAssembly's `wait` and `notify`, the futex, C++20's atomic waits), as protocols over the atomic
operations, and for the wait queue the queue operations, an instance supplies, with the mutex's
invariant and the wait queue's steps in the pool's program logic, and a registry of initialised
objects, by which an instance decides most of the misuses of a mutex or a condition variable that
the object's words cannot tell. It also holds the C and C++ runtime's rule for reusing heap storage,
the allocator's synchronisation, as a reuse rule of `Memory.Binding`'s judgement of address reuse.

* `FVM/Libraries/SyncObjects/Atomics.lean`: the generic interface, protocols over atomic operations:
  the accesses (`Access`), what an instance runs them with (`Atomics`), the errors (`SyncErr`); the
  wait queue needs only this part.
* `FVM/Libraries/SyncObjects/Ops.lean`: POSIX's and the C ABI's objects: what an instance supplies
  to run them (`SyncOps`: the accesses, a compare-exchange's result, the wake-up reads, the
  objects' names, the owner code of a thread, the notes, the mutex kinds), the layout (`Layout`);
  it imports `Atomics`.
* `FVM/Libraries/SyncObjects/Owner.lean`: owner words.
* `FVM/Libraries/SyncObjects/Step.lean`: a blocking call between two of its steps (`SyncStep`).
* `FVM/Libraries/SyncObjects/Mutex.lean`, `Cond.lean`, `Guard.lean`: the protocols, each step at
  most one access.
* `FVM/Libraries/SyncObjects/Registry.lean`: a registry of initialised objects (`Registry.note`),
  which an instance keeps to decide most of the uses POSIX makes undefined that an object's words
  cannot tell (an initialisation of an initialised object, a use of one never initialised, of a
  copy or of a destroyed one), and a call's step noted in it (`noted`).
* `FVM/Libraries/SyncObjects/Run.lean`: a blocking call's next step (`SyncStep.run`), what every
  step ends in (`*_rets`) and reads of the oracles (`*_tickRead`).
* `FVM/Libraries/SyncObjects/Lock.lean`: the lock resource over a word points-to.
* `FVM/Libraries/SyncObjects/Logic.lean`: what the lock's accesses must do (`Mutex.Spec`), and the
  triples of taking and releasing the lock.
* `FVM/Libraries/SyncObjects/WaitQueue.lean`: the wait queue: its parameters (`QueueParams`), its
  state and transitions (`QueueState`, `QueueStep`), what an instance supplies (`QueueOps`), and
  its protocol (`WaitQueue.wait`, `WaitQueue.resume`, `WaitQueue.notify`).
* `FVM/Libraries/SyncObjects/QueueLogic.lean`: what the queue's operations must do
  (`QueueOps.Spec`, `QueueOps.LoadSpec`), and the triples of the wait queue's steps.
* `FVM/Libraries/SyncObjects/QueueRaces.lean`: the wait queue's ghost updates in the clock pass,
  exactly the queue's own order: chained in run order (`QueueRaces.ghost_chain`), and nothing else
  (`QueueRaces.hbPairs_chainAccs`).
* `FVM/Libraries/SyncObjects/Unfold.lean`: the protocols' unfold set (`sync_unfold`), by which a
  language proves a property of its thread step without listing the library's definitions, and the
  rule of `WaitQueue.pick` over any closed property (`WaitQueue.pick_closed`).
* `FVM/Libraries/SyncObjects/Allocator.lean`: the allocator's synchronisation (C11 7.22.3p2, C++
  [new.delete.dataraces]), the rule that judges the reuse of heap storage (`allocatorRule`, a
  `FVM.Memory.Binding.ReuseRule`).

**Credits.** The objects and their undefined behaviour are those of POSIX threads (`pthread_mutex_t`
with the default, normal and error-checking types, `pthread_cond_t`), of glibc 2.35's adaptive mutex
(`PTHREAD_MUTEX_ADAPTIVE_NP`), whose code is its specification, and of the Itanium C++ ABI's guard
(§3.3.3), with C++'s rule on a recursive initialisation (C++20 [stmt.dcl]/4, C++23
[stmt.dcl]/3); the wait queue's rules are WebAssembly's threads proposal's, the futex's and C++20's
([atomics.wait]); the allocator's synchronisation is C11's (7.22.3p2) and C++20's
([new.delete.dataraces]); the library models them as their specification (docs: credits,
"Synchronisation objects").
-/
