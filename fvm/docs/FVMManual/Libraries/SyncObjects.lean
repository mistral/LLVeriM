import VersoManual
import FVM.Core
import FVM.Libraries.SyncObjects
import FVM.Tests.SyncObjects.Toy

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Synchronisation objects" =>
%%%
tag := "sync-objects"
%%%

Languages with threads share a few blocking objects: a mutex, which one thread at a time holds; a
condition variable, on which a thread waits until another signals it; a guard, which makes a
one-time initialisation run once; and a wait queue, in which a thread that finds a word of memory at
the value it expects sleeps until another thread wakes it. Without a common definition, each
language would define them again, with the misuses its standard leaves undefined, and prove the same
lock invariant again. This library gives them once, for any language, as _synchronisation objects_
(the field's usual term is synchronisation primitives). It also gives the rule by which the runtime
of C and C++ reuses heap storage, for a language whose heap is theirs. It builds on these parts of
FVM, none of which imports it:

- the core's {ref "effects-layer"}[effects layer], for the monad that runs each step; its
  {ref "choice-layer"}[choice layer], for the internal choices by which a condition wait may return
  with no signal and a notify picks whom it wakes; and its {ref "memory-layer"}[memory layer], for
  resources, the lock's invariant;
- two Concurrency libraries: the {ref "pool-layer"}[pool], for threads, atomic steps and blocking,
  and the {ref "pool-logic"}[pool logic], for proofs over every interleaving;
- three Memory libraries: {ref "graph-models"}[Weak memory models], for the orderings of C11, the
  2011 ISO C standard; {ref "races"}[Races along a run], whose clock pass finds a run's races and
  orders the wait queue's events where the queue's rules ask; and {ref "bindings"}[Bindings], whose
  judgement of address reuse takes the rule for heap storage.

The objects follow their specifications. POSIX, the Portable Operating System Interface standardised
as IEEE Std 1003.1, defines the mutex and the condition variable in its threads interface. The
Itanium C++ ABI, the binary interface for C++ first written for the Itanium processor and now that
of most Unix-like platforms, defines the guard of a static variable's initialisation. The wait queue
takes its rules from three sources: WebAssembly's threads proposal, which adds shared memory to
WebAssembly, the W3C's portable binary instruction format (the instructions `memory.atomic.wait32`,
`wait64` and `notify`); the futex, the fast user-space mutex of the Linux kernel, a system call that
waits on a word or wakes its waiters; and the atomic waits of C++20, the 2020 ISO C++ standard
(`atomic::wait`, `notify_one`, `notify_all`). The rule for reusing heap storage is that of C11 and
C++20 for the storage of the allocation functions, such as `malloc` and `free`: a deallocation
synchronises with every later allocation of all or part of its storage in C11, and happens before
the next one in C++20.

:::table +header
*
  * part
  * what it gives
*
  * {ref "sync-objects-what-a-language-supplies"}[What a language supplies]
  * the accesses the language runs as its own, the queues' and the objects' operations, their
    layout, and what it owes
*
  * {ref "sync-objects-what-it-offers"}[What it offers]
  * the calls, the continuations each takes, and how each ends; the allocator's rule; a call's
    first step noted in a registry of initialised objects
*
  * {ref "sync-objects-a-shared-counter-under-a-mutex"}[A shared counter under a mutex]
  * the example of use: a small language wired to the mutex, its tests, and what a weak memory
    model must give
*
  * {ref "sync-objects-what-it-guarantees"}[What it guarantees]
  * the undefined behaviour each object reports; what each step of a blocking call can do; what the
    wait queue's transitions do; the proofs of taking and releasing the mutex, and of the wait
    queue's steps; what makes the allocator's rule a rule for reusing storage; what they assume
*
  * {ref "sync-objects-limits-of-the-objects"}[Limits]
  * the misuses missed or found late, where the objects differ from POSIX and the wait queue from
    its specifications, and what the proofs and the run do not cover
*
  * {ref "sync-objects-how-it-works"}[How it works]
  * a word that records which thread holds the mutex, with glibc's fields beside it for a mutex that
    checks no owner, a queue that a condition wait enters as it
    releases the mutex, so that no wake-up is lost and a signal wakes one waiter, a registry of
    initialised objects, for the misuses that the objects' words cannot show, an initialisation
    claimed by one thread, a queue that a wait enters in the step that reads its word, and a reuse
    of heap storage justified by a read of its end
*
  * {ref "sync-objects-reference"}[Reference]
  * a section per module: its declarations, each call's access and undefined behaviour; the tests
:::

```lean -show
namespace SyncObjectsChapter

open FVM FVM.Concurrency FVM.SyncObjects

variable {ε σ E μ P V σ' C R : Type}
```

# What a language supplies
%%%
tag := "sync-objects-what-a-language-supplies"
%%%

A step of the pool is atomic: no other thread runs during it ({ref "pool-layer-atomic-steps"}[Atomic
steps]). A call that made two accesses to shared memory in one step would lose the interleavings
between them, such as a signal that falls between a condition wait's check and its sleep. So the
objects' calls are _protocols_ over accesses: each step of one makes at most one access, and a call
that needs several, such as a condition wait, makes one per step. The wait queue's read, with the
updates that order it, is the one exception, for a reason that
{ref "sync-objects-the-wait-queue"}[The wait queue] gives.

The access is data: the protocol names it, and the language runs it as one of its own operations,
in one step. An access made by the library itself would be invisible to the model that judges the
language's runs ({ref "pool-layer-models-of-runs"}[Models of runs]). So the language supplies the
operations that run the accesses, and what only it can know of its objects: where the platform puts
their fields, how it numbers its threads, where it keeps the waiters. The accesses and the objects'
operations are over six types: the errors `ε`, the thread's state `σ` and the events `E` of the
semantic monad in which a step runs ({ref "effects-layer-the-semantic-monad"}[The semantic monad]),
the shared memory `μ` that the pool keeps, the pointers `P`, and the language's values `V`; the
queues' operations take keys `K` in place of `V`, and the layout only `P`. Which object asks for
which piece:

:::table +header
*
  * piece
  * asked by
*
  * the accesses
  * the mutex, the condition variable and the guard; the wait queue only to build its read or
    prove where its ghost updates fall
*
  * the errors
  * the mutex, the condition variable and the guard
*
  * the queues' operations
  * the wait queue and the condition variable
*
  * the wait queue's rules
  * the wait queue
*
  * the objects' operations, and the layout
  * the mutex, the condition variable and the guard
*
  * a view of block liveness and the heap blocks
  * the allocator's rule
:::

*The accesses.* {name}`FVM.SyncObjects.Atomics` is the generic interface through which the mutex,
the condition variable and the guard run their accesses, and from which the wait queue's read may be
built. It runs an access ({name}`FVM.SyncObjects.Access`), a compare-exchange, a read-modify-write,
a load or a store of a `w`-bit word at a pointer, with orderings of C11 (the library Weak memory
models, {ref "graph-models-the-orderings-of-c11"}[The orderings of C11]), and returns the value
read. And it decodes a value as a `w`-bit integer, since a value need not be a word. That is all the
wait queue's read uses; what the other objects ask beyond it is in their operations (*The
objects' operations*).

*The language decides what an access does.* The library never reads an ordering. It hands each
access, orderings included, to the instance, which runs it at its own counterpart of each ordering,
so the language's operations, and the model that judges its runs, decide what the access reads and
what it makes visible. The mutex, the condition variable and the guard use three of the five
orderings of C11, and plain stores to initialise: `acquire` where a thread takes what another handed
over, as a lock does; `release` where it hands over, as an unlock and a signal do; and `relaxed`
where an access orders nothing, as the updates of the counts do. The Reference gives each access's
ordering. None both takes and hands over, so none is acquire-release, and none is sequentially
consistent: a mutex is handed on by a release that an acquire reads, with no need of the one total
order across objects that sequential consistency adds. The wait queue's read takes its caller's
ordering, and under `sync` its ghost updates are sequentially consistent. What a weak memory model
must give is in the running example ({ref "sync-objects-a-shared-counter-under-a-mutex"}[A shared
counter under a mutex]).

*The errors.* An instance of the type class {name}`FVM.SyncObjects.SyncErr` gives the language's
errors for the three ends that the objects raise: undefined behaviour; "outside the model", a case
that the library does not decide ({ref "memory-layer-error-kinds"}[Error kinds]); and an abnormal
end of the program, as C's `abort` ends it, which only a mutex that checks no owner raises, where
the assertion of the C library it follows fails
({ref "sync-objects-a-mutex-that-checks-no-owner"}[A mutex that checks no owner]). The last
defaults to "outside the model", so an instance whose language has no abnormal end of its own gives
none; one that has gives it there.

*The queues' operations.* The wait queue and the condition variable keep their waiters in queues,
which are no words of memory: a waiter that times out leaves from the middle of one. The language
keeps them in its shared memory, as data of its own, and supplies their operations,
{name}`FVM.SyncObjects.QueueOps`: the key of a word's queue, such as the word's address; the queues,
read and replaced inside a step with no access, and read off a shared memory for the condition on
which a blocked waiter waits; a _ghost update_ of a key; and the wait's read. A ghost update is an
access to the key's _ghost word_, which only the queue's events touch, so that the clock pass of the
library {ref "races"}[Races along a run], which judges a run by its accesses, sees the queue's
events ordered as they happen. The read is the language's because, under `sync` without
`syncOnMismatch` (below), whether ghost updates surround it depends on the value it finds, and the
first of them comes before it; the read may look at the word with no access first, as the instance
of the test module `FVM.Tests.SyncObjects.Queue` for that setting does
({ref "sync-objects-the-wait-queue"}[The wait queue]).

*The wait queue's rules.* A {name}`FVM.SyncObjects.QueueParams` holds four Booleans: whether a
notify wakes the oldest waiters first (`fifo`); whether a waiter may return with no notify, a
spurious wake-up (`spurious`); whether the queue's events are ordered by happens-before through
ghost updates (`sync`); and, under `sync`, whether a wait that finds another value is so ordered too
(`syncOnMismatch`), which the instance's read decides. WebAssembly's rules set all but `spurious`,
and those of the futex and of C++20 set `spurious` alone ({ref "sync-objects-the-wait-queue"}[The
wait queue] compares the three). The queue's calls take the rules and the operations, and a notify
the thread's counters, through which it reads its internal choices, but no accesses: a language that
uses the wait queue alone writes its accesses only to build its read from them, or to prove where
its ghost updates fall.

*The objects' operations.* The mutex, the condition variable and the guard take a
{name}`FVM.SyncObjects.SyncOps`, which extends the accesses with what only these objects need, so
that a language that uses the wait queue alone writes none of it. A `SyncOps` `A` gives its accesses
as {name}`FVM.SyncObjects.SyncOps.toAtomics`, a coercion that Lean inserts where a declaration's
type is `Atomics` or where the language writes `(A : Atomics …)`, but not at an argument such as
`QueueOps.loadOf A`: there the language writes `QueueOps.loadOf A.toAtomics`. It adds six things:

- *A compare-exchange's result* ({name FVM.SyncObjects.SyncOps.casRes}`casRes`): a value decoded as
  what a compare-exchange read and whether it wrote.
- *Wake-up reads* ({name FVM.SyncObjects.SyncOps.wordAt}`wordAt`): a word read with no access, for
  the conditions on which blocked threads wait, which the pool evaluates between steps, outside any
  access ({ref "pool-layer-waits"}[Waits]).
- *Names* ({name FVM.SyncObjects.SyncOps.tag}`tag`): an object's name, so that a condition variable
  can record the mutex that its waiters use.
- *The owner code* of a thread ({name FVM.SyncObjects.SyncOps.owner}`owner`), from which the objects
  record the thread that holds a mutex or claims a guard ({ref "sync-objects-the-mutex"}[The
  mutex]). Two threads with one code are one owner to the objects. The numbering is the
  language's, a function of the thread's id, and it has no default. The id's own code, which the
  pool computes from the thread's place in the spawn tree ({ref "pool-layer-thread-ids"}[Thread
  ids]), squares with each level of depth, so that it runs out of the 32-bit owner word early: every
  thread seven levels or more below the root has none, and so do some two levels below, such as
  `[0, 431]`, the first child of the root's thread of index 431; their calls that need an owner
  word are outside the model
  ({ref "sync-objects-limits-of-the-objects"}[Limits] gives the exact condition). A language whose
  threads may nest deep, or spawn many, numbers them with fewer bits per level.
- *The notes*, for a language that keeps a registry of initialised objects, which reports the
  misuses that an object's words cannot show, such as a second initialisation
  ({ref "sync-objects-the-registry-of-initialised-objects"}[The registry of initialised objects]).
  The default keeps no registry.
- *The mutex kinds*: the kind of the mutex at a pointer, one of POSIX's default, normal and
  error-checking types, or the adaptive type of glibc, the GNU C library, which checks no owner and
  keeps two fields of glibc's beside the lock word; they answer a relock, and
  an unlock or a condition wait by a thread that does not hold the mutex, differently
  ({ref "sync-objects-the-mutex"}[The mutex]). The default gives every mutex POSIX's default type.

The notes and the kinds are operations, not data, because, like an access, each runs in the
language's monad and reads the language's memory: POSIX sets a mutex's type when it initialises the
mutex, and the language reads it where it keeps it. Neither makes an access.

*The layout.* The library fixes each object's first word, at the object's pointer: a mutex's 32-bit
_lock word_, a condition variable's 32-bit counter, and a guard's done byte, the first byte of the
ABI's 64-bit guard. A {name}`FVM.SyncObjects.Layout` places the fields that the platform puts beside
it: a mutex's count of users, the condition waits that use it, and, for a mutex that checks no
owner, its owner field and its count of holders; a condition variable's count of waiters, the name
of the mutex that they use, and the waiter's record, which holds the counter's value when the
latest waiter began its wait; and a guard's claim, which records the thread that initialises the
guarded variable. It also gives POSIX's `EBUSY`, the status of a trylock of a held mutex and of a
destruction that a mutex that checks no owner refuses.

The condition variable keeps its waiters in a queue of the wait queue, at its key, under rules of
its own ({ref "sync-objects-the-condition-variable"}[The condition variable]), so a language that
uses it supplies the queues' operations too, but no rules; the condition variable never runs their
ghost update or their read.

*For the allocator's rule.* A language whose allocation functions reuse heap storage as C's do
already judges address reuse with the library Bindings, through a view of block liveness in the
labels of its runs' events ({ref "bindings-block-liveness"}[Block liveness]). It gives the
allocator's rule that view and a Boolean function that says which of its blocks are heap blocks, the
storage of its allocation functions. Each of its allocations must also read, before its allocation
event, the write that marked gone each earlier heap block whose storage it overlaps, even in the
thread that freed it: the rule rejects a reuse without that read
({ref "sync-objects-the-allocators-synchronisation"}[The allocator's synchronisation]).

*What no theorem checks.* The protocols rely on these facts of an instance, which no theorem of the
library proves of it; a theorem that needs part of one assumes it
({ref "sync-objects-what-the-guarantees-assume"}[What the guarantees assume]):

- *Counts in the first 64-bit word.* A mutex's count of users and a condition variable's count of
  waiters lie inside the 64-bit word at the object's pointer, so that an initialisation, which
  zeroes that word with one 64-bit store of `0`, zeroes the count too.
- *The count of holders beside the owner field.* A mutex's count of holders lies inside the 64-bit
  word at its owner field, so that the second store of an initialisation of a mutex that checks no
  owner, one more 64-bit store of `0`, zeroes both.
- *One store read whole.* Under a memory model in which a race is no error, such as WebAssembly's,
  a thread that has read one 32-bit part of a 64-bit store, such as an initialisation's, reads no
  older value of its other part; otherwise a wait may count itself on a count that an
  initialisation zeroed and read the counter from before it
  ({ref "sync-objects-limits-of-the-objects"}[Limits]).
- *Distinct names.* Two objects have one name only if they are one, or a wait with another mutex of
  the same name goes unreported.
- *Distinct owner codes.* Two threads have one owner code only if they are one, or each passes the
  other's owner check.
- *A condition variable's queue is its own.* The queue at a condition variable's key holds only
  that variable's waiters: no other condition variable and no wait of the wait queue uses the key.
  A signal wakes the waiters at its key, and a destruction or a wait with another mutex takes any
  waiter there for one blocked on the variable: undefined behaviour.
- *No access but the protocol's.* The decodings, names, notes and kinds, the reads and replacements
  of the queues, and whatever the language's step does around a call, its continuations included,
  make no access to shared memory, so that no interleaving is lost.
- *A compare-exchange that never fails spuriously.* One that finds the expected word writes: a lock
  that failed on a free word would block until the word changes, perhaps for good.
- *A word read with no access is what the accesses wrote.* So too are the queues read off the shared
  memory those that a step last replaced, and the words that a note reads: otherwise a blocked
  thread may not wake, or a registry may misjudge zeroed memory.
- *Ghost words left alone.* No access that the language's programs make touches a ghost word; only
  the ghost updates do.
- *Ghost words as the clock pass reads them.* The language's account of how locations meet and of
  which reads read no write ({ref "races-what-a-language-supplies"}[What a language supplies] in
  Races along a run) reads each ghost word in four ways: it overlaps itself; a location overlaps it
  exactly when it overlaps that location; it is its own exact location; and no read of it is marked
  as reading no write.

The guarantees' theorems ask more of an instance that wants them, such as what its accesses do to a
lock word; each such requirement is stated with its theorem in
{ref "sync-objects-what-it-guarantees"}[What it guarantees], and gathered in
{ref "sync-objects-what-the-guarantees-assume"}[What the guarantees assume].

# What it offers
%%%
tag := "sync-objects-what-it-offers"
%%%

The library offers its calls, each a protocol of one step or several. A protocol's step has the
type of a thread's step of the pool, `SemM ε σ E (Next σ' μ C R)`: a computation of the semantic
monad over the errors `ε`, the thread's state `σ` and its events `E`, whose result is the step's
end ({name}`FVM.Concurrency.Next`), over the shared memory `μ`, the controls `C` and the threads'
results `R`. `σ'` is the state a spawned thread starts in, `σ` in the pool; no protocol spawns, so
the library leaves it free.

A step ends in one of four ways: it goes on at a _control_, the language's record of where the
thread is; blocks on a condition over the shared memory, with a control to resume at; hands over to
a computation that the caller gives (`ret` or `fin`), ending as that computation ends; or raises an
error. The controls `C` are the language's, so a call takes from its caller the
_continuations_ that reach them:

- `ret`, from the call's 32-bit status to a step's computation: how the call returns, a lock once
  it holds the mutex;
- `k`, from a _call in progress_, a call of the mutex, the condition variable or the guard between
  two of its steps, to a control: where that call goes on;
- `retry`, a control: where a blocked lock resumes, usually one holding the call in progress
  `.lock q`, whose next step {name}`FVM.SyncObjects.SyncStep.run` runs
  ({ref "sync-objects-a-shared-counter-under-a-mutex"}[A shared counter under a mutex]);
- `taken`, a control: where the lock of a mutex that checks no owner goes on once it has taken the
  lock word, usually one holding the call in progress `.ownerCheck q .lock`, its next step;
- `fin`, a step's computation: how a guard's release or abort goes on.

The wait queue's wait takes three continuations over its two steps, two of them named as in the
list before: `retry`, again a control, and `ret`, with another type:

- `resume`, a control: where a thread whose wait blocked takes the wait's second step,
  {name}`FVM.SyncObjects.WaitQueue.resume`, once the pool wakes it;
- `retry`, for that second step: where it resumes if it blocks again, the control of that step
  itself, as `resume` is. It blocks again only when it runs before a notify has taken the
  thread out of the queue, in a wait that may not end without one; the pool never runs it so, but a
  language may ({ref "sync-objects-the-wait-queue"}[The wait queue]);
- `ret`, from how the wait ended ({name}`FVM.SyncObjects.WaitEnd`) to a step's computation, in place
  of a status.

Between two steps of the mutex, the condition variable or the guard, the language keeps the call in
progress in its control ({ref "sync-objects-a-blocking-call-between-its-steps"}[A blocking call
between its steps]), and runs the next step with {name}`FVM.SyncObjects.SyncStep.run`, which also
asks for the thread's counters ({name}`FVM.HasTicks`), since a condition wait takes an internal
choice; so does a signal, to choose whom it wakes. The wait queue's steps are no call in progress.

The table gives each call's explicit arguments in order: `A` the objects' operations, `L` the
layout, `i` the thread's id ({ref "pool-layer-thread-ids"}[Thread ids]), whose owner code `A`
gives, `q`, `c` and `g` the pointers of a mutex, a condition variable and a guard, `name`
the call's name, such as `pthread_cond_broadcast`, in the error messages of its first step, `Q` the
wait queue's operations, where the condition variables' queues lie, and `n?` how many waiters a
signal wakes, `some 1` for `pthread_cond_signal` and `none`, every one, for
`pthread_cond_broadcast`. The wait queue's calls take `Q` too, `pr` its rules, the thread's id `i`,
the read's width `w`, the pointer `q` of the word waited on, the read's ordering `o` and
expected value `x`, whether the wait may time out (`timed`), and how many waiters a notify asks to
wake (`n?`, `none` for all of them); a notify asks for the thread's counters too, to choose whom it
wakes in any order. The {ref "sync-objects-reference"}[Reference] lists each call's access and
undefined behaviour.

:::table +header
*
  * call
  * arguments
  * how it ends
*
  * {name}`FVM.SyncObjects.Mutex.init`
  * `A q k ret`
  * `ret 0`; for a mutex that checks no owner, `k`, and its second step `ret 0`
*
  * {name}`FVM.SyncObjects.Mutex.destroy`
  * `A L name q k ret`
  * `k`; its second step, `ret 0`; for a mutex that checks no owner, `ret` of the layout's `EBUSY`
    when it finds a holder counted, or else `k`, and its second step `ret 0`
*
  * {name}`FVM.SyncObjects.Mutex.lock`
  * `A i q ret retry`
  * `ret 0`, once the mutex is taken, after a block through the `ret` of
    {name FVM.SyncObjects.SyncStep.run}`SyncStep.run`; a relock as the mutex's kind says: an error,
    a block, or `ret` of the kind's `EDEADLK`
*
  * {name}`FVM.SyncObjects.Mutex.lockByKind`
  * `A i q ret retry taken`
  * as {name}`FVM.SyncObjects.Mutex.lock`; for a mutex that checks no owner, once it has taken the
    lock word, `taken`, and four more steps, the last `ret 0`
*
  * {name}`FVM.SyncObjects.Mutex.trylock`
  * `A L i q k ret`
  * `ret 0`, or `ret` of the layout's `EBUSY` when held, by the thread itself too; for a mutex that
    checks no owner, once taken, `k`, and three more steps, the last `ret 0`
*
  * {name}`FVM.SyncObjects.Mutex.unlockStatus`
  * `A L i q k ret`
  * `ret 0`, or `ret` of an error-checking mutex's `EPERM` when the thread does not hold it; for a
    mutex that checks no owner, `k`, and three more steps, the last `ret 0`
*
  * {name}`FVM.SyncObjects.Mutex.unlock`
  * `A i q`
  * returns `()` inside the caller's step, which goes on: the release that a condition wait makes,
    but with a mutex that checks no owner
*
  * {name}`FVM.SyncObjects.Cond.init`
  * `A c k`
  * `k`; its second step, `ret 0`
*
  * {name}`FVM.SyncObjects.Cond.signal`
  * `A Q name c n? ret`
  * `ret 0`
*
  * {name}`FVM.SyncObjects.Cond.destroy`
  * `A L name c k`
  * `k`; its second step, `ret 0`, or, with threads counted as waiting, `k` and a third step that
    raises an error
*
  * {name}`FVM.SyncObjects.Cond.wait`
  * `A L c q k`
  * `k`; its last step, `ret 0`
*
  * {name}`FVM.SyncObjects.Cond.waitStatus`
  * `A L i c q k ret`
  * as {name}`FVM.SyncObjects.Cond.wait`, after one more step for an error-checking mutex; or `ret`
    of an error-checking mutex's `EPERM` when the thread does not hold it
*
  * {name}`FVM.SyncObjects.Guard.check`
  * `A g k ret`
  * `ret 0`, initialised already; or `k`, then `ret 1`, to initialise, or `ret 0`
*
  * {name}`FVM.SyncObjects.Guard.release`
  * `A g fin`
  * `fin`
*
  * {name}`FVM.SyncObjects.Guard.abort`
  * `A L g fin`
  * `fin`
*
  * {name}`FVM.SyncObjects.SyncStep.run`
  * `A Q L i k ret s`
  * as the next step of the call in progress `s`
*
  * {name}`FVM.SyncObjects.WaitQueue.wait`
  * `Q pr i w q o x timed resume ret`
  * `ret .notEqual`; or a block, then the control `resume`
*
  * {name}`FVM.SyncObjects.WaitQueue.resume`
  * `Q pr i q timed retry ret`
  * `ret .woken` or `ret .left`; or a block again, then `retry`
*
  * {name}`FVM.SyncObjects.WaitQueue.notify`
  * `Q pr q n?`
  * returns how many it woke inside the caller's step, which goes on
:::

{name}`FVM.SyncObjects.Cond.signal` serves both signal and broadcast, which differ in the number of
waiters they wake, the call's own; the condition variable has no timed wait. A language's
`pthread_mutex_lock` is {name}`FVM.SyncObjects.Mutex.lockByKind`, which reads the mutex's kind and
is {name}`FVM.SyncObjects.Mutex.lock` at every kind but the one that checks no owner
({name}`FVM.SyncObjects.Mutex.lockByKind_of_ne`). Its `pthread_mutex_unlock` is
{name}`FVM.SyncObjects.Mutex.unlockStatus`, which reads the kind too;
{name}`FVM.SyncObjects.Mutex.unlock`, the release under the default and normal kinds, ends no step,
so a condition wait's step makes it and goes on. Its `pthread_cond_wait` is
{name}`FVM.SyncObjects.Cond.waitStatus`, which reads the kind as well: an error-checking mutex is
checked before the wait begins, and under the other kinds the call's first step is
{name}`FVM.SyncObjects.Cond.wait`'s.

The lock by kind and the steps that the mutex's calls gained in 0.6.0 are stable, since the step
of a blocking call (`SyncStep.run`) runs them; their lemmas are provisional: until a language relies
on them, a release may change them without an alias
({ref "building-a-language-keeping-in-step-with-fvm"}[Keeping in step with FVM]). They are the
lemmas of {name}`FVM.SyncObjects.Mutex.lockByKind`, of the steps on glibc's two fields and on a
destruction ({name FVM.SyncObjects.Mutex.initFields}`initFields`,
{name FVM.SyncObjects.Mutex.mark}`mark`,
{name FVM.SyncObjects.Mutex.markUnchecked}`markUnchecked`,
{name FVM.SyncObjects.Mutex.ownerCheck}`ownerCheck`,
{name FVM.SyncObjects.Mutex.ownerSet}`ownerSet`,
{name FVM.SyncObjects.Mutex.holdersRead}`holdersRead`,
{name FVM.SyncObjects.Mutex.holdersWrite}`holdersWrite`,
{name FVM.SyncObjects.Mutex.ownerClear}`ownerClear`,
{name FVM.SyncObjects.Mutex.releaseWord}`releaseWord`,
{name FVM.SyncObjects.Mutex.unlockRelease}`unlockRelease`) and of
{name}`FVM.SyncObjects.Cond.clear`, and of the cases of {name}`FVM.SyncObjects.SyncStep` that run
them.

Beside its calls, the library offers one rule, {name}`FVM.SyncObjects.allocatorRule`, built from the
view of block liveness and the heap blocks. It is a reuse rule of the library Bindings
({name}`FVM.Memory.Binding.ReuseRule`): the part of that library's judgement of address reuse that
decides the reuse of the blocks the rule names, here the heap blocks
({ref "bindings-block-liveness"}[Block liveness]). The language gives it to that judgement in place
of {name}`FVM.Memory.Binding.ReuseRule.accept`, the rule of a language whose runtime reuses no
storage. Its condition on a run's graph is {name}`FVM.SyncObjects.AllocatorSync`
({ref "sync-objects-the-allocators-synchronisation"}[The allocator's synchronisation]).

For a language that keeps a registry of initialised objects, the library also offers
{name}`FVM.SyncObjects.noted`, which wraps a call's first step with its note, and the registry's
verdict on a call, {name}`FVM.SyncObjects.Registry.note`, a pure function of the registry and the
call, which the language's note calls ({ref "sync-objects-the-registry-of-initialised-objects"}[The
registry of initialised objects]).

For proofs over its own steps, such as an invariant of its controls, a language unfolds the
protocols that a step runs. The library gathers them in one unfold set, the tactic `sync_unfold`
(module `FVM.Libraries.SyncObjects.Unfold`), a `simp only` over the set: the language writes
`sync_unfold`, then walks what is left, its own operations. A language whose instance depends on the
step, such as a queue keyed by the step, rewrites those arguments first,
`unfold step; simp only [keys]; sync_unfold`, not inside the set (`sync_unfold [keys]`): a
protocol's `if` whose condition mentions the instance keeps the form it had before the rewrite, and
`split` then fails on it. Its proofs name none of the library's definitions, so a protocol that
the library splits or adds breaks none of them, and the language states its rules about its own
operations in its own namespace, never in the library's. The notify's choice of whom it wakes,
{name}`FVM.SyncObjects.WaitQueue.pick`, is recursive and stays out of the set: one rule,
{name}`FVM.SyncObjects.WaitQueue.pick_closed`, gives it every property closed under the monad's
structure that holds of an internal choice, and the language instantiates that rule at its own.


# A shared counter under a mutex
%%%
tag := "sync-objects-a-shared-counter-under-a-mutex"
%%%

*Running example: a shared counter.* Two threads, whose owner codes are `0` and `1`, each take
the same mutex, load a counter, store it
plus one, and release the mutex. {ref "sync-objects-limits-of-the-objects"}[Limits] refers to it.

The test module `FVM.Tests.SyncObjects.Toy` wires the example to the library. Its small language
runs, in each thread, a list of the library's calls and of loads and stores of a register. Its
instance's shared memory holds a 32-bit word at each address, and the condition variables' queues,
and each access is one pool step, so the memory is sequentially consistent. A 64-bit access covers
two words, the one at its pointer as the low half and the next as the high half, and an 8-bit
access, the guard's done byte, reads or
writes the whole word at its pointer. A thread's control holds the operations left, the register,
and a call in progress, if any.

Here are the toy's operations, {name}`FVM.Tests.SyncObjects.Toy.A`, as the test module defines
them.
`rdW w q` and `wrW w q x` read and write the `w`-bit word at `q` as just said, and a value is a
pair: the word read (`0` for a store), and whether a compare-exchange wrote, `true` for the other
accesses.

```lean
open FVM.Tests.SyncObjects.Toy in
example : SyncOps Err St Nat Mem Nat (Nat × Bool) where
  acc a := match a with
    | .cas w q x y _ _ => do
      let v ← rdW w q
      if v = x.toNat then
        wrW w q y.toNat
        return (v, true)
      else return (v, false)
    | .rmw op w q x _ => do
      let v ← rdW w q
      let n : BitVec w := match op with
        | .xchg => x
        | .add => BitVec.ofNat w v + x
        | .sub => BitVec.ofNat w v - x
      wrW w q n.toNat
      return (v, true)
    | .load w q _ => do return (← rdW w q, true)
    | .store w q x _ => do
      wrW w q x.toNat
      return (0, true)
  int w v := pure (BitVec.ofNat w v.1)
  casRes w v := pure (BitVec.ofNat w v.1, v.2)
  wordAt w m q := some (word w m q)
  tag q := pure (BitVec.ofNat 64 q)
  owner t := t.enc
```

Notice that the toy ignores every ordering, that its decodings cannot fail, and that a thread's
owner code is the code of its id ({ref "pool-layer-thread-ids"}[Thread ids]); the toy keeps the
defaults of the notes and the kinds. Its errors,
{name}`FVM.Tests.SyncObjects.Toy.Err`, have one constructor for each error of
{name}`FVM.SyncObjects.SyncErr`, carrying the message, and its layout puts each field at the address
after the object's first word, except two of the condition variable's and two of the mutex's: the
name of the condition variable's mutex ({name FVM.SyncObjects.Layout.bound}`bound`), a 64-bit field
placed after the counter and its count, and its record of the latest waiter
({name FVM.SyncObjects.Layout.marked}`marked`), placed five addresses after the counter, past the
name; and the mutex's owner field and count of holders ({name FVM.SyncObjects.Layout.owner}`owner`,
{name FVM.SyncObjects.Layout.holders}`holders`), which only a mutex that checks no owner uses,
placed ten and eleven addresses after the lock word, past the words that the tests show:

```lean
open FVM.Tests.SyncObjects.Toy in
example : Lay =
    { claim := (· + 1), waiters := (· + 1), bound := (· + 2), users := (· + 1),
      owner := (· + 10), holders := (· + 11), ebusy := 16, marked := (· + 5) } :=
  rfl
```

So a mutex's count of users is the high half of the 64-bit word at its pointer, which
{name}`FVM.SyncObjects.Mutex.init` zeroes, its count of holders the high half of the 64-bit word at
its owner field, and an object is named by its address. Its queue operations,
{name}`FVM.Tests.SyncObjects.Toy.Q`, key a queue by its address and read and replace the queues in
the shared memory.

A thread's step ({name}`FVM.Tests.SyncObjects.Toy.step`) runs the call in progress, if any, or else
its next operation. The test module writes it once for any objects' operations `B`, as
{name}`FVM.Tests.SyncObjects.Toy.stepWith`, so that the tests of the mutex's kinds run it on
operations that give each mutex a kind; the toy's own step runs it on `A`. Here it is, as the test
module defines it:

```lean
open FVM.Tests.SyncObjects.Toy in
def stepWith (B : SyncOps Err St Nat Mem Nat (Nat × Bool)) (i : Tid) (c : Ctl) :
    M (Next St Mem Ctl Nat) :=
  let ret (c' : Ctl) (v : BitVec 32) : M (Next St Mem Ctl Nat) :=
    pure (.cont { c' with pend := none, r := v.toNat })
  match c.pend with
  | some s => SyncStep.run B Q Lay i (fun s => { c with pend := some s }) (ret c) s
  | none =>
    match c.ops with
    | [] => pure (.done c.r)
    | op :: ops =>
      let c' := { c with ops }
      match op with
      | .lock q =>
        Mutex.lockByKind B i q (ret c') { c' with pend := some (.lock q) }
          { c' with pend := some (.ownerCheck q .lock) }
      | .unlock q => Mutex.unlockStatus B Lay i q (fun s => { c' with pend := some s }) (ret c')
      | .trylock q => Mutex.trylock B Lay i q (fun s => { c' with pend := some s }) (ret c')
      | .destroy q =>
        Mutex.destroy B Lay "pthread_mutex_destroy" q (fun s => { c' with pend := some s }) (ret c')
      | .mutexInit q => Mutex.init B q (fun s => { c' with pend := some s }) (ret c')
      | .load x => do return .cont { c' with r := ← rd x }
      | .store x d => do
        wr x (c.r + d)
        pure (.cont c')
      | .waitWhile cv q x =>
        if c.r = 0 then
          let c'' := { c with ops := .load x :: op :: ops }
          Cond.waitStatus B Lay i cv q (fun s => { c'' with pend := some s }) (ret c'')
        else pure (.cont c')
      | .wait cv q =>
        Cond.waitStatus B Lay i cv q (fun s => { c' with pend := some s }) (ret c')
      | .signal cv => Cond.signal B Q "pthread_cond_signal" cv (some 1) (ret c')
      | .broadcast cv => Cond.signal B Q "pthread_cond_broadcast" cv none (ret c')
      | .condInit cv => Cond.init B cv fun s => { c' with pend := some s }
      | .condDestroy cv =>
        Cond.destroy B Lay "pthread_cond_destroy" cv fun s => { c' with pend := some s }
      | .guardAcquire g => Guard.check B g (fun s => { c' with pend := some s }) (ret c')
      | .guardReleaseIf g =>
        if c.r = 1 then Guard.release B g (pure (.cont c')) else pure (.cont c')

open FVM.Tests.SyncObjects.Toy in
def step (i : Tid) (c : Ctl) : M (Next St Mem Ctl Nat) := stepWith A i c
```

```lean -show
example : SyncObjectsChapter.stepWith = FVM.Tests.SyncObjects.Toy.stepWith := rfl
example : SyncObjectsChapter.step = FVM.Tests.SyncObjects.Toy.step := rfl
```

What to notice in it:

- *The call in progress.* When `c.pend` holds one, the step is
  `SyncStep.run B Q Lay i k (ret c) s`: the objects' operations, the queues' operations, the layout,
  the thread's id, a `k` that keeps the call in progress in the control, and `ret`.
- *Returning.* `ret c' v` goes on at `c'`, with no call in progress and the status `v` in the
  register.
- *A lock.* `ret` is `ret c'`, the next operation with the status in the register, and `retry` is
  `c'` with the call in progress `.lock q`: a blocked thread resumes there, and its next step
  retries the lock. `taken` is `c'` with the call in progress `.ownerCheck q .lock`, where a mutex
  that checks no owner goes on once its lock has taken the lock word; under the toy's kind, the
  default one, the lock is {name}`FVM.SyncObjects.Mutex.lock`, which never goes there
  ({name}`FVM.SyncObjects.Mutex.lockByKind_posixDefault`).
- *An unlock.* {name}`FVM.SyncObjects.Mutex.unlockStatus` returns its status through `ret`, as a
  trylock does, and keeps its call in progress through `k`, as a trylock and an initialisation do,
  for the later steps of a mutex that checks no owner. Under the toy's kind it is
  {name}`FVM.SyncObjects.Mutex.unlock`, then `ret 0`. That release has no continuation: it makes the
  step's one access and the owner check, then returns. It needs none because it never blocks and
  takes one step, and having none lets the caller's step do more after it, provided it makes no
  further access, as
  {name}`FVM.SyncObjects.Cond.release`, a step of a condition wait, does: it releases the mutex,
  then enters the condition variable's queue and blocks, or goes on at once when the wait returns
  with no signal ({ref "sync-objects-the-condition-variable"}[The condition variable]).
- *A signal and a broadcast.* Both are {name}`FVM.SyncObjects.Cond.signal`, the first asking to wake
  one waiter, `some 1`, the second every one, `none`.
- *A condition wait.* {name}`FVM.SyncObjects.Cond.waitStatus` takes `ret` as an unlock does, for an
  error-checking mutex that the thread does not hold, whose wait returns `EPERM` at once. Under the
  toy's kind it is {name}`FVM.SyncObjects.Cond.wait`, whose last step returns through the `ret` of
  {name}`FVM.SyncObjects.SyncStep.run`.
- *A condition wait in a loop.* `waitWhile cv q x` waits only while the register, the last value
  loaded, is `0`, and the control it gives the wait loads `x` again and runs `waitWhile` again: the
  usual loop around a condition wait, which may return before the fact it waits for holds.

A lock ends through `ret` on its first try and after a block alike. The call in progress is data
over pointers, `.lock q`, so it cannot hold a computation of the language's monad, and when the
retry takes the mutex, {name}`FVM.SyncObjects.SyncStep.run`, which has only `k` and `ret`, ends the
call through `ret 0`. A lock that took the mutex at once ends the same way, and an error-checking
mutex's relock returns its `EDEADLK` through the same `ret`.

The lock's access is `.cas 32 q 0 w .acquire .acquire`: from `0`, a free mutex's lock word, to `w`,
the thread's owner word, its owner code plus one ({name}`FVM.SyncObjects.ownerWord`).

One interleaving of the two threads:

1. Thread 0's compare-exchange finds `0` and writes its owner word, `1`.
2. Thread 1's compare-exchange finds `1`, not its own word `2`, and thread 1 blocks until the word
   is no longer `1`.
3. Thread 0 loads the counter and stores `1`; its release, an exchange of the word with `0`, reads
   `1`, its own word, and writes `0`.
4. Thread 1's condition holds; it retries, finds `0`, and takes the mutex.

Step 2 is a computation of {name}`FVM.SyncObjects.Mutex.lockThen`, the part of a lock after its
compare-exchange. Its arguments are the objects' operations `A`, the thread's owner word, the
pointer `q`, the word read, whether it wrote, `ret` and `retry`; its result ends the thread's step:

```lean
example [SyncErr ε] (A : SyncOps ε σ E μ P V) (q : P)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) (retry : C) :
    Mutex.lockThen A (ownerWord 1) q (ownerWord 0) false ret retry =
      pure (.block (.cond (fun m => A.wordAt 32 m q != some 1) retry)) :=
  rfl
```

Notice that the block is a value: the retry is another step, with an access of its own.

The test module explores every interleaving of the two threads. Each interleaving ends with both
threads done, the counter at `2` and the mutex free again; without the mutex, one ends with the
counter at `1`. These are checks run on the toy instance, not theorems. The toy's memory starts as
zeros and no thread initialises the mutex: a lock word of `0` reads as free
({ref "sync-objects-limits-of-the-objects"}[Limits]).

*Under a weak memory model.* A language whose memory is weaker than the toy's relies on its weak
memory model for the counter to reach `2`, and no theorem of the library says it does
({ref "sync-objects-limits-of-the-objects"}[Limits]). Under RC11, the repaired C11 model of the
library Weak memory models, three of its rules give it
({ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]):

- two updates cannot read the same write, so two compare-exchanges cannot both take the mutex from
  one `0`;
- a releasing write synchronises with an acquiring read that reads it: the second thread's
  compare-exchange, `acquire`, reads the `0` that the first thread's unlock, `release`, wrote, so
  the first thread's store of the counter happens before the second thread's load, and the two do
  not race;
- no event happens before an event that precedes it through communication edges: so the second
  load reads `1`, not the counter's first `0`, which the first store, happening before the load,
  has overwritten, and the second store follows the first, so the counter ends at `2`.

A language's model gives the same where it has these three rules, the second for its counterparts
of `acquire` and `release`.

# What it guarantees
%%%
tag := "sync-objects-what-it-guarantees"
%%%

A language relies on six guarantees: the undefined behaviour each object reports, what each step of
a blocking call can do, what the wait queue's transitions do to the queues, the triples of taking
and releasing the mutex, the triples of the wait queue's steps, and the two facts that make the
allocator's rule a reuse rule; what their theorems assume is in
{ref "sync-objects-what-the-guarantees-assume"}[What the guarantees assume]. The undefined behaviour
is what the protocols' definitions, and a registry's verdicts, raise: tests check some of it on the
toy instance, and no theorem states that a misuse is reported. The limits of all six follow
({ref "sync-objects-limits-of-the-objects"}[Limits]).

## Undefined behaviour reported
%%%
tag := "sync-objects-undefined-behaviour-reported"
%%%

The mutex, the condition variable and the guard report, as undefined behaviour of the run, some of
the misuses that POSIX, or for the guard the C++ standard, leaves undefined; the wait queue reports
none ({ref "sync-objects-limits-of-the-objects"}[Limits]):

- *the mutex:* locking a mutex the thread holds, for the default type; unlocking a mutex it does
  not hold, a free one included, for the default and normal kinds; destroying a locked mutex, or
  one that a condition wait uses, for the three kinds of POSIX's types
  ({ref "sync-objects-the-mutex"}[The mutex]); using a destroyed mutex, for every kind;
- *the condition variable:* waiting without holding a mutex of the default or normal kind, or
  with a destroyed mutex of the other two kinds; waiting with another mutex, unless the wait's own
  mutex checks no owner, or destroying the condition variable, while a waiter is in its queue, or
  while its latest waiter is blocked on it, or about to block, as the record of that waiter's start
  shows; waiting with another mutex, with the same exception, when that waiter was blocked, or about
  to block, as the wait began, or began after it and was about to block during it
  ({ref "sync-objects-the-condition-variable"}[The condition variable]); signalling, waiting on
  or destroying a destroyed condition variable; and destroying it during a wait, which the wait
  reports when it reads the counter after the destruction replaced it, at its read of the counter
  or, with another mutex, at its later one;
- *initialising an object in use:* a mutex that a thread holds, when the holder next unlocks it
  without having locked it again, unless that unlock is an error-checking mutex's, which returns
  `EPERM`, or that of a mutex that checks no owner; a mutex or a condition variable that a condition
  wait uses, when
  a waiter leaves its count ({ref "sync-objects-the-condition-variable"}[The condition variable]);
- *with a registry of initialised objects:* initialising a live mutex or condition variable again
  as the same kind, whatever its state; using or destroying one that no call initialised, or a copy
  at an address that no call initialised, unless its words are all zero; a call that begins on a
  destroyed one, other than an initialisation; and using or destroying one as the other kind
  ({ref "sync-objects-the-registry-of-initialised-objects"}[The registry of initialised objects]);
- *the guard:* a thread re-entering a static variable's declaration while it runs that variable's
  initialisation, a recursive initialisation.

Reporting a relock, and an unlock by a thread that does not hold the mutex, as undefined covers
every answer POSIX allows the default mutex type. That type may behave as one of "the three other
standard mutex types", which answer a relock with a deadlock, an error or a recursive lock, and
such an unlock with an error or undefined behaviour. Otherwise POSIX leaves both undefined, for a
mutex that is not robust, as here. The two other kinds answer as POSIX's types of their names: a
normal mutex's relock blocks for good, a deadlock that the run does not report, and its unlock by
another thread is undefined; an error-checking mutex returns an error number for both, the call's
status, which the run does not report either, and so does a condition wait by a thread that does
not hold it, before the wait begins.

The fourth kind, {name}`FVM.SyncObjects.MutexKind.unchecked`, is glibc's adaptive type
(`PTHREAD_MUTEX_ADAPTIVE_NP`), which POSIX does not name, so the code of glibc 2.35 is its only
specification, and that code checks no owner. The library runs every call of it as glibc does,
but for the two deviations at the end of this paragraph, with glibc's two fields beside the lock
word, so the misuses that glibc's code answers get its answers, not undefined behaviour: a relock
blocks until another thread's unlock or condition wait
releases the mutex, for good when none does; an unlock by a thread that does not hold the mutex
releases it and returns `0`, which POSIX's table of unlocks, naming four types only, does not
answer for this one; a condition wait by such a thread runs, which POSIX's `pthread_cond_wait`
leaves undefined for this type too; and a destruction reads glibc's count of holders alone,
returning `EBUSY` when it is not `0`, or else destroying the mutex, even locked or used by a wait.
What follows them is glibc's too: a later destruction of the free mutex may return `EBUSY` and
leave it usable, and a later lock may find glibc's owner field set and end the program abnormally
({ref "sync-objects-a-mutex-that-checks-no-owner"}[A mutex that checks no owner]). A language that
gives glibc's normal type this kind replaces POSIX's undefined behaviour, an unlock by a thread
that does not own a normal mutex, with these answers. Two deviations from glibc remain: using the
mutex once destroyed is undefined behaviour, as under every kind, where glibc answers `EINVAL`;
and a condition wait that ends outside the model (in the list that follows), where glibc runs it.
They are listed in {ref "sync-objects-limits-of-the-objects"}[Limits], and
{ref "sync-objects-a-mutex-that-checks-no-owner"}[A mutex that checks no owner] gives the reason
for each.

Beside undefined behaviour, the objects raise "outside the model" in five cases, and a registry
of initialised objects in two more, both after the step's own undefined behaviour:

- a thread that has no owner word, when it locks or unlocks a mutex, waits on a condition variable
  or claims a guard ({ref "sync-objects-the-mutex"}[The mutex]);
- a condition wait whose mutex checks no owner, when its check of the condition variable's binding
  finds another mutex's name, or none yet, which glibc runs
  ({ref "sync-objects-a-mutex-that-checks-no-owner"}[A mutex that checks no owner]);
- a wait with another mutex, or a destruction of the condition variable that finds waiters
  counted, when no waiter is in the queue and the record does not show the latest waiter blocked:
  POSIX defines the case when every waiter has been woken, and leaves it undefined when a waiter is
  about to block, such as one that has counted itself but not yet released its mutex; the library
  does not tell them apart ({ref "sync-objects-the-condition-variable"}[The condition variable]);
- a woken waiter that finds its condition variable destroyed when it returns, after it counted
  itself;
- a signal that wraps the condition variable's counter
  ({ref "sync-objects-limits-of-the-objects"}[Limits]);
- with a registry, an initialisation of one kind over a live object of the other, which the
  registry cannot tell, or a call that the language's note says it cannot tell;
- with a registry, a call on an object of zero words that no call initialised, when the language
  refuses such objects ({ref "sync-objects-the-registry-of-initialised-objects"}[The registry of
  initialised objects]).

The test module `FVM.Tests.SyncObjects.Toy` checks some of these reports on small programs
({ref "sync-objects-reference"}[Reference]).

## A blocking call between its steps
%%%
tag := "sync-objects-a-blocking-call-between-its-steps"
%%%

A lock that blocks, a destruction, a condition variable's initialisation, a condition wait, a
guard's acquisition and each call of a mutex that checks no owner make several accesses, one per
pool step, but, for that kind, a trylock that finds the mutex held and a destruction that finds a
holder counted, which make one; between two steps something must remember where the call is. The
library does not own the language's control (its frames, its registers, where the call returns), so
it cannot keep that itself.

A call in progress is therefore a value, a `SyncStep P` ({name}`FVM.SyncObjects.SyncStep`), that the
instance keeps in its control, beside what the call needs to return. Its cases name the call's
next step, its _pending step_: a lock to retry, each step of a destruction after the first, the
second step of a condition variable's initialisation, each step of a condition wait's call after
the first, each of the two steps of a guard's acquisition, and each later step of a call of a mutex
that checks no owner. {name}`FVM.SyncObjects.SyncStep.run` takes the next step, with the
continuations `k` and `ret`.

Two theorems say what a pending step can do. Each call has one of each kind for its first step,
with its own continuations in place of `k` and `ret`, but {name}`FVM.SyncObjects.Mutex.unlock` and
{name}`FVM.SyncObjects.Mutex.releaseWord`, which end no step, have only the second (the Reference
names examples):

- it goes on at a control that `k` gives, blocks on a condition that reads the shared memory only
  through `wordAt` ({name}`FVM.SyncObjects.Wake`) or, for a condition wait in its queue, only
  through the queues ({name}`FVM.SyncObjects.QueueOps.Wake`), raises an error, or ends as `ret`
  does; apart from what `ret` does, it never spawns, joins or detaches a thread, finishes or meets a
  barrier, the pool's object at which threads wait for one another in rounds
  ({name}`FVM.SyncObjects.SyncStep.run_rets`; {ref "pool-layer-barriers"}[Barriers]);
- it reads the thread's oracles only at its counters, when the instance's accesses, decodings,
  names and mutex kinds, and its queue operations, do and so does `ret`
  ({name}`FVM.SyncObjects.SyncStep.run_tickRead`).

With the first, an instance proves a property of its steps' ends once, such as an invariant of its
controls: if every control `k` gives, every block on a condition read through `wordAt` or through
the queues that resumes at one, and every end of `ret` have it, every step of a call has it.

The second is about choices: a step must read the thread's oracles only at its counters
({ref "effects-layer-reading-the-oracles-only-at-the-counters"}[Reading the oracles only at the
counters]). The library `Concurrency.Pool` asks this of every step, to re-order a thread's steps
among other threads' and to replay a run from the answers it read
({ref "pool-layer-oracles-read-at-a-threads-own-counters"}[Oracles read at a thread's own
counters]). {name}`FVM.SyncObjects.SyncOps.TickReads` asks it of each access, decoding, name and
mutex kind of the instance; an instance that keeps the default kind has nothing to prove of the
last. An access that resolves a weak load's choice of write with {name FVM.choose}`choose`,
which reads an oracle at the thread's counter and advances the counter, has it; one that reads the
whole oracle with {name MonadReader.read}`read` and uses its answer at an index of its own, such as
the address, does not.

A language that notes its calls in a registry of initialised objects wraps their first steps, and
a wrapped step keeps both theorems: what holds of every value the step returns holds of the wrapped
step's ({name}`FVM.SyncObjects.noted_rets`), and it reads the oracles only at the counters when the
note and the step do ({name}`FVM.SyncObjects.noted_tickRead`).

The wait queue's two steps are no call in progress: a call in progress runs with the accesses, the
layout and the queue's operations under the condition variable's rules, and the queue's steps run
with the queue's operations and the language's rules instead, so the language keeps a pending wait
in its control itself. They have the same two theorems. A step ends
in a return, or in a block on a condition that reads the shared memory only through the queues
({name}`FVM.SyncObjects.QueueOps.Wake`; {name}`FVM.SyncObjects.WaitQueue.wait_rets`,
{name}`FVM.SyncObjects.WaitQueue.resume_rets`). Each step reads the oracles only at the counters
when the instance's queue operations do and so does `ret`, and a notify when the queue operations do
({name}`FVM.SyncObjects.QueueOps.TickReads`). A notify in any order reads them, to choose whom it
wakes.

A third theorem says which queues a pending step changes. A condition wait's release enters the
queue of its condition variable and its wake resumes from it; no other pending step changes a
queue. So a pending step keeps the waiters of every key but that of the condition variable it names
({name}`FVM.SyncObjects.SyncStep.queue?`), and a signal those of every key but its condition
variable's ({name}`FVM.SyncObjects.SyncStep.run_keeps`, {name}`FVM.SyncObjects.Cond.signal_keeps`),
when the instance's accesses keep the queues, its queue operations do what the theorem asks
({name}`FVM.SyncObjects.QueueOps.KeepSpec`), and `ret` keeps the waiters. An instance whose memory
must have a decidable equality needs it: the queues' state holds a function of the keys, so such an
instance holds the queues in a finite form, such as a list of the keys that have waiters, and a
replacement that keeps the waiters of the listed keys and of the key that the step or the signal
names loses none. The wait queue's notify and second step
keep the waiters of every key but their word's in the same way
({name}`FVM.SyncObjects.WaitQueue.notify_keeps`, {name}`FVM.SyncObjects.WaitQueue.resume_keeps`).

## The wait queue's transitions
%%%
tag := "sync-objects-the-wait-queues-transitions"
%%%

The queues' guarantees are stated once, over the queues' state rather than over a language's steps,
so that they assume nothing of an instance and cover every choice of the rules. The state
({name}`FVM.SyncObjects.QueueState`) holds the waiters of each key, oldest first; and, for all keys
together, the threads that a notify has dequeued and that have not yet resumed, and the threads
whose wait may time out. A transition
({name}`FVM.SyncObjects.QueueStep`) is a wait that enters a queue, a notify, a dequeued thread's
resumption, or a waiter's leave without a notify, each allowed by the rules `pr`. A notify's
transition records the count `n` it was asked for and the count `m` it woke; with `len` waiting, a
notify that gives no count (`n?` is `none`) asks for all of them (`n = len`). Five theorems say what
the transitions guarantee:

- under `fifo`, a notify wakes the `m = min n len` oldest and returns that count
  ({name}`FVM.SyncObjects.QueueStep.notify_fifo`);
- under `fifo`, one that wakes fewer than asked (`m < n`) leaves the queue empty: it wakes as many
  as it can ({name}`FVM.SyncObjects.QueueStep.notify_fifo_lt`);
- without `fifo`, the count is `m = min n len` too, and the threads woken are the first of some
  order of the waiters ({name}`FVM.SyncObjects.QueueStep.notify_any_count`);
- without `spurious`, a waiter leaves its queue only by a notify at its key, or by its own leave
  when its wait may time out ({name}`FVM.SyncObjects.QueueStep.leave_only`);
- from a state where no thread is in two places, no transition puts one there: in two queues, twice
  in one, dequeued twice, or both queued and dequeued ({name}`FVM.SyncObjects.QueueStep.wf`).

The protocol's steps make these transitions when a client's invariant gives what each needs, as the
wait queue's triples show: the notify's triple concludes its transition, and the wait's and the
second step's give the new queues, from which three lemmas give the others. Those triples come in
{ref "sync-objects-the-wait-queue-in-the-pool-logic"}[The wait queue in the pool logic], after the
lock's, which introduce the word assertion `pt` and the fact `G` on the state that they use too
({ref "sync-objects-the-lock-in-the-pool-logic"}[The lock in the pool logic]).

Three facts tie the steps to the pool and to the accesses:

- the pool wakes a blocked waiter ({name}`FVM.SyncObjects.WaitQueue.resume_isSome_iff`) exactly when
  a notify has dequeued it or its wait may end without one;
- a wait's second step returns as left only when its wait may end without a notify
  ({name}`FVM.SyncObjects.WaitQueue.resume_rets`; {ref "sync-objects-the-wait-queue"}[The wait
  queue]);
- for an instance that proves {name}`FVM.SyncObjects.QueueOps.SyncSpec` with a Boolean `mis`, which
  it sets to its `syncOnMismatch`, a wait's first step runs, at every oracle and state, as the load
  between two ghost updates, finding the expected value, then the entry into the queue; as the load
  between two ghost updates, not finding it, then the return, only when `mis` holds; or as the
  load alone, not finding it, then the return, only when it does not
  ({name}`FVM.SyncObjects.WaitQueue.wait_run_sync`): its ghost updates fall exactly where
  {ref "sync-objects-the-wait-queue"}[The wait queue] says they must.

What those ghost updates give is a theorem of the clock pass, which computes happens-before along
a run ({ref "races-how-the-pass-works"}[How it works] in Races along a run): the pass orders the
queue events exactly as the queue's own order does, the queue events of a key chained in run order,
with every edge of that order and no other. It holds, under the pass's default readings of acting
together and of releases ({ref "races-what-a-language-supplies"}[What a language supplies] in Races
along a run), of a run whose ghost words meet two hypotheses:

- the pass reads each ghost word in the four ways that *Ghost words as the clock pass reads them*
  lists ({ref "sync-objects-what-a-language-supplies"}[What a language supplies];
  {name}`FVM.SyncObjects.QueueRaces.GhostWords`), with an overlap that is symmetric, as it is over
  the bindings' byte extents;
- every access that overlaps a ghost word is an update of exactly that word, atomic, acquiring and
  releasing ({name}`FVM.SyncObjects.QueueRaces.GhostWord`).

The theorem compares the pass with a _reference_ ({name}`FVM.SyncObjects.QueueRaces.ChainRun`): the
pass with each access of a ghost word read as a queue event of its key, which is no access. At
such an event, the thread takes the key's clock, and the key's clock takes what the thread has
seen. Then:

- of two updates of a ghost word, the later has seen, thread by thread, all that the earlier had,
  so the earlier happens before the later, and whatever happens before an update happens before
  every later one ({name}`FVM.SyncObjects.QueueRaces.ghost_chain`,
  {name}`FVM.SyncObjects.QueueRaces.hb_ghost_chain`);
- the pass records every other access as the reference does, clocks included, and so finds the
  reference's races, no more and no fewer
  ({name}`FVM.SyncObjects.QueueRaces.hbAccs_filter_offGhost`,
  {name}`FVM.SyncObjects.QueueRaces.hbPairs_chainAccs`).

Of the wait queue's runs, the tests check what the theorems do not cover. The test module
`FVM.Tests.SyncObjects.Queue` runs the protocol over every interleaving of small programs, in the
two settings and in `sync` without `syncOnMismatch`: among its checks, no wake-up is lost between a
wait's read and its entry into the queue, on the program that
{ref "sync-objects-the-wait-queue"}[The wait queue] shows. The test module
`FVM.Tests.SyncObjects.QueueRaces` runs the clock pass on queue events written by hand, not run by
the protocol: message passing through the queue races without `sync` and not with it, and a ghost
word that the language misuses breaks the chain. The Reference lists both modules' checks
({ref "sync-objects-syncobjectswaitqueue"}[`FVM.Libraries.SyncObjects.WaitQueue`],
{ref "sync-objects-syncobjectsqueueraces"}[`FVM.Libraries.SyncObjects.QueueRaces`]).

## The lock in the pool logic
%%%
tag := "sync-objects-the-lock-in-the-pool-logic"
%%%

The pool logic proves facts of every interleaving from triples of single steps, each over the
resources its thread owns and one shared resource that no thread owns: a step may take resources
out of it and put others back, since no other thread runs during the step
({ref "pool-logic-the-shared-resource"}[The shared resource]). A mutex's invariant is such a shared
resource.

The invariant must say who holds the lock, for two reasons: so that a release passes its owner
check, which asks that the word it reads be the thread's own owner word, and so that no thread
relocks. It does so with each thread's _token_, a resource that the client chooses, of which two
copies cannot hold together. A thread owns its token while it does not hold the lock; taking the
lock moves the token into the shared resource. The _lock resource_
({name}`FVM.SyncObjects.Lock.res`) is one of two things:

- *free:* the lock word `0`, owned in full, beside the protected resource `Rp`;
- *held by the thread of owner code `n`:* half of the word, at `n`'s owner word, beside `n`'s
  token `tok n`.

The holder owns the other half of the word beside `Rp` (halves are the memory layer's permissions:
{ref "memory-layer-permissions-and-resources"}[Permissions and resources]). With both halves, a
release can write the word and knows its value, so its owner check passes. A compare-exchange by
another thread reads the word through the half in the shared resource, fails and writes nothing.

A thread that owns its token never finds the lock held by itself: the shared resource would then
hold a second copy of its token ({name}`FVM.SyncObjects.Lock.find`). So a relock is excluded by a
resource of the memory, with no ghost state, the pool logic's proof-only state kept beside the
configuration ({ref "pool-logic-ghost-state"}[Ghost state]), unrelated to the wait queue's ghost
words.

The instance proves what its two accesses do to the word ({name}`FVM.SyncObjects.Mutex.Spec`). The
word is owned through a word assertion that the instance chooses, `pt p x`: the 32-bit word owned
at permission `p` and holding `x`. Each access keeps a fact `G` on the thread's state, a parameter
for what the language's proofs carry through the step, such as an invariant of its state. The
instance proves three laws of `pt` too ({name}`FVM.SyncObjects.WordLaws`): two halves make the
whole, two owners agree on the value, and a full owner excludes any other. The accesses must do
this:

- the compare-exchange from `0`, on a free word owned in full, writes the owner word and reports
  that it wrote;
- on a word that is not `0`, owned at any permission, it writes nothing and reads the word;
- the exchange with `0`, on a word owned in full, reads the word and writes `0`.

From these, over any memory model of the memory layer, an instance of the type class through which
a language gives its memory ({ref "memory-layer-memory-models"}[Memory models]), the library proves
the triples of taking and releasing the lock ({name}`FVM.SyncObjects.Mutex.triple_lock`,
{name}`FVM.SyncObjects.Mutex.triple_unlock`):

- *taking*, for a lock that goes on at a control once taken, from the lock resource beside the
  thread's token: either the lock is taken and the thread owns its half of the word with `Rp`, or
  the thread blocks with everything as it was;
- *releasing*, from the lock resource beside the holder's half and `Rp`: the lock resource holds
  again, with the word free, and the token is back with the thread.

A lock that blocks and retries needs no other triple when its retry runs the same lock: blocking
leaves the thread with its token, the precondition of that step. A retry through
{name}`FVM.SyncObjects.SyncStep.run` is such a lock when the call's return, `ret`, only goes on at a
control (`fun _ => pure (.cont c)`).

The triples, of {name}`FVM.SyncObjects.Mutex.lock` and {name}`FVM.SyncObjects.Mutex.unlock`,
assume no kind: taking never reads the kind, since the token excludes a relock, and releasing
reads none. They describe the lock that a language calls at every kind but the one that checks no
owner ({name}`FVM.SyncObjects.Mutex.lockByKind_of_ne`), and its unlock at the default and normal
kinds, where the unlock that returns a status is that release, then `0`
({name}`FVM.SyncObjects.Mutex.unlockStatus_of_unlock`). An error-checking mutex's unlock is a
compare-exchange from the owner word, which the instance's specification does not describe, and the
calls of a mutex that checks no owner also write glibc's two fields: no triple covers either
({ref "sync-objects-limits-of-the-objects"}[Limits]).

Each triple asks that the thread have an owner word, or that its error assertion, which says what
holds if the step ends in an error ({ref "memory-layer-the-local-triple"}[The local triple]), allow
the error of an owner word outside the model. Taking also asks that two copies of the thread's
token never hold together.

## The wait queue in the pool logic
%%%
tag := "sync-objects-the-wait-queue-in-the-pool-logic"
%%%

A step's triple in the pool logic speaks of what the thread owns and of facts on its state. The
queues are in the shared memory, not owned, so a fact on the state names them: in a state `s` they
are `Q.stateAt (L.get s)`, through the lens `L` to the memory
({ref "memory-layer-a-lens-onto-the-memory"}[A lens onto the memory]); in the triples, `L` is this
lens, not the layout of the calls' table. The library asks two things of the instance:

- what its queue operations do ({name}`FVM.SyncObjects.QueueOps.Spec`): reading the queues returns
  them and keeps them, replacing them makes them the new queues, and a ghost update keeps them, each
  keeping a fact `G` on the state, as the lock's accesses do, and whatever the thread owns;
- what the wait's read does ({name}`FVM.SyncObjects.QueueOps.LoadSpec`): on a word owned through a
  word assertion `pt`, as the lock's word is, at any permission, holding `v`, it returns `v` and
  keeps the queues, `G` and what the thread owns.

From these, over any memory model of the memory layer, one triple per step, each from the queues
`qs`:

- *the wait* ({name}`FVM.SyncObjects.WaitQueue.triple_wait`): `v` is not the expected value, and the
  step goes on as not equal with the queues unchanged; or it is, and the step blocks on the waiter's
  condition, with the thread entered at the end of its key's queue;
- *the second step* ({name}`FVM.SyncObjects.WaitQueue.triple_resume`): dequeued, the thread goes on
  as woken and leaves the dequeued threads; allowed to end without a notify, it goes on as left and
  leaves its queue; otherwise it blocks again, nothing changed;
- *the notify* ({name}`FVM.SyncObjects.WaitQueue.triple_notify`): it returns how many it woke,
  `m = min n len`, and the queues have made a notify's transition of
  {name}`FVM.SyncObjects.QueueStep`.

A client keeps the queues in its shared resource as a fact on the memory, an invariant that each
step must keep, and reads the new queues off these triples. Three lemmas give the transition of a
wait, a resumption and a leave from what each needs: a thread that waits nowhere and is not
dequeued, a dequeued one, a waiter allowed to leave ({name}`FVM.SyncObjects.WaitQueue.wait_step`,
{name}`FVM.SyncObjects.WaitQueue.resume_step`, {name}`FVM.SyncObjects.WaitQueue.leave_step`). The
transitions' theorems then apply, such as {name}`FVM.SyncObjects.QueueStep.wf`.

A notify in any order reads its thread's oracle, which advances a counter of the state. Its triple
therefore asks that the lens ignore the counters and that `G` survive a counter's advance. The test
module `FVM.Tests.SyncObjects.QueueLogic` gives a memory model of the memory layer whose global
part, the part of its state that no one owns ({ref "memory-layer-memory-models"}[Memory models]),
holds the queues, proves both specifications for it, and obtains the three triples.

## The allocator's rule as a reuse rule
%%%
tag := "sync-objects-the-allocators-rule-as-a-reuse-rule"
%%%

The theorems of the library Bindings carry its judgement of address reuse from the graph of a run
to the prefixes of the run's re-orderings, each of which contains, for each of its reads, the write
that the read reads from. So a reuse rule must hold of such a prefix whenever it holds of the whole
graph, and must read only what a re-ordering keeps
({name}`FVM.Memory.Binding.ReuseRule`). The library proves both of
{name}`FVM.SyncObjects.AllocatorSync`, the condition of the allocator's rule, for any view of block
liveness and any heap blocks:

- it survives a prefix that contains, for each of the prefix's reads, the write that the read reads
  from ({name}`FVM.SyncObjects.AllocatorSync.restrict`);
- it reads a graph through its labels and reads-from only, so two graphs that agree on them agree
  on it ({name}`FVM.SyncObjects.allocatorSync_congr`).

It is also decidable on a finite graph ({name}`FVM.SyncObjects.decAllocatorSync`), so that a
language computes the judgement of a finite run. The test module `FVM.Tests.SyncObjects.Allocator`
checks its verdicts on small graphs and runs ({ref "sync-objects-syncobjectsallocator"}[Reference]).

## What the guarantees assume
%%%
tag := "sync-objects-what-the-guarantees-assume"
%%%

Neither the protocols nor the theorem on what a step ends in assume a law of the instance's
accesses: {name}`FVM.SyncObjects.SyncOps` has none, so the protocols are defined, and that theorem
holds, whatever an access returns. The theorem on the oracles asks only that each access, decoding,
name and mutex kind, and each of the wait queue's operations, read the oracles at the counters
({name}`FVM.SyncObjects.SyncOps.TickReads`, {name}`FVM.SyncObjects.QueueOps.TickReads`), and that
`ret` do so too, whatever it returns, and, for a noted step, its note. The theorems on which keys a
step changes ask that the accesses keep the queues ({name}`FVM.SyncObjects.SyncOps.Keeps`) and that
the queue operations do what {name}`FVM.SyncObjects.QueueOps.KeepSpec` says, and that `ret` keep the
waiters. Beyond that, the protocols rely on the obligations that no theorem checks
({ref "sync-objects-what-a-language-supplies"}[What a language supplies]).

The toys' checks are each of one instance, with a sequentially consistent memory. The mutex's
triples hold over any memory model of the memory layer, for an instance that proves
{name}`FVM.SyncObjects.Mutex.Spec` of its accesses and {name}`FVM.SyncObjects.WordLaws` of its word
assertion: each of the two accesses must read the value that the word, as the thread owns it, holds.
Each triple also asks that the thread's owner code fit, or that its error assertion allow that
error; taking also asks that two copies of the thread's token never hold together. A memory model of
the memory layer is not a weak memory model, which judges a run by its execution graph; and the
triples speak of single steps, not of a whole program such as the running example's
({ref "sync-objects-a-shared-counter-under-a-mutex"}[A shared counter under a mutex]).

The wait queue's transition theorems assume nothing of an instance: they are about the queues' state
alone; its triples, on the two specifications of the instance's operations and, for a notify, on a
lens that ignores the counters and a `G` that survives their advance. Where its ghost updates fall
is a theorem for an instance that proves {name}`FVM.SyncObjects.QueueOps.SyncSpec`. What they give
in the clock pass, exactly the queue's own order, is a theorem for a run whose ghost words meet
{name}`FVM.SyncObjects.QueueRaces.GhostWords`: no access of the language's programs touches a ghost
word, and the pass reads ghost words as {ref "sync-objects-what-a-language-supplies"}[What a
language supplies] says. That a run of the protocol meets it is not proved, and that the run's
order gives WebAssembly's verdicts over the program is an argument.

The two facts of the allocator's rule assume nothing of the language: they hold for every view of
block liveness, every choice of heap blocks and every graph.

None of them assumes a model of runs, the predicate that says which of the pool's runs are
consistent ({ref "pool-layer-models-of-runs"}[Models of runs]): the pool logic's facts hold in every
interleaving, so in every run that a model of runs accepts.

# Limits
%%%
tag := "sync-objects-limits-of-the-objects"
%%%

Where a registry of initialised objects, which a language may keep, changes a limit, the limit says
what it changes ({ref "sync-objects-the-registry-of-initialised-objects"}[The registry of
initialised objects]).

Several limits turn on the steps of a condition variable's calls, which
{ref "sync-objects-the-condition-variable"}[The condition variable] lists and names. A wait counts
itself among the waiters, reads the counter, and later stores the counter it read in the waiter's
record. A destruction makes its exchange of the count, which replaces the count of waiters with the
reserved word, then its exchange of the counter; when it found waiters counted, its last step is
its verdict, which compares the latest waiter's record with the counter it replaced. An
initialisation makes its store, which zeroes the counter and the count, then its withdrawal of the
record.

- *Misuses not found.* POSIX leaves undefined initialising a mutex or a condition variable already
  initialised. An initialisation reads nothing, so the protocols report nothing at a second
  initialisation of a free mutex that no wait uses, whose words are zeros already, or of a condition
  variable with no waiter, whose counter, set back to `0`, wakes no waiter; a wait that has begun
  has counted itself, so an initialisation during it is the next case. A registry reports every such
  initialisation, except that of an object initialised only statically, before any call on it.
- *Misuses found late, or missed.* Initialising a mutex that a thread holds is reported only when
  the holder next unlocks it without having locked it again, and initialising an object that a
  condition wait uses only when a waiter leaves the object's count: a run that ends first misses it,
  and so does a holder that locks the zeroed mutex again before it unlocks, the holder of an
  error-checking mutex, whose unlock or condition wait then returns `EPERM`, or the holder of a
  mutex that checks no owner, whose unlock and condition wait check none. When a destruction of
  the condition variable then finds its count zeroed, it passes: a waiter in the queue stays
  blocked, since every later signal is undefined behaviour, and one that a signal woke before the
  destruction, or that woke spuriously, reports "outside the model" when it leaves
  ({ref "sync-objects-the-condition-variable"}[The condition variable]). A registry reports these
  initialisations at once, except one that begins during a destruction of the object (*An
  initialisation during a wait*). For a mutex of POSIX's types that a wait uses, a destruction
  during which it is initialised reads the zeroed count of users and passes, so both misuses are
  found only when the waiter leaves. POSIX also leaves undefined destroying a mutex that a blocked
  thread is locking. Once the holder has released the mutex, such a destruction is reported only on
  the runs where the blocked thread retries. The library may miss undefined behaviour that POSIX's
  definition has.
- *A zero word read as initialised.* POSIX leaves undefined using a mutex or a condition variable
  never initialised. The protocols keep no record of initialisation, so they report such a use only
  where the words they find lead a call to an error, such as a word that reads as destroyed. A word
  reading zero is free, so an object whose words are all zeros, as an all-zeros static initialiser
  leaves it, works as an initialised one, like the running example's mutex. A registry reports a
  use of an object that no call initialised, except one whose words are all zero, which the
  language accepts as initialised statically or refuses as outside the model.
- *Copies.* POSIX leaves undefined locking, unlocking or destroying a copy of an object (XSH
  2.9.9); here a copy works as an object of its own. A registry reports a use of a copy at an
  address that no call initialised, unless the copy's words are all zero, as a free mutex's are
  when no wait uses it, and a condition variable's when no call has written it. An initialisation's
  withdrawal sets the waiter's record to `1`, so a copy of a condition variable that a call
  initialised is not all zero, and is reported.
- *A destroyed object written over.* A destruction leaves the reserved word in the object, which
  later calls find; a program that writes over it hides the destruction, and the object works
  again. A registry reports every call that begins on a destroyed object, other than its
  initialisation, which POSIX allows.
- *The registry's reach.* A registry judges a call by what it recorded at the object's address,
  and judges only the calls whose first step the language notes: no theorem checks that a language
  notes every call. It does not see a copy written over a live object of the same kind, and reads
  an object that a static initialiser left with some word other than zero as never initialised. It
  holds mutexes and condition variables, not guards, which no call initialises. No theorem states
  its verdicts. The tests call {name}`FVM.SyncObjects.Registry.note` on every case of its table, and
  run a few programs of two or three threads through the protocols with a registry, so what a
  registry reports between a call's steps is checked on those programs and argued otherwise.
- *A registry and re-ordered runs.* For a pool program, Bindings proves that the whole-run
  judgement under truncation and the judgement in order report the same undefined behaviour when,
  among other conditions, the program's runs are closed under re-orderings that keep each facet's
  order, a facet being a thread's own part of the pool's state or the claim to join or detach it
  ({ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in order] in Bindings).
  Such a re-ordering may swap two threads' calls on one object, and a registry's verdicts depend on
  their order: on a destroyed object, an initialisation then a use goes on, a use first is
  undefined. A note reads the registry, which lies in the shared memory, so a program that keeps
  one is not blind to that memory, the case for which the pool proves that closure
  ({ref "pool-layer-blind-programs"}[Blind programs] in The pool), and its closure is the
  language's to show.
- *Blocked or woken.* POSIX makes a wait with another mutex, and a destruction of the condition
  variable, undefined while a thread is blocked on it, and defined once every waiter is unblocked,
  even before the woken waiters return. The verdicts find every waiter in the condition variable's
  queue, which holds those that have released the mutex without choosing a spurious wake-up and that
  no signal has woken, and, by its record, the latest waiter about to block while no signal has come
  since its wait began ({ref "sync-objects-the-condition-variable"}[The condition variable]).
  Otherwise the library neither runs the cases that POSIX defines nor reports as undefined those
  where a waiter is about to block, such as one that has counted itself but not yet recorded its
  start: all end outside the model, and so does a woken waiter's return that finds the condition
  variable destroyed after it counted itself. A queue that held another object's waiters would make
  these verdicts wrong (*A condition variable's queue is its own* in
  {ref "sync-objects-what-a-language-supplies"}[What a language supplies]).
- *A destruction during a wait with the waiters' mutex.* POSIX leaves undefined destroying a
  condition variable that a wait is using, before that wait has released its mutex. The wait finds
  the destruction at its count, or at its read of the counter, where the destruction's exchange of
  that word came first, and the destruction reports it at its verdict while the waiter is in
  the queue or its record shows it. A waiter that has read the counter does not read it again: it
  enters the queue at its release, and only a signal wakes it. A signal after the destruction's
  exchange of the counter is undefined, but one between the destruction's two exchanges wakes the
  waiter, which can then return before the verdict and find its count destroyed: outside the model
  on that interleaving, as after a spurious wake-up chosen at the release. In the toy, with no
  signal, each of the 61 interleavings of a waiter beside one destruction is undefined.
- *The counter's width.* The counter has 32 bits and moves by `2`, to stay even
  ({ref "sync-objects-the-condition-variable"}[The condition variable]), so `2^31` signals would
  bring it back to the value it held before them. The counter wakes nobody, but the verdicts read
  it: a waiter's record equal to the counter shows that no signal has come since the waiter's start,
  and after `2^31` signals that may have woken the waiter, a verdict would take it for blocked and
  report undefined behaviour where POSIX may define the call. Signals alone bring the counter back
  to a value only through a signal that wraps it, from `2^32 − 2` to `0`, and that signal is outside
  the model, at the price of the runs that signal one condition variable `2^31` times between two
  initialisations.
- *An initialisation during a wait.* Without a registry, an initialisation during a wait is a misuse
  found only when a waiter returns. It sets the counter back and zeroes the count, but loses no
  wake-up: the waiter stays in the queue, and later signals wake it as they would have. A registry
  reports at once, at the note of its first step, before its store, an initialisation that begins
  while a waiter is counted, except between the exchange of the count and the verdict of a
  destruction that counted the waiter, whose verdict ends the run. A wait counts itself before it
  reads the counter, so a destruction during a wait finds it counted, or the wait finds the
  destroyed count, and no initialisation after a destruction reaches a wait that read the counter
  before it ({ref "sync-objects-the-registry-of-initialised-objects"}[The registry of initialised
  objects]).
- *Counting before reading, under a weak memory model.* That a wait counts itself before it reads
  the counter closes *An initialisation during a wait* on the toy's memory, which is sequentially
  consistent. Under a weaker model, the destruction's exchange of the count and the waiter's
  addition to it stay ordered, two read-modify-writes of one word. The initialisation's store is one
  64-bit store that covers the counter and the count (*Counts in the first 64-bit word* in
  {ref "sync-objects-what-a-language-supplies"}[What a language supplies]). When the waiter's
  addition reads the count from that store, its later `relaxed` read of the counter sees the same
  store only if the initialisation happens before the read. In a run without races it does, and in a
  C11 instance the initialisation's plain store, unordered with the wait, is itself a data race. A
  model under which a race is no error, such as WebAssembly's, must itself ensure that a thread that
  has read one part of a store reads no older value of its other part (*One store read whole* in
  {ref "sync-objects-what-a-language-supplies"}[What a language supplies]).
- *Platform choices.* Owner words, lock words and the counts have 32 bits
  ({ref "sync-objects-what-a-language-supplies"}[What a language supplies];
  {ref "sync-objects-syncobjectsops"}[`FVM.Libraries.SyncObjects.Ops`]). An owner word is the
  thread's owner code plus one, so a thread whose code is `2^32 − 2` or more has none, and its calls
  that need one end outside the model. The code is the language's. With the code of the thread's
  id, which grows fast with the depth in the spawn tree ({ref "pool-layer-thread-ids"}[Thread ids]
  in The pool), every thread seven levels or more below the root has no owner word, nor have some
  at two levels, such as `[0, 431]`; a numbering that the language's threads fit has no such
  limit.
- *Four kinds of mutex.* The mutex has three of POSIX's types, the default, normal and
  error-checking ones, and glibc's adaptive type, each with the default robustness
  (`PTHREAD_MUTEX_STALLED`, not robust). The recursive type is not a kind: its relock, and its
  holder's trylock, succeed and count the holder's locks, which needs a count beside the lock word
  that the layout does not give. A language must not read a recursive mutex as one of the kinds:
  none has those runs, and the default type's trylock answers `EBUSY` where the recursive type's
  succeeds.
- *glibc's adaptive type.* A mutex that checks no owner gives glibc 2.35's answers, where POSIX
  leaves a use undefined and glibc answers too, with two deviations from glibc
  ({ref "sync-objects-a-mutex-that-checks-no-owner"}[A mutex that checks no owner]). Any use of a
  destroyed mutex is undefined behaviour, where glibc answers `EINVAL`, and `0` to a second
  destruction; so a thread blocked on a locked mutex that is destroyed wakes and meets the mark,
  where in glibc it stays blocked. And a condition wait whose check of the binding finds another
  mutex's name, or none yet, is outside the model, where glibc runs it, even where the verdicts of
  the other kinds would report undefined behaviour.
- *glibc's two fields.* glibc's plain accesses to the owner field and the count of holders are read
  as `relaxed` atomic ones, in the order of Ubuntu 22.04's build of glibc 2.35, and the `++` and
  `--` of the count, each one memory add or subtract without the `lock` prefix, as a load and a
  store that another thread's write can split; so two threads that update them at once, after a
  misuse, make no data race under C11's rules, and may lose an update, as in glibc. Another build
  that orders the two fields otherwise has other interleavings. The library has no timed lock, so
  glibc's timed lock of the type, which records the owner and the count without the assertion, has
  no counterpart.
- *The wait queue's happens-before.* For a queue that synchronises, a theorem says that the clock
  pass sees exactly the queue's own order, the queue events of a key chained in run order, and
  finds its races, in a run whose ghost words meet its hypotheses
  ({name}`FVM.SyncObjects.QueueRaces.hbPairs_chainAccs`). Nothing proves that the protocol's runs
  meet them: {name}`FVM.SyncObjects.WaitQueue.wait_run_sync` places the ghost updates of a wait's
  first step, but no theorem takes a pool run of the queue to its events, and the tests of the clock
  pass write their runs by hand. That the run's order, which may resume a woken thread after other
  queue events of its key, hides no race of WebAssembly's model, which resumes it at once, is
  argued, not proved ({ref "sync-objects-the-wait-queue"}[The wait queue]): the argument compares
  runs. All of it rests on the assumptions that
  {ref "sync-objects-what-the-guarantees-assume"}[What the guarantees assume] lists.
- *A woken waiter resumes later.* A woken waiter returns at its own next step, whereas WebAssembly
  resumes it right after the notify, before any other queue event of the word
  ({ref "sync-objects-the-wait-queue"}[The wait queue]).
- *Timeouts without a clock.* The run has no clock: a timeout's length is ignored, and a wait with a
  long timeout may time out at once ({ref "sync-objects-the-wait-queue"}[The wait queue]).
- *Waiters that are always ready.* Under spurious wake-ups, or when timed, a waiter is ready as soon
  as it waits, so the pool never deadlocks on it and a loop that waits again may run for ever. The
  condition variable's queue allows neither, so its waiters are not such.
- *C++20's eligible waiters.* C++20's `notify_one` unblocks at least one _eligible_ waiter, if any:
  one that blocked after seeing a value that a later change of the word replaced, the change
  happening before the notify. Here a notify of one may wake any waiter, eligible or not. A waiter
  left queued may still leave at any time, as a spurious wake-up, so every run of C++20 is a run
  here; runs are added, none lost.
- *No misuse reported.* The wait queue raises no error itself: WebAssembly's traps (a misaligned or
  out-of-bounds address, a wait on memory that is not shared) and a futex's errors are the
  language's to raise around a call.
- *The wait queue's runs.* That no wake-up is lost between a wait's read and its entry into the
  queue is checked on small programs, not proved of runs: the triples give each step's new queues,
  and no theorem follows a run.
- *The triples.* They cover the mutex's lock and unlock and the wait queue's steps, not the
  condition variable or the guard, nor an error-checking mutex's unlock, a compare-exchange that
  {name}`FVM.SyncObjects.Mutex.Spec` does not describe, nor the calls of a mutex that checks no
  owner, which also write glibc's two fields; no triple hands a resource from a notifier
  to the thread it wakes; and the library proves no progress. The test module
  `FVM.Tests.SyncObjects.Logic` proves the mutex's two triples for an instance on the memory layer's
  toy memory, and `FVM.Tests.SyncObjects.QueueLogic` obtains the wait queue's three on a memory
  model of its own; no proof carries the mutex's through to the running example's counter, whose
  mutual exclusion `FVM.Tests.SyncObjects.Toy` only checks
  ({ref "sync-objects-a-shared-counter-under-a-mutex"}[A shared counter under a mutex]).
- *A read of the end, not an order.* The allocator's rule asks for a read of the freed block's end,
  not for an order; the memory model decides whether the read synchronises
  ({ref "sync-objects-the-allocators-synchronisation"}[The allocator's synchronisation]).
- *Every earlier end, not only the last.* The rule judges each pair of overlapping heap blocks, so
  an allocation that reuses storage must read the end of every earlier heap block that overlaps it,
  not only that of the block freed last: a read of the last end alone does not meet the rule, even
  when the earlier ends happen before it. A language whose allocation function reads one end, such
  as that of the last free, has its runs rejected from the third use of the same storage. Those runs
  are lost, so a proof that no run of such a language goes wrong may be false of the program that
  runs.
- *A reusing allocation logged before the end it read.* The judgement of address reuse checks every
  prefix of a run's log. A memory model that lets a read come before the write it reads allows a
  log where the reusing allocation comes before the write of the end that its read takes. Some
  prefix of that log holds both allocations but not that end: the rule fails there, and the log is
  rejected, though its whole graph meets the rule. The theorem that carries the rule to a prefix
  ({name}`FVM.SyncObjects.AllocatorSync.restrict`) asks that the prefix contain the writes its reads
  read from, which this one does not; Bindings' order rejects the same shape for the other
  blocks.
- *Deadlocks not reported.* When no thread can move, the pool stops with the end `.ok ()`, as when
  every thread has finished, and the blocked threads stay blocked
  ({ref "pool-layer-scheduling-and-the-run"}[Scheduling and the run]); only a pool stuck with a
  thread at a strict barrier, one whose arrivals in a phase must reach one dynamic instance of it
  ({ref "pool-layer-barriers"}[Barriers]), or at a meeting of a strict rendezvous is undefined
  behaviour ({name}`FVM.Concurrency.Cfg.stuck`), and only when no thread waits on a condition: a
  thread blocked on a mutex, a condition variable, a guard or a wait queue counts as able to move,
  so a deadlock with such a thread is a stop. The toy's exploration shows a deadlocked thread as not
  finished, with no fault. A thread that finishes while it holds a mutex leaves its owner word in
  the lock word, so a thread that later locks the mutex blocks for good, unless the mutex is
  initialised again, a misuse that only a registry reports, or, for a mutex that checks no owner,
  another thread unlocks it. A normal mutex's relock is such a deadlock too, and so is that of a
  mutex that checks no owner when no other thread's unlock or condition wait releases it. A waiter
  that no signal wakes stays in its condition variable's queue for good, as when a program signals
  once where two waiters need a broadcast; the usual bad ends of a pool run count such a stop bad
  ({ref "pool-layer-termination-of-pool-runs"}[Termination of pool runs]).
- *A memory without queues.* A waiter in its condition variable's queue wakes once the queues that
  {name FVM.SyncObjects.QueueOps.stateAt}`stateAt` reads off the shared memory show that a signal
  has dequeued it. A language may run the protocols over a memory that holds no queues, such as one
  it builds for another purpose: there a replacement of the queues is lost, no signal dequeues a
  waiter, and a waiter that enters the queue blocks for good, the run stopping as on a deadlock,
  with no report. Only a wait whose release chooses a spurious wake-up goes on. Such a memory
  breaks the obligation that the queues read with no access are those that a step last replaced
  (*A word read with no access is what the accesses wrote* in
  {ref "sync-objects-what-a-language-supplies"}[What a language supplies]). A language whose
  memory cannot hold queues should refuse condition waits there, as outside the model at the
  call's first step, rather than let them block.

# How it works
%%%
tag := "sync-objects-how-it-works"
%%%

This part shows why each object, and the allocator's rule, is built as it is.

## The mutex
%%%
tag := "sync-objects-the-mutex"
%%%

The mutex's lock word is `0` while free, and the holder's owner word while held. The _owner word_ of
a thread is its owner code plus one ({name}`FVM.SyncObjects.ownerWord`), the code being the
language's numbering of its threads ({name FVM.SyncObjects.SyncOps.owner}`owner`). Taking the mutex
is a compare-exchange of the word from `0` to the thread's owner word, `acquire`
({name}`FVM.SyncObjects.Mutex.lock`); releasing it exchanges the word with `0`, `release`, and the
word read must be the thread's own ({name}`FVM.SyncObjects.Mutex.unlock`), except at the
`pthread_mutex_unlock` of an error-checking mutex and of one that checks no owner (*The kinds*).
Destroying exchanges the word with a reserved word, {name}`FVM.SyncObjects.destroyedWord`, so the
word read tells a free mutex from a held or a destroyed one.

The mutex also keeps its count of users, the condition waits that use it
({ref "sync-objects-the-condition-variable"}[The condition variable]); initialising zeroes it with
the lock word. Unless the mutex checks no owner, a destruction takes a further step, which
reads the count with an addition of `0`; a count that is not `0` is undefined behaviour
({name}`FVM.SyncObjects.Mutex.checkUsers`). No wait by a thread that holds the mutex begins or ends
between the step that marks the word and that one: a waiter changes the count only while it holds
the mutex, and once the word is marked no thread holds it or can take it. A mutex that checks no
owner takes no such step: its destruction reads glibc's count of holders alone, which a holder's
wait keeps off `0`, so that the destruction returns `EBUSY`
({ref "sync-objects-a-mutex-that-checks-no-owner"}[A mutex that checks no owner]).

Owner words make the check and the act one access. A word that only said "held" would need a
second access to learn who holds it, and another thread could run between the two. With owner
words, a release reads exactly the word it replaces, so its check passes for the holder alone, and
a lock whose compare-exchange reads the thread's own word has found a relock. A thread whose owner
code `n` has `n + 2 ≥ 2^32` has no owner word, since `n + 1` would be the reserved word, `2^32 − 1`,
or would not fit 32 bits: its calls that need one are outside the model
({name}`FVM.SyncObjects.ownerWord?`).

A lock that finds the word held blocks on a condition, "the word is no longer the one read", which
the pool evaluates on the shared memory; once it holds, the thread retries the compare-exchange in a
step of its own. Waiting for a change, rather than for `0`, also wakes the thread when the mutex is
destroyed, so the retry meets that misuse. A spin would repeat the compare-exchange, a further
access each time, and run for ever where the word never changes again; the blocked thread instead
stays blocked, a deadlock, which the run does not report
({ref "sync-objects-limits-of-the-objects"}[Limits]).

*The kinds.* A lock whose compare-exchange reads the thread's own word has found a relock, and an
unlock whose access reads another word has found a release by a thread that does not hold the mutex.
The mutex's kind decides what follows a relock ({name}`FVM.SyncObjects.Mutex.relock`); read before
an unlock's access, which access the unlock makes ({name}`FVM.SyncObjects.Mutex.unlockStatus`); and,
read before a condition wait's first access, whether the wait first checks that the thread holds the
mutex ({name}`FVM.SyncObjects.Cond.waitStatus`). The language gives it per mutex, as POSIX sets a
type per mutex. The kind is read with no access, and only where a step needs it, so a step still
makes one access at most. {name}`FVM.SyncObjects.Mutex.lock` reads it only at a relock; the lock
that a language calls, {name}`FVM.SyncObjects.Mutex.lockByKind`, reads it first, to choose whether
the lock goes on to glibc's fields once taken, and the other calls of a mutex that checks no owner
read it where their steps part from the other kinds'
({ref "sync-objects-a-mutex-that-checks-no-owner"}[A mutex that checks no owner]):

- *a relock:* the default type reports undefined behaviour; a normal mutex, for which POSIX
  provides no deadlock detection, blocks as on a mutex that another thread holds, until the word
  changes, which only the thread itself would do, short of a misuse such as an initialisation of
  the held mutex, so for good; a mutex that checks no owner blocks the same way, until another
  thread's unlock or condition wait releases the word, as glibc's does, and for good when none
  does; an error-checking mutex returns its `EDEADLK` and leaves the mutex held;
- *an unlock:* the default and normal kinds exchange the word with `0` and report a word other
  than the thread's own; an error-checking mutex makes a compare-exchange from the thread's owner
  word to `0`, `release`, and returns its `EPERM` when that fails, unless the mutex is destroyed,
  which is undefined behaviour. The exchange would have written
  `0` over another holder's word, freeing a mutex that its holder still uses, before the check
  could return the error; the compare-exchange writes nothing unless the thread holds the mutex. A
  mutex that checks no owner runs glibc's unlock, which updates glibc's fields, then makes the
  exchange, with no check, so that only a destroyed mutex is undefined behaviour;
- *a condition wait by a thread that does not hold the mutex:* the default and normal kinds begin
  the wait, and its release, the exchange of an unlock of theirs, reports the word; an
  error-checking mutex's wait first loads the lock word, `relaxed`, in a step of its own, and
  returns `EPERM` when the word is not the thread's owner word, unless the mutex is destroyed,
  which is undefined behaviour. A load suffices, since only the thread itself writes its owner word
  there. A mutex that checks no owner begins the wait at once, as glibc's wait does, and the wait
  runs.

A trylock answers `EBUSY` on a held mutex under every kind, the thread's own included, as POSIX's
trylock does on a mutex "currently locked (by any thread, including the current thread)", so it
reads the kind only once it has taken the mutex. Under POSIX's default kind the calls are those of
a mutex of one kind ({name}`FVM.SyncObjects.Mutex.lockThen_posixDefault`,
{name}`FVM.SyncObjects.Mutex.lockByKind_posixDefault`,
{name}`FVM.SyncObjects.Mutex.unlockStatus_posixDefault`,
{name}`FVM.SyncObjects.Cond.waitStatus_posixDefault`).

An error-checking mutex's wait checks the word before it counts itself among the waiters, not at
its release, which would find the misuse too: by the release the wait has counted itself among the
waiters and the mutex's users and recorded its start, which a return would have to undo, and the
steps by which a waiter binds the condition variable to its mutex and records its start, which rely
on its holding the mutex, would have run without it
({ref "sync-objects-the-condition-variable"}[The condition variable]). From the check to the release
the thread holds the mutex, so only a misuse, such as an initialisation of the held mutex, changes
the word, and the release's owner check reports it.

## The condition variable
%%%
tag := "sync-objects-the-condition-variable"
%%%

A thread often waits for a fact about shared data, such as a flag that another thread sets: it
takes the mutex, checks the fact, and if the fact does not hold, waits for a signal that it may
have changed. A signal that falls after the check and before the wait begins would wake nobody,
and the waiter would sleep for good: a lost wake-up.

The condition variable keeps the threads blocked on it in a queue, one of the wait queue's
({ref "sync-objects-the-wait-queue"}[The wait queue]), at its own key. A wait releases the mutex and
enters the queue in one step ({name}`FVM.SyncObjects.Cond.release`), as POSIX's wait releases the
mutex and blocks "atomically", and a signal wakes waiters from the queue in its own step
({name}`FVM.SyncObjects.Cond.signal`). A signaller that changes the fact under the mutex cannot run
between the waiter's check and its release, so its signal finds the waiter in the queue, and no
wake-up is lost. A signal that comes before the release, from a thread that does not hold the
mutex, does not wake that waiter, as in POSIX, where a thread not yet blocked is not unblocked. The
test modules `FVM.Tests.SyncObjects.Toy` and `FVM.Tests.SyncObjects.Signal` check both
({ref "sync-objects-syncobjectscond"}[Reference]).

A signal wakes one waiter, and a broadcast every one: both are the same call, given the number to
wake, `some 1` or `none`. POSIX lets a signal unblock any of the blocked waiters ("at least one"),
and C, C++ and Rust one of them, so the signalling thread's oracle picks which, by internal choices,
as a notify of the wait queue does when it wakes in any order. A waiter that the signal leaves in
the queue stays blocked until a later signal. Where no thread signals again, the pool stops with it
blocked: the deadlock of a program that signals where its waiters need a broadcast. Waking every
waiter at each signal would be one allowed run, not the only one, and would hide that deadlock.
Waking one loses no run: a waiter that POSIX's signal unblocks beside the one picked here returns
here as by a spurious wake-up.

The queue's rules are the condition variable's own ({name}`FVM.SyncObjects.Cond.queueRules`): any
order, no ghost update, since the condition variable synchronises through its mutex, and no
spurious wake-up in the queue. Under the futex's rules, a waiter that may wake spuriously is ready
at every moment, so a waiter that no signal wakes would never stop the pool, and the deadlock would
go unseen. The spurious wake-ups that POSIX allows come instead from the waiter itself, before it
enters the queue.

Each signal also advances a counter by `2`, `release`. The counter wakes nobody: it tells the
verdicts whether a signal has come since a waiter's start (*Which waiters are blocked*). It starts
at `0` and stays even, so it never reaches {name}`FVM.SyncObjects.destroyedWord`, which is odd: an
initialised condition variable never reads as destroyed after many signals.

POSIX also allows _spurious wake-ups_, waits that return with no signal. At the release, the
waiting thread takes one internal choice, decoded as a Boolean
({ref "choice-layer-decoded-choices"}[Decoded choices]): one answer makes it wake at its next step
instead of entering the queue, then retake the mutex. A later spurious wake-up needs nothing more: a
blocked thread's state does not change while it waits, so waking at once and then not being
scheduled gives the same runs; a signal meanwhile picks among the waiters in the queue, as a POSIX
signal may unblock a waiter other than this one.

A wait makes nine accesses, one per step, and more when the relock blocks or the waiter wakes
spuriously. With an error-checking mutex, a step before the first loads the mutex's lock word and
returns `EPERM` when the thread does not hold the mutex
({ref "sync-objects-the-mutex"}[The mutex]), so the wait that goes on makes one more. With a mutex
that checks no owner, a step before the release clears glibc's owner field, and two after the
retake check and set it, as a lock does, so the wait makes twelve
({ref "sync-objects-a-mutex-that-checks-no-owner"}[A mutex that checks no owner]).

1. Count itself among the waiters ({name}`FVM.SyncObjects.Cond.wait`).
2. Read the counter ({name}`FVM.SyncObjects.Cond.read`).
3. Record the mutex's name, if it is the first waiter, or check the name.
4. Record the counter it read, as the latest waiter's record.
5. Count itself among the mutex's users.
6. Release the mutex, and enter the queue and block; after a spurious wake-up, one more step
   withdraws the record, as *Which waiters are blocked* explains.
7. Once a signal has woken it, resume from the queue and retake the mutex, as a lock does
   ({name}`FVM.SyncObjects.Cond.wake`).
8. Leave the mutex's users.
9. Leave the waiters, and return.

Step 3 binds the condition variable to one mutex ({name}`FVM.SyncObjects.Cond.bind`). The first
waiter, which found the count `0`, records its mutex's name; each later waiter checks it. The name
is kept until the last waiter's wait returns, since the count includes every waiter until then, and
it is read only while the count is not `0`, so it never needs clearing. A name left by an earlier
binding is harmless; the {ref "sync-objects-syncobjectscond"}[Reference] shows why. The check
relies on the mutex: two waits with one mutex each hold it from their count to their release, so a
later waiter reads the name only after the first has recorded it. A wait by a thread that does not
hold its mutex breaks that order; it is undefined behaviour, or returns `EPERM` before it begins,
except with a mutex that checks no owner, which lets it run
({ref "sync-objects-a-mutex-that-checks-no-owner"}[A mutex that checks no owner]).

The condition variable's other two calls take several steps too, and the chapter refers to each
step by its name. A destruction ({name}`FVM.SyncObjects.Cond.destroy`) makes two
accesses, one per step, and a third when it finds waiters counted:

1. _Exchange of the count:_ replace the count of waiters with the reserved word. A count destroyed
   already is undefined behaviour, and a wait that counts itself later finds the reserved word.
2. _Exchange of the counter:_ replace the counter with the reserved word, so that later signals and
   reads of the counter find it destroyed. With no waiter counted, the call returns.
3. _Verdict:_ when the exchange of the count found waiters counted, read the latest waiter's record
   and, with no access, the queue, and compare the record with the counter that the exchange of the
   counter replaced ({name}`FVM.SyncObjects.Cond.blocked`), as *Which waiters are blocked* explains.
   The verdict always ends the run, as undefined behaviour or outside the model.

An initialisation ({name}`FVM.SyncObjects.Cond.init`) makes two accesses, one per step:

1. _Store:_ one plain 64-bit store of `0` at the object, which zeroes the counter and, inside that
   word, the count of waiters.
2. _Withdrawal:_ a plain store of `1` in the latest waiter's record
   ({name}`FVM.SyncObjects.Cond.initRecord`), as *Which waiters are blocked* explains.

The two counts find the misuses of an object that a wait uses: a destruction of the condition
variable finds the count of waiters at its exchange of the count, and a destruction of the mutex
finds the count of users ({ref "sync-objects-the-mutex"}[The mutex]). An initialisation zeroes a
count, which then runs out before its last waiter leaves it: the waiter that finds `0`, at step 8
or 9, reports the misuse.

A waiter leaves both counts only after it has retaken the mutex, so it changes a count only while
it holds the mutex. For the count of users, that keeps a wait from beginning or ending between the
two steps of the mutex's destruction. Leaving the count of waiters when woken, before the relock,
would take its updates out from under the mutex, the signal changing the count of each waiter it
wakes. The price is a count that includes the woken waiters that have not yet returned.

*Which waiters are blocked.* POSIX makes a wait with another mutex, and a destruction, undefined
while a thread is blocked on the condition variable: the binding "remains in effect as long as at
least one thread is blocked", and a condition variable "upon which no threads are currently blocked"
may be destroyed, even while woken waiters have yet to return. A count that includes those waiters
cannot tell, but the queue can: it holds exactly the waiters that have released the mutex without
choosing a spurious wake-up and that no signal has woken, so a waiter in it is blocked, and a call
that a blocked waiter makes undefined reads it ({name}`FVM.SyncObjects.Cond.blocked`,
{name}`FVM.SyncObjects.Cond.clashCounter`). A waiter about to block is not in it yet. For that one,
each waiter, at step 4, while it holds its mutex, stores the counter value its wait began at in the
condition variable's _waiter's record_, over the previous waiter's. A waiter that wakes spuriously
withdraws the record, if it still holds its value, by a compare-exchange from that value to `1`,
which no counter that started at `0` equals. A condition variable that no call initialised, with
zero words, starts with the record `0`, which equals the counter only while no signal has moved the
counter from `0`, when no waiter can have been woken by a signal.

An initialisation's withdrawal sets the record to `1` too, so that no record from before the
initialisation is read as a waiter's. That changes few verdicts. A record from before the
initialisation can be read only while the waiters counted since have not recorded their own, by a
destruction or a wait with another mutex that overlaps their calls, which POSIX leaves undefined in
any case. On those interleavings the withdrawal turns undefined behaviour, where the old record
equalled the counter, into outside the model (*Blocked or woken* in
{ref "sync-objects-limits-of-the-objects"}[Limits]), and the interleaving where the waiter records
first stays undefined. The withdrawal's gain is that a condition variable that a call initialised is
not all zero, so a registry of initialised objects reports a copy of it (*Copies* in Limits).

The initialisation's store comes before its withdrawal, so that the step a registry notes is the
store, and a wait noted after the initialisation reads the zeroed counter
({ref "sync-objects-the-registry-of-initialised-objects"}[The registry of initialised objects]). A
wait that begins between the two steps, during the call, may have its record withdrawn, and a
destruction or a wait with another mutex then says outside the model where the record would have
said undefined.

Unless it was withdrawn, the latest waiter is blocked, or about to block, while the counter still
equals its record: no signal has reached the condition variable since its wait began, and a signal
before cannot wake it, since it enters the queue after its read. Once a signal has moved the
counter, the record no longer tells: the signal may have woken the latest waiter or not, and a
waiter that read the counter just before a signal that its signaller made without the mutex may
still be about to block. The queue shows those that have blocked; for the others, the verdicts say
outside the model where POSIX may say undefined. An initialisation during a wait can also set the
counter back to a waiter's record; a registry of initialised objects reports most such
initialisations itself ({ref "sync-objects-the-registry-of-initialised-objects"}[The registry of
initialised objects]).

A destruction that finds waiters counted, and a wait that finds another mutex's name, are undefined
behaviour when a waiter is in the queue; otherwise they compare the record with the counter. The
destruction's verdict compares the record with the counter that its exchange of the counter
replaced. The wait reads the record ({name}`FVM.SyncObjects.Cond.clash`), then the counter, in one
more step ({name}`FVM.SyncObjects.Cond.clashCounter`). It reads the record first so that the counter
it compares is the current one: a counter equal to the record shows that no signal has woken the
waiter whose record it read, even by the wait's last step. In both calls, when the two are equal,
the latest waiter is blocked, or about to block, and the call is undefined behaviour.

The wait also compares the record with the counter it read at its own start. When the two are
equal, no signal came between the two waits' reads of the counter, in either order. So the latest
waiter was blocked, or about to block, when this wait began, or began after it and was about to
block during it. POSIX judges a call as if at the beginning of its processing, so the wait is
undefined behaviour even if a signal has woken that waiter since.

A waiter counts itself before it reads the counter and records it, so a destruction between its
count and its record finds it counted while the record is still an earlier waiter's. The
destruction's verdict then decides by that earlier record, outside the model where it differs from
the counter. That interleaving is not the program's only one, and two others keep its undefined
behaviour:

- where the waiter reads the counter between the destruction's exchange of the counter and its
  verdict, the read finds the counter destroyed, which is undefined behaviour;
- where the waiter records its start before the verdict, the verdict finds the record equal to the
  counter it replaced, which is undefined behaviour unless a signal has moved the counter since the
  waiter's read. For a destruction that begins after the waiter's read, this interleaving is the
  only one left.

Otherwise, with no waiter in the queue and a record equal to no counter it is compared with, the
call is outside the model, since the library cannot tell whether a waiter is about to block
({ref "sync-objects-limits-of-the-objects"}[Limits]). The record and the counter differ after one
of three events:

- a signal has moved the counter since the latest waiter's start, so the latest waiter, or another,
  may have been woken, and one that read the counter before that signal may be about to block;
- the latest waiter woke spuriously and withdrew its record;
- an initialisation has withdrawn the record, or set the counter back, and a waiter counted since
  may be about to block.

Even where POSIX defines a wait with another mutex, the protocol cannot run it, since it keeps the
first mutex's name until the last waiter returns.

A woken waiter that finds the count destroyed when it leaves is outside the model too. A
destruction wrote that word after the waiter counted itself. If it counted this waiter, its verdict
decides on the interleavings where the verdict runs first; if it found the count zeroed by an
initialisation during the wait, that misuse goes unreported as such, unless a registry reported it
at the initialisation. A wait with another mutex that finds the counter destroyed is undefined
behaviour instead, as it would be at its count or at its first read of the counter: it has not
released its mutex, so no signal has unblocked it, and the destruction ran during its call, on a
condition variable in use, which POSIX leaves undefined.

## A mutex that checks no owner
%%%
tag := "sync-objects-a-mutex-that-checks-no-owner"
%%%

glibc's adaptive mutex type (`PTHREAD_MUTEX_ADAPTIVE_NP`) is an extension that POSIX does not name,
and the code of glibc 2.35 checks no owner: an unlock by any thread releases the mutex, a
condition wait by any thread runs, and a destruction refuses or destroys the mutex by a count
alone. POSIX answers the first for four types, not this one, so glibc's code is the only answer
there. It does answer the second: `pthread_cond_wait` makes a wait by a thread that does not hold
the mutex an error for an error-checking or robust mutex and "undefined behavior (for other
mutexes)", this type included; and `pthread_mutex_destroy` leaves a locked mutex, or one that a
condition wait uses, undefined. A program written for glibc may rely on those answers, so a language
that offers the type needs them as runs, not as undefined behaviour: where POSIX says undefined
behaviour and glibc answers, this kind gives glibc's answer. Every call of the kind is glibc's but
for two deviations from glibc: a use of a destroyed mutex (*A use of a destroyed mutex*), and a
condition wait whose check of the binding finds another mutex's name, or none yet (*The one case
outside the model*). glibc runs its normal type with the same unlock, trylock and condition wait,
and with a lock that differs only by the adaptive type's spin before it blocks
(`nptl/pthread_mutex_lock.c:136-153`), so a language may give glibc's normal type this kind too.
Such a language replaces POSIX's undefined behaviour, an unlock of a normal mutex by a thread that
does not own it, with glibc's answers; the normal kind stays POSIX's reading of that type.

glibc's answers come from two fields beside the lock word, which its calls update with plain
accesses and read in two places. The lock word alone cannot give them: it says who holds the mutex,
where glibc's destruction asks how many locks no unlock has matched yet, and its lock asks whether
an owner is recorded. So a mutex of this kind has three fields:

- *the lock word*, as under every kind: `0` when free, the taker's owner word while held, the
  reserved word once destroyed. glibc's holds `0`, `1` or `2`; the taker's owner word changes no
  answer here, since a relock blocks as a lock of a mutex that another thread holds does;
- *the owner field* ({name FVM.SyncObjects.Layout.owner}`owner`), glibc's `__owner`: a lock asserts
  that it is clear once it has taken the lock word, then sets it, a trylock sets it with no check,
  and every release clears it (`nptl/pthread_mutex_lock.c:155, 170`,
  `nptl/pthread_mutex_unlock.c:62`). The library stores the thread's owner word where glibc stores
  its thread id; only whether it is `0` is ever read;
- *the count of holders* ({name FVM.SyncObjects.Layout.holders}`holders`), glibc's `__nusers`,
  unsigned: a lock and a trylock add one to it, an unlock takes one from it, and a destruction
  reads it (`nptl/pthread_mutex_lock.c:171-172`, `nptl/pthread_mutex_destroy.c:31-34`). It is not
  the count of users, which counts the condition waits that use the mutex, under every kind.

glibc's x86-64 layout puts the two fields at the object's bytes `8` and `12`
(`sysdeps/x86/nptl/bits/struct_mutex.h:24-28`): the count lies inside the 64-bit word at the owner
field, as the layout requires, so that one 64-bit store of `0` zeroes both, as glibc's
initialisation zeroes the whole object (`nptl/pthread_mutex_init.c:89`).

*Accesses.* glibc reads and writes the two fields with plain accesses, and the `++` and `--` of
its count are each one memory add or subtract without the `lock` prefix: a read-modify-write that
is not atomic, which another thread's write can split. Each access to the two fields becomes a
`relaxed` access of its own step, and an update of the count a load and then a store, two steps, in
the order that Ubuntu 22.04's build of glibc 2.35 runs them (`libc6` `2.35-0ubuntu3`, amd64). That
build puts the count before the owner field in the unlock and the trylock, where the source puts the
owner field first (`nptl/pthread_mutex_unlock.c:62-65`, `nptl/pthread_mutex_trylock.c:78-79`); the
lock records the owner, then counts itself, in both. After a misuse, two threads may update a field
at once; plain accesses would then race, which is undefined behaviour under C11's rules, where the
build's code makes word-sized accesses, neither torn nor invented. A `relaxed` load or store is such
an access, and two threads that update the count between each other's load and store lose one
update, as a write that falls inside glibc's add or subtract does.

*The calls.* Each call makes glibc's accesses to the two fields, one per step, in that build's
order, beside those to the lock word that every kind makes:

:::table +header
*
  * call
  * its steps
  * glibc
*
  * initialisation
  * the 64-bit store of `0` at the object, as under every kind; then a 64-bit store of `0` at the
    owner field, which zeroes the count too
  * `nptl/pthread_mutex_init.c:89`
*
  * lock
  * the compare-exchange of every kind, a relock blocking until another thread's unlock or
    condition wait releases the word; once it has taken the lock word, a load of the owner field,
    which ends the program abnormally when the field is set; a store of the thread's owner word
    there; the count, one more, a load and a store; `0`
  * `nptl/pthread_mutex_lock.c:133-172`
*
  * trylock
  * the compare-exchange of every kind, `EBUSY` when held; once taken, the count one more, a load
    and a store; then the owner word stored, with no check of the owner field; `0`
  * `nptl/pthread_mutex_trylock.c:72-81`
*
  * unlock
  * the count one fewer, a load and a store; a store of `0` in the owner field; the exchange of the
    lock word with `0`, `release`, with no owner check; `0`, or undefined behaviour on a destroyed
    mutex
  * `nptl/pthread_mutex_unlock.c:61-72, 92-94`
*
  * destruction
  * a load of the count; not `0`, `EBUSY`, with nothing written; `0`, the lock word exchanged with
    the reserved word, then `0`, whether the mutex is locked or a condition wait uses it
  * `nptl/pthread_mutex_destroy.c:31-41`
*
  * condition wait
  * no check before it begins; before its release, a store of `0` in the owner field; the release,
    an exchange with no owner check; the retake, a lock's compare-exchange, check and store of the
    owner field, with no change to the count
  * `nptl/pthread_cond_wait.c:379-419, 607`, `nptl/pthread_mutex_cond_lock.c:20`
:::

A language's lock reaches these steps through {name}`FVM.SyncObjects.Mutex.lockByKind`, whose
compare-exchange goes on at the control `taken` once it has taken the lock word; a condition wait's
retake goes through it too, and leaves the count alone. Each step on the fields that several calls
share names its call, a {name}`FVM.SyncObjects.MutexCall`: a lock, a trylock, an unlock, or a
condition wait's retake with its condition variable; the step goes on as that call does. A thread
that ends holding the mutex leaves it held, as glibc leaves a mutex that is not robust, until
another thread's unlock releases it. Under the other kinds none of these calls makes an access to
the two fields.

*What gets glibc's answer.* The misuses that glibc's code answers, and their consequences, run as
they do there:

- *A relock* blocks as on a mutex that another thread holds, until another thread's unlock or
  condition wait releases the word, as glibc's futex wait ends at any unlock
  (`nptl/pthread_mutex_lock.c:145`); when none does, the thread stays blocked for good, a deadlock
  that the run does not report.
- *An unlock by a thread that does not hold the mutex* returns `0`, takes one from the count and
  clears the owner field. Of a free mutex, it leaves the count one less than the mutex's holders, so
  `2^32 − 1` with none. Of a mutex that another thread holds, it leaves the count right until that
  thread's own unlock, of a mutex it no longer holds, takes one more. Once the count is off, a later
  destruction of the free mutex finds it so, returns `EBUSY` and leaves the mutex usable, until an
  initialisation zeroes the count; and the next lock brings the count of the locked mutex to `0`,
  so that a destruction then destroys the mutex under its holder.
- *glibc's assertion.* A release whose clear of the owner field comes before another call's record
  of the owner, and whose exchange comes after that call's compare-exchange, frees the word before
  that call records itself, which it then does on a free mutex. A lock that takes the word next,
  before any release has cleared the field, finds it set, and the program ends abnormally, as
  glibc's failed `assert` ends it.
- *A condition wait by a thread that does not hold the mutex* runs, where POSIX leaves it
  undefined: its release clears the owner field and frees the word, and its retake checks and sets
  the field, neither changing the count. glibc's wait leaves the count alone so that a destruction
  finds a holder's wait by it (`nptl/pthread_cond_wait.c:372-376`); a thread that did not hold the
  mutex returns holding it, uncounted, so its unlock after the wait leaves the count one below, as
  above.
- *A destruction of a locked mutex, or of one that a condition wait uses*, which POSIX leaves
  undefined, reads the count alone, as glibc's does, and writes nothing before it decides: not `0`,
  as it is while a holder holds the mutex or waits with it, it returns `EBUSY` and leaves the mutex
  as it was, usable; `0`, after a misuse, it marks the lock word
  ({name}`FVM.SyncObjects.Mutex.markUnchecked`) and returns `0`, whatever the word held and
  whatever waits use the mutex.
- *Lost updates.* Two threads that both believe they hold the mutex, after one of these misuses,
  may update the count between each other's load and store, and one update is lost.

*A use of a destroyed mutex.* POSIX leaves undefined any use of a destroyed mutex, whatever the
type, and so does glibc's own comment on its destruction. It stays undefined behaviour under this
kind, as under every kind, and that is a deviation from glibc's code, which answers `EINVAL` and
leaves the mutex as it is: glibc's destruction marks the kind field, which every call reads first
(`nptl/pthread_mutex_destroy.c:36-39`, `nptl/pthread_mutex_lock.c:84-86, 600-602`), where the
library marks the lock word, as for every kind. So a thread blocked on a locked mutex that is
destroyed wakes and meets the mark, undefined behaviour, where in glibc it stays blocked.

*The abnormal end.* A failed assertion is an error of its own,
{name}`FVM.SyncObjects.SyncErr.abort`: not undefined behaviour, since glibc's code defines it, nor
a case that the library does not decide. Its default is "outside the model", so a language with no
abnormal end of its own needs nothing new, and one that has gives it
({ref "sync-objects-what-a-language-supplies"}[What a language supplies]).

*The one case outside the model.* The condition variable's binding relies on the mutex: a waiter
checks the name that the first waiter recorded only after that waiter has recorded it, because two
waits with one mutex each hold it from their count to their release
({ref "sync-objects-the-condition-variable"}[The condition variable]). A wait by a thread that does
not hold a mutex of this kind runs without that order, so its check may read the name before the
first waiter, with the same mutex, records it, and find none, or a stale one. The verdicts that
decide a wait with another mutex could then report undefined behaviour of a program that has none,
and they cannot tell this case from a true wait with another mutex. So a wait whose mutex checks no
owner and whose check finds another name, or none, ends outside the model
({name}`FVM.SyncObjects.Cond.bind`). The case is the protocol's, not glibc's, whose condition
variable records no mutex and runs the wait: the second deviation from glibc. Deciding it exactly
would need a check of the binding that does not rely on the mutex.

## The registry of initialised objects
%%%
tag := "sync-objects-the-registry-of-initialised-objects"
%%%

Some misuses that POSIX leaves undefined leave no trace in an object's words, so no protocol can
find them. An initialisation reads nothing, so it cannot see that the object is initialised
already, whether free, held or waited on. An object that no call initialised, with zeros for words,
looks like a free mutex or a condition variable with no waiter, and a copy of an object works as an
object of its own. A destroyed object whose words a program has written over no longer shows the
reserved word. A language that wants these reported keeps a _registry of initialised objects_ in its
shared memory: for each mutex or condition variable that its calls have met, the object's address,
its kind and whether it was destroyed. An object that the registry holds is a _live object_ until
a destruction marks it destroyed.

{name}`FVM.SyncObjects.Registry.note` gives the verdict on one call. It takes the registry, what the
call does to the object (an initialisation; a use, which is a lock, a trylock, an unlock, a wait or
a signal; or a destruction), the object's kind and address, and whether the words that the protocol
reads are all zero, which the language reads with no access. Its verdict is undefined behaviour, or
one of three answers, each with the registry after the call: the call goes on; the registry _cannot
tell_ whether the call is defined, and the call ends outside the model after its step; or _zero_,
for an object of zero words that the registry did not hold, which the language decides. A call
changes the registry at its first step, the one the language notes, so a destruction marks its
object destroyed before its later steps run. The table gives each verdict by what the registry holds
at the address:

:::table +header
*
  * the registry holds
  * an initialisation
  * a use
  * a destruction
*
  * a live object of the call's kind
  * undefined
  * goes on
  * goes on; the object is marked destroyed
*
  * a live object of the other kind
  * cannot tell
  * undefined
  * undefined
*
  * a destroyed object
  * goes on; the object is live again, of the call's kind
  * undefined
  * undefined
*
  * nothing, and the words are not all zero
  * goes on; the object is registered
  * undefined
  * undefined
*
  * nothing, and the words are all zero
  * zero; the object is registered
  * zero; the object is registered
  * zero; the object is registered as destroyed
:::

The registry judges by its record of each address, so it sees what the protocols miss: a second
initialisation, whatever the object's state; a use of an object that no call initialised, or of a
copy, at an address that no call initialised; and any call that begins on a destroyed object, other
than a new initialisation, which POSIX allows. It does not see what a program writes over a live
object, so a copy written over a live object of the same kind passes as that object. A destruction
of a live object goes on, since the protocol itself finds a held mutex or a condition variable with
waiters. An initialisation over a live object of the other kind reuses its storage, a case that
POSIX does not address, so the registry cannot tell.

*Zero words.* Nor does the registry hold whether an object that no call initialised was initialised
statically, by `PTHREAD_MUTEX_INITIALIZER` or `PTHREAD_COND_INITIALIZER`. Where the platform's
initialisers leave the protocol's words zero, which the protocols read as a free mutex or a
condition variable with no waiter, such an object looks like zeroed memory. It also looks like a
copy of a free mutex that no wait uses, or of a condition variable that no call has written; a
condition variable that a call initialised has its record withdrawn, at `1`, so a copy of it is
not taken for one of these. The registry then registers the object, as destroyed after a
destruction, and answers {name FVM.SyncObjects.Seen.zero}`zero`, which the language decides:

- accepted, as programs that use static initialisers need: a use or a destruction goes on as if a
  static initialiser had initialised the object, an initialisation as if none had, and a later
  initialisation, unless a destruction comes between, is undefined;
- refused: the call ends outside the model, and so does the first initialisation of any zeroed
  storage, such as a global variable that starts at zero, which the registry cannot tell from a
  second one.

*Noting a call.* {name}`FVM.SyncObjects.noted` wraps a call's first step in its note. The registry's
undefined behaviour comes first, before the step makes its access; then the step runs, with its own
undefined behaviour; and only after it does a call that the registry cannot tell, or an object of
zero words that the language refuses, end outside the model. So the step's undefined behaviour, the
registry's or its own, is reported before the registry's "outside the model".

Only the first step is noted, since the later steps belong to the same call: a blocked lock
retries, and a condition wait releases and retakes its mutex with the mutex's own steps, which are
no new calls. A wait uses two objects, so the language notes both, one noted step inside the other.

*Storage reused.* An address holds a new object once the storage there ends or begins a new
lifetime, as a freed block does when an allocation reuses it. The language then drops the objects in
that storage from the registry ({name}`FVM.SyncObjects.Registry.drop`), so that an initialisation
there is a new object's first, not a second one.

*An initialisation during a wait.* Without a registry, an initialisation during a wait is found
only when a waiter returns and leaves the count it zeroed
({ref "sync-objects-limits-of-the-objects"}[Limits]). A registry reports most such initialisations.
A condition variable in which a waiter is counted is live in the registry: the call's first step
registered it or found it registered, and a destruction between that step and the count, which an
error-checking mutex's check puts apart, makes the count find the reserved word, unless an
initialisation has registered the object again. While its storage lasts, it stays live until a
destruction marks it. So an initialisation that begins while the waiter is counted is undefined
behaviour at its note, its first step, before its stores.

One case escapes: an initialisation that begins during a destruction, after its exchange of the
count and before its last step ({ref "sync-objects-the-condition-variable"}[The condition
variable]), goes on, since the registry holds the object destroyed. What follows depends on the
destruction:

- if it counted a waiter, its verdict ends the run, as undefined or outside the model;
- if it counted none, its exchange of the counter marks the counter destroyed over the
  initialisation's store, so every later call on the object is undefined behaviour, a signal
  included; a wait that counted itself after the initialisation and read the counter before that
  mark blocks in the queue with nothing reported, until such a call.

An initialisation after a destruction during a wait cannot escape. A wait counts itself at its
first step, before it reads the counter, so the destruction's exchange of the count finds it
counted and the verdict ends the run, or the wait's count finds the reserved word, undefined
behaviour. With the counter read first, a destruction between the read and the count would find
no waiter counted, an initialisation after it would zero the count, and the wait would count itself
on the new object with a counter read from the old one: the destruction during the wait would go
unreported, and the waiter's record would hold the old object's counter.

The initialisation's two steps add no case, because its store comes first and is the step that the
registry notes. A wait noted after the store reads the zeroed counter and counts itself on the
zeroed count. A wait that begins between the store and the withdrawal runs during the call, a
misuse that the registry does not see, and the withdrawal can only take its record. With the
withdrawal first, such a wait would count itself and read the counter before the store, which would
then zero its count and set the counter back under it.

## The guard of a one-time initialisation
%%%
tag := "sync-objects-the-guard-of-a-one-time-initialisation"
%%%

A static variable inside a function is initialised the first time control passes its declaration,
once, even when threads arrive together. The Itanium C++ ABI gives it a 64-bit guard: a _done byte_,
the guard's first byte, which compiled code may read inline, with an `acquire` load, and runtime
calls that acquire, release and abort the initialisation. {name}`FVM.SyncObjects.Guard.check` makes
that load itself, as the acquisition's first step, so a language need not compile the inline read.
The library's protocol also uses a _claim_, a 32-bit field that the layout places, for instance in
the guard's other bytes, which the ABI leaves to the implementation, holding the owner word of the
thread that initialises the variable.

Acquiring takes two steps. The first reads the done byte; if it is set, the call returns `0`. The
second claims the guard with a compare-exchange of the claim from `0` to the thread's owner word,
and returns `1`: the caller initialises ({name}`FVM.SyncObjects.Guard.claim`). Releasing sets the
done byte. Aborting, for an initialisation that ends by an exception, clears the claim, so another
thread may try. Neither checks that the thread holds the claim, so a release or an abort by
another thread goes unreported.

A claim held by another thread blocks the thread until the done byte is set or the claim changes;
then it reads the done byte again: the mutex's blocking, with two ways to wake. Releasing does not
clear the claim, so a thread that read the done byte before the release and tries to claim after it
finds the claim held: it blocks, wakes at once since the byte is set, and returns `0`.

A claim that is the thread's own word means that control re-entered the declaration during its own
initialisation. The C++ standard, the ISO standard of the C++ language, leaves that undefined in
its rule on declaration statements, and so does the library.

## The wait queue
%%%
tag := "sync-objects-the-wait-queue"
%%%

A thread that waits for a word to change, such as a lock's state or a flag, should sleep rather than
spin, and the thread that changes the word then wakes the sleepers. The danger is the condition
variable's: a change and its wake-up that fall between the waiter's check of the word and its sleep
wake nobody, and the waiter sleeps for good. The wait queue has no mutex to close that gap, so it
closes it in one step: a wait reads the word, compares it with the value it expects and, when they
are equal, enters the word's queue and blocks ({name}`FVM.SyncObjects.WaitQueue.wait`). A notify
falls before that step, and the waiter reads the changed word, or after it, and finds the waiter
queued.

*Example: a lost wake-up.* Under WebAssembly's rules
({name FVM.SyncObjects.QueueParams.ordered}`ordered`), three threads share a word `a` and a flag
`g`, both `0`.

- Thread 0 waits on `a`, expecting `0`, and returns `r`: `0` when woken, `1` when `a` is not `0`.
- Thread 1 stores `1` in `a`, notifies one waiter of `a`, its count `n1`, and stores `1` in `g`.
- Thread 2 spins until it reads `g` at `1`, then notifies one waiter of `a`, its count `n2`.

Thread 2 is there so that a lost wake-up shows in the results: without it, the waiter that thread
1's notify missed would stay blocked for good, a deadlock that the run does not report. Suppose the
read and the entry into the queue were two steps. Thread 0 reads `0`; thread 1 runs to its end, and
its notify finds nobody; thread 0 enters the queue, and thread 2's notify wakes it. The run ends
with `r = 0`, `n1 = 0` and `n2 = 1`. WebAssembly forbids that end, since its wait is one event,
before thread 1's store or after it. In one step, every interleaving ends with `(r, n1, n2)` either
`(0, 1, 0)` or `(1, 0, 0)`, which the test module `FVM.Tests.SyncObjects.Queue` checks.

*The queues are not words.* A queue is a list of threads, from whose middle a thread that times out
leaves, so no access to one word changes it. The queues are the language's data in its shared
memory, which the protocol reads and replaces inside a step with no access
({name}`FVM.SyncObjects.QueueOps`): steps are atomic, so no other thread sees them half changed. A
waiter blocks on a condition that reads the queues,
"a notify has dequeued me, or my wait may end without one"
({name}`FVM.SyncObjects.WaitQueue.wakeCond`), and its second step
({name}`FVM.SyncObjects.WaitQueue.resume`) runs once the condition holds.

*A notify* dequeues the waiters it asks for, or all of them if fewer wait, and returns how many it
woke ({name}`FVM.SyncObjects.WaitQueue.notify`). Under `fifo`, it takes them from the front of the
queue. Without `fifo`, the notifying thread's oracle chooses them one by one, by internal choices
({ref "choice-layer-decoded-choices"}[Decoded choices]), so every choice is some run's.

*Ending without a notify.* A wait that may time out, or that spurious wake-ups may end, needs no
other thread to end it. Its condition holds as soon as it waits, so the scheduler chooses when its
second step runs: if a notify has dequeued it by then, it returns woken; otherwise it leaves the
queue and returns as left. A timeout is thus a choice of the schedule.

The condition variable decides a spurious wake-up differently, by the thread's oracle at the moment
it blocks ({ref "sync-objects-the-condition-variable"}[The condition variable]). That would not do
here: a waiter that leaves must also leave its queue, a change that other threads' notifies see, so
the leave is a step of the waiter, taken when the schedule runs it. The pool runs the second step of
any other wait only once a notify has dequeued it. Should a language run that step earlier, the step
blocks again rather than return as left, so an untimed wait under WebAssembly's rules never returns
as left.

*Happens-before.* WebAssembly orders the queue events of one word by happens-before, in the order
they happen: a value written before a notify is read without a race after the wait it ends. The
clock pass judges the races of a run with the order of its accesses and their orderings
({ref "races-how-the-pass-works"}[How it works] in Races along a run), so a queue event that made no
access would order nothing. Under `sync`, each queue event is therefore a ghost update of its key
({ref "sync-objects-what-a-language-supplies"}[What a language supplies]), and the queue events of a
key are then ordered as they happen: the later of two has seen all that the earlier had
({name}`FVM.SyncObjects.QueueRaces.ghost_chain`), and they order nothing else
({name}`FVM.SyncObjects.QueueRaces.hbPairs_chainAccs`).

The read of a wait that enters the queue sits between two ghost updates. The first orders the
earlier queue events before the read: without it, the read could race with a write that a thread
made before an earlier notify, which WebAssembly orders before the read. The second orders the read
before the later queue events.

A wait that finds another value enters no queue, but in WebAssembly it is still ordered with the
queue events of its word. In the web embedding a wait is ECMAScript's `Atomics.wait`, which reads
the word inside the critical section of the address's waiter list and, when the word holds another
value, leaves it and returns; entering the critical section synchronises with the last leave of it
(ECMA-262, §25.4.3.14 DoWait, §25.4.3.6 EnterCriticalSection). An instance that sets
`syncOnMismatch`, as WebAssembly's rules do, therefore places that wait's read between two ghost
updates too. An instance that does not makes none there: the wait is then no queue event, and an
update would order it, hiding a race.

For a language that proves that its own read, {name FVM.SyncObjects.QueueOps.load}`load`, places its
ghost updates so ({name}`FVM.SyncObjects.QueueOps.SyncSpec`), a theorem says that the protocol's
step around that read, a wait's first step, makes them exactly there
({name}`FVM.SyncObjects.WaitQueue.wait_run_sync`); a read that placed them otherwise would miss
edges, reporting races that WebAssembly does not have, or add some, hiding races that it has.

*Why the run's order is enough.* WebAssembly resumes a woken thread right after the notify, before
any other queue event of the word; the pool may run other threads first, the woken thread returning
at its own next step. The run that resumes it at once has WebAssembly's order. The others order
more events before the woken thread, which removes races and adds none, and lose only the edges
from its resumption to the queue events run meanwhile, which order nothing new: since its wait,
which precedes the notify, the woken thread has made no event. A race is a race of
the program when some run has it, so the queue's edges neither hide a race of WebAssembly's model
nor add one. Within one run, that the ghost updates give exactly the chain of the queue events is
a theorem ({name}`FVM.SyncObjects.QueueRaces.hbPairs_chainAccs`); the step from runs to the program,
that a later resumption hides no race, is this argument, under
{name}`FVM.SyncObjects.QueueOps.SyncSpec`, and not a theorem
({ref "sync-objects-limits-of-the-objects"}[Limits]).

*Without synchronisation.* The futex and C++20 give their queues no happens-before, so without
`sync` a queue's steps make no access beyond the wait's read. A relaxed update would not do: in
the clock pass, as in C11, a release fence followed by a relaxed update synchronises with an
acquire fence that follows a relaxed read of it. Relaxed queue updates would thus order a fence
before a notify with a fence after the wake-up, an edge C++20 does not give, since a notify modifies
nothing.

*Three specifications, two settings.* The rules ({ref "sync-objects-what-a-language-supplies"}[What
a language supplies]) and the language's choices for each specification:

:::table +header
*
  * specification
  * rules
  * the read
  * timed
  * count
  * how a wait ends
*
  * WebAssembly
  * {name FVM.SyncObjects.QueueParams.ordered}`ordered`
  * sequentially consistent, between ghost updates
  * a timeout of `0` or more
  * the instruction's
  * woken `0`, not equal `1`, left `2` (timed out)
*
  * futex
  * {name FVM.SyncObjects.QueueParams.loose}`loose`
  * the futex word's load, at the ordering the language gives it
  * a timeout given
  * the call's
  * woken `0`; not equal `EAGAIN`; left `0`, or, when timed, `0` or `ETIMEDOUT` as the language
    chooses
*
  * C++20
  * {name FVM.SyncObjects.QueueParams.loose}`loose`
  * a load at the call's ordering
  * never
  * one, or all (`none`)
  * not equal returns; woken or left waits again
:::

## The allocator's synchronisation
%%%
tag := "sync-objects-the-allocators-synchronisation"
%%%

A language whose blocks are allocated and freed at run time judges address reuse with the library
Bindings: the run's graph must have an order of its allocations and ends along which no two
overlapping blocks are alive at once ({ref "bindings-block-liveness"}[Block liveness]). For the
storage of C's and C++'s allocation functions, that order asks too little. It accepts a reuse of
storage by a thread that never learned that the storage was freed, as long as some order of the
events puts the end first. C11 promises more: a call to `free` or `realloc` that deallocates a
region "synchronizes with any allocation call that allocates all or part of the region", and in
C++20 each deallocation happens before the next allocation of its storage.

The _allocator's synchronisation_ asks the run for evidence of that promise
({name}`FVM.SyncObjects.AllocatorSync`): of two heap blocks whose ranges overlap, the thread that
allocates one of them must, before the event that marks that allocation, read the other's end, the
write that marked it gone. An allocator learns that storage is free by reading what the
deallocation wrote, so a language's allocation function makes that read when it reuses storage, and
the judgement rejects a run in which an allocation reused storage without it. It also rejects two
overlapping heap blocks allocated with neither freed, a double allocation, since neither end was
written.

The rule, {name}`FVM.SyncObjects.allocatorRule`, is a reuse rule of the library Bindings that
manages the heap blocks. The order exempts two blocks that a rule manages, so the rule alone judges
a reuse between heap blocks, and the order still judges every pair with another block, such as a
stack slot over heap storage. A reuse rule is a condition on the run's graph and is given no memory
model ({name}`FVM.Memory.Binding.ReuseRule`), and the allocator's rule serves every model, so it
asks for a read and leaves to the model whether the read synchronises, so that the freed block's
accesses happen before the new block's. The model decides it from the orderings of the end's write
and of the read, which the language chooses.

The rule is the C and C++ runtime's, as the mutex and the condition variable are POSIX's, so it
sits in this library rather than in Bindings: a language whose heap is C's reuses it, and one whose
runtime reuses storage under another protocol supplies a reuse rule of its own.

```lean -show
end SyncObjectsChapter
```

# Reference
%%%
tag := "sync-objects-reference"
%%%

Modules `FVM.Libraries.SyncObjects.*`, gathered by `FVM.Libraries.SyncObjects`, one section each.
Every section lists its main declarations, then shows the docstrings of the most important ones.

The library's imports: the core up to the memory layer (`FVM.Core.Effects.Monad`,
`FVM.Core.Effects.TickRead`, `FVM.Core.Effects.Rets`, `FVM.Core.Effects.Fixes`,
`FVM.Core.Choice.Decoders` and
`FVM.Core.Memory.VCGen`), the pool and the pool logic (`FVM.Libraries.Concurrency.Pool.Tid`,
`FVM.Libraries.Concurrency.Pool.Basic` and `FVM.Libraries.Concurrency.PoolLogic.Kit`),
`FVM.Libraries.Memory.WeakModels.C11Ord`, `FVM.Libraries.Memory.Races.Clock`, and
`FVM.Libraries.Memory.Binding.Liveness`.

The tests are `FVM.Tests.SyncObjects.Toy`, `.Signal`, `.Mutex`, `.Keeps`, `.Lock`, `.Logic`,
`.Queue`, `.QueueLogic`, `.QueueRaces`, `.Allocator` and `.Unfold`. `Toy` is the running example's
instance ({ref "sync-objects-a-shared-counter-under-a-mutex"}[A shared counter under a mutex]); it
explores every interleaving of a few threads, at the oracle that chooses no spurious wake-up, and
each check over every interleaving fails on one that the bound on moves cuts. It checks the reports
of a relock, an unlock of a mutex not held, a destroyed mutex locked, a locked mutex destroyed, a
wait without the mutex and a recursive initialisation.

With a thread that waits once, it checks that
every interleaving with a thread that destroys the waiter's mutex, or its condition variable,
reports a misuse, and that a thread that initialises either during the wait, then signals, has the
misuse reported on some interleaving. With a signal before the destruction, some interleaving is
undefined and some outside the model; with the destruction right after the signal that every waiter
waited for, no interleaving is undefined; with two waiters and one signal, the destruction finds the
waiter left in the queue and is undefined. A wait with another mutex, run from its read of the
record on given words, beside a signal or a destruction, is undefined where the record equals the
counter the wait began at or the counter it reads, or that counter reads as destroyed, and outside
the model otherwise. After an initialisation, a record from before it that equals the counter makes
neither a destruction nor a wait with another mutex undefined, and the condition variable's words
are no longer all zero; a wait that begins between an initialisation's two steps can have its record
withdrawn, and a destruction is then outside the model on that interleaving and undefined on others.
A signal that wraps the counter is outside the model. `Signal` runs on `Toy`'s instance: with two
waiters on a flag, a signal wakes one and leaves the other blocked for good where both blocked
before it, a stop that the pool's check of every continuation counts bad, and a broadcast ends every
continuation with the three threads done; a signal before a waiter's release, from a thread that
does not hold the mutex, does not wake it.

Outside the pool, `Toy` checks every verdict of
{name}`FVM.SyncObjects.Registry.note` at integer addresses, and, on its accesses with a note that
reads a fixed registry, the order in which a noted step reports. With a registry kept in its memory
and each call noted at its first step, it checks:

- that a waiter beside the initialisation of storage that held a condition variable, then a signal
  under the mutex, loses no wake-up in any interleaving;
- that a waiter and a signaller end as without a registry;
- that an initialisation while a waiter is counted is reported at its note, before the waiter's
  own report;
- that destroying a condition variable a thread waits on still faults;
- that a destruction and an initialisation during a wait lose no wake-up in any interleaving, with
  or without a registry.

Without a registry, it checks, on one interleaving, that an initialisation alone after a wait's read
loses no wake-up: the next signal wakes the waiter, which reports the initialisation when it leaves.
It also runs single interleavings move by move: the escape that
{ref "sync-objects-the-registry-of-initialised-objects"}[The registry of initialised objects]
names, and destructions during a wait. A destruction right after a wait's count is outside the
model, and undefined where the waiter reads the counter between the destruction's exchange of the
counter and its verdict; at that point, it is undefined on an object that no call initialised and
outside the model after an initialisation. A destruction that begins after the wait's read and its
name check is outside the model, and undefined where the waiter records its start before the
destruction begins.

`Mutex` runs the toy with a kind for each mutex ({name}`FVM.SyncObjects.MutexKind`) and pins each
kind's verdicts on a relock, an unlock by a thread that does not hold the mutex, free or held by
another thread, a trylock by the holder, `EBUSY` under every kind, and a condition wait by a thread
that does not hold the mutex:

- *the default type:* undefined behaviour for the relock and the unlock, and for the wait at its
  release; given explicitly, the kind ends every interleaving as the toy does;
- *a normal mutex:* the relock blocked for good with no fault, the pool stopped; the unlock
  undefined, and the wait at its release;
- *an error-checking mutex:* `EDEADLK` and `EPERM`, the mutex left as it was; the wait's `EPERM`,
  with nothing counted, and undefined behaviour on a destroyed mutex;
- *a mutex that checks no owner:* the relock blocked as the normal mutex's where no other thread
  releases the mutex; glibc's unlock, `0` and the count of holders one fewer, so that a later
  destruction of the free mutex returns `EBUSY` and leaves it usable, until an initialisation, and
  a destruction of it once locked again returns `0`; the unlock undefined on a destroyed mutex, the
  named deviation, and the holder's `0`, the count back to `0`; a destruction of a locked mutex
  `EBUSY` and the mutex left held, and so is one beside a holder's condition wait, on some
  interleaving; a trylock beside another thread's unlock then lock that ends the program abnormally
  on some interleaving, glibc's failed assertion, and without a fault on the others; the wait run
  with no fault, and the thread's unlock after it leaving the count one less than the mutex's
  holders, so that a destruction returns `EBUSY`; and a wait that finds the condition variable bound
  to another mutex outside the model.

Under each kind, two threads incrementing a counter, and a waiter beside a signaller, end as under
the default; a normal and an error-checking mutex in one thread each answer by their own kind; and
a holder's wait with an error-checking mutex, or with one that checks no owner, goes on and blocks
in the queue.

## `FVM.Libraries.SyncObjects.Atomics`
%%%
tag := "sync-objects-syncobjectsatomics"
%%%

The accesses and the errors ({ref "sync-objects-what-a-language-supplies"}[What a language
supplies]): the generic interface, which the wait queue's module imports alone.

- The accesses: {name}`FVM.SyncObjects.Access`, {name}`FVM.SyncObjects.RmwOp`.
- What an instance supplies: {name}`FVM.SyncObjects.Atomics` and an instance of
  {name}`FVM.SyncObjects.SyncErr`.

*The accesses.* `Atomics ε σ E μ P V` takes the errors `ε`, the thread's state `σ` and the events
`E` of the semantic monad ({ref "effects-layer-the-semantic-monad"}[The semantic monad]), the
shared memory `μ` that the pool keeps, the pointers `P` and the language's values `V`. Its fields:

- {name FVM.SyncObjects.Atomics.acc}`acc` runs an access and returns the value it read;
- {name FVM.SyncObjects.Atomics.int}`int` decodes a value as a `w`-bit integer. A value need not be
  a word and may fail to decode, so a protocol decodes only the values it uses: an access whose
  value it ignores, such as an initialising store, cannot fail at a decoding.

No field of `Atomics` uses `μ`: it is there for the objects' wake-up reads
({name}`FVM.SyncObjects.SyncOps.wordAt`).

*The errors.* {name FVM.SyncObjects.SyncErr.ub}`ub` is undefined behaviour,
{name FVM.SyncObjects.SyncErr.unsupported}`unsupported` is "outside the model", and
{name FVM.SyncObjects.SyncErr.abort}`abort` is an abnormal end of the program, which a lock of a
mutex that checks no owner raises where glibc's assertion fails; each takes a message, for `ub` the
rule broken, for `unsupported` the case, for `abort` the failed check. `abort` defaults to
`unsupported`. A decoding is a computation of the instance's monad, so one that fails raises an
error the instance chooses.

{docstring FVM.SyncObjects.Access}

{docstring FVM.SyncObjects.Atomics}

## `FVM.Libraries.SyncObjects.Ops`
%%%
tag := "sync-objects-syncobjectsops"
%%%

What the mutex, the condition variable and the guard ask beyond the accesses
({ref "sync-objects-what-a-language-supplies"}[What a language supplies]). The module imports
`FVM.Libraries.SyncObjects.Atomics`, so importing it gives both.

- What an instance supplies: {name}`FVM.SyncObjects.SyncOps`, with its coercion to the accesses
  {name}`FVM.SyncObjects.SyncOps.toAtomics`, and {name}`FVM.SyncObjects.Layout`.
- The defaults of its fields: {name}`FVM.SyncObjects.SyncOps.defaultNote`,
  {name}`FVM.SyncObjects.SyncOps.defaultMutexKind`.
- The kind of a mutex: {name}`FVM.SyncObjects.MutexKind`.
- What a registry of initialised objects notes: {name}`FVM.SyncObjects.ObjKind`,
  {name}`FVM.SyncObjects.Note`, {name}`FVM.SyncObjects.Seen`.

*The objects' operations.* `SyncOps ε σ E μ P V` extends `Atomics ε σ E μ P V` with six fields:

- {name FVM.SyncObjects.SyncOps.casRes}`casRes` decodes a value as what a compare-exchange read and
  whether it wrote; like `int`, a protocol runs it only on a value it uses;
- {name FVM.SyncObjects.SyncOps.wordAt}`wordAt` reads the `w`-bit word at a pointer of the shared
  memory with no access, for the conditions that blocked threads wait on
  ({ref "pool-layer-waits"}[Waits]). It gives `none` where the instance has no word, such as at a
  pointer outside its memory. Since `none` differs from every word read, the blocked thread's
  condition then holds, the thread wakes, and a lock or a claim retries its access there and meets
  the instance's own fault;
- {name FVM.SyncObjects.SyncOps.tag}`tag` gives an object's name, a 64-bit integer, with which a
  condition variable records the mutex its waiters use;
- {name FVM.SyncObjects.SyncOps.owner}`owner`, which has no default, gives the owner code of a
  thread id ({ref "sync-objects-the-mutex"}[The mutex]);
- {name FVM.SyncObjects.SyncOps.note}`note` notes what a call does to an object in the language's
  registry of initialised objects, and raises the registry's undefined behaviour; its default,
  {name}`FVM.SyncObjects.SyncOps.defaultNote`, answers `none` and keeps no registry
  ({ref "sync-objects-the-registry-of-initialised-objects"}[The registry of initialised objects]);
- {name FVM.SyncObjects.SyncOps.mutexKind}`mutexKind` gives the kind of the mutex at a pointer, read
  with no access; its default, {name}`FVM.SyncObjects.SyncOps.defaultMutexKind`, gives every mutex
  POSIX's default type ({ref "sync-objects-the-mutex"}[The mutex]);
- {name FVM.SyncObjects.SyncOps.checksNoOwner}`checksNoOwner` says whether the mutex at a pointer
  checks no owner, read with no access where a step needs only that, a destruction, whose steps are
  the same for every other kind; its default reads the kind, and a language answers it for a type
  it gives no kind, such as glibc's recursive one, which glibc destroys as any other
  (`nptl/pthread_mutex_destroy.c:31-41`). An instance made from another by
  `{ B with mutexKind := … }` keeps `B`'s answer, so it sets both.

An instance is built by field name, as
`{ acc := …, int := …, casRes := …, wordAt := …, tag := …, owner := fun t => t.enc }`, which keeps
the defaults of the last three. Its accesses are
{name}`FVM.SyncObjects.SyncOps.toAtomics`, which Lean inserts as a coercion where a declaration's
type is `Atomics` or where `(A : Atomics …)` is written out, but not at an argument whose type
parameters are still to be found, such as the wait queue's read built from them: write
`QueueOps.loadOf A.toAtomics`.

*The kinds.* {name}`FVM.SyncObjects.MutexKind` has four constructors: three of POSIX's types that
are not robust, {name FVM.SyncObjects.MutexKind.posixDefault}`posixDefault`,
{name FVM.SyncObjects.MutexKind.normal}`normal`, and
{name FVM.SyncObjects.MutexKind.errorcheck}`errorcheck`, which carries the platform's `EDEADLK` and
`EPERM`, in that order; and {name FVM.SyncObjects.MutexKind.unchecked}`unchecked`, glibc's adaptive
type, which checks no owner.

*The layout.* `Layout P` gives the platform's choices beside each object's first word, each field
but `ebusy` a function from the object's pointer to the field's pointer:

- {name FVM.SyncObjects.Layout.users}`users`, a mutex's 32-bit count of users, the condition waits
  that use it;
- {name FVM.SyncObjects.Layout.owner}`owner` and {name FVM.SyncObjects.Layout.holders}`holders`, a
  mutex's 32-bit owner field and count of holders, glibc's, which only a mutex that checks no owner
  reads or writes, the count inside the 64-bit word at the owner field;
- {name FVM.SyncObjects.Layout.waiters}`waiters`, a condition variable's 32-bit count of waiters;
- {name FVM.SyncObjects.Layout.bound}`bound`, the 64-bit name of the mutex that the condition
  variable's waiters use;
- {name FVM.SyncObjects.Layout.marked}`marked`, a condition variable's 32-bit waiter's record: the
  counter at which its latest waiter's wait began, or `1` once withdrawn
  ({name}`FVM.SyncObjects.Cond.withdrawn`);
- {name FVM.SyncObjects.Layout.claim}`claim`, a guard's 32-bit claim, which records the thread that
  initialises the guarded variable;
- {name FVM.SyncObjects.Layout.ebusy}`ebusy`, the status that a trylock of a held mutex returns,
  and a destruction of a mutex that checks no owner whose count of holders is not `0`, POSIX's
  `EBUSY`, whose number, like the fields' places, is the platform's.

{docstring FVM.SyncObjects.SyncOps}

{docstring FVM.SyncObjects.MutexKind}

{docstring FVM.SyncObjects.Layout}

## `FVM.Libraries.SyncObjects.Owner`
%%%
tag := "sync-objects-syncobjectsowner"
%%%

Owner words ({ref "sync-objects-the-mutex"}[The mutex]).

- {name}`FVM.SyncObjects.ownerWord`, {name}`FVM.SyncObjects.ownerWord?`,
  {name}`FVM.SyncObjects.ownerUnsupported`, {name}`FVM.SyncObjects.destroyedWord`.
- {name}`FVM.SyncObjects.ownerWord_toNat`, {name}`FVM.SyncObjects.ownerWord_ne_zero`,
  {name}`FVM.SyncObjects.ownerWord_ne_destroyed`, {name}`FVM.SyncObjects.ownerWord_inj`,
  {name}`FVM.SyncObjects.ownerWord?_tickRead`.

A thread's owner word exists when its owner code `n` satisfies `n + 2 < 2^32`.

{docstring FVM.SyncObjects.ownerWord?}

## `FVM.Libraries.SyncObjects.Step`
%%%
tag := "sync-objects-syncobjectsstep"
%%%

A call in progress ({ref "sync-objects-a-blocking-call-between-its-steps"}[A blocking call between
its steps]).

- {name}`FVM.SyncObjects.SyncStep`, {name}`FVM.SyncObjects.MutexCall`.

{docstring FVM.SyncObjects.SyncStep}

{docstring FVM.SyncObjects.MutexCall}

## `FVM.Libraries.SyncObjects.Mutex`
%%%
tag := "sync-objects-syncobjectsmutex"
%%%

The mutex ({ref "sync-objects-the-mutex"}[The mutex]).

:::table +header
*
  * call or step
  * access
  * undefined behaviour
*
  * {name}`FVM.SyncObjects.Mutex.init`
  * plain 64-bit store of `0` at the lock word, which zeroes the count of users too; then the
    mutex's kind read
  * none
*
  * {name}`FVM.SyncObjects.Mutex.initFields`, an initialisation's second step, checking no owner
  * plain 64-bit store of `0` at the owner field, which zeroes the count of holders too
  * none
*
  * {name}`FVM.SyncObjects.Mutex.lock`, {name}`FVM.SyncObjects.Mutex.lockThen`,
    {name}`FVM.SyncObjects.Mutex.blockOn`
  * compare-exchange from `0`, `acquire`; held, a block until the word changes, then a retry
  * a destroyed mutex
*
  * {name}`FVM.SyncObjects.Mutex.lockByKind`
  * the mutex's kind read; then the compare-exchange of {name}`FVM.SyncObjects.Mutex.lock`, which,
    checking no owner, goes on at `taken` once it has taken the word
  * as {name}`FVM.SyncObjects.Mutex.lock`
*
  * {name}`FVM.SyncObjects.Mutex.relock`, a lock that read the thread's own word
  * none; the mutex's kind read
  * the default type; a normal mutex blocks for good, one that checks no owner until another
    thread's unlock or condition wait releases the word, an error-checking one returns `EDEADLK`
*
  * {name}`FVM.SyncObjects.Mutex.ownerCheck`, checking no owner: a lock's, or a condition wait's
    retake's, step after it took the word
  * load of the owner field, `relaxed`
  * none; a field that is not `0`: an abnormal end ({name}`FVM.SyncObjects.SyncErr.abort`)
*
  * {name}`FVM.SyncObjects.Mutex.ownerSet`, the next step, or a trylock's last, after it counted
    itself
  * store of the thread's owner word in the owner field, `relaxed`; a trylock then returns `0`
  * none
*
  * {name}`FVM.SyncObjects.Mutex.holdersRead`, {name}`FVM.SyncObjects.Mutex.holdersWrite`, the
    next two steps of a lock, not of a retake, or of a trylock after it took the word;
    {name}`FVM.SyncObjects.Mutex.holdersWrite` alone, an unlock's second step
  * load, then store, of the count of holders, one more, unsigned, `relaxed`; an unlock's store of
    the count one fewer
  * none
*
  * {name}`FVM.SyncObjects.Mutex.ownerClear`, an unlock's step after its store of the count
  * store of `0` in the owner field, `relaxed`
  * none
*
  * {name}`FVM.SyncObjects.Mutex.trylock`
  * compare-exchange from `0`, `acquire`, `relaxed` on failure; held, `EBUSY`, under every kind;
    taken, the mutex's kind read
  * a destroyed mutex
*
  * {name}`FVM.SyncObjects.Mutex.unlock`, {name}`FVM.SyncObjects.Mutex.unlockCheck`
  * exchange with `0`, `release`
  * a word other than the thread's own
*
  * {name}`FVM.SyncObjects.Mutex.unlockStatus`
  * the mutex's kind read; the default and normal kinds, as {name}`FVM.SyncObjects.Mutex.unlock`;
    error-checking, compare-exchange from the owner word to `0`, `release`, `relaxed` on failure,
    `EPERM` when it fails; checking no owner, load of the count of holders, `relaxed`, then its
    store one fewer, the owner field's clear and the release at the next steps
  * the default and normal kinds, as {name}`FVM.SyncObjects.Mutex.unlock`; error-checking, a
    destroyed mutex; checking no owner, none
*
  * {name}`FVM.SyncObjects.Mutex.releaseWord`, {name}`FVM.SyncObjects.Mutex.unlockRelease`, the
    last step of an unlock checking no owner, and a condition wait's release with such a mutex
  * exchange with `0`, `release`, with no owner check
  * a destroyed mutex
*
  * {name}`FVM.SyncObjects.Mutex.destroy`
  * whether the mutex checks no owner asked, with no access
    ({name}`FVM.SyncObjects.SyncOps.checksNoOwner`); if it does, load of the count of holders,
    `relaxed`, and `EBUSY` when it is not `0`, with nothing written; otherwise as
    {name}`FVM.SyncObjects.Mutex.mark`
  * checking no owner, none; otherwise as {name}`FVM.SyncObjects.Mutex.mark`
*
  * {name}`FVM.SyncObjects.Mutex.mark`, the first step under the other kinds
  * exchange of the lock word with the reserved word, `relaxed`
  * a locked or destroyed mutex
*
  * {name}`FVM.SyncObjects.Mutex.checkUsers`, the next step
  * add `0` to the count of users, `relaxed`
  * a count that is not `0`: a condition wait uses the mutex
*
  * {name}`FVM.SyncObjects.Mutex.markUnchecked`, checking no owner, the next step after a count of
    `0`, which returns `0`
  * exchange of the lock word with the reserved word, `relaxed`
  * a destroyed mutex, a deviation: glibc answers `EINVAL`
:::

Under POSIX's default kind, the calls are those of a mutex of one kind:
{name}`FVM.SyncObjects.Mutex.lockThen_posixDefault` gives a lock's end after its compare-exchange as
the library's with one kind, {name}`FVM.SyncObjects.Mutex.lockByKind_posixDefault` the lock that a
language calls as {name}`FVM.SyncObjects.Mutex.lock`, as
{name}`FVM.SyncObjects.Mutex.lockByKind_of_ne` does at every kind but the one that checks no owner,
and {name}`FVM.SyncObjects.Mutex.unlockStatus_posixDefault`, with
{name}`FVM.SyncObjects.Mutex.unlockStatus_of_unlock` at the normal kind too, gives the unlock that
returns a status as {name}`FVM.SyncObjects.Mutex.unlock`, then `0`. Each takes the kind's read as a
hypothesis, which an instance that keeps the field's default proves by `rfl`.

Tests: `FVM.Tests.SyncObjects.Mutex` pins each kind's verdicts on the toy instance, the values of
the count of holders that a lock and an unlock of a mutex that checks no owner leave, the owner
that a lock records, and what its destruction returns.

{docstring FVM.SyncObjects.Mutex.lock}

{docstring FVM.SyncObjects.Mutex.lockByKind}

{docstring FVM.SyncObjects.Mutex.relock}

{docstring FVM.SyncObjects.Mutex.unlock}

{docstring FVM.SyncObjects.Mutex.unlockStatus}

{docstring FVM.SyncObjects.Mutex.destroy}

## `FVM.Libraries.SyncObjects.Cond`
%%%
tag := "sync-objects-syncobjectscond"
%%%

The condition variable ({ref "sync-objects-the-condition-variable"}[The condition variable]).

:::table +header
*
  * call or step
  * access
  * undefined behaviour
*
  * {name}`FVM.SyncObjects.Cond.init`
  * plain 64-bit store of `0` at the counter, which zeroes the count of waiters too
  * none
*
  * {name}`FVM.SyncObjects.Cond.initRecord`, an initialisation's second step
  * plain store of `1` in the waiter's record, which withdraws it
  * none
*
  * {name}`FVM.SyncObjects.Cond.signal` (signal and broadcast)
  * add `2` to the counter, `release`; then, with no access, wake one waiter of the queue, or every
    one
  * a destroyed condition variable; outside the model: a counter that wraps
*
  * {name}`FVM.SyncObjects.Cond.wait`
  * add `1` to the count of waiters, `relaxed`
  * a destroyed count: a destruction began
*
  * {name}`FVM.SyncObjects.Cond.waitStatus`, `pthread_cond_wait`
  * the mutex's kind read; the default and normal kinds, and checking no owner, as
    {name}`FVM.SyncObjects.Cond.wait`; error-checking, load of the lock word, `relaxed`, then
    {name}`FVM.SyncObjects.Cond.wait` at the next step, or `EPERM` when the word is not the thread's
    owner word
  * the default and normal kinds, and checking no owner, as {name}`FVM.SyncObjects.Cond.wait`;
    error-checking, a destroyed mutex
*
  * {name}`FVM.SyncObjects.Cond.read`
  * load of the counter, `relaxed`
  * a destroyed condition variable: a destruction that counted this waiter
*
  * {name}`FVM.SyncObjects.Cond.bind`
  * the first waiter stores its mutex's name, a later one loads it, `relaxed`
  * none; another mutex's name goes on to {name}`FVM.SyncObjects.Cond.clash`, but, when the
    waiter's mutex checks no owner, is outside the model
*
  * {name}`FVM.SyncObjects.Cond.mark`
  * store of the counter read in the waiter's record, `relaxed`
  * none
*
  * {name}`FVM.SyncObjects.Cond.clash`, after another mutex's name
  * load of the waiter's record, `relaxed`
  * none; the next step decides
*
  * {name}`FVM.SyncObjects.Cond.clashCounter`, the next step
  * load of the counter, `relaxed`; then, with no access, the queue
  * a destroyed counter: a destroyed condition variable; a waiter in the queue, or a record equal to
    the counter the wait began at or to this one: another thread waits with another mutex;
    otherwise outside the model
*
  * {name}`FVM.SyncObjects.Cond.use`
  * add `1` to the mutex's count of users, `relaxed`; then the mutex's kind read
  * none
*
  * {name}`FVM.SyncObjects.Cond.clear`, the next step, checking no owner
  * store of `0` in the mutex's owner field, `relaxed`
  * none
*
  * {name}`FVM.SyncObjects.Cond.release`
  * the mutex's kind read; the mutex's release, {name}`FVM.SyncObjects.Mutex.unlock`, or, checking
    no owner, {name}`FVM.SyncObjects.Mutex.releaseWord`; then, with no access, the entry into the
    queue and a block, or a spurious wake-up
  * the release's owner check; checking no owner, a destroyed mutex
*
  * {name}`FVM.SyncObjects.Cond.wake`, once a signal has woken the waiter
  * with no access, the resumption from the queue; then the compare-exchange of
    {name}`FVM.SyncObjects.Mutex.lockByKind`, retried after a block; checking no owner, the owner
    field's check and store at the next two steps, with no change to the count of holders
  * the lock's: a destroyed mutex; the thread's own word, for POSIX's default type only: a normal
    mutex and one that checks no owner block, and an error-checking one's `EDEADLK` is
    ignored, the wait going on with the mutex held; checking no owner, an owner field that is not
    `0` ends the program abnormally
*
  * {name}`FVM.SyncObjects.Cond.spur`, after a spurious wake-up
  * compare-exchange of the waiter's record from the counter read to `1`, `relaxed`
  * none
*
  * {name}`FVM.SyncObjects.Cond.unuse`
  * subtract `1` from the mutex's count of users, `relaxed`
  * a count of `0`: the mutex was initialised during the wait
*
  * {name}`FVM.SyncObjects.Cond.leave`
  * subtract `1` from the count of waiters, `relaxed`
  * a count of `0`: the condition variable was initialised during the wait; outside the model: the
    reserved word, a destruction during the wait
*
  * {name}`FVM.SyncObjects.Cond.destroy`
  * exchange of the count of waiters with the reserved word, `relaxed`
  * a destroyed condition variable
*
  * {name}`FVM.SyncObjects.Cond.destroyCounter`, a destruction's second step, no thread counted
  * exchange of the counter with the reserved word, `relaxed`
  * a destroyed condition variable
*
  * {name}`FVM.SyncObjects.Cond.destroyBusy`, a destruction's second step, threads counted
  * exchange of the counter with the reserved word, `relaxed`
  * a destroyed condition variable
*
  * {name}`FVM.SyncObjects.Cond.blocked`, a destruction's third step
  * load of the waiter's record, `relaxed`; then, with no access, the queue
  * a waiter in the queue, or a record equal to the counter replaced: threads wait on the condition
    variable; otherwise outside the model
:::

The condition variable's queue is the wait queue's, under the rules
{name}`FVM.SyncObjects.Cond.queueRules`: any order, no spurious wake-up, no ghost update.

*Example: a flag.* A waiter takes the mutex, loads a flag and waits while it is `0`; a signaller
takes the mutex, sets the flag and signals. Say the waiter releases the mutex and enters the queue,
and the signaller then takes the mutex, sets the flag and signals. Notice that the signal wakes the
waiter though the waiter has not run since its release: the signal fell between the release and the
wake-up, and was not lost. The test module `FVM.Tests.SyncObjects.Toy` checks that every
interleaving of the two threads (`waiter`, `signaller`) ends with both done, the flag set and no
waiter left; it explores schedules, not spurious wake-ups.

*Example: a signal where a broadcast is needed.* Two waiters as above, and a thread that sets the
flag and signals once. Where both waiters block before the signal, it wakes one; the other stays in
the queue, and once the first has returned the pool stops with it blocked: a stop with a thread not
finished, which the usual bad ends of a pool run count bad. With a broadcast in place of the signal,
both wake and every run from there ends with the three threads done. The test module
`FVM.Tests.SyncObjects.Signal` checks both on the toy instance, from the moment both waiters have
blocked.

*A stale name.* A name left by an earlier binding can still be read before the first waiter
records its own. That loses nothing, because the pool reports undefined behaviour
({name}`FVM.Concurrency.PostUB.Reports`) when a run of any interleaving reaches it and the model of
runs accepts that run
({ref "pool-layer-after-undefined-behaviour"}[After undefined behaviour]). With the name of a
mutex `M` left from an earlier binding:

1. Thread `a`, holding a mutex `N`, counts itself: it is the first waiter.
2. Thread `b`, holding `M`, counts itself: it is not the first.
3. Thread `b` reads the name `M`, its own mutex's, and reports no misuse.
4. Thread `a` records `N`; both go on to wait, with two mutexes.

On the interleaving that runs `a`'s recordings, of its mutex's name and of the counter, before
`b`'s read, `b` reads `N`, finds `a`'s record equal to the counter when no signal has come since `a`
began, and reports the misuse.

The seventh step of a wait, once a signal has woken it, resumes from the queue and retakes the
mutex as {name}`FVM.SyncObjects.Mutex.lockByKind` does, with its own control at `taken`, from which
a mutex that checks no owner checks and sets its owner field and leaves the count of holders.

{docstring FVM.SyncObjects.Cond.signal}

{docstring FVM.SyncObjects.Cond.bind}

{docstring FVM.SyncObjects.Cond.clashCounter}

{docstring FVM.SyncObjects.Cond.release}

## `FVM.Libraries.SyncObjects.Guard`
%%%
tag := "sync-objects-syncobjectsguard"
%%%

The guard ({ref "sync-objects-the-guard-of-a-one-time-initialisation"}[The guard of a one-time
initialisation]).

- Acquiring: {name}`FVM.SyncObjects.Guard.check`, an `acquire` load of the done byte;
  {name}`FVM.SyncObjects.Guard.claim`, a compare-exchange of the claim from `0` to the owner word,
  `acquire`, undefined when the claim is the thread's own word.
- {name}`FVM.SyncObjects.Guard.release`, a `release` store of `1` in the done byte;
  {name}`FVM.SyncObjects.Guard.abort`, a `release` store of `0` in the claim.

{docstring FVM.SyncObjects.Guard.check}

## `FVM.Libraries.SyncObjects.Registry`
%%%
tag := "sync-objects-syncobjectsregistry"
%%%

The registry of initialised objects ({ref "sync-objects-the-registry-of-initialised-objects"}[The
registry of initialised objects]).

- The registry: {name}`FVM.SyncObjects.Obj`, {name}`FVM.SyncObjects.Registry.note`,
  {name}`FVM.SyncObjects.Registry.drop`, {name}`FVM.SyncObjects.ObjKind.words`,
  {name}`FVM.SyncObjects.ObjKind.name`.
- A call's step noted: {name}`FVM.SyncObjects.noted`, {name}`FVM.SyncObjects.noted_rets`,
  {name}`FVM.SyncObjects.noted_tickRead`.

`Registry.note os name n k key zero` takes the registry `os`, the call's name for its messages,
what the call does `n`, the object's kind `k` and address `key`, and whether the object's words are
all zero. `noted A name n k q zero x` takes the accesses, the same call, kind and pointer, the
language's reading of an object of zero words that no call initialised (`none` accepts it, `some
why` refuses it with the message `why`), and the step `x`.

{docstring FVM.SyncObjects.Registry.note}

{docstring FVM.SyncObjects.noted}

## `FVM.Libraries.SyncObjects.Run`
%%%
tag := "sync-objects-syncobjectsrun"
%%%

A call's next step, what each step ends in, and how it reads the oracles
({ref "sync-objects-a-blocking-call-between-its-steps"}[A blocking call between its steps]).

- {name}`FVM.SyncObjects.SyncStep.run`.
- What a step ends in: {name}`FVM.SyncObjects.Wake`, {name}`FVM.SyncObjects.SyncStep.run_rets`, and
  one theorem per function that runs a step, a call's first or a later one, such as
  {name}`FVM.SyncObjects.Mutex.lock_rets` and {name}`FVM.SyncObjects.Cond.release_rets`; a condition
  wait's block in its queue reads the shared memory through the queues only
  ({name}`FVM.SyncObjects.QueueOps.Wake`).
- What a step reads: {name}`FVM.SyncObjects.SyncOps.TickReads`,
  {name}`FVM.SyncObjects.SyncStep.run_tickRead`, and one theorem per function, such as
  {name}`FVM.SyncObjects.Mutex.lock_tickRead` and {name}`FVM.SyncObjects.Cond.release_tickRead`.
- Which keys a step changes: {name}`FVM.SyncObjects.SyncOps.Keeps`,
  {name}`FVM.SyncObjects.SyncStep.queue?`, {name}`FVM.SyncObjects.SyncStep.run_keeps`, and
  {name}`FVM.SyncObjects.Cond.release_keeps`, {name}`FVM.SyncObjects.Cond.wake_keeps` and
  {name}`FVM.SyncObjects.Cond.signal_keeps`, the three that change a queue.

Tests: `FVM.Tests.SyncObjects.Keeps` shows that the toy instance's accesses keep its queues and
that its queue operations meet {name FVM.SyncObjects.QueueOps.KeepSpec}`QueueOps.KeepSpec`, and
applies the theorems on which keys a step changes to it.

{docstring FVM.SyncObjects.Wake}

{docstring FVM.SyncObjects.SyncStep.run_rets}

{docstring FVM.SyncObjects.SyncOps.TickReads}

{docstring FVM.SyncObjects.SyncStep.run_tickRead}

{docstring FVM.SyncObjects.SyncStep.run_keeps}

## `FVM.Libraries.SyncObjects.Lock`
%%%
tag := "sync-objects-syncobjectslock"
%%%

The lock resource ({ref "sync-objects-the-lock-in-the-pool-logic"}[The lock in the pool logic]).

- {name}`FVM.SyncObjects.WordLaws`, with {name FVM.SyncObjects.WordLaws.halves}`halves`,
  {name FVM.SyncObjects.WordLaws.agree}`agree` and {name FVM.SyncObjects.WordLaws.excl}`excl`.
- {name}`FVM.SyncObjects.Lock.res`, {name}`FVM.SyncObjects.Lock.held`,
  {name}`FVM.SyncObjects.Lock.res_free`, {name}`FVM.SyncObjects.Lock.res_held`.
- {name}`FVM.SyncObjects.Lock.pre`, {name}`FVM.SyncObjects.Lock.find`,
  {name}`FVM.SyncObjects.Lock.release`.

Tests: `FVM.Tests.SyncObjects.Lock` takes the word as one cell of the memory layer's resources,
proves its three laws, and finds the lock free or held by another thread and releases it.

{docstring FVM.SyncObjects.Lock.res}

{docstring FVM.SyncObjects.Lock.find}

## `FVM.Libraries.SyncObjects.Logic`
%%%
tag := "sync-objects-syncobjectslogic"
%%%

The triples of the lock ({ref "sync-objects-the-lock-in-the-pool-logic"}[The lock in the pool
logic]).

- {name}`FVM.SyncObjects.Mutex.Spec`, {name}`FVM.SyncObjects.triple_owner`.
- {name}`FVM.SyncObjects.Mutex.triple_lock`, {name}`FVM.SyncObjects.Mutex.triple_unlock`, and their
  forms with a frame `F` beside what the thread owns, {name}`FVM.SyncObjects.Mutex.triple_lockF` and
  {name}`FVM.SyncObjects.Mutex.triple_unlockF`.

Each triple takes `hQE`: the thread has an owner word (`A.owner i + 2 < 2^32`), or the
error assertion allows the error {name}`FVM.SyncObjects.ownerUnsupported`. Taking also takes
`hexcl`: two copies of the thread's token never hold together.

Tests: `FVM.Tests.SyncObjects.Logic` gives an instance on the memory layer's toy memory, whose
compare-exchange and exchange are a load and a store in one step, proves its
{name FVM.SyncObjects.Mutex.Spec}`Mutex.Spec`, and obtains the two triples for it, and the release's
for its unlock that returns a status, at its default kind.

{docstring FVM.SyncObjects.Mutex.Spec}

{docstring FVM.SyncObjects.Mutex.triple_lockF}

{docstring FVM.SyncObjects.Mutex.triple_unlockF}

## `FVM.Libraries.SyncObjects.WaitQueue`
%%%
tag := "sync-objects-syncobjectswaitqueue"
%%%

The wait queue ({ref "sync-objects-the-wait-queue"}[The wait queue]).

- The rules: {name}`FVM.SyncObjects.QueueParams`, {name}`FVM.SyncObjects.QueueParams.ordered`,
  {name}`FVM.SyncObjects.QueueParams.loose`.
- The state: {name}`FVM.SyncObjects.QueueState`, with {name}`FVM.SyncObjects.QueueState.enq`,
  {name}`FVM.SyncObjects.QueueState.deq`, {name}`FVM.SyncObjects.QueueState.leave`,
  {name}`FVM.SyncObjects.QueueState.unwake`, {name}`FVM.SyncObjects.QueueState.Idle` and
  {name}`FVM.SyncObjects.QueueState.Wf`.
- The transitions: {name}`FVM.SyncObjects.QueueEv`, {name}`FVM.SyncObjects.QueueStep`, and
  {name}`FVM.SyncObjects.QueueStep.notify_fifo`, {name}`FVM.SyncObjects.QueueStep.notify_fifo_lt`,
  {name}`FVM.SyncObjects.QueueStep.notify_any_count`, {name}`FVM.SyncObjects.QueueStep.leave_only`,
  {name}`FVM.SyncObjects.QueueStep.wf`.
- What an instance supplies: {name}`FVM.SyncObjects.QueueOps`,
  {name}`FVM.SyncObjects.QueueOps.loadOf`.
- The protocol: {name}`FVM.SyncObjects.QueueOps.ghostIf`, {name}`FVM.SyncObjects.WaitEnd`,
  {name}`FVM.SyncObjects.WaitQueue.wakeCond`, {name}`FVM.SyncObjects.WaitQueue.wait`,
  {name}`FVM.SyncObjects.WaitQueue.resume`, {name}`FVM.SyncObjects.WaitQueue.pick`,
  {name}`FVM.SyncObjects.WaitQueue.order`, {name}`FVM.SyncObjects.WaitQueue.notify`.
- What a step ends in: {name}`FVM.SyncObjects.QueueOps.Wake`,
  {name}`FVM.SyncObjects.WaitQueue.wakeCond_eq_true`,
  {name}`FVM.SyncObjects.WaitQueue.resume_isSome_iff`, {name}`FVM.SyncObjects.WaitQueue.wait_rets`,
  {name}`FVM.SyncObjects.WaitQueue.resume_rets`.
- What a step reads: {name}`FVM.SyncObjects.QueueOps.TickReads`,
  {name}`FVM.SyncObjects.WaitQueue.wait_tickRead`,
  {name}`FVM.SyncObjects.WaitQueue.resume_tickRead`,
  {name}`FVM.SyncObjects.WaitQueue.notify_tickRead`.
- Where the ghost updates fall: {name}`FVM.SyncObjects.RunsTo`,
  {name}`FVM.SyncObjects.QueueOps.bracketed`, {name}`FVM.SyncObjects.QueueOps.SyncSpec`,
  {name}`FVM.SyncObjects.QueueOps.PlainSpec`, {name}`FVM.SyncObjects.WaitQueue.wait_run_sync`.
- Which keys a step changes: {name}`FVM.SyncObjects.QueueOps.KeepSpec`,
  {name}`FVM.SyncObjects.WaitQueue.notify_keeps`, {name}`FVM.SyncObjects.WaitQueue.resume_keeps`,
  and the state's changes, which keep the waiters of every key but their own:
  {name}`FVM.SyncObjects.QueueState.enq_waiters_of_ne`,
  {name}`FVM.SyncObjects.QueueState.deq_waiters_of_ne`,
  {name}`FVM.SyncObjects.QueueState.leave_waiters_of_ne`,
  {name}`FVM.SyncObjects.QueueState.unwake_waiters`.

Tests: `FVM.Tests.SyncObjects.Queue` gives a toy instance whose shared memory holds its words, its
queues and a log of its accesses, and runs the two settings, with C++20's wait loop, over every
interleaving of small programs up to a bound on the moves. Its instance for WebAssembly's setting
makes each ghost update a read-modify-write of a ghost word past the words the tests use and proves
{name FVM.SyncObjects.QueueOps.SyncSpec}`QueueOps.SyncSpec`; its instance for the futex's and
C++20's proves {name FVM.SyncObjects.QueueOps.PlainSpec}`QueueOps.PlainSpec`.
An interleaving that the bound cuts is kept and flagged, and every check over every interleaving
requires that none was cut, except on C++20's wait loop: there a spurious wake-up sends the loop
round again, some interleavings never end, and the checks read the interleavings up to the bound.
Among its checks: no wake-up is lost between a wait's read and its entry into the queue; under
`fifo`, a notify wakes the oldest waiter; a waiter that timed out is not counted; without `fifo`,
the notifier's oracle can wake the younger waiter; under `sync`, a wait that enters the queue makes
a ghost update before its read and one after, and a wait that finds another value makes them too
on the instance that sets `syncOnMismatch`, and none on the one that does not; without `sync`, no
step makes one.

{docstring FVM.SyncObjects.QueueParams}

{docstring FVM.SyncObjects.QueueOps}

{docstring FVM.SyncObjects.WaitQueue.wait}

{docstring FVM.SyncObjects.WaitQueue.resume}

{docstring FVM.SyncObjects.WaitQueue.notify}

{docstring FVM.SyncObjects.QueueOps.SyncSpec}

{docstring FVM.SyncObjects.QueueOps.KeepSpec}

## `FVM.Libraries.SyncObjects.QueueLogic`
%%%
tag := "sync-objects-syncobjectsqueuelogic"
%%%

The triples of the wait queue's steps ({ref "sync-objects-the-wait-queue-in-the-pool-logic"}[The
wait queue in the pool logic]).

- What the instance proves: {name}`FVM.SyncObjects.QueueOps.Spec`,
  {name}`FVM.SyncObjects.QueueOps.LoadSpec`.
- The triples: {name}`FVM.SyncObjects.WaitQueue.triple_wait`,
  {name}`FVM.SyncObjects.WaitQueue.triple_resume`, {name}`FVM.SyncObjects.WaitQueue.triple_notify`,
  and their forms with a frame `F` beside what the thread owns,
  {name}`FVM.SyncObjects.WaitQueue.triple_waitF`, {name}`FVM.SyncObjects.WaitQueue.triple_resumeF`
  and {name}`FVM.SyncObjects.WaitQueue.triple_notifyF`.
- The order a notify takes: {name}`FVM.SyncObjects.WaitQueue.triple_pick`,
  {name}`FVM.SyncObjects.WaitQueue.triple_order`.
- The transitions: {name}`FVM.SyncObjects.WaitQueue.wait_step`,
  {name}`FVM.SyncObjects.WaitQueue.resume_step`, {name}`FVM.SyncObjects.WaitQueue.leave_step`.

The notify's triple takes `hT` and `hG` ({ref "sync-objects-the-wait-queue-in-the-pool-logic"}[The
wait queue in the pool logic]).

Tests: `FVM.Tests.SyncObjects.QueueLogic` gives a memory model of its own, a cell at every address
with the queues as its global part and one load request, proves
{name FVM.SyncObjects.QueueOps.Spec}`QueueOps.Spec` and
{name FVM.SyncObjects.QueueOps.LoadSpec}`QueueOps.LoadSpec` for it, and obtains the three triples.

{docstring FVM.SyncObjects.QueueOps.Spec}

{docstring FVM.SyncObjects.WaitQueue.triple_waitF}

{docstring FVM.SyncObjects.WaitQueue.triple_resumeF}

{docstring FVM.SyncObjects.WaitQueue.triple_notifyF}

## `FVM.Libraries.SyncObjects.QueueRaces`
%%%
tag := "sync-objects-syncobjectsqueueraces"
%%%

The wait queue's ghost updates in the clock pass ({ref "sync-objects-the-wait-queue"}[The wait
queue]).

- A ghost word in a run: {name}`FVM.SyncObjects.QueueRaces.GhostAcc`,
  {name}`FVM.SyncObjects.QueueRaces.GhostWord`, {name}`FVM.SyncObjects.QueueRaces.GhostWords`.
- The chain: {name}`FVM.SyncObjects.QueueRaces.ghost_chain`,
  {name}`FVM.SyncObjects.QueueRaces.hb_ghost_chain`, whose proof compares clocks with the laws of
  {ref "races-memoryracesclock"}[`FVM.Libraries.Memory.Races.Clock`].
- The queue's own order: {name}`FVM.SyncObjects.QueueRaces.ChainRun`,
  {name}`FVM.SyncObjects.QueueRaces.ChainRun.queueEv`,
  {name}`FVM.SyncObjects.QueueRaces.ChainRun.step`, {name}`FVM.SyncObjects.QueueRaces.chainAccs`,
  {name}`FVM.SyncObjects.QueueRaces.offGhost`, and the theorems
  {name}`FVM.SyncObjects.QueueRaces.hbAccs_filter_offGhost` and
  {name}`FVM.SyncObjects.QueueRaces.hbPairs_chainAccs`, whose proof drops the ghost updates' records
  with {name}`FVM.Memory.Races.hbPairs_filter`.

Tests: `FVM.Tests.SyncObjects.QueueRaces` writes out the events of a queue over C11's orderings
and runs the clock pass on them: three queue events chained, with an instance of
{name FVM.SyncObjects.QueueRaces.ghost_chain}`ghost_chain`; a relaxed update and a plain write of
the ghost word, each of which breaks the chain, and an update that only acquires or only releases,
which breaks one side; the order carried forward, with an instance of
{name FVM.SyncObjects.QueueRaces.hb_ghost_chain}`hb_ghost_chain`; message passing through the queue
with and without `sync`; a wait that finds another value, with and without ghost updates around
its read; the races of those runs against the reference's, with an instance of
{name FVM.SyncObjects.QueueRaces.hbPairs_chainAccs}`hbPairs_chainAccs`, and the records of one, with
an instance of {name FVM.SyncObjects.QueueRaces.hbAccs_filter_offGhost}`hbAccs_filter_offGhost`; a
plain write of the ghost word, which makes them differ; one run for each of three of the four
conditions of {name FVM.SyncObjects.QueueRaces.GhostWords}`GhostWords` on how the pass reads a ghost
word, the symmetric overlap, the exact location and the reads' sources, each failing one and making
them differ; and the message-passing run at the bindings' byte extents, whose overlap is symmetric,
with a second instance.

{docstring FVM.SyncObjects.QueueRaces.GhostWord}

{docstring FVM.SyncObjects.QueueRaces.ghost_chain}

{docstring FVM.SyncObjects.QueueRaces.ChainRun.queueEv}

{docstring FVM.SyncObjects.QueueRaces.hbPairs_chainAccs}

## `FVM.Libraries.SyncObjects.Allocator`
%%%
tag := "sync-objects-syncobjectsallocator"
%%%

The allocator's synchronisation ({ref "sync-objects-the-allocators-synchronisation"}[The
allocator's synchronisation]).

- The rule: {name}`FVM.SyncObjects.ReusedBy`, {name}`FVM.SyncObjects.AllocatorSync`,
  {name}`FVM.SyncObjects.allocatorRule`, with {name}`FVM.SyncObjects.allocatorRule_managed` and
  {name}`FVM.SyncObjects.allocatorRule_holds`.
- What makes it a reuse rule: {name}`FVM.SyncObjects.AllocatorSync.restrict`,
  {name}`FVM.SyncObjects.allocatorSync_congr`.
- Its decision on a finite graph: {name}`FVM.SyncObjects.reusedBy_iff`,
  {name}`FVM.SyncObjects.allocatorSync_iff`, {name}`FVM.SyncObjects.decAllocatorSync`.

`AllocatorSync lv heap G` takes the language's liveness view `lv` over its blocks, which blocks are
heap blocks (`heap`), and a graph `G`; `allocatorRule lv heap` bundles it as a
{name}`FVM.Memory.Binding.ReuseRule`.

Tests: `FVM.Tests.SyncObjects.Allocator`, on the fixtures of the liveness tests
(`FVM.Tests.Memory.Binding.Liveness`), whose blocks `3` and `4` are heap blocks over one range. On
hand-made graphs, the rule accepts a reuse whose allocation reads the freed block's end and rejects
one without the read, which the order alone accepts, and a double allocation, which the order
exempts. On every prefix of a toy language's logs, with the rule as the judgement's reuse rule, it
gives the same verdicts.

{docstring FVM.SyncObjects.AllocatorSync}

{docstring FVM.SyncObjects.allocatorRule}

## `FVM.Libraries.SyncObjects.Unfold`
%%%
tag := "sync-objects-syncobjectsunfold"
%%%

The unfold set, the tactic `sync_unfold` ({ref "sync-objects-what-it-offers"}[What it offers]): a
`simp only` over every protocol definition that a step runs. It is a tactic rather than a simp
attribute because registering an attribute needs the module `Lean`, which a library does not
import. `sync_unfold [l₁, …]` adds lemmas to the set, but none that rewrites the instance's own
arguments: a language whose instance depends on the step, such as a queue keyed by the step
(`Q (keys s)`), rewrites the keys before the protocols are unfolded,
`unfold step; simp only [keys]; sync_unfold`. Inside the set, the rewrite reaches the condition of
the queue test of {name}`FVM.SyncObjects.Cond.blocked` and
{name}`FVM.SyncObjects.Cond.clashCounter`, which mentions the instance through `Q.key c`, but not
the `Decidable` instance built before it, and `split` fails on that `if`.

- The set: every protocol definition that {name}`FVM.SyncObjects.SyncStep.run` and the calls' first
  steps run, and the wait queue's steps.
- Out of the set: the recursive {name}`FVM.SyncObjects.WaitQueue.pick`, with its rule
  {name}`FVM.SyncObjects.WaitQueue.pick_closed`, and the values that a step computes but does not
  run, {name}`FVM.SyncObjects.WaitQueue.wakeCond` and {name}`FVM.SyncObjects.Cond.queueRules`.

Tests: `FVM.Tests.SyncObjects.Unfold` proves a property of a small instance's steps with
`sync_unfold`, and of the steps of one whose queue is keyed by the step, with the keys rewritten
first.

{docstring FVM.SyncObjects.WaitQueue.pick_closed}
