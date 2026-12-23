import FVM.Libraries.SyncObjects.Step
import FVM.Libraries.SyncObjects.Mutex
import FVM.Libraries.SyncObjects.WaitQueue
import FVM.Core.Choice.Decoders

/-!
# The condition variable (POSIX `pthread_cond_t`)

Four fields: a sequence counter, the object's first `32`-bit word; the count of waiting threads
(`Layout.waiters`, `32` bits), which the layout puts in the `64`-bit word at the object, beside the
counter; the name of the mutex the waiters use (`Layout.bound`, `64` bits, `SyncOps.tag`); the
record of the counter at which the latest waiter's wait began (`Layout.marked`, `32` bits). Beside
them, the waiters blocked on it are in its queue, a queue of the wait queue at the object's key
(`QueueOps`, `WaitQueue.lean`), under rules of its own (`queueRules`).

* `Cond.init` makes one plain `64`-bit store of `0` at the object, which zeroes the counter and,
  by the layout's requirement on `Layout.waiters`, the count, then withdraws the record, a plain
  store of `Cond.withdrawn` (`Cond.initRecord`); it leaves the mutex's name as it is.
* `Cond.destroy` exchanges the count with `destroyedWord` (`relaxed`), then the counter
  (`Cond.destroyCounter`); when it found waiters counted, it exchanges the counter
  (`Cond.destroyBusy`), then decides by the latest waiter's record (`Cond.blocked`).
* `Cond.signal` adds `2` to the counter (`release`), then wakes as many waiters of the queue as the
  call asks (`WaitQueue.notify`): one for `pthread_cond_signal`, every one for
  `pthread_cond_broadcast`. POSIX lets a signal unblock any of the blocked waiters ("at least one
  of these threads"; C23 7.28.3.4, C++ `notify_one` and Rust's `Condvar::notify_one`: one), so the
  signalling thread's oracle picks which, and a waiter that the signal leaves in the queue stays
  blocked until a later one: where a program needs a broadcast and signals, the pool stops with it
  blocked, a deadlock. The counter wakes nobody: it tells the verdicts whether a signal has come
  since a waiter's start (*Which waiters are blocked*). It starts at `0` and stays even, so it never
  reaches `destroyedWord`, which is odd (for an initialised counter: an odd one, in memory never
  initialised, can reach it after enough signals). It has `32` bits: `2 ^ 31` signals would bring
  it back to the value it had, so a waiter's record would equal it again after signals that may
  have woken that waiter, and a verdict would take the waiter for a blocked one. Every return to an
  earlier value by signals alone passes a signal that wraps the counter, and that signal is outside
  the model (`SyncErr.unsupported`). An initialisation during a wait, a misuse the protocol reports
  only when a waiter returns, can still set the counter back, but loses no wake-up: a waiter in the
  queue stays there, and later signals wake it as they would have, whatever the counter. An instance
  that notes its calls in a registry of initialised objects reports most such initialisations
  itself, at their first step, which makes their store (`Registry.note`), but not one that begins
  between the first and the last step of a destruction, whose last step ends the run if it counted a
  waiter (`Cond.blocked`) and otherwise marks the counter destroyed over the store, which makes
  every later call undefined (`Cond.destroyCounter`). A wait counts itself at its first step
  (`Cond.wait`), before it reads the counter, so a destruction during the wait finds it counted, or
  the wait finds the destroyed count: no initialisation after a destruction reaches a wait that read
  the counter before it.
* A wait on `c` with the mutex at `q`, while it holds the mutex, is nine steps, more when the relock
  blocks or the waiter wakes spuriously: count itself among the waiters (`Cond.wait`); read the
  counter (`Cond.read`); record the mutex's name if it is the first waiter, or check it
  otherwise (`Cond.bind`); record the counter it read (`Cond.mark`); count itself among the mutex's
  users (`Cond.use`); release the mutex and block in the queue, one step (`Cond.release`); once a
  signal has woken it, resume from the queue and retake the mutex as `Mutex.lockByKind` does,
  retried after a block (`Cond.wake`, `SyncStep.relock`); leave the mutex's users (`Cond.unuse`);
  leave the waiters (`Cond.leave`).
* A language's `pthread_cond_wait` reads the mutex's kind first (`Cond.waitStatus`): the default
  and normal kinds, and a mutex that checks no owner, begin with the count; an error-checking mutex
  takes a step before it, a load of the lock word, and the call returns `EPERM` there, before the
  wait counts itself, when the thread does not hold the mutex. A mutex that checks no owner adds a
  step before the release, which clears glibc's owner field (`Cond.clear`), and its retake checks
  and records the owner at two more steps (`Mutex.ownerCheck`, `Mutex.ownerSet`), as glibc's does;
  a thread that does not hold it waits, as in glibc, where POSIX leaves the wait undefined.

**Spurious wake-ups**: POSIX allows a wait to return without a signal. At the release, the thread's
oracle chooses (`decBool` of an internal choice: never at the answer `0`) to wake at its next step
(`Cond.spur`, which withdraws its record), then retake the mutex; such a thread does not enter the
queue. The queue itself has none (`queueRules`): a waiter in it moves only once a signal wakes it,
so a waiter that no signal wakes is blocked for good and the pool stops when no other thread can
move. A spurious wake-up at any later time is that one with the thread not scheduled until then,
since a waiting thread's state does not change, and a signal that unblocks several waiters in POSIX
wakes one here and the others spuriously, so every run POSIX allows is a run here.

**Undefined behaviour** (`pthread_cond_wait`, `pthread_cond_destroy`): waiting without holding a
mutex of the default or normal kind (the release's owner check; an error-checking mutex's wait
returns `EPERM` instead, `Cond.waitStatus`, and a mutex that checks no owner lets it run, as glibc
does, where POSIX leaves it undefined), or a destroyed mutex; waiting with another
mutex while a thread is blocked on the
condition variable (`pthread_cond_wait`: the binding "remains in effect as long as at least one
thread is blocked on the condition variable. During this time, the effect of an attempt by any
thread to wait on that condition variable using a different mutex is undefined"); destroying a
condition variable on which a thread is blocked (`pthread_cond_destroy`: "Attempting to destroy a
condition variable upon which other threads are currently blocked results in undefined
behavior"); any use of a destroyed condition variable; initialising one during a wait, when a
waiter returns (its `Cond.leave` finds the count `0`).

**Which waiters are blocked.** A waiter counts until its wait returns, so the count does not tell a
thread blocked on the condition variable from one that a signal has unblocked and that has not yet
returned from its wait (its `Cond.leave`, after the relock and `Cond.unuse`). The queue tells most:
a waiter enters it in the step that releases its mutex (`Cond.release`) and leaves it only when a
signal wakes it (`queueRules` has no spurious wake-up in the queue), so a waiter in the queue is
blocked, and a destruction or a wait with another mutex that finds one there is UB (`Cond.blocked`,
`Cond.clashCounter`, which read the queue without an access; the instance's keys hold only the
condition variable's own waiters, `QueueOps.key`). A woken waiter, dequeued by a signal and not yet
returned, is not counted as blocked: POSIX calls it unblocked. What the queue does not hold is a
waiter between its count and its release, or one about to block. POSIX lets the binding
"be removed or replaced between the time a thread is unblocked from a wait on the condition variable
and the time that it returns to the caller", and says that "It shall be safe to destroy an
initialized condition variable upon which no threads are currently blocked"
(`pthread_cond_destroy`). The record (`Layout.marked`) tells some. Unless it woke spuriously
(`Cond.spur` withdraws the record), the latest waiter is blocked, or about to block, while the
counter still equals the value its wait began at: no signal has come since, and a signal before
that read cannot have woken it. Once a signal has moved the counter, the record no longer tells: the
signal may have woken that waiter or another, and an earlier waiter, or one that read the counter
just before the signal and has not yet released its mutex, may still be blocked or about to block;
the verdicts then say outside the model. The record is that of the latest waiter since an
initialisation withdrew it (`Cond.initRecord`). That changes few verdicts: a record from before the
initialisation can be read only while every waiter counted since has not yet recorded its own
(`Cond.mark` overwrites it), so by a destruction or a wait with another mutex that overlaps such a
waiter's call, which POSIX leaves undefined in any case. On those interleavings the withdrawal turns
UB, where the old record equalled the counter, into outside the model, and the interleaving where
the waiter records first stays UB. Its gain is elsewhere: a condition variable that a call
initialised is not all zero (`ObjKind.words`), so a registry of initialised objects reports a copy
of it. A wait that began during the initialisation, between its two steps, may have its own record
withdrawn, and the verdicts then say outside the model. An object that no call has initialised, but
whose words are all zero, as a static initialiser may leave them, starts with the record `0`; it
equals the counter only while no signal has moved the counter from `0`, so a verdict that reads it
speaks, as a waiter's record does, of waiters that no signal has woken.

So a destruction that finds waiters counted (`Cond.blocked`) is UB when a waiter is in the queue or
the counter it replaced equals the record, and outside the model otherwise: with the queue empty and
the counter moved by a signal, a waiter counted is one a signal woke, which POSIX calls unblocked,
or one between its count and its release, about to block or not, which the record no longer tells;
or the latest waiter woke spuriously. Two waiters, one signal, then a destruction is UB: the waiter
the signal left is in the queue. A wait with another mutex reads the record (`Cond.clash`), then the
counter and the queue (`Cond.clashCounter`), and is UB when a waiter is in the queue, or the record
equals either the counter its own wait began at or the counter now. Equal to the first, no signal
came between the two waits' reads of the counter, so the waiter whose record it read was blocked, or
about to block, when this wait began, or began after it and was about to block during it, as POSIX
judges a call, "as if … at the beginning of processing"; equal to the second, it is blocked, or
about to block, now. Otherwise outside the model, where POSIX may define the wait, but the protocol,
which keeps the name until the last waiter returns, cannot run it with another mutex. A waiter
counts itself before it reads the counter and records it (`Cond.wait`, `Cond.read`, `Cond.mark`), so
a destruction between those steps finds it counted with the record still an earlier waiter's: it
decides by that record, outside the model where the record differs from the counter. The program
keeps its UB on other interleavings: where the waiter reads the counter between the destruction's
exchange of the counter and its last step, it finds the counter destroyed (`Cond.read`); and where
the waiter records its start before that last step, the destruction finds the record equal to the
counter it replaced, unless a signal moved the counter since the waiter's read (`Cond.blocked`), the
only one left for a destruction after the read.

Leaving the count when woken, before the relock, would take the count's updates out from under the
mutex, the signal changing the count of each waiter it wakes. A woken waiter that finds the count
destroyed at its return (`Cond.leave`) is outside the model too: only a destruction can have written
it, one that counted this waiter, whose own step (`Cond.blocked`) decides on the interleaving where
it runs first, or one that found the count zeroed by an initialisation during the wait, a misuse
then reported as outside the model. A wait with another mutex that finds the counter destroyed
(`Cond.clashCounter`) is UB, as at the wait's first two steps: it has not released its mutex, so no
signal has unblocked it, and the destruction that marked the counter ran during its call ("If an
implementation detects that the value specified by the cond argument to pthread_cond_destroy() …
refers to a condition variable that is in use (for example, in a pthread_cond_wait() call) by
another thread", the case POSIX made undefined).

**What it loses** (each undefined in POSIX, defined by the protocol alone; an instance that notes
its calls in a registry of initialised objects, `SyncOps.note` and `noted`, decides by the object's
address, `FVM/Libraries/SyncObjects/Registry.lean`, the initialisations, except the one that the
bullet on `Cond.signal` names, the uses of memory never initialised and of a copy, except a copy
written over a live condition variable, and the calls that begin on a destroyed condition variable;
an object never initialised by a call whose words are all zero is left to its reading of such an
object): initialising a condition variable that is initialised and has no waiter (the initialisation
reads nothing, and the counter it sets back to `0` wakes no waiter; a wait counts itself before it
reads the counter, so a wait that has begun is a waiter, the next case); initialising
one during a wait, on the runs where the waiter never returns (the initialisation reads nothing;
with spurious wake-ups some run returns every waiter whose mutex can be taken); using memory never
initialised as a condition variable, whose counter and count are taken at face value, decoded as the
instance decodes any value (`Atomics.int`); using a copy of a condition variable (POSIX XSH 2.9.9);
using a destroyed condition variable whose words a program wrote since (a destruction leaves
`destroyedWord`, which a use finds, and a write over it hides it).

**Credits.** The condition variable is POSIX's `pthread_cond_t`, its spurious wake-ups, its
signal that unblocks any of the blocked waiters and its binding to a mutex POSIX's (docs: credits,
"Synchronisation objects").
-/

namespace FVM.SyncObjects

open FVM FVM.Concurrency

namespace Cond

variable {ε σ E μ P V K σ' C R : Type} [SyncErr ε]

/-- **A withdrawn record**: `1`, odd, which a counter that started at `0` never equals, so that no
verdict takes it for a waiter's start (`spur`, `initRecord`). -/
def withdrawn : BitVec 32 := 1

/-- **`pthread_cond_init`** of the condition variable at `c`, its first step: one plain `64`-bit
store of `0` at `c`. It takes no layout: the store zeroes the count only because the layout puts
the count inside that word (the requirement on `Layout.waiters`), and the mutex's name
(`Layout.bound`) is read only while the count is not `0` (`bind`). The next step withdraws the
record (`k` of `condInitRecord`). The store comes first so that it is the step a registry of
initialised objects notes (`noted`): a wait noted after the initialisation reads the zeroed counter
and counts itself on the zeroed count. With the record first, a wait noted between the two steps
would count itself and read the counter before the store, which would then zero its count and set
the counter back under it. -/
def init (A : SyncOps ε σ E μ P V) (c : P) (k : SyncStep P → C) :
    SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.store 64 c 0 none)
  return .cont (k (.condInitRecord c))

/-- **`pthread_cond_init`, the record** of the condition variable at `c`, once its counter and
count are zeroed (`init`): withdrawn, a plain store of `withdrawn` in `Layout.marked`, so that no
record from before the initialisation is read as a waiter's. A wait that began between the two
steps, during the call, may have its own record withdrawn; a destruction or a wait with another
mutex then says outside the model where the record would have said UB. The call returns `0`. -/
def initRecord (A : SyncOps ε σ E μ P V) (L : Layout P) (c : P)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.store 32 (L.marked c) withdrawn none)
  ret 0

/-- **`pthread_cond_destroy`, the count of waiters** (`name`: the call's name in the message of a
second destruction) of the condition variable at `c`: exchanged with `destroyedWord` (`relaxed`).
Destroyed already: UB. A wait that begins after the exchange meets the destroyed count at its
first step (`wait`). The next step marks the counter (`k` of `condCounter`), or, with threads
counted as waiting (the count is not `0`), marks it before deciding (`k` of `condBusy`). -/
def destroy (A : SyncOps ε σ E μ P V) (L : Layout P) (name : String) (c : P)
    (k : SyncStep P → C) : SemM ε σ E (Next σ' μ C R) := do
  let n ← A.int 32 (← A.acc (.rmw .xchg 32 (L.waiters c) destroyedWord .relaxed))
  if n == destroyedWord then throw (SyncErr.ub s!"{name}: destroyed already")
  if n != 0 then return .cont (k (.condBusy c))
  return .cont (k (.condCounter c))

/-- **`pthread_cond_destroy`, the counter** of the condition variable at `c`, once its count is
marked (`destroy`): exchanged with `destroyedWord` (`relaxed`), so that a later signal or wait finds
it destroyed. Destroyed already: UB. The call returns `0`. -/
def destroyCounter (A : SyncOps ε σ E μ P V) (c : P)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  let old ← A.int 32 (← A.acc (.rmw .xchg 32 c destroyedWord .relaxed))
  if old == destroyedWord then throw (SyncErr.ub "pthread_cond_destroy: destroyed already")
  ret 0

/-- **`pthread_cond_destroy` with threads counted as waiting, the counter** of the condition
variable at `c`, once its count is marked (`destroy`): exchanged with `destroyedWord` (`relaxed`).
Destroyed already: UB. The next step decides by the latest waiter's record against the counter it
read (`k` of `condBlocked`). -/
def destroyBusy (A : SyncOps ε σ E μ P V) (c : P) (k : SyncStep P → C) :
    SemM ε σ E (Next σ' μ C R) := do
  let old ← A.int 32 (← A.acc (.rmw .xchg 32 c destroyedWord .relaxed))
  if old == destroyedWord then throw (SyncErr.ub "pthread_cond_destroy: destroyed already")
  return .cont (k (.condBlocked c old))

/-- **A destruction's verdict with threads counted as waiting**, from the counter `old` it read:
the latest waiter's record, read `relaxed`, and the condition variable's queue (`Q.get`, no access).
A waiter in the queue is blocked: it entered the queue as it released its mutex, and leaves it only
when a signal wakes it (`queueRules`). So is the latest waiter while its record equals `old`: it is
blocked, or about to block. Either way UB ("Attempting to destroy a condition variable upon which
other threads are currently blocked results in undefined behavior"). Otherwise no waiter is in the
queue, a signal has come since the latest waiter's start, or the latest woke spuriously: a waiter
counted may be one that a signal has woken and that has not returned (`QueueState.woken`, which
POSIX calls unblocked), or one between its count and its release, which the record no longer tells:
outside the model (the module's "Which waiters are blocked"). -/
def blocked (A : SyncOps ε σ E μ P V) (Q : QueueOps ε σ E μ P K) (L : Layout P) (c : P)
    (old : BitVec 32) : SemM ε σ E (Next σ' μ C R) := do
  let r ← A.int 32 (← A.acc (.load 32 (L.marked c) .relaxed))
  let queued := !((← Q.get).waiters (Q.key c)).isEmpty
  if queued || r == old then
    throw (SyncErr.ub "pthread_cond_destroy: threads wait on the condition variable")
  throw (SyncErr.unsupported
    "pthread_cond_destroy: threads counted as waiting, which may have been unblocked")

/-- **The rules of a condition variable's queue** (`QueueParams`): a signal wakes any of the
waiters, the signalling thread's oracle choosing which (`fifo` off), since POSIX, C, C++ and Rust
let it unblock any one of them; a waiter leaves the queue only when a signal wakes it (`spurious`
off), so that a waiter no signal wakes stays blocked and the pool stops on the deadlock, a spurious
wake-up being the waiter's choice at its release, before it enters the queue (`release`); no ghost
update (`sync` off), since a condition variable synchronises through its mutex, and its queue
events then make no access. -/
def queueRules : QueueParams :=
  { fifo := false, spurious := false, sync := false, syncOnMismatch := false }

/-- **`pthread_cond_signal` and `pthread_cond_broadcast`** (`name`: the call's name in the
messages) of the condition variable at `c`, asking to wake `n?` of its waiters (`none`: every
one), which the call gives: `some 1` for a signal, `none` for a broadcast. One step: add `2` to the
counter (`release`), so that a counter that starts even never reaches `destroyedWord`; then wake
the waiters from the queue (`WaitQueue.notify` under `queueRules`, no access), the thread's oracle
choosing which. A waiter that a signal of one leaves in the queue stays blocked until a later
signal. Destroyed: UB, and no waiter woken. A signal that wraps the counter is outside the model:
the counter would come back to a waiter's record after signals that may have woken it, and a
verdict that reads the record (`blocked`, `clashCounter`) would take that waiter for a blocked
one. -/
def signal [HasTicks σ] [DecidableEq K] (A : SyncOps ε σ E μ P V) (Q : QueueOps ε σ E μ P K)
    (name : String) (c : P) (n? : Option Nat) (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) :
    SemM ε σ E (Next σ' μ C R) := do
  let old ← A.int 32 (← A.acc (.rmw .add 32 c 2 .release))
  if old == destroyedWord then throw (SyncErr.ub s!"{name}: a destroyed condition variable")
  if old.toNat + 2 ≥ 2 ^ 32 then
    throw (SyncErr.unsupported s!"{name}: the condition variable's counter wraps")
  let _ ← WaitQueue.notify Q queueRules c n?
  ret 0

/-- **A condition wait's first step** on `c` with the mutex at `q` (with an error-checking mutex,
the call's second, once `waitStatus` has found the thread holding the mutex): count the thread among
the condition's waiters, an addition of `1` to the count (`relaxed`); a destroyed count, UB; the
next step reads the counter, knowing whether no thread was waiting (`first`, `k` of `condRead`). The
count comes before the read so that no destruction falls between the read and the count unseen: the
destruction's exchange of the count and this addition are ordered, so a destruction either finds
this waiter counted, and its last step ends the run (`blocked`), or comes first, and this step finds
the destroyed count. With the read first, a destruction between the two that found no waiter
counted, then an initialisation whose store zeroed the count, would let the wait count itself on the
new object with the counter it had read from the old one: the destruction during the wait would go
unreported, even by a registry of initialised objects, which holds the object live again after the
initialisation, and the waiter's record would hold the old object's counter. -/
def wait (A : SyncOps ε σ E μ P V) (L : Layout P) (c q : P) (k : SyncStep P → C) :
    SemM ε σ E (Next σ' μ C R) := do
  let n ← A.int 32 (← A.acc (.rmw .add 32 (L.waiters c) 1 .relaxed))
  if n == destroyedWord then throw (SyncErr.ub "pthread_cond_wait: a destroyed condition variable")
  return .cont (k (.condRead c q (n == 0)))

/-- **`pthread_cond_wait` on `c` with the mutex at `q`, by the mutex's kind**, thread `i`: the
call's first step, the wait's first under the default and normal kinds and for a mutex that checks
no owner, and otherwise a check that begins the wait at the next step or returns the call's status
(`ret`). The kind is read first (`SyncOps.mutexKind`). The default and normal kinds begin the wait
at once (`wait`), and a thread that does not hold the mutex meets the release's owner check, UB
(`release`). A mutex that checks no owner begins it at once too, as glibc's wait, which does not
look at the mutex before its release (`nptl/pthread_cond_wait.c:379-419`): a thread that does not
hold it waits, where POSIX leaves such a wait undefined, its release clearing glibc's owner field
and freeing the lock word (`clear`, `release`), its retake checking and setting the owner field,
neither taking from nor adding to the count of holders (`MutexKind.unchecked`). An error-checking
mutex is checked first, by a load of its lock word (`relaxed`): the thread's owner word, which only
the thread itself writes there, so it holds the mutex, and the next step begins the wait (`k` of
`condWait`); a destroyed mutex, UB; any other word, the call returns its `EPERM`, having counted and
recorded nothing and left the mutex and the queue as they were. The check comes before the wait's
first access rather than at its release: by then the wait has counted itself among the waiters and
the mutex's users and recorded its start, which a return would have to undo, and its steps that rely
on the mutex being held (`bind`, `mark`) would have run without it. From the check to the release
the thread holds the mutex, so only a misuse changes the word, which the release's owner check
reports, as under the other kinds. -/
def waitStatus (A : SyncOps ε σ E μ P V) (L : Layout P) (i : Tid) (c q : P) (k : SyncStep P → C)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  match ← A.mutexKind q with
  | .posixDefault | .normal | .unchecked => wait A L c q k
  | .errorcheck _ eperm =>
    let w ← ownerWord? (A.owner i)
    let old ← A.int 32 (← A.acc (.load 32 q .relaxed))
    if old == w then return .cont (k (.condWait c q))
    else if old == destroyedWord then throw (SyncErr.ub "pthread_cond_wait: a destroyed mutex")
    else ret eperm

/-- **A condition wait's second step**: read the counter (`relaxed`), while the thread holds its
mutex, so that a signaller that changes the waited-for fact under the mutex signals after this
read (`release`); destroyed (a destruction after the first step, which counted this waiter), UB;
the next step binds the condition to the mutex if no thread was waiting (`first`), or checks the
binding. -/
def read (A : SyncOps ε σ E μ P V) (c q : P) (first : Bool) (k : SyncStep P → C) :
    SemM ε σ E (Next σ' μ C R) := do
  let v ← A.int 32 (← A.acc (.load 32 c .relaxed))
  if v == destroyedWord then throw (SyncErr.ub "pthread_cond_wait: a destroyed condition variable")
  return .cont (k (.condBind c q v first))

/-- **A condition wait's third step: the condition's mutex.** The first waiter (`first`: the count
it found was `0`) records its mutex's name (`SyncOps.tag`) in the condition, a `relaxed` store; a
later one reads the name, `relaxed`, and a name other than its mutex's is decided at the next two
steps, by the latest waiter's record against the counter its wait began at and the counter then
(`clash`, `k` of `condClash`). The count
includes every waiter until its wait returns (`leave`), so the name is kept from the first waiter's
registration to the last one's return, longer than POSIX's binding, which ends when no waiter is
blocked (the module's "Which waiters are blocked"). A name is read only while the count is not
`0`, so it never needs clearing. The next step records the counter the wait began at (`k` of
`condMark`).

Both steps run while the thread holds its mutex, so two waiters with one mutex never interleave
them, except where the mutex checks no owner and a thread that does not hold it waits: a check may
then read the name before the first waiter writes it, so a waiter whose mutex checks no owner and
that finds another name, or none yet, is outside the model, where the clash verdicts below could
call two waits with one mutex UB, and where glibc, whose condition variable records no mutex, runs
the wait. Otherwise: a waiter that reads a name not yet written (another waiter counted
itself, but has not written its name) is waiting with another mutex, beside a waiter that has begun
to wait; `clashCounter` reports it as UB once that waiter has recorded the counter its wait began at,
while
no signal came between that waiter's read and either this wait's read or its last step. A waiter
that reads a stale name equal to its mutex's misses that UB on this interleaving only: the
interleaving that runs the other waiter's four steps (its count, its read, its name, its record)
first has it while no signal has come since that waiter's read. -/
def bind (A : SyncOps ε σ E μ P V) (L : Layout P) (c q : P) (v : BitVec 32) (first : Bool)
    (k : SyncStep P → C) : SemM ε σ E (Next σ' μ C R) := do
  let tag ← A.tag q
  if first then
    let _ ← A.acc (.store 64 (L.bound c) tag (some .relaxed))
  else
    let b ← A.int 64 (← A.acc (.load 64 (L.bound c) .relaxed))
    unless b == tag do
      match ← A.mutexKind q with
      | .unchecked =>
        throw (SyncErr.unsupported "pthread_cond_wait: a condition variable bound to another \
          mutex, or not yet to this one, which checks no owner: a wait by a thread that does not \
          hold it may run before the first waiter records the name")
      | _ => return .cont (k (.condClash c v))
  return .cont (k (.condMark c q v))

/-- **A condition wait's fourth step: its record**, the counter `v` its wait began at, a `relaxed`
store in the record (`Layout.marked`), while the thread holds its mutex; the next step counts it
among the mutex's users (`k` of `condUse`). -/
def mark (A : SyncOps ε σ E μ P V) (L : Layout P) (c q : P) (v : BitVec 32)
    (k : SyncStep P → C) : SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.store 32 (L.marked c) v (some .relaxed))
  return .cont (k (.condUse c q v))

/-- **A wait with another mutex**, its wait begun at counter `v` (`bind` found another mutex's
name): the latest waiter's record, read `relaxed`; the next step reads the counter and decides by
the record against `v` and the counter (`k` of `condClashCounter`). -/
def clash (A : SyncOps ε σ E μ P V) (L : Layout P) (c : P) (v : BitVec 32) (k : SyncStep P → C) :
    SemM ε σ E (Next σ' μ C R) := do
  let r ← A.int 32 (← A.acc (.load 32 (L.marked c) .relaxed))
  return .cont (k (.condClashCounter c v r))

/-- **A wait with another mutex, its verdict**, from the counter `v` its wait began at and the
latest waiter's record `r` (`clash`): the counter, read `relaxed`, and the condition variable's
queue (`Q.get`, no access). A waiter in the queue is blocked (`blocked`): UB. A counter comes back
to a value only through a signal that wraps it, outside the model, or an initialisation during a
wait, and a waiter that woke spuriously has withdrawn its record (`spur`), so:
* `r` equal to `v`: no signal came between that waiter's read of the counter and this wait's, in
  either order, so that waiter was blocked, or about to block, when this wait began, or began after
  it and was about to block during it; POSIX judges a call "as if … at the beginning of
  processing", and the attempt is UB ("the effect of an attempt by any thread to wait on that
  condition variable using a different mutex is undefined"), even if a signal has woken that
  waiter since;
* `r` equal to the counter: no signal has moved it since that waiter's read, so it is blocked, or
  about to block, now, also when it began after a signal that followed this wait's start: UB;
* otherwise, with no waiter in the queue, a signal has come since that waiter's start, or that
  waiter woke spuriously: the waiters counted are woken ones that have not returned, which POSIX
  calls unblocked, or ones between their count and their release, which the record no longer tells;
  POSIX may define the wait, but the name stays until the last waiter returns (`bind`), so the wait
  cannot go on with another mutex: outside the model.

The counter destroyed: UB, as at the wait's
first two steps (`wait`, `read`): this wait has counted itself and not yet released its mutex,
so no signal has unblocked it, unlike a woken waiter at its return (`leave`), and the destruction
that marked the counter ran during the wait, on a condition variable in use by it. The record is
read before the counter, so that the counter compared is the current one: equal, no signal has
woken the waiter whose record was read, even by this step. -/
def clashCounter (A : SyncOps ε σ E μ P V) (Q : QueueOps ε σ E μ P K) (c : P) (v r : BitVec 32) :
    SemM ε σ E (Next σ' μ C R) := do
  let n ← A.int 32 (← A.acc (.load 32 c .relaxed))
  if n == destroyedWord then throw (SyncErr.ub "pthread_cond_wait: a destroyed condition variable")
  let queued := !((← Q.get).waiters (Q.key c)).isEmpty
  if queued || r == v || n == r then
    throw (SyncErr.ub
      "pthread_cond_wait: another thread waits on the condition variable with another mutex")
  throw (SyncErr.unsupported "pthread_cond_wait: another thread counted as waiting on the \
    condition variable with another mutex, which may have been unblocked")

/-- **A condition wait's fifth step**: count the thread among the users of the mutex at `q`, an
addition of `1` to its count of users (`relaxed`, its result unread), while the thread holds the
mutex, so that destroying the mutex during the wait is UB (`Mutex.checkUsers`); the next step
releases the mutex. -/
def use (A : SyncOps ε σ E μ P V) (L : Layout P) (c q : P) (v : BitVec 32)
    (k : SyncStep P → C) : SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.rmw .add 32 (L.users q) 1 .relaxed)
  match ← A.mutexKind q with
  | .unchecked => return .cont (k (.condClear c q v))
  | _ => return .cont (k (.condUnlock c q v))

/-- **A condition wait's step before its release, for a mutex that checks no owner**: a `relaxed`
store of `0` in glibc's owner field, as glibc's release for a wait clears it, with no change to the
count of holders (glibc's `__pthread_mutex_unlock_usercnt` with its count flag `0`,
`nptl/pthread_cond_wait.c:419`, `nptl/pthread_mutex_unlock.c:62-65`); the next step releases
(`k` of `condUnlock`). -/
def clear (A : SyncOps ε σ E μ P V) (L : Layout P) (c q : P) (v : BitVec 32)
    (k : SyncStep P → C) : SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.store 32 (L.owner q) 0 (some .relaxed))
  return .cont (k (.condUnlock c q v))

/-- **A condition wait's sixth step**, thread `i`, its wait begun at counter `v`: release the mutex
at `q` (`Mutex.unlock`, or `Mutex.releaseWord` for a mutex that checks no owner, the step's one
access), then, in the same step, enter the queue of `c` and
block until a signal wakes the thread (`WaitQueue.wakeCond` under `queueRules`); the seventh step
resumes from the queue and retakes the mutex (`wake`). The release and the block are one step, as
POSIX's "atomically release mutex and cause the calling thread to block", so a signal from a thread
that takes the mutex after the release finds this waiter in the queue, and no wake-up is lost; a
signal before the release, from a thread that does not hold the mutex, does not wake it, as in
POSIX. The thread's oracle may choose a spurious wake-up instead (`decBool`, never at the answer
`0`): it does not enter the queue, and wakes at its next step (`spur`). A wait with an
error-checking mutex comes here only once the call's first step has found the thread holding the
mutex (`waitStatus`), so its owner check fails only after a misuse during the wait, such as an
initialisation of the held mutex. -/
def release [HasTicks σ] [DecidableEq K] (A : SyncOps ε σ E μ P V) (Q : QueueOps ε σ E μ P K)
    (i : Tid) (c q : P) (v : BitVec 32) (k : SyncStep P → C) : SemM ε σ E (Next σ' μ C R) := do
  match ← A.mutexKind q with
  | .unchecked => Mutex.releaseWord A q
  | _ => Mutex.unlock A i q
  if decBool (← chooseInt) then return .cont (k (.condSpur c q v))
  Q.set ((← Q.get).enq (Q.key c) i false)
  return .block (.cond (WaitQueue.wakeCond Q queueRules i false) (k (.condWake c q)))

/-- **A condition wait's seventh step**, thread `i`, once a signal has woken it in the queue of `c`
(`release`): resume from the queue, where the signal's notify dequeued it (`WaitQueue.resume` under
`queueRules`, no access), then retake the mutex at `q` as `Mutex.lockByKind` does, the step's one
access, retried after a block (`k` of `relock`); the next step leaves the mutex's users (`k` of
`condUnuse`), or, for a mutex that checks no owner, checks the owner field (`k` of `ownerCheck`)
before the owner's record and that step. Run before a signal has woken the thread, which the pool
never does, the step blocks again (`k` of `condWake`). -/
def wake [DecidableEq K] (A : SyncOps ε σ E μ P V) (Q : QueueOps ε σ E μ P K) (i : Tid) (c q : P)
    (k : SyncStep P → C) : SemM ε σ E (Next σ' μ C R) :=
  WaitQueue.resume Q queueRules i c false (k (.condWake c q)) fun _ =>
    Mutex.lockByKind A i q (fun _ => pure (.cont (k (.condUnuse c q)))) (k (.relock c q))
      (k (.ownerCheck q (.retake c)))

/-- **A spurious wake-up** of a waiter whose wait began at counter `v`: the record withdrawn if it
still holds `v` (a `relaxed` compare-exchange of the record from `v` to `withdrawn`), so that no
later verdict counts this waiter as blocked; a later waiter's record of the same value is withdrawn
with it, and the verdicts then say outside the model. Then it retakes the mutex (`k` of
`relock`). -/
def spur (A : SyncOps ε σ E μ P V) (L : Layout P) (c q : P) (v : BitVec 32)
    (k : SyncStep P → C) : SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.cas 32 (L.marked c) v withdrawn .relaxed .relaxed)
  return .cont (k (.relock c q))

/-- **A condition wait's eighth step**, after the seventh retook the mutex (`wake`,
`SyncStep.relock`):
leave the users of the mutex at `q`, a subtraction of `1` from its count (`relaxed`). A count of
`0`: the mutex was initialised during the wait, UB. The next step leaves the waiters. -/
def unuse (A : SyncOps ε σ E μ P V) (L : Layout P) (c q : P) (k : SyncStep P → C) :
    SemM ε σ E (Next σ' μ C R) := do
  let n ← A.int 32 (← A.acc (.rmw .sub 32 (L.users q) 1 .relaxed))
  if n == 0 then
    throw (SyncErr.ub "pthread_cond_wait: the mutex was initialised during the wait")
  return .cont (k (.condLeave c))

/-- **A condition wait's ninth and last step**: leave the waiters, a subtraction of `1` from the
count (`relaxed`), and return `0`. A count of `0`: the condition variable was initialised during the
wait, UB. A count of `destroyedWord`: a destruction marked it, one that counted this waiter, whose
own step decides on the interleaving where it runs first (`blocked`), the waiter, woken, having
perhaps been unblocked when the destruction began; or one that found the count zeroed by an
initialisation during the wait. Outside the model. -/
def leave (A : SyncOps ε σ E μ P V) (L : Layout P) (c : P)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  let n ← A.int 32 (← A.acc (.rmw .sub 32 (L.waiters c) 1 .relaxed))
  if n == 0 then
    throw (SyncErr.ub "pthread_cond_wait: the condition variable was initialised during the wait")
  if n == destroyedWord then
    throw (SyncErr.unsupported "pthread_cond_wait: the condition variable was destroyed while \
      this waiter, woken, was counted")
  ret 0

/-! ## POSIX's default type

Under POSIX's default type, which FVM's default gives every mutex (`SyncOps.defaultMutexKind`), a condition
wait is that of a mutex of one kind: its first step counts the thread among the waiters. -/

section Default

variable {A : SyncOps ε σ E μ P V} {q : P}

/-- **At the default and normal kinds, a condition wait by the mutex's kind is the wait**: its
first step counts the thread among the waiters (`wait`), and a thread that does not hold the mutex
meets the release's owner check. -/
theorem waitStatus_of_wait {κ : MutexKind} (hA : A.mutexKind q = pure κ)
    (hκ : κ = .posixDefault ∨ κ = .normal) (L : Layout P) (i : Tid) (c : P) (k : SyncStep P → C)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) :
    waitStatus A L i c q k ret = wait A L c q k := by
  rcases hκ with rfl | rfl <;> simp only [waitStatus, hA, pure_bind]

/-- **At the default kind, a condition wait by the mutex's kind is the wait.** -/
theorem waitStatus_posixDefault (hA : A.mutexKind q = pure .posixDefault) (L : Layout P) (i : Tid)
    (c : P) (k : SyncStep P → C) (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) :
    waitStatus A L i c q k ret = wait A L c q k :=
  waitStatus_of_wait hA (.inl rfl) L i c k ret

end Default

end Cond

end FVM.SyncObjects
