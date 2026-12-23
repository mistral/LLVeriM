import LLVM2Lean.IR.Sem.Exec
import FVM.Libraries.Concurrency.Pool.Basic
import FVM.Libraries.Concurrency.Pool.Reach
import LLVM2Lean.IR.Concurrency.Shared
import LLVM2Lean.IR.Concurrency.AccMode
import FVM.Libraries.SyncObjects.Run
import FVM.Libraries.SyncObjects.Registry
import FVM.Core.Choice.Partial

/-!
# LLVM threads: the thread library (docs: threads and GPU launches, "The thread library")

The thread-library functions the pool implements, the control a thread holds around them
(`TCtlG`), and the steps of a call: the call itself, which becomes a pool request (`threadCall`), a
blocking primitive's next step (`syncStep`), and the step that finishes a call the pool answered
(`answerStep`). They are run by the thread step `tstepT` in a module that spawns and by the
sequential step `sstep` otherwise (`IR/Concurrency/Thread.lean`).

**Thread-library calls** (`ThreadFn`; `pthread_create`, `pthread_join`, `pthread_exit`,
`pthread_self`, at glibc's x86-64 prototypes, `pthread_t` being `unsigned long`): a call is an
environment frame (docs: calls, "External calls are environment frames") that the thread step
recognises before the machine steps it (`threadCallAt?`), checks as a built-in is checked
(`threadPrelude`: the arguments) and turns into a pool request (`threadCall`). Each step judges the
UB it decides first, then answers `unsupported` (`threadPending`: a poison argument, a read or a
possible `errno` write that `memory(...)` excludes). A write is judged where the call makes it: the
library's own state at the spawn, the join's return or the exit, `*t` and `*ret` at the answer, the
objects at each access (`syncAcc`).

* `pthread_create(t, attr, start, arg)`: the thread's oracle first chooses whether it fails, as an
  allocation may (answer `1` fails). A failure returns `EAGAIN` without a thread and leaves an
  unspecified value at `t` (POSIX: "the contents of the location referenced by thread are
  undefined"). On success, `start` must designate a function: null, or a pointer to no code, is UB
  (an invalid argument, POSIX 2.1.1); a non-null `attr`, a provenance-less nonzero `start` (which
  `inttoptr` may have based on a function), and a start routine that is external, of another type
  than `ptr (ptr)` (a mismatched signature, whose behaviour LangRef leaves to the target) or with
  ABI attributes are `unsupported`, after the step's UB; the pool
  spawns a thread that calls `start(arg)` on an empty stack (`St.child`); the parent's next step
  stores the child's id at `t` as an `i64` (`pthread_t`) and returns `0`
  (`ThreadAnswer.created`). The store comes one pool step after the spawn, so the child may run
  before it: a child that reads `t` without synchronisation races with the store, as it does
  under POSIX.
* `pthread_join(t, ret)`: the thread blocks until thread `t` finishes (`Wait.join`), then stores
  its result at `ret` unless `ret` is null, and returns `0` (`ThreadAnswer.joined`). `t = 0`, a
  value that is no thread's id, and the calling thread's id are UB at once; a join of a thread
  that does not exist yet or was joined already is the pool's fault at its wake-up (`Fault.join`).
  POSIX makes each UB ("The behavior is undefined if the value specified by the thread argument to
  pthread_join() refers to the calling thread", and a value that "does not refer to a joinable
  thread", POSIX.1-2024 `pthread_join`), and so are simultaneous joins of one thread ("multiple
  simultaneous calls"). The step judges simultaneous joins itself: a join that blocks while
  another thread's join of the same thread has not returned is UB at once, whether that thread
  ends or not (`joinNote`, over the joins in progress the shared part keeps, `LShared.joins?`).
  It comes before the join's own `unsupported` answers, which do not bear on which thread it
  joins; a poison id is `unsupported` first, since the thread it would join is not known. The
  guessing heap keeps no joins in progress (its steps read nothing shared beside the log), and
  FVM's pool judges them there: a join of a thread that has not ended faults as soon as another
  thread waits to join it too (`JoinFail.pending`), and once that thread has ended, the join served
  after the first faults as a join of a joined thread (`JoinFail.joined`); both are UB, FVM's
  default kind (docs: threads and GPU launches, "The thread library").
* `pthread_exit(v)` ends the calling thread with `v`, freeing its stack blocks (their lifetime
  ends with the thread); in the main thread it is `unsupported` (the process would go on until the
  last thread ends), and so it is with a frame suspended in an `invoke`, whose landing pad glibc's
  forced unwinding would run.
* `pthread_self()` returns the thread's id. A thread's `pthread_t` is the code of its pool id plus
  one (`threadIdVal`, `Tid.enc`): the main thread's is `1`, and none is `0` (glibc's ids are
  addresses, never `0`, which programs use for "no thread"). The pool's ids are tree ids (a child's
  is its parent's extended by its index among the parent's spawns), so a thread's `pthread_t` does
  not depend on the interleaving; a code that does not fit 64 bits is `unsupported`
  (`threadId?`). `pthread_join` decodes the value back (`Tid.dec`), and a value that is no code
  of the id it decodes to is UB at once.

**Blocking primitives** (`syncCall`, `SyncStep`; docs: threads and GPU launches, "Mutexes, condition
variables and one-time initialisation"): the mutex, the condition variable and
`__cxa_guard_acquire`, `_release` and `_abort` (Itanium C++ ABI §3.3.3). Their protocols are the
library's (`FVM.SyncObjects`: `Mutex`, `Cond`, `Guard`, `SyncStep.run`, with their UB and what they
lose). LLVM gives them:

* **its accesses** (`syncOps`): each access the protocols make to shared memory is an atomic
  instruction (`syncInst`, on the operands `syncEnv`: `cmpxchg`, `atomicrmw`, an atomic or plain
  `load` or `store`, C11's `relaxed` being LangRef's `monotonic`) executed as the machine executes
  it (`syncAcc`: the effect check, the memory operation, so the instruction's label),
  one per pool step; a thread that must wait blocks on a condition on the shared memory
  (`Wait.cond`, docs: threads and GPU launches, "Waiting on a condition on the heap"), which is a
  scheduling condition, not an access, and then retries. The values read are decoded only where the
  protocol uses them (`syncInt`: poison is UB; `syncCasRes`);
* **its layout** (`syncLayout`), inside glibc x86-64's objects, all zeros when statically
  initialised by the default initialisers: the 40-byte `pthread_mutex_t` holds the lock word (the
  `i32` at offset 0), the count of the condition waits that use it (`i32`, offset 4,
  `mutexUsersPtr`) and its type (the kind word, `i32`, offset 16, `mutexKindPtr`), the default
  type's being `0`; the 48-byte
  `pthread_cond_t` holds the counter (the `i32` at offset 0), the count of waiters (`i32`, offset
  4) and the mutex's name (`mutexTag`, `i64`, offset 8); the 64-bit guard's first byte is its done
  byte and its second word its claim (`guardOwnerPtr`); `EBUSY` is Linux's;
* **its wait queues** (`syncQueues`): a condition variable's waiters, in the shared heap
  (`Heap.queues`), keyed by the object's block and offset; a waiter enters its queue in the step
  that releases the mutex, `pthread_cond_signal` wakes one (`some 1`), which the signalling
  thread's oracle picks, and `pthread_cond_broadcast` every one (`none`). The guessing heap holds
  no queue;
* **its calls** (`syncCall`): the objects (a pointer with provenance, else UB; a poison one
  `unsupported`), the call noted in the heap's registry of initialised objects (`syncNoted`,
  `syncNote`), then the library's call, returning through the call's frame (`syncRet`), and last
  the call's `unsupported` answers (`syncLate`: `threadPending`, a call that may synchronise under
  `nosync` in a module that may run another thread, `syncPending`; a non-null attribute): the
  registry's UB first, then the step's, then the `unsupported` answers;
* **its registry of initialised objects** (`SyncObjects/Registry.lean`, `HeapReg.syncNote`): the
  heap with the registry (`WithReg`, `Reg.objs`, which the interpreter runs every threaded module
  over) makes an initialisation of a live mutex or condition variable UB (POSIX
  `pthread_mutex_init`, `pthread_cond_init`), and a use of one never initialised, of a copy (XSH
  2.9.9) or of a destroyed one; an object never initialised whose words are all zero
  (`syncZero`) is read under the named assumption `sync-zero-initialiser` (`syncZeroReading`).
  A mutex's kind word gives its kind (`syncMutexKind`): `0` the default type, `2` (glibc's
  error-checking static initialiser) the error-checking one, whose condition wait by a thread that
  does not hold it returns `EPERM` (`FVM.SyncObjects.Cond.waitStatus`), `3` (glibc's adaptive
  static initialiser) FVM's mutex that checks no owner (`FVM.SyncObjects.MutexKind.unchecked`), as
  glibc's code runs it: its relock blocks, and its unlock or condition wait by a thread that does
  not hold it is `unsupported`; a use of a recursive mutex
  (`1`) is `unsupported` before the step, an initialisation over a kind word that is not zero after
  it, over every heap (`syncKindWhy`, `syncKindLate`). The guessing heap's thread part
  cannot tell (`unsupported` after the step's UB; a mutex use before it, since it cannot read the
  kind word either); without a registry (`Mem`, the poisoning heap) the protocols take the words at
  face value.

The other bytes of the objects are not written, nor read but for the mutex's kind word, and a
program that inspects glibc's fields sees zeros, its own writes, or the records above. Without a
registry an uninitialised object that is not all zeros (from `malloc`) is read as it is: a poison
word is `unsupported` (a compare-exchange against poison) or UB, another value is taken at face
value.

Every other `pthread_*` function stays `unsupported` (`Decl.isStdLib`), `pthread_cond_timedwait`
included.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels LLVM2Lean.IR.MemInst

export FVM.SyncObjects (ownerWord ownerWord? destroyedWord)

/-- The synchronisation objects' errors are LLVM's outcomes: undefined behaviour, and a case
outside the model. -/
instance : FVM.SyncObjects.SyncErr Outcome where
  ub := .ub
  unsupported := .unsupported

variable {H : Type} [LShared H]

/-! ## The thread-library functions -/

section
variable [Who]

/-- The thread-library functions the pool implements (POSIX threads, glibc's prototypes; the C++
ABI's guards of one-time initialisation). -/
inductive ThreadFn where
  /-- `pthread_create` -/
  | create
  /-- `pthread_join` -/
  | join
  /-- `pthread_exit` -/
  | exit
  /-- `pthread_self` -/
  | self
  /-- `pthread_mutex_init` -/
  | mutexInit
  /-- `pthread_mutex_destroy` -/
  | mutexDestroy
  /-- `pthread_mutex_lock` -/
  | mutexLock
  /-- `pthread_mutex_trylock` -/
  | mutexTrylock
  /-- `pthread_mutex_unlock` -/
  | mutexUnlock
  /-- `pthread_cond_init` -/
  | condInit
  /-- `pthread_cond_destroy` -/
  | condDestroy
  /-- `pthread_cond_wait` -/
  | condWait
  /-- `pthread_cond_signal` -/
  | condSignal
  /-- `pthread_cond_broadcast` -/
  | condBroadcast
  /-- `__cxa_guard_acquire` -/
  | guardAcquire
  /-- `__cxa_guard_release` -/
  | guardRelease
  /-- `__cxa_guard_abort` -/
  | guardAbort
  deriving DecidableEq, Repr, Inhabited

end

namespace ThreadFn

section
variable [Who]

/-- Every thread-library function. -/
def all : List ThreadFn :=
  [.create, .join, .exit, .self, .mutexInit, .mutexDestroy, .mutexLock, .mutexTrylock,
    .mutexUnlock, .condInit, .condDestroy, .condWait, .condSignal, .condBroadcast, .guardAcquire,
    .guardRelease, .guardAbort]

/-- The C name. -/
def name : ThreadFn → String
  | .create => "pthread_create"
  | .join => "pthread_join"
  | .exit => "pthread_exit"
  | .self => "pthread_self"
  | .mutexInit => "pthread_mutex_init"
  | .mutexDestroy => "pthread_mutex_destroy"
  | .mutexLock => "pthread_mutex_lock"
  | .mutexTrylock => "pthread_mutex_trylock"
  | .mutexUnlock => "pthread_mutex_unlock"
  | .condInit => "pthread_cond_init"
  | .condDestroy => "pthread_cond_destroy"
  | .condWait => "pthread_cond_wait"
  | .condSignal => "pthread_cond_signal"
  | .condBroadcast => "pthread_cond_broadcast"
  | .guardAcquire => "__cxa_guard_acquire"
  | .guardRelease => "__cxa_guard_release"
  | .guardAbort => "__cxa_guard_abort"

/-- The prototype on x86-64 Linux (glibc): `pthread_t` is `unsigned long`, `i64`; the mutex,
condition and guard functions take their object by pointer and return an `int` status, but the
guard's release and abort, which return nothing (Itanium C++ ABI §3.3.3). -/
def ty : ThreadFn → FnTy
  | .create => ⟨[.ptr, .ptr, .ptr, .ptr], .int 32, false⟩
  | .join => ⟨[.int 64, .ptr], .int 32, false⟩
  | .exit => ⟨[.ptr], .void, false⟩
  | .self => ⟨[], .int 64, false⟩
  | .mutexInit | .condInit | .condWait => ⟨[.ptr, .ptr], .int 32, false⟩
  | .mutexDestroy | .mutexLock | .mutexTrylock | .mutexUnlock | .condDestroy | .condSignal
  | .condBroadcast | .guardAcquire => ⟨[.ptr], .int 32, false⟩
  | .guardRelease | .guardAbort => ⟨[.ptr], .void, false⟩

/-- Whether `f` reads and writes the thread library's own state (LangRef's `inaccessiblemem`):
`pthread_create` when it creates a thread (a failing one may), `pthread_join` when it returns with
the joined thread's result, `pthread_exit`. -/
def usesState : ThreadFn → Bool
  | .create | .join | .exit => true
  | _ => false

/-- Whether `f` reads the object its pointer argument designates (`argmem`): every mutex,
condition-variable and guard call but the two initialisations and the guard's release and abort,
which only store. The writes are judged where each access makes them (`syncAcc`). -/
def readsArg : ThreadFn → Bool
  | .mutexDestroy | .mutexLock | .mutexTrylock | .mutexUnlock | .condDestroy | .condWait
  | .condSignal | .condBroadcast | .guardAcquire => true
  | _ => false

/-- Whether `f` may set `errno`: POSIX leaves `errno` unspecified after a call unless the
function's description says it is not modified (XSH 2.3), so every one but `pthread_self`, which
glibc declares `const`. A call may write it but need not. -/
def mayErrno : ThreadFn → Bool
  | .self => false
  | _ => true

/-- **Whether `f` may synchronise with another thread** by its object (LangRef: *synchronizes-with*
pairs "are introduced by platform-specific techniques, like pthread locks", `LangRef
c46feed:4115-4116`): the mutex's lock, trylock and unlock, the condition variable's wait, signal and
broadcast, and the guard's acquire, release and abort, whose accesses are `acquire` or `release`
(`syncInst`). The initialisations and destructions make plain or `monotonic` accesses only.
`pthread_create`, `pthread_join` and `pthread_exit` are judged where their edge is made
(`createChecks`, `joinedChecks`, `threadExitWhy`); `pthread_self` makes none. -/
def maySync : ThreadFn → Bool
  | .mutexLock | .mutexTrylock | .mutexUnlock | .condWait | .condSignal | .condBroadcast
  | .guardAcquire | .guardRelease | .guardAbort => true
  | _ => false

/-- The function a name designates. -/
def ofName? (s : String) : Option ThreadFn := all.find? (·.name == s)

end

end ThreadFn

section
variable [Who]

/-- The thread-library function a declaration designates: its name and prototype. -/
def Decl.threadFn? (dc : Decl) : Option ThreadFn :=
  (ThreadFn.ofName? dc.name).filter (·.ty == dc.ty)

/-- Whether the module declares a thread-library function, by name: the interpreter runs such a
module in the pool (`IR/Concurrency/ThreadExec.lean`), and a module that does not is the
sequential machine itself (`sstep_mach`, `threadCallAt?_eq_none`). -/
def Module.threaded (m : Module) : Bool :=
  m.decls.toList.any fun dc => (ThreadFn.ofName? dc.name).isSome

/-- Whether the module declares `pthread_create` at its prototype (`Decl.threadFn?`), the only call
that makes a second thread. A module that does not runs one thread, whatever else of the thread
library it declares: the sequential step with the library on one thread (`sstep`, `tprog_seq`). -/
def Module.spawns (m : Module) : Bool :=
  m.decls.toList.any fun dc => dc.threadFn? == some .create

end

/-- A module that declares no thread-library function does not spawn. -/
theorem Module.spawns_eq_false {m : Module} (h : m.threaded = false) : m.spawns = false := by
  simp only [Module.threaded, List.any_eq_false, Option.isSome_iff_ne_none, ne_eq,
    Decidable.not_not] at h
  simp only [Module.spawns, List.any_eq_false, beq_iff_eq]
  intro dc hdc
  simp [Decl.threadFn?, h dc hdc]

/-! ## The thread's control -/

section
variable [Who]

/-- A blocking primitive between two of its steps, each making one access to shared memory: the
library's (`FVM.SyncObjects.SyncStep`) at LLVM's pointers. -/
abbrev SyncStep := FVM.SyncObjects.SyncStep Ptr

/-- What the pool answered to a thread-library call: the id of the thread `pthread_create`
spawned, that it failed, or the result of the thread `pthread_join` joined. -/
inductive ThreadAnswer where
  /-- `pthread_create` spawned thread `n` -/
  | created (n : Tid)
  /-- `pthread_create` failed (`EAGAIN`) -/
  | failed
  /-- `pthread_join` joined a thread that ended with `r` -/
  | joined (r : Ret)

/-- **A thread's control**: the main thread before its module is initialised (`init`: the setup,
which initialises the module and gives the entry call, as `Exec.run`'s), the LLVM machine
(`mach`), or a thread-library call the pool has answered, whose environment frame `e` (its
arguments checked) finishes in the next step above the stack `st` (`answer`). -/
inductive TCtlG (H : Type) [LShared H] where
  /-- a thread's first step (`initStep`): the main thread before its module is initialised, about
  to run `setup`; a spawned thread of a module with an `errno` object before its start routine,
  `setup` giving the routine's call (`threadCall`) -/
  | init (setup : MG H CallTarget)
  /-- the LLVM machine at state `s` -/
  | mach (s : MState CallTarget CallFrame Ret)
  /-- a thread-library call the pool answered with `a`, in its environment frame `e` above the
  stack `st` -/
  | answer (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame)
  /-- a blocking primitive's next step (`SyncStep`), in the environment frame `e` of its call
  above the stack `st` -/
  | sync (s : SyncStep) (e : EnvFrame) (st : List CallFrame)
  /-- the only thread of a module that does not spawn (`sstep`), waiting until `p` holds of the
  heap, then going on at `k`: a blocking primitive's block, as the sequential loop runs it. No
  other thread can change the heap, so unless `p` holds already the thread waits for good, a hang
  (in a module that spawns, the pool's block, `Wait.cond`) -/
  | wait (p : LShared.Sh H → Bool) (k : TCtlG H)

/-- The thread control over the whole memory. -/
abbrev TCtl := TCtlG Mem

instance : Inhabited (TCtlG H) := ⟨.mach (.ret (.ret .unit) [])⟩

/-- **Thread `t`'s `pthread_t`**: the code of its id (`Tid.enc`) plus one, as an `i64`. The main
thread's code is `0`, but glibc's ids are descriptor addresses, never `0`, so a program may use `0`
for "no thread"; `pthread_join` subtracts `1` back and decodes (`Tid.dec`). -/
def threadIdVal (t : Tid) : Val := .int 64 (.val (BitVec.ofNat 64 (t.enc + 1)))

/-- Thread `t`'s `pthread_t`, when it fits: a code that would wrap in 64 bits is `unsupported`, so
that two threads never share a `pthread_t`. -/
def threadId? (t : Tid) : MG H Val := do
  unless t.enc + 1 < 2 ^ 64 do unsupported "a thread whose id's code does not fit 64 bits"
  return threadIdVal t

/-- The prototype of a start routine: `void *(*)(void *)`. -/
def startTy : FnTy := ⟨[.ptr], .ptr, false⟩

/-- A child thread's initial state, made from its parent's `s`: an empty stack (its memory
component's heap is the pool's, `Cfg.stateOf`), its own oracle counters from zero, no active
function, no caught exception; the address table, the exit handlers and the environment's state
are copied, but for the parent's `errno` object (`Addrs.errno`): the child's is its own, which its
first step allocates (`initStep`), and the parent's is another thread's to it, which its accesses
judge as `other` (`StG.errnoAt`). Its activation ids move to its own space at its first step
(`StG.enterThread`). The OS state is copied too, and never read: only the main thread runs OS
entries (`Sys.onMain`). Its signal state keeps the parent's mask and nothing else: no handler
contexts, no forced delivery, no saved mask, no alternate stack (`pthread_create`). -/
def StG.child (s : StG H) : StG H :=
  { s with mem := LShared.child s.mem, ticks := {}, active := [], acts := [], eh := [],
           addrs := { s.addrs with errno := none }, sig := { mask := s.sig.mask } }

/-! ## A thread's own `errno` object

C17 7.5p2: `errno` "expands to a modifiable lvalue that has type `int` and thread local storage
duration". The initial thread's object is the start link's global (`Start.errnoGlobal`); each other
thread of a module with one gets its own, a block of the C library's family (`Fam.lib`), allocated
by its first step (`initStep`, `IR/Concurrency/Thread.lean`) and released at its end, after which an
access to it is UB (C17 6.2.4p2). -/

/-- **The allocation of a spawned thread's `errno` block**: 4 bytes, aligned to 4, of the C
library's family (`Fam.lib`), which no program deallocator matches (a `free` of it is UB, C17
7.22.3.3p2); the oracle's answer places it. -/
def errnoNew : MG H Ptr := do
  LHeap.access ‹Who› (.malloc .lib 4 4 true (← chooseInt))

/-- **A spawned thread's `errno` block `p` set up**: it holds an environment answer, a defined
`int` (C17 7.5p3 leaves the value in a thread other than the initial one indeterminate; `int` has
no trap representation on x86-64, and glibc's and musl's zero-filled thread storage gives `0`, one
of the answers), written as a whole by a write no step ends (`initGlobal`), and it becomes the
thread's object (`Addrs.errno`). -/
def errnoInit (p : Ptr) : MG H Unit := do
  let v ← chooseEnv
  LHeap.access ‹Who› (.initGlobal p.blk (.int 32) (.int 32 (.val (BitVec.ofNat 32 v))))
  modify fun s => { s with addrs := { s.addrs with errno := some p } }

/-- **The running thread's `errno` object is a block of its own**, which its end releases: a
thread other than the initial one (whose object is the start link's global, alive for the whole
run), outside a GPU launch (whose threads run no C library and have no object, `launchChild`). -/
def ownErrno : Bool := ‹Who›.place.isNone && decide (‹Who›.tid ≠ .root)

/-- **The running thread's own `errno` block**, in state `s`, which the thread's end releases
(`threadEnd`, `freeThreadStack`): a spawned thread's (`errnoNew`, `ownErrno`); none for the
initial thread and in a GPU launch. -/
def StG.errnoOwn (s : StG H) : List BlockId :=
  if ownErrno then (s.addrs.errno.map (·.blk)).toList else []

/-- **The release of the running thread's own `errno` block at its end** (`threadEnd`; a
`pthread_exit` releases it with the stack, `freeThreadStack`): the block is freed, so that a later
access through a pointer to it is UB (C17 6.2.4p2: "If an object is referred to outside of its
lifetime, the behavior is undefined"; 7.5p2, thread storage duration), whichever thread makes it.
The same request as the end of a thread's stack (`freeStack`), a write that reads nothing, so that
the step that ends the thread keeps a step's shape (`IR/Concurrency/Bind/LogShape.lean`). Not
judged against another thread's live `nofreeobj` parameter on the object, as a stack's end is
(`checkStackFree`). Nothing where the thread has no block of its own. -/
def errnoEnd : MG H Unit := do
  if let some p := (← get).addrs.errno then
    if ownErrno then LHeap.access ‹Who› (.freeStack [p.blk])

omit [Who] in
/-- A thread of a GPU launch has no `errno` block of its own to release. -/
@[simp] theorem errnoEnd_launched (t : Tid) (p : GpuCtx) :
    (haveI : Who := Who.launched t p; errnoEnd (H := H)) = pure () :=
  SemM.ext fun o s => by
    rcases h : s.addrs.errno with _ | q <;>
      simp [errnoEnd, ownErrno, SemM.run_bind, SemM.run_get, h]

omit [Who] [LShared H] in
/-- A thread of a GPU launch has no `errno` block of its own. -/
@[simp] theorem StG.errnoOwn_launched (t : Tid) (p : GpuCtx) (s : StG H) :
    (haveI : Who := Who.launched t p; s.errnoOwn) = [] := rfl

/-- The thread-library call a machine state is about to run: an environment frame that has not
started, of a declaration `Decl.threadFn?` recognises. -/
def threadCallAt? (m : Module) : MState CallTarget CallFrame Ret →
    Option (ThreadFn × Decl × EnvFrame × List CallFrame)
  | .exec (.env e) st =>
    if e.exit.isNone && !e.started then
      match m.decls[e.decl]? with
      | some dc => dc.threadFn?.map fun f => (f, dc, e, st)
      | none => none
    else none
  | _ => none

end

/-- In a module that declares no thread-library function, no machine state is about to run one. -/
theorem threadCallAt?_eq_none {m : Module} (hm : m.threaded = false)
    (s : MState CallTarget CallFrame Ret) : threadCallAt? m s = none := by
  simp only [Module.threaded, List.any_eq_false, Option.isSome_iff_ne_none, ne_eq,
    Decidable.not_not] at hm
  unfold threadCallAt?
  split
  · rename_i e st
    split
    · split
      · rename_i dc hdc
        have hmem : dc ∈ m.decls.toList := by
          rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hdc
        simp [Decl.threadFn?, hm dc hmem]
      · rfl
    · rfl
  · rfl

/-! ## The checks of a call -/

section
variable [Who]

/-- The rights over the location kinds no block holds (`inaccessiblemem`, `errnomem`) that judge a
thread-library call in the environment frame `e`: the call's own `memory(...)` and each live
activation's (`acts`). Its accesses to the other kinds are judged where it makes them: the
objects' (`syncAcc`), `*t` and `*ret` (`answerStep`). -/
def threadRights (e : EnvFrame) (acts : List Act) : List (Access × Access) :=
  (e.attrs.mem.inaccessiblemem, e.attrs.mem.errnomem) :: acts.map fun a => (a.inaccmem, a.errnomem)

/-- A right excludes writes to the thread library's state: UB where the call writes it ("Writing
to the location results in immediate undefined behavior" under `read`, `LangRef c46feed:2334-2336`;
under `none` by inference from `read`), `unsupported` where it may write it but need not. -/
def stateWriteBarred (e : EnvFrame) (acts : List Act) : Bool :=
  (threadRights e acts).any fun r => !r.1.writes

/-- A right excludes reads of the thread library's state: `unsupported` (under `none` LangRef gives
the read no consequence; under `write` it reads poison, `LangRef c46feed:2339-2340`, and what the
library then does is no standard's). -/
def stateReadBarred (e : EnvFrame) (acts : List Act) : Bool :=
  (threadRights e acts).any fun r => !r.1.covers .read

/-- A right excludes writes to `errno`, which the call may make but need not (`ThreadFn.mayErrno`):
`unsupported`. -/
def errnoWriteBarred (e : EnvFrame) (acts : List Act) : Bool :=
  (threadRights e acts).any fun r => !r.2.writes

/-- **The `unsupported` answers of a thread-library call** of `f` in the frame `e`, its checked
arguments `args`, the thread's live activations `acts`; the call raises them only after the UB its
step decides (`threadCall`, `syncCall`): a poison argument (no LangRef, C17 or POSIX sentence says
what these functions do with an indeterminate argument; `noundef` makes it UB, `checkArgs`); a read
of the library's state a right excludes (`stateReadBarred`); an `errno` write a right excludes
(`errnoWriteBarred`); a read of its object the call's `argmem` excludes. The first, or `none`. -/
def threadPending (f : ThreadFn) (e : EnvFrame) (args : List Val) (acts : List Act) :
    Option String :=
  if Val.hasPoisonList args then
    some s!"poison argument to @{f.name}: what the library does with it is not modelled"
  else if f.usesState && stateReadBarred e acts then
    some s!"memory(...): @{f.name} reads the thread library's state, which the call or a calling \
      function may not read"
  else if f.mayErrno && errnoWriteBarred e acts then
    some s!"memory(...): @{f.name} may set errno, which the call or a calling function may not \
      write"
  else if f.readsArg && !e.attrs.mem.argmem.covers .read then
    some s!"memory(...): @{f.name} reads its object, which the call's argmem excludes"
  else none

/-- Whether a thread-library call in the environment frame `e` runs under `nosync`: the call's
own attribute (the declaration's or the call site's) or a live activation of the thread's. -/
def threadNosync (e : EnvFrame) (s : StG H) : Bool :=
  e.attrs.nosync || s.acts.any (·.nosync)

/-- A frame suspended in an `invoke`, whose landing pad an unwind through it would enter. -/
def CallFrame.inInvoke : CallFrame → Bool
  | .fn f =>
    match f.k with
    | .invoke .. => true
    | .inst => false
  | .env _ => false

/-- **The checks of a thread-library call before it acts** that decide UB whatever it then does, as
a built-in's (`Libc.prelude`): the arguments (`checkArgs` with `Libc.builtinChecks`: `noundef`,
`nonnull`, …); for `pthread_exit`, `willreturn` (it never returns) and a right that excludes writes
to the library's state, which it writes at once. The checked arguments. The UB a call decides later
in its step comes next (`threadCall`), then its `unsupported` answers (`threadPending`).

**`nosync`** (`threadNosync`): "If a `nosync` function does ever synchronize with another thread,
the behavior is undefined" (`LangRef c46feed:2561-2562`), and "thread creation, thread joining"
introduce *synchronizes-with* pairs (`:4115-4116`). `pthread_create` and `pthread_join` synchronise
by themselves and are judged where their edge is made: a successful `pthread_create` at the spawn
(`threadCall`; a failing one makes no thread and no edge), a `pthread_join` when it returns with
the joined thread's result (`answerStep`; a join that never returns makes no edge). `pthread_exit`
makes an edge only if a join of the thread follows, which no step of the thread can see: under
`nosync` it is `unsupported`. So is a mutex, condition or guard call that may synchronise ("pthread
locks", `:4115-4116`; `ThreadFn.maySync`), in a module that may run another thread, after its
step's UB (`syncPending`). -/
def threadPrelude (f : ThreadFn) (e : EnvFrame) (dc : Decl) : MG H (List Val) := do
  let args ← checkArgs "library call argument" Libc.builtinChecks dc.paramAttrs e.args
  if f == .exit then
    if e.attrs.willreturn then ub s!"@{dc.name}: willreturn, but it ends the thread"
    if stateWriteBarred e (← get).acts then
      ub s!"memory(...): @{dc.name} writes the thread library's state, which the call or a \
        calling function may not write"
  return args

/-- Store `v` of type `t` through the pointer argument `p`, as the library function's write: the
active functions' limits judge it (`checkEffect`), then the memory stores it (UB on a null, dead,
read-only or misaligned pointer, `Mem.store`). -/
def storeArg (p : Val) (t : Ty) (v : Val) (align : Nat) : MG H Unit := do
  let q ← p.asPtr
  unless (← get).accessFree do
    let _ ← checkEffect q t.storeSize true
  LHeap.access ‹Who› (.store {} t q v align none)

/-- **The code a start routine designates**, judged only on the branch that calls it (a
`pthread_create` that succeeds): UB if it designates no function, a null pointer (a provenance-less
0 included), a pointer to no code or a block address: the call passed an invalid argument value to
a library function (POSIX 2.1.1 "Use and Implementation of Functions", as C17 7.1.4p1). Otherwise
the code (`.inl`), or why it is `unsupported` (`.inr`), which the step answers after its decided
UB (`createChecks`): a provenance-less nonzero address, which `inttoptr` may have based on a
function (`LangRef c46feed:3869-3871`), as a call through one is (`Callee.resolve`); a poison
pointer (`threadPending` answers it first). -/
def startCode (_m : Module) (start : Val) : MG H (Code ⊕ String) := do
  match ← start.asPtr with
  | .val q =>
    match (← getAddrs).codeAt q with
    | some (.block ..) | none =>
      ub "pthread_create: the start routine is not a function (an invalid argument, POSIX 2.1.1)"
    | some c => pure (.inl c)
  | .noprov a .. =>
    if a == 0 then
      ub "pthread_create: the start routine is not a function, a null pointer (an invalid \
        argument, POSIX 2.1.1)"
    else
      pure (.inr "pthread_create: a start routine without provenance (inttoptr): the function it \
        is based on is not tracked")
  | .poison => pure (.inr "pthread_create: a poison start routine")

/-- **What makes a start routine `unsupported`** (`code`): a function of another type than
`ptr (ptr)`, since LangRef leaves a call whose signature does not match the callee's to the target
("the behavior is target-specific", `LangRef c46feed:14347-14350`) and C17's rule (6.5.2.2p9, with
6.3.2.3p8 for the conversion) is on C types, which the module does not carry; ABI attributes on its
parameter or result, which the library's call through `void *(*)(void *)` does not pass
(`abiMismatch`); an external start routine. The reason, or `none`. -/
def startPending (m : Module) (code : Code) : MG H (Option String) := do
  match code with
  | .fn f =>
    let fn ← m.func? f
    if fn.ty != startTy then
      return some "pthread_create: a start routine whose type is not ptr (ptr)"
    match abiMismatch [{}] {} fn.paramAttrs fn.retAttrs 1 with
    | some why => return some s!"pthread_create: the start routine's ABI attributes: {why}"
    | none => return none
  | _ => return some "pthread_create: a start routine that is not defined in the module"

/-- **Free every block of the thread's stack** (`pthread_exit`): the lifetime of a thread's
automatic objects ends with it, its frames' blocks and the `byval` copies of its pending calls
(`Stack.copies`). Innermost frame first, the copies the frame made for its pending call end
(`Stack.copiesAt`, the `freeCopy` request: first those of `pthread_exit`'s own call), then the
frame pops, in the order of a call's end and its caller's return; then the blocks of the whole
stack, frames and copies, are freed in one request (`freeStack`), the end POSIX gives a thread's
automatic objects. The same request releases the thread's own `errno` block (`StG.errnoOwn`,
C17 7.5p2: thread storage duration), which no activation's check judges. A pop and a copy's end are
not frees (`popFrame`): this request is the stack's one free, and the only stack end judged against
the activations. The frees are checked first
against the parameters of the running thread's own live activations, through no pointer
(`Act.paramForbidsFree`: a `nofreeobj` parameter's object, an exact `noalias` one the call accessed
through it), UB; then against the other threads' (`checkStackFree`, `IR/Sem/State.lean`), UB; then a
`nofree` function's, which forbids a block made before its entry (the frames below it and the copies
passed to it included): its reason is returned, not thrown, no sentence of LangRef giving a
consequence to breaking a function's `nofree` (`LangRef c46feed:2435-2450`; `StG.fnNofreeOnly` for
a free), and the step answers it `unsupported` at its end (`threadExitWhy`), after every UB it decides:
the requests' own, and over the registry the verdicts of the thread's activations when the
registry settles their exits (`tstepR`). Last, each live activation of the thread exits, innermost
first (`actExit`): a heap that judges `nofree` on the graph draws each verdict after every end
write of the thread's stack, so the frees another thread made and synchronised with the thread are
judged too. In a launch no registry judges the other launched threads' activations, so the launch's
heap answers the `freeStack` request `unsupported` unless the stack holds no block (`launchGuard`,
`CReq.freesBlock`, `IR/Gpu/Region.lean`), after the UB of the thread's own activations. -/
def freeThreadStack : MG H (Option String) := do
  let s ← get
  let bs := s.stack.owned ++ s.stack.copyBlks
  if bs.any fun b => s.acts.any fun a => a.paramForbidsFree b (some ⟨b, 0, []⟩)
  then ub "nofree: pthread_exit frees a stack object that a live call of the thread may not free"
  checkStackFree fun k => k.owned ++ k.copyBlks
  for _ in List.range (← get).stack.frames.length do
    let k := (← get).stack
    for b in k.copiesAt k.frames.length do
      LHeap.access ‹Who› (.freeCopy (.ptr (.val ⟨b, 0, []⟩)))
    stackWrite (Stack.dropCopiesAt k.frames.length)
    LHeap.access ‹Who› .popFrame
  LHeap.access ‹Who› (.freeStack (bs ++ s.errnoOwn))
  for _ in List.range (← get).acts.length do
    LHeap.access ‹Who› .actExit
  return if bs.any fun b => s.acts.any fun a => a.nofree && !HeapReg.newer s.mem a.mark b then
      some "nofree: pthread_exit frees a stack object made before a live nofree call of the \
        thread (LangRef gives no consequence to breaking a function's nofree)"
    else none

/-! ## Blocking primitives: mutexes, condition variables, guards -/

/-- An `i32` value. -/
def syncI32 (x : BitVec 32) : Val := .int 32 (.val x)

/-- An `i8` value. -/
def syncI8 (x : BitVec 8) : Val := .int 8 (.val x)

/-- `EBUSY` on Linux: `pthread_mutex_trylock` of a mutex held. -/
def ebusy : BitVec 32 := 16

/-- `EDEADLK` on Linux: an error-checking mutex's relock by its holder. -/
def edeadlk : BitVec 32 := 35

/-- `EPERM` on Linux: an error-checking mutex's unlock, or a condition wait on it, by a thread that
does not hold it (POSIX.1-2024 `pthread_mutex_unlock`, `pthread_cond_wait`, ERRORS). -/
def eperm : BitVec 32 := 1

/-- `EAGAIN` on Linux: `pthread_create` without the resources for another thread. -/
def eagain : BitVec 32 := 11

/-- The `w`-bit integer at `q` in heap `h`, read without an access (a wake-up condition,
`Wait.cond`; docs: threads and GPU launches, "Waiting on a condition on the heap"): `none` if the
bytes there are not one, so that a condition on a freed or poisoned word holds and the retried
access meets the fault. -/
def syncWordAt (w : Nat) (h : Heap) (q : Ptr) : Option Nat :=
  match (h.toMem {}).load (.int w) (.val q) 1 with
  | .ok v =>
    match (Val.asInt w v : Except Outcome (PVal w)) with
    | .ok (.val x) => some x.toNat
    | _ => none
  | .error _ => none

/-- An `i64` value. -/
def syncI64 (x : BitVec 64) : Val := .int 64 (.val x)

/-- The guard's claim: the `i32` 4 bytes past `g`, `0` when no thread initialises the object,
the initialising thread's `ownerWord` otherwise, so that a thread that meets its own claim is
re-entering the initialisation. -/
def guardOwnerPtr (g : Ptr) : Ptr := { g with off := g.off + 4 }

/-- A condition variable's count of the threads waiting on it: the `i32` 4 bytes past `c`. -/
def condWaitersPtr (c : Ptr) : Ptr := { c with off := c.off + 4 }

/-- A mutex's count of the condition waits that use it: the `i32` 4 bytes past `q`, inside the
`i64` at `q` that `pthread_mutex_init` zeroes. -/
def mutexUsersPtr (q : Ptr) : Ptr := { q with off := q.off + 4 }

/-- A mutex's owner field, glibc's `__owner`: the `i32` 8 bytes past `q`, read and written only
by a mutex that checks no owner (`FVM.SyncObjects.Layout.owner`). glibc 2.35:
`bits/struct_mutex.h:22-32`. -/
def mutexOwnerPtr (q : Ptr) : Ptr := { q with off := q.off + 8 }

/-- A mutex's count of holders, glibc's `__nusers`: the `i32` 12 bytes past `q`, inside the `i64`
at the owner field (`FVM.SyncObjects.Layout.holders`). glibc 2.35: `bits/struct_mutex.h:22-32`. -/
def mutexHoldersPtr (q : Ptr) : Ptr := { q with off := q.off + 12 }

/-- The mutex a condition variable is bound to while threads wait on it (`mutexTag`): the `i64`
8 bytes past `c`. -/
def condMutexPtr (c : Ptr) : Ptr := { c with off := c.off + 8 }

/-- A condition variable's record of the counter at which its latest waiter's wait began
(`FVM.SyncObjects.Cond.mark`): the `i32` 16 bytes past `c`, inside glibc's 48-byte object. -/
def condMarkPtr (c : Ptr) : Ptr := { c with off := c.off + 16 }

/-- **A mutex's kind word**: glibc x86-64's `__kind`, the `i32` 16 bytes past `q`, after `__lock`,
`__count`, `__owner` and `__nusers` (`bits/struct_mutex.h`). glibc's static initialisers set it:
`0` (`PTHREAD_MUTEX_TIMED_NP`, the default type) in `PTHREAD_MUTEX_INITIALIZER`, `1`, `2` and `3`
(`PTHREAD_MUTEX_RECURSIVE_NP`, `_ERRORCHECK_NP`, `_ADAPTIVE_NP`) in
`PTHREAD_RECURSIVE_MUTEX_INITIALIZER_NP`, `PTHREAD_ERRORCHECK_MUTEX_INITIALIZER_NP` and
`PTHREAD_ADAPTIVE_MUTEX_INITIALIZER_NP` (`pthread.h`). Read only by `syncKindWord`. glibc 2.35:
`bits/struct_mutex.h:22-32`, `sysdeps/x86_64/nptl/pthread-offsets.h:1`
(`__PTHREAD_MUTEX_KIND_OFFSET 16`), `pthread.h:49-52, 90-98` (docs: threads and GPU launches,
"Mutexes, condition variables and one-time initialisation"). -/
def mutexKindPtr (q : Ptr) : Ptr := { q with off := q.off + 16 }

/-- **The name of the mutex at `q`**, as a condition variable records it: its block and offset in
one integer, `blk · 2³² + off`, so that two mutexes have one name only if they are one object.
An object beyond `2³²` blocks or at an offset beyond `2³²` is `unsupported`. The integer, not the
pointer, is recorded: storing the pointer would capture it, which an activation's `captures` may
forbid, while glibc's own object need not hold it. -/
def mutexTag (q : Ptr) : MG H (BitVec 64) := do
  unless q.blk < 2 ^ 32 ∧ q.off.toNat < 2 ^ 32 do
    unsupported "a mutex whose block or offset does not fit 32 bits, waited on with a condition"
  return BitVec.ofNat 64 (q.blk * 2 ^ 32 + q.off.toNat)

/-- The instructions a primitive's accesses are: an atomic compare-exchange, exchange, addition,
load or store of type `t`, at the orderings given, on the operands in an environment of locals
(`0`: the pointer, then the values). Each is executed as that instruction is (`syncAcc`), so its
checks, its memory operation and its label (`Inst.labelAt?`, `IR/Concurrency/Label.lean`) are
the instruction's: a binding sees a mutex's synchronisation as the compare-exchange and the
release it is, with no special case. -/
def syncCasI (t : Ty) (s f : AtomicOrd) : Inst := .cmpxchg t (.loc 0) (.loc 1) (.loc 2) 0 false false s f .system

/-- See `syncCasI`. -/
def syncRmwI (op : RmwOp) (t : Ty) (o : AtomicOrd) : Inst := .atomicrmw op t (.loc 0) (.loc 1) 0 false ⟨o, .system⟩

/-- See `syncCasI`. -/
def syncLoadI (t : Ty) (o : AtomicOrd) : Inst := .load t (.loc 0) 0 false {} (some ⟨o, .system⟩)

/-- See `syncCasI`; `none`: a plain store (the initialisations). -/
def syncStoreI (t : Ty) (ao : Option Atomic) : Inst := .store t (.loc 1) (.loc 0) 0 false ao

/-- Whether the access `i` wrote, `v` the value it read: a store and a read-modify-write always,
a compare-exchange when it succeeded. -/
def syncWrote : Inst → Val → Bool
  | .store .., _ | .atomicrmw .., _ => true
  | .cmpxchg .., .agg [_, .int _ (.val b)] => b.toNat == 1
  | _, _ => false

/-- Execute instruction `i` in the environment `ρ` as the machine does (`Inst.exec` after its
effect check, `checkInstEffect`: the active functions' `memory(...)`; a `cmpxchg`'s write judged
after it, when it succeeded, `checkCasWrite`; a read's unmarked
`initializes` bytes read as poison, `poisonInits` writing nothing), under the limits of the library
function's own attributes (`withLimits`); a write the call's `argmem` excludes is UB (a
`memory(...)` that tells location kinds apart binds nothing in `withLimits`). `nosync` is not
judged per access: the call's step judges it once, after its UB (`syncPending`). A read that only a
live activation's right `none` forbids (`InitPz.noneRead`) is UB, as at every read (`noneReadWhy`,
docs: readings of LangRef, "Reads under a memory(...) right none"). -/
def syncAcc (e : EnvFrame) (ρ : Env) (i : Inst) : MG H Val :=
  withLimits e do
    let (ur, pz) ← checkInstEffect ρ i
    let v ← Inst.exec ρ i ur
    checkCasWrite ρ i v
    if !e.attrs.mem.argmem.writes && syncWrote i v then
      ub "memory(...): the call's argmem excludes the library's write to its object"
    -- A read only a right `none` forbids is UB, as at every read (docs: readings of LangRef, "Reads
    -- under a memory(...) right none").
    if let some z := pz then
      if z.noneRead.isSome then
        ub "memory(...): the function reads memory it may not access"
    poisonInits pz
    return v

/-- The `w`-bit integer an access read. -/
def syncInt (w : Nat) (v : Val) : MG H (BitVec w) := do
  match ← v.asInt w with
  | .val x => pure x
  | .poison => ub "a synchronisation object holds poison"

/-- The value a compare-exchange read, and whether it wrote (`{ t, i1 }`). -/
def syncCasRes (w : Nat) : Val → MG H (BitVec w × Bool)
  | .agg [old, ok] => do
    let x ← syncInt w old
    match ← ok.asInt 1 with
    | .val b => pure (x, b == 1)
    | .poison => throwIllFormed "cmpxchg: a poison success flag"
  | _ => throwIllFormed "cmpxchg: not a { value, success } pair"

/-- The end of a library call: its result `v`, checked as a built-in's (`builtinResult`), returned
to the frame below. -/
def syncRet (m : Module) (e : EnvFrame) (st : List CallFrame) (v : Val) :
    MG H (Next (StG H) (LShared.Sh H) (TCtlG H) Ret) := do
  let dc ← m.decl? e.decl
  let v ← builtinResult e dc e.args v
  return .cont (.mach (.ret (.ret v) st))

/-- The ordering of an access: C11's as LLVM's (`AtomicOrd.ofC11`; `relaxed` is `monotonic`). -/
def syncOrd : FVM.Memory.WeakModels.C11Ord → AtomicOrd := AtomicOrd.ofC11

/-- The read-modify-write operation of an access. -/
def syncRmwOp : FVM.SyncObjects.RmwOp → RmwOp
  | .xchg => .xchg
  | .add => .add
  | .sub => .sub

/-- **The instruction an access is**: a `cmpxchg` (never `weak`), an `atomicrmw`, an atomic `load`,
or a `store`, atomic or plain, on `iN` at the access's orderings, `syncscope` the whole system. -/
def syncInst : FVM.SyncObjects.Access Ptr → Inst
  | .cas w _ _ _ s f => syncCasI (.int w) (syncOrd s) (syncOrd f)
  | .rmw op w _ _ o => syncRmwI (syncRmwOp op) (.int w) (syncOrd o)
  | .load w _ o => syncLoadI (.int w) (syncOrd o)
  | .store w _ _ o => syncStoreI (.int w) (o.map fun o => ⟨syncOrd o, .system⟩)

/-- The operands of an access's instruction (`syncInst`): the pointer, then the values. -/
def syncEnv : FVM.SyncObjects.Access Ptr → Env
  | .cas w q x y _ _ => #[.ptr (.val q), .int w (.val x), .int w (.val y)]
  | .rmw _ w q x _ => #[.ptr (.val q), .int w (.val x)]
  | .load _ q _ => #[.ptr (.val q)]
  | .store w q x _ => #[.ptr (.val q), .int w (.val x)]

/-- **The objects' layout** inside glibc x86-64's objects: the guard's claim (`guardOwnerPtr`), the
condition variable's count of waiters (`condWaitersPtr`, the upper half of the `i64` at `c`, as
`FVM.SyncObjects.Layout.waiters` requires) and mutex name (`condMutexPtr`), the mutex's count of users
(`mutexUsersPtr`, the upper half of the `i64` at `q`, as `FVM.SyncObjects.Layout.users` requires);
Linux's `EBUSY`; the condition variable's record of its latest waiter (`condMarkPtr`). -/
def syncLayout : FVM.SyncObjects.Layout Ptr where
  claim := guardOwnerPtr
  waiters := condWaitersPtr
  bound := condMutexPtr
  users := mutexUsersPtr
  owner := mutexOwnerPtr
  holders := mutexHoldersPtr
  ebusy := ebusy
  marked := condMarkPtr

/-- **The reading of an object the registry of initialised objects never held, whose words are all
zero** (`FVM.SyncObjects.Seen.zero`): a source fact the IR does not carry, since glibc's
`PTHREAD_MUTEX_INITIALIZER` and `PTHREAD_COND_INITIALIZER` are all zero, and so is an object left
without initialiser or copied from one that is free and unused (a condition variable only from one
no call initialised: an initialisation withdraws its record, `FVM.SyncObjects.Cond.initRecord`, so a
copy of one a call initialised is not all zero). Read under the named assumption
`sync-zero-initialiser` (`--assumptions`, `env_assumptions`): such an object was initialised
statically when its first call uses it, and was not when its first call initialises it. A mutex's
kind word gives its type whatever this reading (`syncMutexKind`, `syncKindLate`). `none` takes that
reading; `some why` would make a call on such an object `unsupported` instead, after the step's
UB (`FVM.SyncObjects.noted`). -/
def syncZeroReading : Option String := none

/-- **Whether the words of the object of kind `k` at `q` are all zero** (`FVM.SyncObjects.ObjKind.words`
at the objects' layout): read in the shared heap without an access, as a wake-up condition reads it
(`syncWordAt`); a word that is not an integer there (poison, freed, out of bounds) is not zero. -/
def syncZero (k : FVM.SyncObjects.ObjKind) (q : Ptr) : MG H Bool := do
  let h := LShared.shHeap (LShared.shL.get (← get).mem)
  return (k.words syncLayout q).all fun (w, p) => syncWordAt w h p == some 0

/-- **The kind word of the mutex at `q`** (`mutexKindPtr`): the integer there, read in the shared
heap without an access, as `syncZero` reads the words; `none` where it is no integer (a fresh
`alloca` or `malloc` block, and the guessing heap's `wakeHeap`, which holds no word). -/
def syncKindWord (q : Ptr) : MG H (Option Nat) := do
  return syncWordAt 32 (LShared.shHeap (LShared.shL.get (← get).mem)) (mutexKindPtr q)

/-- **The kind of the mutex at `q`** (`FVM.SyncObjects.SyncOps.mutexKind`), read off its kind word
(`syncKindWord`) where a step needs it: POSIX's default type for `0` (`PTHREAD_MUTEX_INITIALIZER`)
and where no integer is there (a block only a call initialises); the error-checking type for `2`
(`PTHREAD_ERRORCHECK_MUTEX_INITIALIZER_NP`), with Linux's `EDEADLK` and `EPERM`; for `3`
(`PTHREAD_ADAPTIVE_MUTEX_INITIALIZER_NP`), FVM's mutex that checks no owner
(`FVM.SyncObjects.MutexKind.unchecked`), as glibc's code runs it (`syncKindWhy`). A mutex a call
initialised reads as the default type: an initialisation over a kind word other than `0` is
`unsupported` (`syncKindWhy`), since the semantics' `pthread_mutex_init` does not write the word.
Any other word (`1`, the recursive initialiser, a kind FVM does not give) is
`unsupported` before a use's step (`syncKindLate`), so no step reads it, and here too. -/
def syncMutexKind (q : Ptr) : MG H FVM.SyncObjects.MutexKind := do
  match ← syncKindWord q with
  | none | some 0 => pure .posixDefault
  | some 2 => pure (.errorcheck edeadlk eperm)
  | some 3 => pure .unchecked
  | some v => unsupported s!"a mutex whose kind word is {(BitVec.ofNat 32 v).toInt}, of a type the \
      semantics does not model"

/-- **Whether the mutex at `q` checks no owner** (`FVM.SyncObjects.SyncOps.checksNoOwner`), what a
destruction asks: its kind word (`syncKindWord`) is `3`, glibc's adaptive type, read without an
access as `syncMutexKind` reads it. Every other word, glibc's recursive type (`1`) included, which
`syncMutexKind` refuses, is destroyed as the common kinds are (`nptl/pthread_mutex_destroy.c:31-41`). -/
def syncChecksNoOwner (q : Ptr) : MG H Bool := do
  return (← syncKindWord q) == some 3

/-- **Why a call refuses the mutex at `q` by its kind word** (`syncKindWord`), the call `name`, its
note `n` on an object of kind `k`: `none` for a condition variable, and for a kind word that is `0`
or no integer. Otherwise:
* an initialisation is refused whatever the word: the object was initialised statically (UB) or
  holds other bytes, which the IR does not tell, and the semantics' `pthread_mutex_init` does not
  write the word, which the later steps read (`syncMutexKind`);
* a use of an error-checking mutex (`2`) is not refused: the library's calls answer it by its kind
  (`FVM.SyncObjects.Mutex.relock`, `unlockStatus`, and `FVM.SyncObjects.Cond.waitStatus`). An
  unlock or a condition wait by a thread that does not hold the mutex returns `EPERM`, as POSIX
  says: "[EPERM] The mutex type is PTHREAD_MUTEX_ERRORCHECK or PTHREAD_MUTEX_RECURSIVE, or the
  mutex is a robust mutex, and the current thread does not own the mutex." (POSIX.1-2024
  `pthread_mutex_unlock`, ERRORS) and "[EPERM] The mutex type is PTHREAD_MUTEX_ERRORCHECK or the
  mutex is a robust mutex, and the current thread does not own the mutex." (POSIX.1-2024
  `pthread_cond_wait`, ERRORS);
* a use of an adaptive mutex (`3`) is not refused: it reads as FVM's mutex that checks no owner
  (`syncMutexKind`, `FVM.SyncObjects.MutexKind.unchecked`). POSIX defines no adaptive type, so it
  makes neither misuse UB: glibc's `PTHREAD_MUTEX_ADAPTIVE_NP` is its own extension, which glibc's
  manual does not document, and glibc's code is its only specification. That code checks no owner
  (glibc 2.35: `nptl/pthread_mutex_lock.c:133-155`, `nptl/pthread_mutex_unlock.c:61-72, 92-94`,
  `nptl/pthread_mutex_trylock.c:69-81`): a relock blocks for good, the holder's trylock returns
  `EBUSY`, and an unlock by a thread that does not hold the mutex releases it. Of a free mutex, that
  release takes one from glibc's count of users, which then stays one below the mutex's holders, so
  that a later destruction of the free mutex returns `EBUSY` (`nptl/pthread_mutex_destroy.c:33-34`);
  of a mutex another thread holds, it clears the owner field that a lock asserts clear
  (`nptl/pthread_mutex_lock.c:155`), so a lock racing it may abort. A condition wait by such a
  thread releases the mutex unchecked and retakes it uncounted, neither taking from nor adding to
  that count, so the thread's unlock after the wait may leave the count off. FVM keeps neither
  field, and answers that unlock and that wait `unsupported` (docs: threads and GPU launches,
  "Mutexes, condition variables and one-time initialisation");
* a use of a mutex of another type (`1`: recursive) is refused: FVM's kinds
  (`FVM.SyncObjects.MutexKind`) have no recursive one.
A destruction answers the same for every type (`syncKindLate` refuses none). -/
def syncKindWhy (name : String) (n : FVM.SyncObjects.Note) (k : FVM.SyncObjects.ObjKind) (q : Ptr) :
    MG H (Option String) := do
  match k with
  | .cond => pure none
  | .mutex =>
    match ← syncKindWord q with
    | none | some 0 => pure none
    | some v =>
      let what := s!"{name}: a mutex whose kind word is {(BitVec.ofNat 32 v).toInt} (glibc's \
        __kind: 1, 2 and 3 are the recursive, error-checking and adaptive static initialisers)"
      match n, v with
      | .init, _ => pure (some s!"{what}, initialised again: the semantics' pthread_mutex_init \
          does not write the kind word")
      | .use, 2 | .use, 3 => pure none
      | _, _ => pure (some s!"{what}, of a type the semantics does not model")

/-- **A note's verdict `seen` with the mutex's kind word** (`kind`, from `syncKindWhy`), for a note
`n` on an object of kind `k`. A use refused by its kind word is `unsupported` at once, after the
registry's UB and before the step, whatever the registry saw; an initialisation refused by its kind
word answers `unknown` when the registry decided nothing else, so `unsupported` after its step
(`FVM.SyncObjects.noted`). A destruction is not refused: POSIX answers it the same for every type. A
heap that cannot tell whether a call initialised the object (`unknown` at a use: the guessing heap,
whose wake-up heap holds no word, `wakeHeap`) cannot read the kind word either, so a use of a mutex
there is `unsupported` before the step too, for the heap's reason. Another verdict `unknown` (the
registry's, at an initialisation) is kept. -/
def syncKindLate (k : FVM.SyncObjects.ObjKind) (n : FVM.SyncObjects.Note) (kind : Option String)
    (seen : Option FVM.SyncObjects.Seen) : MG H (Option FVM.SyncObjects.Seen) :=
  match k, kind, n, seen with
  | _, some why, .use, _ => unsupported why
  | .mutex, none, .use, some (.unknown why) => unsupported why
  | _, some why, .init, none | _, some why, .init, some .zero | _, some why, .init, some .known =>
    pure (some (.unknown why))
  | _, _, _, seen => pure seen

/-- **A call's note on a synchronisation object** (`FVM.SyncObjects.SyncOps.note`; `name` the call, `n`
what it does to the object of kind `k` at `q`): the heap's registry of initialised objects
(`HeapReg.syncNote`), told whether the object's words are all zero (`syncZero`); its UB thrown, the
heap it answers kept; `none` on a heap without a registry. Then a mutex's kind word (`syncKindWhy`,
`syncKindLate`): a use of a mutex of a type the semantics does not model and an initialisation over
a kind word that is not zero are `unsupported`. -/
def syncNote (name : String) (n : FVM.SyncObjects.Note) (k : FVM.SyncObjects.ObjKind) (q : Ptr) :
    MG H (Option FVM.SyncObjects.Seen) := do
  let zero ← syncZero k q
  let kind ← syncKindWhy name n k q
  match HeapReg.syncNote (← get).mem name n k q zero with
  | none => syncKindLate k n kind none
  | some (.error why) => ub why
  | some (.ok (seen, none)) => syncKindLate k n kind (some seen)
  | some (.ok (seen, some h)) => do
    modify fun s => s.setMem h
    syncKindLate k n kind (some seen)

/-- **LLVM's accesses for the synchronisation objects**, in the environment frame `e` of the call:
each access is its instruction executed as the machine executes it (`syncAcc`); the values read are
decoded as integers (`syncInt`) and compare-exchange results (`syncCasRes`); a wake-up condition
reads the shared heap (`syncWordAt`); a mutex is named by its block and offset (`mutexTag`); a
call's note goes to the heap's registry of initialised objects (`syncNote`); a mutex's kind is
read off its kind word (`syncMutexKind`); a thread's owner code is the code of its id (`Tid.enc`),
which `pthread_self` also returns plus one (`threadIdVal`). -/
def syncOps (e : EnvFrame) : FVM.SyncObjects.SyncOps Outcome (StG H) Event (LShared.Sh H) Ptr Val where
  acc a := syncAcc e (syncEnv a) (syncInst a)
  int := syncInt
  casRes := syncCasRes
  wordAt w h q := syncWordAt w (LShared.shHeap h) q
  tag := mutexTag
  owner t := t.enc
  note := syncNote
  mutexKind := syncMutexKind
  checksNoOwner := syncChecksNoOwner

/-- **The queues as FVM's state** (`FVM.SyncObjects.QueueState`): no waiter at a key not listed. -/
def CondQueues.state (q : CondQueues) : FVM.SyncObjects.QueueState CondKey where
  waiters k := ((q.waiting.find? (·.1 == k)).map (·.2)).getD []
  woken := q.woken
  timed := q.timed

/-- **The finite form of a queue state `s` whose waiters lie at the keys `ks` only**: each key of
`ks` with a waiter, in the order of `ks`, first occurrences. The state is kept exactly when no key
outside `ks` has a waiter. -/
def CondQueues.ofState (s : FVM.SyncObjects.QueueState CondKey) (ks : List CondKey) : CondQueues where
  waiting := ks.eraseDups.filterMap fun k =>
    match s.waiters k with
    | [] => none
    | w => some (k, w)
  woken := s.woken
  timed := s.timed

/-- **The key of a condition variable's wait queue**: its block and offset, as a mutex is named
(`mutexTag`). -/
def condKey (c : Ptr) : CondKey := (c.blk, c.off)

/-- **The condition variables' wait queues** (`FVM.SyncObjects.QueueOps`), in the environment frame
`e` of a call or step on the condition variables of keys `ks`: held in the shared heap
(`Heap.queues`, read through `LShared.shHeap`, replaced by `LShared.setQueues`), keyed by the
object's block and offset (`condKey`), read and replaced without an access. A replacement keeps
the waiters at the keys the heap lists and at `ks` (`CondQueues.ofState`): the library changes a
queue only at the key of the object its call or step names (`FVM.SyncObjects.Cond.release`,
`signal`, `wake`), so that is the whole state. The guessing heap holds none (`wakeHeap`): there a
waiter in a queue stays blocked, and only a spurious wake-up at its release goes on. The condition
variable's queue runs no ghost update and no wait's read (`FVM.SyncObjects.Cond.queueRules`), so
`ghost` does nothing and `load` is the plain load (`FVM.SyncObjects.QueueOps.loadOf`). -/
def syncQueues (e : EnvFrame) (ks : List CondKey) :
    FVM.SyncObjects.QueueOps Outcome (StG H) Event (LShared.Sh H) Ptr CondKey where
  key := condKey
  get := do return (LShared.shHeap (shLens.get (← get))).queues.state
  set qs := modify fun s =>
    let old := (LShared.shHeap (shLens.get s)).queues
    shLens.set (LShared.setQueues (.ofState qs (old.waiting.map (·.1) ++ ks)) (shLens.get s)) s
  stateAt x := (LShared.shHeap x).queues.state
  ghost _ := pure ()
  load := FVM.SyncObjects.QueueOps.loadOf (syncOps e).toAtomics

/-- **The wait-queue keys a step changes** (`syncQueues`): its condition variable's, for the
release that enters the queue and the step that leaves it (`FVM.SyncObjects.Cond.release`,
`FVM.SyncObjects.Cond.wake`); none for the other steps. -/
def syncStepKeys : SyncStep → List CondKey
  | .condUnlock c _ _ | .condWake c _ => [condKey c]
  | _ => []

/-- **A blocking primitive's next step** (`TCtlG.sync`), thread `t`: the library's
(`FVM.SyncObjects.SyncStep.run`) at LLVM's accesses and wait queues, going on in the call's
environment frame `e` above the stack `st` (`TCtlG.sync`), and returning through it
(`syncRet`). -/
def syncStep (m : Module) (t : Tid) (e : EnvFrame) (st : List CallFrame) (s : SyncStep) :
    MG H (Next (StG H) (LShared.Sh H) (TCtlG H) Ret) :=
  FVM.SyncObjects.SyncStep.run (syncOps e) (syncQueues e (syncStepKeys s)) syncLayout t
    (fun x => .sync x e st) (fun v => syncRet m e st (syncI32 v)) s

/-- A null attribute argument; otherwise `unsupported` (`what`: the function). -/
def syncNoAttr (what : String) (attr : Val) : MG H Unit := do
  match ← attr.asPtr with
  | .val q => unless q == Ptr.null do unsupported s!"{what}: an attribute object"
  | _ => unsupported s!"{what}: an attribute object"

/-- **The alignment and size an object's address must allow**: glibc x86-64's `pthread_mutex_t`
and `pthread_cond_t` and the Itanium C++ ABI's 64-bit guard are all aligned to 8, and each is at
least 8 bytes long. -/
def syncObjAlign : Nat := 8

/-- The object a primitive's pointer argument designates; `none` for a poison one, or a pointer
without provenance whose address alone does not decide (`Mem.noprovAccess`), which the call answers
`unsupported` once the other object's note has decided its UB (`syncPoisonWhy`). A pointer without
provenance is judged as an access through it is (`Mem.noprovAccess` at `syncObjAlign`): UB at
address 0, at an address the object's alignment does not divide, or whose object would wrap past
the top of the address space; otherwise the object it is based on is not tracked (`LangRef
c46feed:3869-3871`), and the memory may be outside the module (`:3853-3855`). -/
def syncObj (what : String) (v : Val) : MG H (Option Ptr) := do
  match ← v.asPtr with
  | .val q => pure (some q)
  | .poison => pure none
  | .noprov a .. =>
    match Mem.noprovAccess a syncObjAlign syncObjAlign with
    | .ub why => ub s!"{what}: {why}"
    | _ => pure none

/-- **Why a call on a poison object, or on a pointer without provenance that its address does not
decide (`syncObj`), is `unsupported`**, as `threadPending` answers a poison argument (no LangRef,
C17 or POSIX sentence says what these functions do with an indeterminate argument; the object a
pointer without provenance is based on is not tracked, `Mem.noprovAccess`). -/
def syncPoisonWhy (f : ThreadFn) : String :=
  s!"poison argument, or pointer without provenance, to @{f.name}: what the library does with it \
    is not modelled"

/-- The answer to a call of `f` that may synchronise (`ThreadFn.maySync`) under `nosync`, in a
module that may run another thread (`syncPending`). -/
def syncNosyncWhy (f : ThreadFn) : String :=
  s!"nosync: @{f.name}, which may synchronize, under nosync, in a module that may run another \
    thread (whether it synchronizes with that thread is not modelled)"

/-- **A mutex, condition or guard call's `unsupported` answers**, in module `m`: the call's
(`threadPending`), then `nosync` (LangRef: "If a `nosync` function does ever synchronize with
another thread, the behavior is undefined", `LangRef c46feed:2561-2562`). A call that may
synchronise (`ThreadFn.maySync`) under `nosync` (`threadNosync`: the call's own attribute or a live
activation's), in a module that can run another thread (`Module.mayRunThreads`; in one that
cannot, there is none to synchronise with), synchronises with another thread only if that thread
released the object last, or acquires it next, which neither the object's words nor the step
records: `unsupported`, as an ordered atomic access is (`nosyncLate`); in a module whose threads
raise a deferred refusal (`Module.defers`), noted for the end of the thread step
(`StG.deferNote`), after the registry's verdicts. The arms of `syncCall` raise them after their
step (`syncLate`). -/
def syncPending (m : Module) (f : ThreadFn) (e : EnvFrame) (args : List Val) : MG H Unit := do
  if let some why := threadPending f e args (← get).acts then unsupported why
  -- The function and the module first, so that a call that cannot synchronise with another
  -- thread reads nothing more.
  if f.maySync && m.mayRunThreads then do
    if threadNosync e (← get) then
      if m.defers then modify (·.deferNote (syncNosyncWhy f)) else unsupported (syncNosyncWhy f)

/-- **A mutex, condition or guard call's step `x` in module `m`, then its `unsupported` answers**:
the call's (`syncPending`: a poison argument, an `errno` write or a read of its object that
`memory(...)` excludes, a call that may synchronise under `nosync`), then its attribute's
(`syncNoAttr`, for an initialisation's `attr`). The step's UB comes first: the registry's
(`syncNoted`), its first access's and its protocol's (a relock, an unlock of a mutex the thread does
not hold, a destroyed object). -/
def syncLate {α : Type} (m : Module) (f : ThreadFn) (e : EnvFrame) (args : List Val)
    (attr : Option Val) (x : MG H α) : MG H α := do
  let r ← x
  syncPending m f e args
  (match attr with
    | some a => syncNoAttr f.name a
    | none => pure ())
  return r

/-- **A mutex or condition call's step `x` on the object of kind `k` at `q`, noted** in the heap's
registry of initialised objects (`FVM.SyncObjects.noted`, `syncNote`): the registry's UB (an
initialisation of a live object; a use of one never initialised, of a copy, or of a destroyed one),
then the step, then the registry's `unsupported` (an object it cannot tell; one never initialised
whose words are all zero, when the reading refuses it, `syncZeroReading`). -/
def syncNoted {α : Type} (e : EnvFrame) (f : ThreadFn) (n : FVM.SyncObjects.Note)
    (k : FVM.SyncObjects.ObjKind) (q : Ptr) (x : MG H α) : MG H α :=
  FVM.SyncObjects.noted (syncOps e) f.name n k q syncZeroReading x

/-- **The mutex, condition and guard calls** of thread `t` (`f`, its arguments checked): the
objects decoded (`syncObj`; a poison one `unsupported`, after the other object's note), then the
library's call at LLVM's accesses (`syncOps`), which is one access, or begins a primitive of several
steps (`SyncStep`: a lock that blocks, a condition wait, a destruction, a guard's acquisition); it
returns `0` or a status through the call's frame (`syncRet`), nothing for the guard's release and
abort. A mutex or condition call is noted first in the heap's registry of initialised objects
(`syncNoted`: an initialisation, a use, a destruction), whose UB comes first. The call's
`unsupported` answers come after the step's UB (`syncLate`). -/
def syncCall (m : Module) (t : Tid) (f : ThreadFn) (args : List Val) (e : EnvFrame)
    (st : List CallFrame) : MG H (Next (StG H) (LShared.Sh H) (TCtlG H) Ret) :=
  match f, args with
  | .mutexInit, [p, attr] => do
    let some q ← syncObj f.name p | unsupported (syncPoisonWhy f)
    syncLate m f e args (some attr) <| syncNoted e f .init .mutex q <|
      FVM.SyncObjects.Mutex.init (syncOps e) q (fun s => .sync s e st)
        fun v => syncRet m e st (syncI32 v)
  | .condInit, [p, attr] => do
    let some q ← syncObj f.name p | unsupported (syncPoisonWhy f)
    syncLate m f e args (some attr) <| syncNoted e f .init .cond q <|
      FVM.SyncObjects.Cond.init (syncOps e) q fun s => .sync s e st
  | .mutexDestroy, [p] => do
    let some q ← syncObj f.name p | unsupported (syncPoisonWhy f)
    syncLate m f e args none <| syncNoted e f .destroy .mutex q <|
      FVM.SyncObjects.Mutex.destroy (syncOps e) syncLayout f.name q (fun s => .sync s e st)
        fun v => syncRet m e st (syncI32 v)
  | .condDestroy, [p] => do
    let some q ← syncObj f.name p | unsupported (syncPoisonWhy f)
    syncLate m f e args none <| syncNoted e f .destroy .cond q <|
      FVM.SyncObjects.Cond.destroy (syncOps e) syncLayout f.name q fun s => .sync s e st
  | .mutexLock, [p] => do
    let some q ← syncObj f.name p | unsupported (syncPoisonWhy f)
    syncLate m f e args none <| syncNoted e f .use .mutex q <|
      FVM.SyncObjects.Mutex.lockByKind (syncOps e) t q (fun v => syncRet m e st (syncI32 v))
        (.sync (.lock q) e st) (.sync (.ownerCheck q .lock) e st)
  | .mutexTrylock, [p] => do
    let some q ← syncObj f.name p | unsupported (syncPoisonWhy f)
    syncLate m f e args none <| syncNoted e f .use .mutex q <|
      FVM.SyncObjects.Mutex.trylock (syncOps e) syncLayout t q (fun s => .sync s e st)
        fun v => syncRet m e st (syncI32 v)
  | .mutexUnlock, [p] => do
    let some q ← syncObj f.name p | unsupported (syncPoisonWhy f)
    syncLate m f e args none <| syncNoted e f .use .mutex q <|
      FVM.SyncObjects.Mutex.unlockStatus (syncOps e) syncLayout t q (fun s => .sync s e st)
        fun v => syncRet m e st (syncI32 v)
  | .condWait, [c, p] => do
    let qc ← syncObj f.name c
    let q ← syncObj f.name p
    match qc, q with
    | some qc, some q =>
      syncLate m f e args none <| syncNoted e f .use .cond qc <| syncNoted e f .use .mutex q <|
        FVM.SyncObjects.Cond.waitStatus (syncOps e) syncLayout t qc q (fun s => .sync s e st)
          fun v => syncRet m e st (syncI32 v)
    | some qc, none => syncNoted e f .use .cond qc (unsupported (syncPoisonWhy f))
    | none, some q => syncNoted e f .use .mutex q (unsupported (syncPoisonWhy f))
    | none, none => unsupported (syncPoisonWhy f)
  | .condSignal, [c] => do
    let some q ← syncObj f.name c | unsupported (syncPoisonWhy f)
    syncLate m f e args none <| syncNoted e f .use .cond q <|
      FVM.SyncObjects.Cond.signal (syncOps e) (syncQueues e [condKey q]) f.name q (some 1) fun v =>
        syncRet m e st (syncI32 v)
  | .condBroadcast, [c] => do
    let some q ← syncObj f.name c | unsupported (syncPoisonWhy f)
    syncLate m f e args none <| syncNoted e f .use .cond q <|
      FVM.SyncObjects.Cond.signal (syncOps e) (syncQueues e [condKey q]) f.name q none fun v =>
        syncRet m e st (syncI32 v)
  | .guardAcquire, [g] => do
    let some q ← syncObj f.name g | unsupported (syncPoisonWhy f)
    syncLate m f e args none <|
      FVM.SyncObjects.Guard.check (syncOps e) q (fun s => .sync s e st) fun v =>
        syncRet m e st (syncI32 v)
  | .guardRelease, [g] => do
    let some q ← syncObj f.name g | unsupported (syncPoisonWhy f)
    syncLate m f e args none <| FVM.SyncObjects.Guard.release (syncOps e) q (syncRet m e st .unit)
  | .guardAbort, [g] => do
    let some q ← syncObj f.name g | unsupported (syncPoisonWhy f)
    syncLate m f e args none <|
      FVM.SyncObjects.Guard.abort (syncOps e) syncLayout q (syncRet m e st .unit)
  | _, _ => throwIllFormed "thread call: arguments do not match the prototype"

/-! ## The calls as pool requests -/

/-- **A failing `pthread_create`'s checks** (frame `e`, declaration `dc`, checked arguments `args`,
`attrNull` whether the attribute is null): no thread and no synchronisation, so no UB; its
`unsupported` answers (`threadPending`), a thread attribute, and a write to the library's state it
may make but need not where a right excludes it. Its write to `*t`, which it may make but need not,
is judged where it is made, at the answer (`failedStore`). -/
def createFailChecks (e : EnvFrame) (dc : Decl) (args : List Val) (attrNull : Bool) :
    MG H Unit := do
  if let some why := threadPending .create e args (← get).acts then unsupported why
  unless attrNull do unsupported "pthread_create: a thread attribute"
  if stateWriteBarred e (← get).acts then
    unsupported s!"memory(...): a failing @{dc.name} may write the thread library's state, which \
      the call or a calling function may not write"

/-- **A successful `pthread_create`'s checks**, the UB its step decides first: `nosync`, a start
routine that is no function (`startCode`), a right that excludes the library's write to its state,
the call's `argmem` excluding the store of the id at `*t`; then its `unsupported` answers
(`threadPending`), a thread attribute, and the start routine's (`startCode`'s reason: a poison or
provenance-less one; `startPending`). The code the child calls. -/
def createChecks (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) (attrNull : Bool)
    (start : Val) : MG H Code := do
  if threadNosync e (← get) then
    ub s!"nosync: @{dc.name} synchronizes with the thread it creates, in a nosync function"
  let code? ← startCode m start
  if stateWriteBarred e (← get).acts then
    ub s!"memory(...): @{dc.name} writes the thread library's state, which the call or a calling \
      function may not write"
  unless e.attrs.mem.argmem.writes do
    ub s!"memory(...): @{dc.name} stores the new thread's id at *t, a write the call's argmem \
      excludes"
  if let some why := threadPending .create e args (← get).acts then unsupported why
  unless attrNull do unsupported "pthread_create: a thread attribute"
  let code ← match code? with
    | .inl c => pure c
    | .inr why => unsupported why
  if let some why ← startPending m code then unsupported why
  return code

/-- **A join of thread `u` by thread `t` blocks** (docs: threads and GPU launches, "The thread
library"). Simultaneous joins of one thread are UB: "The results of multiple simultaneous calls to
pthread_join() specifying the same target thread are undefined" (POSIX.1-2024 `pthread_join`). A
join is in progress from the step that blocks it to the joining thread's next step, which returns
from it (`joinDone`; a blocked thread takes no step), so a join of `u` while another thread's join
of `u` is in progress is UB at once, whether `u` ends on the schedule or not; otherwise the join is
noted in the shared part (`LShared.joins?`, `Heap.joins`). The UB comes in the step that blocks,
before FVM's pool sees the second wait, which it would fault (`JoinFail.pending`). A shared part
that keeps no joins in progress (the guessing heap's) judges none here: the pool judges them
(`JoinFail.pending`; `JoinFail.joined` once the thread has ended and one join has returned). -/
def joinNote (t u : Tid) : MG H Unit := do
  if let some js := LShared.joins? (shLens.get (← get)) then
    if js.any fun p => p.2 == u && p.1 != t then
      ub "pthread_join: simultaneous joins of one thread (another thread's join of it has not \
        returned)"
    modify fun s => shLens.set (LShared.setJoins ((t, u) :: js.filter (·.1 != t)) (shLens.get s)) s

/-- **Thread `t`'s join returns** (`answerStep`): it is no longer in progress (`joinNote`). -/
def joinDone (t : Tid) : MG H Unit :=
  modify fun (s : StG H) => match LShared.joins? (shLens.get s) with
    | some js => shLens.set (LShared.setJoins (js.filter (·.1 != t)) (shLens.get s)) s
    | none => s

/-- **A `pthread_join`'s `unsupported` answers** (`threadPending`) on thread `t`, joining `u`; a
self-join, the pool's fault at the block (`Fault.join`), is UB first when there is one. -/
def joinChecks (t u : Tid) (e : EnvFrame) (args : List Val) : MG H Unit := do
  if let some why := threadPending .join e args (← get).acts then
    if u = t then ub "pthread_join: the calling thread joins itself"
    unsupported why

/-- **Why a `pthread_exit` of thread `t` is `unsupported`**, after its stack ended: the stack's
function-`nofree` reason (`nf`, `freeThreadStack`'s); in the main thread; under `nosync` (`ns`, read
before); with a frame of `st` suspended in an `invoke` (glibc's forced unwinding runs its landing
pad); the call's own (`pend`, `threadPending`'s answer, read before). The first, or `none`. The step
answers it at its very end (`threadCall`), and over the registry only once the registry has settled
the thread's activations (`tstepR`), so every UB of the step comes first. -/
def threadExitWhy (t : Tid) (dc : Decl) (st : List CallFrame) (ns : Bool) (pend nf : Option String) :
    Option String :=
  if nf.isSome then nf
  else if t = .root then some "pthread_exit in the main thread"
  else if ns then
    some s!"nosync: @{dc.name} ends the thread, which synchronizes with a later join of it, if any"
  else if st.any CallFrame.inInvoke then
    some s!"@{dc.name} with a frame suspended in an invoke: its landing pad would run in glibc's \
      forced unwinding"
  else pend

/-- **A failing `pthread_create`'s write**: an unspecified value at `*t` (`p`), the oracle's, a
write it may make but need not. Why it is `unsupported`, which the answer raises after its step's UB
(`answerStep`): the call's `argmem` excludes the write (a `memory(...)` that tells location kinds
apart binds nothing in `withLimits`), or the write fails (the pointer or a calling function's limits
do not allow it). -/
def failedStore (e : EnvFrame) (dc : Decl) (p : Val) : MG H (Option String) := do
  let x ← chooseInt
  if !e.attrs.mem.argmem.writes then
    pure (some s!"memory(...): a failing @{dc.name} leaves *t unspecified, a write the call's \
      argmem excludes")
  else
    tryCatch (do withLimits e (storeArg p (.int 64) (syncI64 (BitVec.ofNat 64 x)) 8); pure none)
      fun _ => pure (some s!"a failing @{dc.name} leaves *t unspecified, a write it may make that \
        the pointer or a calling function's limits do not allow")

/-- **A `pthread_join`'s checks when it returns** with the joined thread's result: `nosync`, a
right that excludes the library's write to its state, and, unless `ret` (`p`) is null, the
call's `argmem` excluding the store of the result at `*ret`; all UB. Whether `ret` is null. -/
def joinedChecks (e : EnvFrame) (dc : Decl) (p : Val) : MG H Bool := do
  if threadNosync e (← get) then
    ub s!"nosync: @{dc.name} synchronizes with the end of the thread it joins, in a nosync \
      function"
  if stateWriteBarred e (← get).acts then
    ub s!"memory(...): @{dc.name} writes the thread library's state, which the call or a calling \
      function may not write"
  let null := match ← p.asPtr with
    | .val q => q == Ptr.null
    | _ => false
  unless null || e.attrs.mem.argmem.writes do
    ub s!"memory(...): @{dc.name} stores the joined thread's result at *ret, a write the call's \
      argmem excludes"
  return null

/-- **The C library's single-thread flag** in the module `m` at the addresses `a`: the block of
the global `__libc_single_threaded` (`Start.singleThreadedName`), which the start link sets to `1`
(`Start.linkGlobals`); `none` in a module without it. -/
def singleThreadedAt? (m : Module) (a : Addrs) : Option Ptr := do
  let g ← m.globals.findIdx? (·.name == Start.singleThreadedName)
  if m.localGlobals.contains g then none else a.globals[g]?

/-- **A `pthread_create` that clears the single-thread flag first**: the flag's block
(`singleThreadedAt?`) where the calling thread has started no thread (`StG.spawned`), so that it is
the only one, and the flag, which the step reads, is not `0`; `none` otherwise. glibc's
`pthread_create` reads its copy of the flag and clears both before it does anything else, so the
first call clears it, whether it then fails or not, and no later call writes it **[recalled]**
(glibc 2.39, `nptl/pthread_create.c`). The external copy stands for the internal one, which equals
it while the program does not write it ("Applications must never write to this variable", glibc
manual, "Single-Threaded"). -/
def singleFirst? (m : Module) : MG H (Option Ptr) := do
  let s ← get
  if s.spawned then return none
  let some p := singleThreadedAt? m s.addrs | return none
  let v ← LHeap.access ‹Who› (.load {} (.int 8) (.val p) 1 [] none)
  match ← v.asInt 8 with
  | .val x => return if x == 0 then none else some p
  | .poison => return some p

/-- **The single-thread flag at `p` cleared** by the first `pthread_create` (declaration `dc`,
environment frame `e`): `0` stored as the library's write (`storeArg`), UB where the call's
`memory(...)` excludes a write to the module's globals (location kind `other`) or a calling
function's limits exclude it (`LangRef c46feed:2334-2336`). -/
def singleClear (e : EnvFrame) (dc : Decl) (p : Ptr) : MG H Unit := do
  unless e.attrs.mem.other.writes do
    ub s!"memory(...): @{dc.name} clears __libc_single_threaded, a write the call's memory(...) \
      excludes"
  withLimits e (storeArg (.ptr (.val p)) (.int 8) (.int 8 (.val 0)) 1)

/-- **A thread-library call** of thread `i`, function `f` (declaration `dc`, environment frame `e₀`
above the stack `st`), after its checks: the pool request it makes. In each step, the UB the step
decides comes first, then its `unsupported` answers (`threadPending`).

* The first `pthread_create` of a module with `__libc_single_threaded` (`singleFirst?`) clears the
  flag in a step of its own (`singleClear`), then runs again from its frame `e₀`: the step that
  spawns only reads (`IR/Concurrency/Bind/LogShape.lean`), and the write must come before the
  spawn, so that the child, which reads the flag without synchronisation in libstdc++'s
  `shared_ptr`, does not race with it.

* `pthread_create` may fail, as an allocation may (`Libc.lean`, `allocSucceeds`): the thread's
  oracle chooses first, answer `1` for failure (so the zero oracle always succeeds, and a seeded
  pseudo-random answer but for one value in `2^64`). On failure no thread starts and nothing
  synchronises; the call's `unsupported` answers, then what it may write but need not (the
  library's state, `*t`) where a right excludes it, are `unsupported`; the next step leaves an
  unspecified value at `*t` (POSIX: "the contents of the location referenced by thread are
  undefined", `answerStep`) and returns `EAGAIN`. On success: `nosync`, a start routine that is no
  function, and a right that excludes the library's write to its state or the call's `argmem`
  write to `*t` are UB; then the call's `unsupported` answers, a non-null attribute, a start
  routine without provenance (`startCode`), and one of another type, with ABI attributes, or
  external (`startPending`).
* `pthread_join`: the id `0` and an id that is no thread's are UB, and so is a join of a thread
  another thread's join of which is in progress (`joinNote`); then, if the call answers
  `unsupported`, a self-join is UB first (otherwise the pool faults it at the block); the thread
  blocks until the joined one ends (`answerStep`). A poison id is `unsupported`.
* `pthread_exit`: the thread's stack ends (`freeThreadStack`: UB against a live `nofreeobj` or exact
  `noalias` parameter; the requests' own UB; each activation's exit); then, at the end of the step,
  `unsupported` (`threadExitWhy`) against a live `nofree` function, in the main thread, under `nosync`,
  with a frame suspended in an `invoke` (glibc's forced unwinding runs the landing pads, which the
  model does not), and the call's answers. Over the registry these come after the registry's
  verdicts on the thread's activations (`tstepR`, which runs this arm's form without its last
  check, `tstepTD`). -/
def threadCall (m : Module) (t : Tid) (f : ThreadFn) (dc : Decl) (e₀ : EnvFrame)
    (st : List CallFrame) : MG H (Next (StG H) (LShared.Sh H) (TCtlG H) Ret) := do
  let args ← threadPrelude f e₀ dc
  let e := { e₀ with args, started := true }
  match f, args with
  | .create, [_, attr, start, arg] => do
    if let some p ← singleFirst? m then
      singleClear e dc p
      return .cont (.mach (.exec (.env e₀) st))
    let attrNull := match attr with
      | .ptr (.val q) => q == Ptr.null
      | _ => false
    if (← chooseInt) == 1 then
      -- it fails: no thread, no synchronisation; `*t` is written in the next step
      createFailChecks e dc args attrNull
      return .cont (.answer .failed e st)
    let code ← createChecks m e dc args attrNull start
    modify fun s => { s with spawned := true }
    let s ← get
    let ct : CallTarget := { code, args := [arg], argTys := [.ptr] }
    -- Where the module has an `errno` object, the child's first step allocates its own
    -- (`initStep`), with the child's identity: not here, since a spawning step only reads.
    return .spawn (if s.addrs.errno.isSome then .init (pure ct) else .mach (.call ct [])) s.child
      fun n => .answer (.created n) e st
  | .join, [th, _] => do
    match ← th.asInt 64 with
    | .val x =>
      -- `threadIdVal`: a thread's `pthread_t` is the code of its id plus one
      if x = 0 then ub "pthread_join: 0 is no thread's id"
      let u := Tid.dec (x.toNat - 1)
      unless u.enc = x.toNat - 1 do ub "pthread_join: no thread has this id"
      joinNote t u
      joinChecks t u e args
      return .block (.join u fun r => .answer (.joined r) e st)
    | .poison =>
      unsupported s!"poison argument to @{dc.name}: what the library does with it is not modelled"
  | .exit, [v] => do
    let s ← get
    let ns := threadNosync e s
    let pend := threadPending .exit e args s.acts
    let nf ← freeThreadStack
    match threadExitWhy t dc st ns pend nf with
    | some why => unsupported why
    | none => return .done (.ret v)
  | .self, [] => do
    let v ← builtinResult e dc args (← threadId? t)
    return .cont (.mach (.ret (.ret v) st))
  | .create, _ | .join, _ | .exit, _ | .self, _ =>
    throwIllFormed "thread call: arguments do not match the prototype"
  | f, args => syncCall m t f args e st

/-- **`pthread_create`'s step**: its arguments checked (`threadPrelude`), then, with four of them,
the first call's clearing of the single-thread flag in a step of its own (`singleFirst?`), or the
oracle's choice between failure and a spawn of the start routine's call on an empty stack, or,
where the module has an `errno` object, of a first step that gives that call (`initStep`).
Proofs about the create step read it here rather than unfolding `threadCall`. -/
theorem threadCall_create (m : Module) (t : Tid) (dc : Decl) (e₀ : EnvFrame)
    (st : List CallFrame) :
    threadCall (H := H) m t .create dc e₀ st = (do
      let args ← threadPrelude .create e₀ dc
      let e := { e₀ with args, started := true }
      match args with
      | [_, attr, start, arg] => do
        if let some p ← singleFirst? m then
          singleClear e dc p
          return .cont (.mach (.exec (.env e₀) st))
        let attrNull := match attr with
          | .ptr (.val q) => q == Ptr.null
          | _ => false
        if (← chooseInt) == 1 then
          createFailChecks e dc args attrNull
          return .cont (.answer .failed e st)
        let code ← createChecks m e dc args attrNull start
        modify fun s => { s with spawned := true }
        let s ← get
        let ct : CallTarget := { code, args := [arg], argTys := [.ptr] }
        return .spawn (if s.addrs.errno.isSome then .init (pure ct) else .mach (.call ct [])) s.child
          fun n => .answer (.created n) e st
      | _ => throwIllFormed "thread call: arguments do not match the prototype") := by
  unfold threadCall
  refine congrArg _ (funext fun args => ?_)
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> rfl

/-- **The step that finishes a thread-library call the pool answered.** `pthread_create` that
succeeded stores the child's id through its first argument; one that failed leaves an unspecified
value there (POSIX: "the contents of the location referenced by thread are undefined"), the
oracle's, a write it may make but need not, so a failure of that store, or a call's `argmem` that
excludes it, is `unsupported`, after the step's UB (`failedStore`, then `builtinResult`).
`pthread_join`, when it returns with the joined thread's result: its join is no longer in progress
(`joinDone`); `nosync`, a right that excludes the library's write to its state, and the call's
`argmem` excluding the store of the result at `*ret` (unless `ret` is null) are UB; then it stores
the result. Each returns `0`, a failing create
`EAGAIN` (checked as a built-in's result, `builtinResult`). -/
def answerStep (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame) :
    MG H (Next (StG H) (LShared.Sh H) (TCtlG H) Ret) := do
  let dc ← m.decl? e.decl
  let rw : BitVec 32 × Option String ← match a, e.args with
    | .created n, t :: _ => do
      withLimits e (storeArg t (.int 64) (← threadId? n) 8)
      pure (0, none)
    | .failed, t :: _ => do
      let why ← failedStore e dc t
      pure (eagain, why)
    | .joined r, [_, p] => do
      joinDone Who.tid
      let null ← joinedChecks e dc p
      let v ← match r with
        | .ret v => pure v
        | .unwind _ => throwIllFormed "pthread_join: a thread ended by unwinding"
      unless null do withLimits e (storeArg p .ptr v 8)
      pure (0, none)
    | _, _ => throwIllFormed "thread call: arguments do not match the prototype"
  let v ← builtinResult e dc e.args (.int 32 (.val rw.1))
  if let some why := rw.2 then unsupported why
  return .cont (.mach (.ret (.ret v) st))

end

end LLVM2Lean.IR
