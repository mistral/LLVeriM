import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Threads and GPU launches" =>
%%%
tag := "threads"
%%%

LLVM IR has no instruction that starts a thread. LangRef, LLVM's Language Reference at the pinned
commit `c46feed`, gives concurrent programs a memory model ("Memory Model for Concurrent
Operations") and makes several of a call's promises bind the other threads too, but the threads
come from outside the IR: from the platform's thread library, POSIX threads as POSIX.1-2024
specifies them, or, for a kernel compiled for NVIDIA's GPUs, from the launch that runs it over a
grid of threads. A semantics of LLVM must say which threads run, when each one steps, and what a
step of one thread may do to the memory and the calls of the others.

LLVM2Lean keeps its LLVM machine unchanged and runs one copy of it per thread in FVM's
{ref "pool-layer" (remote := "fvm")}[pool], a library that interleaves the steps of several
threads over one shared memory. Starting a thread, locking a mutex and launching a kernel are
requests that FVM's concurrency libraries answer; LLVM supplies what they cannot know: the
instructions that touch memory, which promises of a running call bind the other threads, and, in a
launch, which memory each GPU thread may touch. {ref "memory-model"}[The memory model] says what an
access reads; this chapter says who runs and what each step judges.

:::table +header
*
  * part
  * sections
  * what it gives
*
  * threads and locks
  * {ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program] to
    {ref "threads-a-program-that-never-spawns"}[A program that never spawns]
  * POSIX threads, mutexes, condition variables and C++ one-time initialisation over the LLVM
    machine, with a call's promises judged across threads
*
  * GPU launches
  * {ref "threads-gpu-kernels-in-the-front-end"}[GPU kernels in the front end] to
    {ref "threads-barriers"}[Barriers]
  * a kernel run over a grid of threads, with its memory kept apart by group and by thread, and
    its barriers
:::

```lean -show
namespace LLVM2LeanManual.ThreadsChapter
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend FVM FVM.Concurrency

/-- How a pool run ended: the process's exit, a thread's undefined behaviour or `unsupported`
outcome with its message, a join fault, or a stop. -/
def ends {σ μ C : Type} : T (Ev Event Empty) (Out σ μ Outcome Event C Ret) → String
  | .div _ => "diverges"
  | .ret _ (.ok (), _) => "stop"
  | .ret _ (.error (_, .err (.exit c)), _) => s!"exit {c.toNat}"
  | .ret _ (.error (i, .err (.ub why)), _) => s!"undefined behaviour in thread {i.enc}: {why}"
  | .ret _ (.error (i, .err (.unsupported why)), _) => s!"unsupported in thread {i.enc}: {why}"
  | .ret _ (.error (i, .join _ _), _) => s!"join fault in thread {i.enc}"
  | .ret _ (.error (i, _), _) => s!"another end in thread {i.enc}"

/-- How a pool run of `main` ends under the schedule `sched`, every thread at the zero oracle, in
the default configuration: over the registry of live activations (`registry`), as the interpreter
runs a module that spawns, or without it. -/
def poolEnds (src : String) (sched : Nat → Nat) (registry : Bool := true) : String :=
  match (do
      let m ← elaborateText src
      m.wf
      let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
      pure (m, f) : Except String (Module × FnId)) with
  | .error e => s!"refused: {e}"
  | .ok (m, f) =>
    let po : POrc := { thr := fun _ => Orc.zero, sched }
    if registry then ends (runThreadsR {} m f [] po) else ends (runThreads {} m f [] po)

/-- Three schedules: round robin, and one thread first for five pool steps then round robin. -/
def scheds : List (Nat → Nat) :=
  [fun n => n, fun n => if n < 5 then 0 else n, fun n => if n < 5 then 1 else n]
```

# The machine as a pool program
%%%
tag := "threads-the-machine-as-a-pool-program"
%%%

A module that declares a thread-library function runs in the pool, whose _pool program_ is one
step function that
every thread runs, a scheduler choosing at each step which thread moves
({ref "pool-layer-moves-and-pool-requests" (remote := "fvm")}[Moves and pool requests]).
LLVM2Lean's pool program, {name LLVM2Lean.IR.tprogG}`tprogG`, is the LLVM machine: a thread's
step, {name LLVM2Lean.IR.tstepT}`tstepT`, is one machine step or, at a call of the thread library,
one step of that call ({ref "threads-the-thread-library"}[The thread library]). Each thread runs
the same machine, so every rule of the other chapters holds of its steps; the pool adds the
interleaving.

Six tests of a module decide where threads change what the semantics does, each under one name
throughout this part:

:::table +header
*
  * test
  * the module
  * what it decides
*
  * (a) _declares a thread-library function_ (`Module.threaded`)
  * declares a function of the thread library, at any prototype
  * the interpreter runs it in the pool over the registry; alias metadata to judge is `unsupported`
*
  * (b) _spawns_ (`Module.spawns`)
  * declares `pthread_create` at its prototype
  * runs thread by thread; where an `unordered` access is `unsupported`; the safety claim's ban on
    a thread-library `nofree`
*
  * (c) _declares `pthread_create`_
  * declares or defines a function of that name, at any prototype
  * the refusals of `llvm.va_start` and `llvm.va_copy`
*
  * (d) _declares `pthread_create` or targets `nvptx64`_
  * as (c), or targets `nvptx64`
  * the refusal of `thread-model` `single`, and, when the module targets `nvptx64`, of volatile
    accesses
*
  * (e) _may start a thread_
  * declares or defines a thread starter (`threadStarter`), or targets `nvptx64`
  * the refusal of `singlethread` atomic accesses
*
  * (f) _may run another thread_ (`Module.mayRunThreads`)
  * targets `nvptx64`, declares `pthread_create`, or declares a function run as an environment
    frame
  * the `nosync` checks of atomic accesses, fences and synchronising calls
:::

The state splits as FVM splits a frame semantics run as a pool program
({ref "pool-layer-a-frame-semantics-as-a-pool-program" (remote := "fvm")}[A frame semantics as a
pool program]):

- shared: the memory's blocks and contents, every stack block included, since another thread may
  reach an `alloca` through an escaped pointer;
- each thread's own: the thread's stack, that is its memory frames and pending `byval` copies, and
  its {ref "memory-the-stack-budget"}[stack budget]; its control, the calls it is in; its
  {ref "semantics-oracles"}[oracle]; its live activations with their limits; and the C++ runtime's
  caught exceptions.

The pool shares the memory, and the registry of live activations where there is one
({ref "threads-activations-across-threads"}[Activations across threads]), so a new thread starts
with a copy of three more parts, each standing for the process's one value:

- the address table of globals and functions, fixed before any thread exists;
- the `atexit` handlers, one list per process in C17: only the main thread's copy is used, since a
  step of another thread that registers a handler or calls `exit` is `unsupported`;
- the pointers the environment may hold after external calls, which the pool program over the
  registry keeps as one set
  ({ref "threads-what-cross-thread-checks-miss"}[What cross-thread checks miss]).

*Running example.* A child thread stores `5` through its argument, the global `@g`, and returns
it; `main` joins the child, reads the value through the joined result, and returns it plus the
join's status, `0`. Its run is in
{ref "threads-a-threads-error-ends-the-run"}[A thread's error ends the run].

```lean
def joinResult : String := "
@g = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)

define ptr @worker(ptr %arg) {
  store i32 5, ptr %arg
  ret ptr %arg
}

define i32 @main() {
  %t = alloca i64
  %res = alloca ptr
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr @g)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr %res)
  %p = load ptr, ptr %res
  %v = load i32, ptr %p
  %s = add i32 %v, %j
  ret i32 %s
}"
```

## Four pool programs
%%%
tag := "threads-four-pool-programs"
%%%

The machine runs as four pool programs, which differ in what a step sees of the other threads.
Each is the one step over a heap of
{ref "memory-model-the-heaps-the-semantics-runs-over"}[The heaps the semantics runs over], the
second and the fourth wrapped with the registry or with a launch's regions:

:::table +header
*
  * pool program
  * heap
  * judged across threads
  * what uses it
*
  * {name LLVM2Lean.IR.tprog}`tprog`
  * the whole memory
  * simultaneous joins alone ({ref "threads-the-thread-library"}[The thread library]): each thread
    judges every limit by its own activations
  * the theorems that a module that never spawns runs as its sequential loop, and one without
    thread-library declarations as the machine alone
    ({ref "threads-a-program-that-never-spawns"}[A program that never spawns]); this chapter's
    checks without the registry
*
  * {name LLVM2Lean.IR.tprogR}`tprogR`
  * the whole memory with the registry of live activations
  * simultaneous joins; `noalias`, `nofreeobj` and parameter `nofree`; a function's `nofree`,
    `unsupported` at the exit; the liveness of `captures` roots and the addresses they keep
    private; initialised mutexes and condition variables
    ({ref "threads-activations-across-threads"}[Activations across threads])
  * the interpreter's run of every module that declares a thread-library function; this chapter's
    thread examples; the twins of the first row's theorems; with the logging or poisoning heap
    inside, the race samples
    ({ref "memory-model-sampling-runs-under-the-race-rule"}[Sampling runs under the race rule])
*
  * `tprogG` over the guessing heap
  * the log of accesses alone
  * the limits across threads, on the graph of the run; simultaneous joins, by FVM's pool
    ({ref "threads-the-thread-library"}[The thread library])
  * the safety claim ({ref "memory-model-safety-of-a-threaded-run"}[Safety of a threaded run])
*
  * {name LLVM2Lean.IR.launchProg}`launchProg`
  * the whole memory with regions, no registry
  * simultaneous joins; regions; barrier arrivals; a launched thread's free and, in the default
    configuration, its `noalias` parameter answered `unsupported`
  * the interpreter's launches ({ref "threads-a-launch"}[A launch])
:::

The interpreter's verdict on a module in the pool is the second's, a proof's claim about
one is the third's, and a statement that holds of only some of them names them.

## One instruction per pool step
%%%
tag := "threads-one-instruction-per-pool-step"
%%%

A machine step runs one instruction, one terminator, one call or one return, so each `load`,
`store`, `cmpxchg` and `atomicrmw` is one shared access in one pool step. This is what the pool
asks of a pool program: that each step be atomic, another thread coming between two steps, never
inside one ({ref "pool-layer-atomic-steps" (remote := "fvm")}[Atomic steps]). A few steps make
several shared accesses at once, and lose the interleavings between them:

- a built-in library call, such as `memcpy`, `memset`, `printf` or `strlen`, and an LLVM memory
  intrinsic, which run whole, so a racing access never sees a copy half done;
- an external call's environment step, which reads and writes in one step the memory it may
  reach;
- a function's entry, which makes its `byval` copies, and its return, which ends every block of
  its memory frame;
- `pthread_exit`, which frees every block of every memory frame of the thread.

A program free of data races has the same behaviours with these steps as with finer ones, since a
race-free access is ordered by synchronisation with every conflicting access; one that races
through such a step has fewer interleavings here than on a real machine
({ref "memory-model-a-racing-read-is-poison"}[A racing read is poison]).

## A thread's error ends the run
%%%
tag := "threads-a-threads-error-ends-the-run"
%%%

In the four pool programs, and so in the interpreter's ordinary run, a thread's step that ends in an
outcome, such as `unsupported` or undefined behaviour
({ref "semantics-undefined-behaviour-is-an-outcome"}[Undefined behaviour is an outcome]), is the
pool's last move: the run ends with it, the other threads staying where they were
({ref "pool-layer-errors-and-their-kinds" (remote := "fvm")}[Errors and their kinds]). The judgement
of whole runs that the safety claim reads, and `--race-rule`'s rounds, read undefined behaviour
letter-first instead: the thread stops and the others go on, while any other outcome still ends the
run ({ref "memory-model-what-follows-undefined-behaviour"}[What follows undefined behaviour]).

The end of the process is an outcome too. When the main thread's entry function returns, its start
frame, the frame below `main` that begins and ends the run
({ref "semantics-the-llvm-frame"}[The LLVM frame]), runs the exit handlers
({ref "library-allocation-and-the-ends-of-the-program"}[Allocation and the ends of the program]),
and the process ends with outcome `exit c`, `c` being the result, the other threads with it
(ISO/IEC 9899:2018, 5.1.2.2.3 and 7.22.4.4); a call of `exit` from the main thread ends it the
same way.

A deadlock, every thread blocked or finished, is no outcome: the pool's run stops, neither
undefined behaviour nor an exit, and the interpreter reports `timeout` with detail `deadlock`.
Only a launch's barrier makes a stuck pool undefined behaviour, and only when no stuck thread
waits on a condition ({ref "threads-barriers"}[Barriers]).

*Reading the checks.* Each check runs an example under a sample of schedules, not all of them: a
schedule gives at each pool step an index into the threads ready to move, taken modulo their
number, and the sample is round robin, `fun n => n`, and one thread first for five steps, then
round robin. Messages number threads from `main`'s `0`
({ref "threads-the-thread-library"}[The thread library]). The running example ends in `exit 5`
under each: the join orders the child's store before `main`'s load.

```lean
#guard scheds.all fun s => poolEnds joinResult s == "exit 5"
```

## The pool logic on LLVM threads
%%%
tag := "threads-the-pool-logic-on-llvm-threads"
%%%

Proofs about threaded code use FVM's {ref "pool-logic" (remote := "fvm")}[pool logic], which
proves what holds in every interleaving from a triple per thread and an invariant of the whole
pool ({ref "pool-logic-adequacy-and-safety" (remote := "fvm")}[Adequacy and safety]); it extends
the sequential {ref "program-logic"}[program logic], which speaks of one thread's run of a call.

On LLVM, each thread's assertion owns part of the shared heap. A fact that every step needs and
none changes, such as "these global blocks exist, are writable and in bounds", is the shared
resource, owned by no thread
({ref "pool-logic-the-shared-resource" (remote := "fvm")}[The shared resource]). LLVM supplies the
pieces a client would otherwise prove again:

- `i32` cells on the heap, with triples for `store`, `load` and a read-modify-write that hold beside
  any assertion on the rest of the heap, and a start heap whose cells a proof begins by owning;
- the mutex's specification as a lock resource, the library's lock
  ({ref "sync-objects-the-lock-in-the-pool-logic" (remote := "fvm")}[The lock in the pool logic])
  over LLVM's own compare-exchange and exchange: taking the lock,
  {name LLVM2Lean.IR.triple_lockF}`triple_lockF`, gives the protected resource or blocks the
  thread, and releasing it, {name LLVM2Lean.IR.triple_unlockF}`triple_unlockF`, gives it back.

The tests prove programs written against the heap's operations, a fork and join and `N` threads
incrementing a counter under the mutex, not parsed modules, and the lock's triples leave out the
library call's environment frame. A claim about a parsed module with threads, such as the running
example, is the safety claim, whose chain and limits, no claim for a module that locks a mutex
among them, are in {ref "memory-model-safety-of-a-threaded-run"}[Safety of a threaded run].

# The thread library
%%%
tag := "threads-the-thread-library"
%%%

POSIX's thread functions are external to the module, and an external call runs as an environment
frame, whose effects the environment chooses
({ref "calls-external-calls-are-environment-frames"}[External calls are environment frames]), but
for these. The thread step recognises a call of `pthread_create`, `pthread_join`, `pthread_exit`
or `pthread_self`, by name and glibc's x86-64 prototype, checks its arguments as a built-in's
({ref "library-built-in-calls-and-their-c-types"}[Built-in calls and their C types]), and turns it
into a pool request ({name LLVM2Lean.IR.threadCall}`threadCall`): a spawn, a join or the thread's
end, `pthread_self` answering at once. A declaration at another prototype is a C library function
the semantics does not model, whose call is `unsupported`. Each step judges its undefined behaviour
before its `unsupported` answers, but for a few cases
({ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB]), and only a
module that spawns, test (b) of {ref "threads-the-machine-as-a-pool-program"}[The machine as a pool
program], runs thread by thread.

*Creating a thread.* `pthread_create(t, attr, start, arg)` may fail, as an allocation may: the
creating thread's oracle chooses, and a failure returns `EAGAIN`, leaving the contents at `t`
undefined, as POSIX says: an oracle's value. On success, a `start` that is null or points to no
code is undefined behaviour, an invalid argument. What the pool cannot run is `unsupported`: a
non-null `attr`, a nonzero `start` without provenance, a start routine that is external, not of
type `ptr (ptr)`, or with ABI attributes. The child calls
`start(arg)` on an empty stack; the parent's next step stores the child's id at `t` and returns
`0`, so a child that reads `t` unsynchronised races with that store, as under POSIX. In a linked
module that declares glibc's `__libc_single_threaded`, the first call first writes `0` to it in a
step of its own, then runs again: the write comes before the spawn, as in glibc, so the child reads
`0` without a race ({ref "modules-the-start-link"}[The start link]).

*Thread ids.* A thread's `pthread_t` is the code of its pool id plus one. Pool ids are tree ids, a
child's being its parent's extended by its rank among the parent's children
({ref "pool-layer-thread-ids" (remote := "fvm")}[Thread ids]), coded as `0` for `main` and, for a
child, one more than a pairing of its rank with its parent's code. So `main`'s `pthread_t` is `1`
and its first child's `2`; none is `0`, which programs use for "no thread", and none depends on the
interleaving.

*Joining.* `pthread_join(t, ret)` blocks until thread `t` ends, stores its result at `ret` unless
`ret` is null, and returns `0`. POSIX.1-2024 (`pthread_join`) makes undefined a join of the calling
thread or of no joinable thread, and simultaneous joins of one thread. A join of `0`, of the
calling thread or of no thread's id is undefined behaviour at once. A join of a thread not created
yet, whose id a program can predict, or of one joined already, is the pool's join fault: undefined
behaviour reported when the join wakes. Such a join wakes as soon as it blocks, since it has no end
to wait for. The fault carries why the join failed ({name FVM.Concurrency.JoinFail}`JoinFail`): the
calling thread itself, a thread not created yet, one joined already, or one another thread waits
to join too; LLVM2Lean keeps FVM's default kinds of the pool's faults, which make each reason
undefined behaviour.

A join is _in progress_ from the step that blocks it to the joining thread's next step, which
returns from it. The joins in progress are shared, kept in the heap beside the blocks
({name LLVM2Lean.IR.Heap.joins}`Heap.joins`). A join that blocks while another thread's join of the
same thread is in progress is undefined behaviour in its step
({name LLVM2Lean.IR.joinNote}`joinNote`), whether that thread ends or not: the two calls overlap.
It comes before the call's own `unsupported` answers, which do not bear on the thread it joins; a
poison id is `unsupported`, since which thread it joins is not known. Every pool program over the
whole memory, the logging heap or the poisoning heap judges it so, GPU launches included. The
guessing heap keeps no joins in progress, since its steps read nothing shared beside the log, and
FVM's pool judges them there: a join of a thread that has not ended faults as soon as another
thread waits to join it too ({name FVM.Concurrency.JoinFail.pending}`JoinFail.pending`), whether
that thread ever ends or not, and once it has ended, a join after the first served faults as a join
of a joined thread. Either is the pool's join fault, undefined behaviour, so the judgements over
that heap, the safety claim {name LLVM2Lean.IR.Module.SafeThreads}`Module.SafeThreads` among them,
judge simultaneous joins too, at the second join's wait rather than its call. A cycle of joins, one
per thread, such as two threads that join each other, is no simultaneous join: the run stops with
every thread blocked.

*Ending.* `pthread_exit(v)` ends the calling thread with result `v` and frees its stack's blocks.
It is `unsupported` in the main thread, whose exit would leave the process running; when it frees a
stack block older than a live `nofree` call of the thread; under `nosync`, its own or a live
activation's, since its exit synchronises only with a later join no step of the thread sees; with
a frame suspended in an `invoke`, whose landing pad glibc's forced unwinding would run; and in a
launched GPU thread whose stack holds a block
({ref "threads-launched-gpu-threads-without-the-registry"}[Launched GPU threads without the
registry]). Creation and joining synchronise in their own step, so under `nosync`, its own or a
live activation's, a successful `pthread_create` or a returning `pthread_join` is undefined
behaviour ({ref "attributes-attributes-across-threads"}[Attributes across threads]).

## Threads started outside the module
%%%
tag := "threads-threads-started-outside-the-module"
%%%

The semantics runs only the threads that `pthread_create` starts; the other starters it knows by
name ({name LLVM2Lean.Frontend.Elab.threadStarter}`threadStarter`), such as C11's `thrd_create`,
Linux's `clone` and the OpenMP runtimes, are `unsupported` when called. An external function could
still start a thread another way, and that thread could do two things the semantics does not see:

- call back into the module. The semantics runs every callback on the calling thread, one at a
  time, so a race between such a callback and the module's other accesses would go unseen.
- touch memory the module can reach, escaped or passed, after the call has returned. The
  environment writes memory only during its own steps
  ({ref "calls-what-an-external-call-does-to-memory"}[What an external call does to memory]), so a
  library's worker thread that stores to a block the module gave it is a write no run makes. A
  module that passes a flag to such a library, clears it and then polls it reads 0 at every poll,
  where the compiled program may read the worker's store.

The semantics therefore assumes that external code starts no such thread: the _named assumption_
`external-threads`, a fact about the environment
({ref "limits-assumptions-about-the-environment"}[Assumptions about the environment]). The report
lists it with every declaration run as an environment frame, `nocallback` or not. A `nocallback`
declaration calls no module code, but what its thread could reach does not depend on the
declaration: every environment step reaches the escaped blocks and the blocks the environment can
name ({ref "calls-escape-what-the-environment-can-reach"}[Escape: what the environment can reach]).

The assumption does not replace tests (e) and (f) of
{ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program], which stay as they
are: they decide what the semantics refuses in a module where another thread could run, and the
assumption excludes what such a thread would do unseen.

Four refusals guard a module where another thread could run, by tests (c) to (e) of
{ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]: volatile accesses
({ref "memory-volatile-accesses"}[Volatile accesses]); `singlethread` atomic accesses
({ref "memory-model-singlethread-accesses-in-threaded-modules"}[`singlethread` accesses in threaded
modules]); the module flag `thread-model` set to `single` ({ref "metadata-module-flags"}[Module
flags]); and
`llvm.va_start` and `llvm.va_copy`, since the semantics would not see a `va_list` initialised in
another thread.

# Mutexes, condition variables and one-time initialisation
%%%
tag := "threads-mutexes-condition-variables-and-one-time-initialisation"
%%%

The blocking primitives are POSIX's mutexes and condition variables and the guards that the C++
ABI uses for the one-time initialisation of a function-local static (Itanium C++ ABI §3.3.3); the
modelled calls are listed in {ref "threads-coverage-and-readings"}[Coverage and readings]. Their
protocols are those of FVM's library of
{ref "sync-objects" (remote := "fvm")}[synchronisation objects], with the undefined behaviour it
reports: a default mutex locked again by its holder or unlocked by a thread that does not hold it,
a destroyed object in use
({ref "sync-objects-undefined-behaviour-reported" (remote := "fvm")}[Undefined behaviour
reported]). LLVM gives them three things: their accesses, their layout, and their calls' checks
({name LLVM2Lean.IR.syncCall}`syncCall`).

Each access a protocol makes to shared memory is an LLVM instruction, a `cmpxchg`, an
`atomicrmw`, or an atomic or plain `load` or `store`, with C11's `relaxed` read as LangRef's
`monotonic`, executed as the machine executes it, one per pool step. The memory model then judges
the objects' accesses as it judges the program's, so a lock orders what it protects by LangRef's
own happens-before ({ref "memory-model-accesses-as-labels"}[Accesses as labels]). The objects
live inside glibc's x86-64 layouts, so a program that inspects their bytes sees zeros, its own
writes, or these words:

:::table +header
*
  * object
  * size
  * words the protocol uses
*
  * `pthread_mutex_t`
  * 40 bytes
  * the lock word (`i32` at 0), the condition waits using it (`i32` at 4), the kind word (`i32` at
    16)
*
  * `pthread_cond_t`
  * 48 bytes
  * a counter (`i32` at 0), the waiters (`i32` at 4), the mutex's name (`i64` at 8), the latest
    wait's mark (`i32` at 16)
*
  * C++ guard
  * 64 bits
  * the done byte (byte 0), the claim (`i32` at 4)
:::

The kind word gives a mutex's type: `0`, the default; `2`, error-checking, from glibc's static
initialiser `PTHREAD_ERRORCHECK_MUTEX_INITIALIZER_NP` (the attribute functions are `unsupported`),
whose relock returns `EDEADLK` and whose unlock or condition wait by a non-holder returns `EPERM`,
as POSIX.1-2024 requires (`pthread_mutex_lock`, `pthread_mutex_unlock` and `pthread_cond_wait`,
ERRORS). `3`, adaptive, is FVM's mutex that checks no owner
(`FVM.SyncObjects.MutexKind.unchecked`): POSIX defines no adaptive type, so it makes neither
misuse undefined, and the reading is glibc's, whose code is the type's only specification (glibc
2.35, `nptl/pthread_mutex_lock.c:133-155`, `nptl/pthread_mutex_unlock.c:61-72, 92-94`,
`nptl/pthread_mutex_trylock.c:69-81`). Its relock blocks for good, a deadlock; its holder's trylock
returns `EBUSY`. Its unlock, or a condition wait with it, by a non-holder is `unsupported`: glibc
releases the mutex and returns `0`, but the release leaves glibc's count of the mutex's users off,
so that a later `pthread_mutex_destroy` of the free mutex returns `EBUSY` and leaves it usable
(`nptl/pthread_mutex_destroy.c:33-34`), and clears the owner field that a lock asserts clear
(`nptl/pthread_mutex_lock.c:155`), so a lock racing the release may abort: fields the semantics does
not keep. A use of a mutex of
any other kind word, such as `1` (recursive), is `unsupported` before its step, a reading: FVM's
mutexes include no recursive one.

POSIX makes it undefined to initialise a live mutex or condition variable, and to use one never
initialised, a copy of one (XSH 2.9.9) or a destroyed one. The pool program over the registry keeps
FVM's {ref "sync-objects-the-registry-of-initialised-objects" (remote := "fvm")}[registry of
initialised objects], _the object registry_ here, for that, in a module of one thread too. It knows
an object by its address, so a copy, at an address no call initialised, is an object never
initialised. An all-zero object that no call initialised is read as statically initialised,
`PTHREAD_MUTEX_INITIALIZER` and `PTHREAD_COND_INITIALIZER` being all zero: the named assumption
`sync-zero-initialiser`, since the IR does not say which initialiser the source used.

A condition variable's waiters queue in the shared heap
({ref "sync-objects-the-condition-variable" (remote := "fvm")}[The condition variable]);
`pthread_cond_signal` wakes one, which the signalling thread's oracle picks, and
`pthread_cond_broadcast` wakes all. `pthread_cond_timedwait` and every other `pthread_*` function
are `unsupported`.

LangRef makes it undefined for a `nosync` function to synchronise with another thread ("Function
Attributes", `nosync`). A lock, trylock or unlock, a wait, signal or broadcast, and a guard's
acquire, release or abort synchronise with another thread only if that thread released the object
last or takes it next, which no step records. Under `nosync`, the call's own or a live activation's,
in a module that may run another thread, test (f) of
{ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program], such a call is
therefore `unsupported`, after its step's undefined behaviour
({name LLVM2Lean.IR.syncPending}`syncPending`); an initialisation or a destruction, which
synchronises with nothing, runs.

## Waiting on a condition on the heap
%%%
tag := "threads-waiting-on-a-condition-on-the-heap"
%%%

A thread that must wait, at a held mutex, a guard another thread has claimed, or a condition
variable, blocks on a condition on the shared memory, which the pool reevaluates
({ref "pool-layer-waits" (remote := "fvm")}[Waits]); once it holds, the thread retries its
access. The wait is a scheduling condition, not an access: it puts no read in the run's log, so the
memory model and the race rule see only the retried access, and blocking needs no spinning read
({ref "sync-objects-a-blocking-call-between-its-steps" (remote := "fvm")}[A blocking call between
its steps]). In a module of one thread, a wait whose condition does not hold waits for good; the
interpreter, whose run is bounded, reports `timeout`.

# Activations across threads
%%%
tag := "threads-activations-across-threads"
%%%

An activation runs under limits on what may happen to memory while it is live, set by attributes
and kept in the activation's record
({ref "attributes-limits-on-the-callee"}[Limits on the callee]). LangRef extends four to the
other threads. Two in these words, "unless they happen-before function entry, or function exit
happens-before them" ("Parameter Attributes"): `noalias`, by which memory the call modifies
through the argument is accessed through no other pointer during the call, and `nofreeobj`, by
which the argument's object is not freed during the call; a parameter's `nofree` and a function's
`nofree` forbid another thread's free that happens before the exit.
{ref "attributes-attributes-across-threads"}[Attributes across threads] states the rule; this
section is its mechanism.

To see another thread's live calls, the threads share a _registry of live rooted activations_,
{name LLVM2Lean.IR.Reg}`Reg`, _the registry_ for short. A _rooted activation_ is one whose pointer
arguments got {ref "pointers-roots-what-a-pointer-is-based-on"}[roots], tags that name what a
pointer is based on, because a parameter attribute or `memory(...)` limits them; the registry keeps
the activation's record of each live one, and of every live `nofree` activation. The pool
program over it, {name LLVM2Lean.IR.tprogR}`tprogR`, wraps each thread's step:

- before it, the thread takes back its calls' `noalias` shadows, which bytes each call accessed
  through the argument or another pointer, which other threads' accesses update;
- during it, the heap judges the thread's accesses and frees against the other threads' entries;
- after it, the thread publishes its records, or drops them when it ended.

Across threads the registry judges:

- `noalias`: another thread's access or free, through a pointer not based on the argument, that
  breaks it;
- `nofreeobj`: another thread's free of the object;
- a parameter's `nofree`: at the exit, once the order is known
  ({ref "threads-activations-bounded-by-happens-before"}[Activations bounded by happens-before]);
- `captures`: a _captures root_, the root of an argument under `captures`, stays live while its
  call is live in any thread, and so does the restriction on its address: another thread's step
  that reads an address a live call keeps private, or one whose call has ended without the reader
  having seen the exit, is `unsupported`
  ({ref "pointers-address-capture-on-definitions"}[Address capture]).

The limits on the function's own accesses, `readonly`, `writeonly`, `memory(...)`, `initializes`
and `nosync`, stay with their thread, as LangRef words them.

*Example.* `main` passes a fresh object to `f`, whose parameter is `nofreeobj`, and a worker frees
the object while `f` runs. Two handshakes, a release store answered by an acquire load on `@start`
and then on `@done`, order the free after `f`'s entry and before its exit on every schedule:

```lean
def freeDuringCall : String := "
@start = global i32 0
@done = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)

define void @f(ptr nofreeobj %p) {
entry:
  store atomic i32 1, ptr @start release, align 4
  br label %spin
spin:
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %spin, label %out
out:
  ret void
}

define ptr @worker(ptr %q) {
entry:
  br label %spin
spin:
  %s = load atomic i32, ptr @start acquire, align 4
  %z = icmp eq i32 %s, 0
  br i1 %z, label %spin, label %go
go:
  call void @free(ptr %q)
  store atomic i32 1, ptr @done release, align 4
  ret ptr null
}

define i32 @main() {
  %m = call ptr @malloc(i64 4)
  %t = alloca i64
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr %m)
  call void @f(ptr %m)
  ret i32 0
}"
```

Over the registry the free is undefined behaviour in thread 1, the worker (`main` is thread 0),
on each schedule tried; without it, each thread judging by its own activations, the program exits
with `0`:

```lean
/--
info: "undefined behaviour in thread 1: nofreeobj: an object freed while another thread's call
holds it"
-/
#guard_msgs (whitespace := lax) in #eval poolEnds freeDuringCall (fun n => n)
#guard scheds.all fun s => poolEnds freeDuringCall s == poolEnds freeDuringCall (fun n => n)
#guard scheds.all fun s => poolEnds freeDuringCall s (registry := false) == "exit 0"
```

What to notice: the free is the worker's and the limit is `main`'s call's, so only a step that
sees the other thread's live activation can judge it.

## Activations bounded by happens-before
%%%
tag := "threads-activations-bounded-by-happens-before"
%%%

LangRef bounds an activation by happens-before, the order that synchronisation makes
({ref "memory-model"}[The memory model]), not by the run's schedule. The registry's entries are
live from the step that enters an activation to the step that pops it, so another thread's access
or free scheduled in between neither happens before the entry nor after the exit, and is judged at
once ({name LLVM2Lean.IR.Reg.foreignAccess}`Reg.foreignAccess`,
{name LLVM2Lean.IR.Reg.foreignFree}`Reg.foreignFree`). One scheduled before the entry or after the
exit may still be unordered with it, through `monotonic` atomics or no synchronisation, and
LangRef judges it too.

For those, the registry keeps vector clocks from the run's first spawn, before which program
order is all of happens-before, and what a later judgement needs: the frees, and, when `noalias` is
checked, the accesses, that not every thread has seen; and each ended rooted activation, for what
it limits after its exit and its `captures` roots, until every thread has seen its exit. Then:

- an access or free scheduled before an entry and unordered with it is judged when the entry is
  published;
- one scheduled after an exit and unordered with it is judged against the ended activation;
- a free that a parameter's `nofree` forbids is undefined behaviour at the call's exit if it
  happens before the exit; one that only the function's `nofree` forbids is `unsupported` there
  ({ref "threads-nofree-when-a-blocks-age-is-undecided"}[`nofree` when a block's age is
  undecided]).

The poison of `initializes` at a call's return is a store through the argument
({name LLVM2Lean.IR.checkFinalize}`checkFinalize`), judged by the other threads' live and ended
`noalias` calls and by the returning thread's callers. Where a limit of an activation on the
returning thread forbids that write, the return is `unsupported` before it
({ref "attributes-the-initializes-attribute"}[The `initializes` attribute]); another thread's
`memory(...)` or `readonly` never judges it. The poison of `dead_on_*`, over the bytes written
through the argument during the call, is the exception: the clocks note it as a write of the
exiting thread, judged only when another thread's entry is published after it, never at once nor
against an ended activation ({ref "threads-what-cross-thread-checks-miss"}[What cross-thread checks
miss]).

The clocks see the module's atomic accesses and fences, the thread library's objects among them,
and spawns and joins, not an environment step's synchronisation, made in code the semantics does
not run. Where such a step could change the answer, the registry answers `unsupported`, never a
guess.

## A call's own allocas across threads
%%%
tag := "threads-a-calls-own-allocas-across-threads"
%%%

`memory(...)` limits what a function may access, but LangRef exempts allocas: "It is always valid
to read and write allocas, … as these effects are not externally observable" ("Function
Attributes", `memory`). The semantics reads the exemption as covering the function's own
`alloca`s, those its activation and its callees made
({ref "attributes-the-effect-check"}[The effect check]). In a module that spawns, "own" means a
block on the running thread's stack made since the call, a memory frame's block or a pending
call's `byval` copy ({name LLVM2Lean.IR.HeapReg.sinceShared}`HeapReg.sinceShared`). Another thread's
`alloca` made during the call is not the call's own, though it is newer than the call: the thread
that made it can observe the call's accesses to it, which the exemption's reason excludes.

Whether LangRef's "allocas" also covers another thread's is not settled by its text, so an access
to another thread's stack block that only the exemption would allow is `unsupported`, after the
step's undefined behaviour. In a module that spawns, this test of ownership applies from the run's
start, not from the first spawn, so the run over the registry, its race samples and the guessing
heap give the same answer, and a call's exemption does not change while it runs.
{name LLVM2Lean.IR.tprog}`tprog` counts
such an `alloca` as the call's own
({ref "threads-what-cross-thread-checks-miss"}[What cross-thread checks miss]), and in a launch the
region rule makes the access undefined
({ref "threads-the-regions-of-a-launchs-memory"}[The regions of a launch's memory]).

## `nofree` when a block's age is undecided
%%%
tag := "threads-nofree-when-a-blocks-age-is-undecided"
%%%

A function's `nofree` forbids it to free memory that existed before the call, a free it arranges
on another thread through synchronisation included ("Function Attributes", `nofree`). LangRef does
not say whether "before" means happens-before or the run's order, nor what breaking the rule gives.
The code answers such a free in three ways:

- on the call's own thread, where the heap places the block against the call's entry, over the
  whole memory without the registry, in a module that never spawns or on the guessing heap's own
  blocks, a free of an older block that only
  `nofree` forbids is undefined behaviour, a reading
  ({ref "readings-frees-only-a-functions-nofree-forbids"}[Frees only a function's `nofree`
  forbids]);
- over the registry, in a module that spawns, the heap does not record which thread made a heap
  block, so places none: such a free is `unsupported`
  ({name LLVM2Lean.IR.StG.freeAgeUnknown}`StG.freeAgeUnknown`) at the end of the step, after its
  undefined behaviour;
- another thread's free that only the call's `nofree` forbids is `unsupported` at the call's exit.

## A global read across overlapping activations
%%%
tag := "threads-a-global-read-across-overlapping-activations"
%%%

Two activations of one function at once on two threads close no cycle of the dynamic call graph,
since each thread has its own stack, so LangRef's `norecurse` allows them (LangRef `c46feed`,
"Function Attributes", `norecurse`). LLVM 23.1.6 reads the attribute as one activation at a time.
GlobalOpt, its pass over global variables, makes a global a local of a function when that one
`norecurse` function accesses it and every load of it follows a store of the function
(`Transforms/IPO/GlobalOpt.cpp:1477-1489`, `:1364-1427` at `llvmorg-23.1.6`). Each activation then
reads its own store where the program reads the other thread's. LangRef defines the run and LLVM
compiles it to another behaviour, so a run that can tell the two apart is `unsupported`, as row R09
of the readings' ledger records ({ref "readings-how-a-reading-is-chosen"}[How a reading is
chosen]). On one stack, the same pattern closes a cycle, which is undefined behaviour
({ref "readings-norecurse-cycles-on-the-call-stack"}[`norecurse` cycles on the call stack]).

No condition on the module's text picks out the globals LLVM localizes, since `-O2` builds the
pattern where the source has none. FunctionAttrs infers `norecurse`
(`Transforms/IPO/FunctionAttrs.cpp:2052-2071`), and GlobalOpt runs again after the inliner has
merged the global's accessors into one function (`Passes/PassBuilderPipelines.cpp:1340-1341`):
among the ledger's cases, `c76` writes the attribute, `c77` leaves it to be inferred, and in
`c109a` only inlining makes the global a candidate. An external global is no exception, since
link-time optimisation makes it internal first. The semantics therefore judges runs where it can:
the run over the registry refuses the read, and the safety claim has a conjunct that a proof
discharges. A launch, which cannot judge the read, refuses every module in which LLVM could
localize a global.

*Example.* `main` and a thread it creates each run `@f` (`c76`). `@f` stores the thread's id to
`@G`, counts itself in at `@arrive`, waits until both threads have, then loads `@G` and returns
whether it read its own id; `main` returns the sum of the two answers:

```lean
def twoThreads : String := "
@G = internal global i32 0
@arrive = global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)

define internal i32 @f(i32 %id) noinline norecurse {
entry:
  store atomic i32 %id, ptr @G seq_cst, align 4
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst
  br label %spin
spin:
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin
go:
  %v = load atomic i32, ptr @G seq_cst, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}

define ptr @t2(ptr %x) {
  %r = call i32 @f(i32 2)
  store i32 %r, ptr @res
  ret ptr null
}

define i32 @main() {
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call i32 @f(i32 1)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res
  %s = add i32 %r, %r2
  ret i32 %s
}"
```

Over the registry, each schedule tried ends `unsupported`; without it, the program exits with `1`,
since both loads read the last store, which is one thread's own. The `-O2` build exits with `2`:

```lean
#guard scheds.all fun s =>
  ((poolEnds twoThreads s).splitOn "unsupported in thread").length > 1 &&
    ((poolEnds twoThreads s).splitOn "norecurse across threads").length > 1
#guard scheds.all fun s => poolEnds twoThreads s (registry := false) == "exit 1"
```

What to notice: the refused read is the one whose store was overwritten, the only read that the
local answers differently.

*The run's refusal.* In a module that spawns, the registry keeps, from the run's start, the last
write to each byte of a global's block, with the writing thread and the functions active on it at
the write. Each thread keeps, for each of its live activations, the first access it made to each
such byte while the activation was live, its callees' accesses included. An activation is _armed_
for a byte when that first access was a write. A read of a global's byte is an _armed foreign read_
({name LLVM2Lean.IR.Reg.armedForeign}`Reg.armedForeign`) when the byte's last write is another
thread's, made inside an activation of a defined function `f`, and the reader has a live activation
of `f` armed for the byte. Every read counts but the read of an _update_, an `atomicrmw` or a
`cmpxchg` that wrote: a load of any ordering, the read of a `cmpxchg` that does not write, the
source of a copy, such as `llvm.memcpy`'s or a `byval` argument's, and a built-in's read, such as a
C string's or `realloc`'s. Such a read is `unsupported` at the end of its step, after every
undefined behaviour of the step, as the registry's other refusals are.

*Updates.* An update is an access only, in the run over the registry, as the interpreter executes
it, and in the safety claim alike: it arms no activation, its read is never refused, and its write
never counts as the other thread's write. GlobalOpt localizes no global that has such a user:
`GlobalStatus` takes an `atomicrmw` or `cmpxchg` user for an escape
(`Transforms/Utils/GlobalStatus.cpp:183`), GlobalOpt then leaves the global alone
(`Transforms/IPO/GlobalOpt.cpp:1657-1658`), and InstCombine at 23.1.6 turns no update into a load or
a store (`Transforms/InstCombine/InstCombineAtomicRMW.cpp:102-157`). An update that a run makes
stays in the build, so its global is not localized. A `cmpxchg` that does not write is a read, in
both. This exemption is per access: it holds for a global that is not kept, in the sense of the next
paragraphs, too.

*Globals GlobalOpt leaves alone.* A global is exempt from the rule, and so never armed, never a last
write and never refused, when the module has an anchored _counted use_ of it
({name LLVM2Lean.IR.Module.locKept}`Module.locKept`, `LLVM2Lean/IR/Syntax/LocKept.lean`). The
counted uses are:

- a volatile `load`, or a volatile `store` that has the global's address as its address operand;
- a volatile `llvm.memcpy`, `memcpy.inline` or `memmove`, at its destination or its source, or a
  volatile `llvm.memset`, at its destination, whose `isvolatile` is not the literal false;
- a `cmpxchg` or an `atomicrmw` at its address;
- its address passed as an argument to a declared thread-library function that takes a pointer (13
  `pthread_*` names), in a `call` or an `invoke`.

"Its address" means a pointer derived from the global: a constant `getelementptr` or `addrspacecast`
over it, and, in a function, the `getelementptr`, `addrspacecast` and `select` results and the phis
over such a pointer, to a fixpoint per function. A use counts only when it is _anchored_: in the
anchored prefix of an anchored function. A function's anchored prefix is its entry chain (the entry
block, then the target of each unconditional jump, until a block repeats or ends otherwise), up to
and including the first instruction that does not pass. A call of a declared thread-library function
other than `pthread_exit`, with no `noreturn`, passes; so do an access at a global or at one of the
function's `alloca`s and an instruction that cannot be undefined. A division does not pass, nor
does any other call. `main` is anchored, and so is each function that an anchored prefix calls
directly or passes to a declared function.

GlobalOpt leaves such a global alone at LLVM 23.1.6. `GlobalStatus::analyzeGlobal` gives up on each
of these uses (`Transforms/Utils/GlobalStatus.cpp`: a volatile load `:94-96`, a volatile store
`:103-105`, a volatile `memcpy` or `memmove` `:161-163`, a volatile `memset` `:169-171`; an update
and a call argument fall in "any other instruction user", `:177-183`), and `processGlobal` then
returns without localizing (`Transforms/IPO/GlobalOpt.cpp:1657-1658`). An anchored use survives the
passes: no branch, no call that may not return and no undefined instruction stands before it, and no
pass can delete its function, so no pass proves it dead. Optimizers keep the number of volatile
operations (LangRef `c46feed:4050-4051`). InstCombine rewrites only an update's operation or operand
(`Transforms/InstCombine/InstCombineAtomicRMW.cpp:102-157`). LLVM's library table names no
`pthread_*` function, so no pass rewrites or drops those calls.

Four kinds of use are not counted, since the passes before GlobalOpt can remove them: a store of
the address, a call to a defined or C-library function (inlining removes it, as `c109a` shows), any
other user, and a constant user. A global with only such uses stays refused.

Live code is not enough. At LLVM 23.1.6, `-O2` deletes a counted use that the control flow and the
call graph reach once it proves the use dead, and then localizes the global. IPSCCP erases the
blocks behind a branch it folds from a constant argument (`c112a`), a constant result, an internal
global never stored, a value range or a local constant (`Transforms/IPO/SCCP.cpp:222-249`).
SimplifyCFG ends a block at a call of a function that FunctionAttrs finds never returns (`c112b`;
`Transforms/IPO/FunctionAttrs.cpp:2075-2086`, `Transforms/Utils/Local.cpp:2741-2746`). GlobalOpt
deletes a start routine whose only `pthread_create` sits on such a branch (`c112c`;
`Transforms/IPO/GlobalOpt.cpp:1960`). GlobalOpt localizes the global on its second run, after the
inliner, with `norecurse` inferred (`Passes/PassBuilderPipelines.cpp:1340-1341`). Hence the
anchoring. The exemption still rests on one assumption: no pass deletes an anchored use.

The semantics carries the exemption in two places. `initModule` allocates each global with `kept`
set from `Module.locKept` (the `kept` of `CReq.allocGlobal`), in a module that declares
`pthread_create`; elsewhere the rule never applies. In the run, the registry records a kept
global's block from the run's start (`Reg.locKept`, `WithReg.noteKept`), and `WithReg.noteLoc`
notes no access to it. In the claim, the guessing heap logs a kept mark after the allocation
(`gKeptMark`, `keptLoc`), and the claim reads the exemption from that mark (the claim's conjunct,
below).

The exemption lets a program that synchronises through a global run when an anchored use keeps the
global, as `mutex_counter`'s `@m2`, whose address `main` passes to `pthread_mutex_init` before any
other call. A use in a loop keeps nothing: `mutex_counter`'s `@m`, locked only in its threads'
loop, and the mutex and condition variables of `condvar_bb` (bench case `f7`) are not kept. A
volatile global, and a global with an update, is exempt too when the use is anchored. `c76`, `c77`
and `c109a` stay refused, since their globals have no counted use; in `c109a`, only `@arrive` is
kept.

*Why the refusal is sound.* Take a run of the program GlobalOpt localized, and replay its schedule
on the source. In the localized program every access of the global lies in the one function `f`,
and each load of the local follows a store of the same activation, so each of the source's loads
reads its own activation's last store until another thread writes the byte. The two runs agree up
to the first read whose byte was last written outside the reader's activation. That write was made
inside an activation of `f` on another thread, and the reader's activation stored the byte first:
the read is an armed foreign read, and the source run ends `unsupported`. The argument assumes that
LLVM's passes invent no store to a global on a path where the thread made none. Writes by the
_environment_, the code outside the module that the semantics does not run, are not noted, and
need not be: a global the environment can write has escaped to it
({ref "calls-escape-what-the-environment-can-reach"}[Escape]), and GlobalOpt localizes only a
global that one function accesses by loads and stores.

*What the run refuses beyond LLVM.* The rule reads no condition on the global or the function, so
it refuses reads that LLVM 23.1.6 compiles as written:

- a read of a global that another function also accesses, such as a flag that two workers each
  store and then wait on while `main` writes it too, which GlobalOpt does not localize;
- a foreign write of the value the reader wrote, which no read can tell;
- a global of an address space other than the alloca space, which GlobalOpt keeps
  (`GlobalOpt.cpp:1485`);
- a `cmpxchg` that does not write, after the activation's own store: GlobalOpt localizes no
  global with a `cmpxchg` user (`Transforms/Utils/GlobalStatus.cpp:183`);
- an activation that wrote first on a path where another path of the function loads first.

It does not refuse an activation whose first access to the byte is a read, such as a counter under a
lock or a flag a thread waits on; activations that never overlap; nor a write by a function that is
not active on the reader's thread, such as `main` writing while a worker reads.

*A launch.* Launched GPU threads step without the registry
({ref "threads-launched-gpu-threads-without-the-registry"}[Launched GPU threads without the
registry]), so a launch cannot judge the read, and every launched thread runs the kernel, so two
activations of one function overlap in any launch of more than one thread. A launch therefore
refuses, at its start, a module with a writable global of address space 0 that is neither constant
nor `externally_initialized` and whose name does not start with `llvm.`
({name LLVM2Lean.IR.Module.launchLocalizable}`Module.launchLocalizable`). The exemption of kept
globals does not apply: a launch allocates its globals with `kept` false. This condition on the
module's text is sound because it takes in every global LLVM could localize, not only those it
does: GlobalOpt localizes only a global of the alloca address space (`GlobalOpt.cpp:1485`), and
NVPTX's data layout names no alloca space, so it is 0 (`TargetParser/TargetDataLayout.cpp:458-475`).
`opt -O2` on an `nvptx64` kernel's helper localizes such a global, and leaves as it is a global of
space 1 with the same accesses (`c109b`). Clang puts CUDA's and HIP's device globals,
function-local statics included, in spaces 1, 3 and 4, so a module Clang makes from them has none.
The refusal's excess is every writable global of space 0 in a module written by hand, even one that
no two threads share or that a function reads first.

*The claim's conjunct.* The safety claim judges the graph of a run, not the registry
({ref "memory-model-safety-of-a-threaded-run"}[Safety of a threaded run]), so it states the rule on
the graph. Every activation of a defined function logs its _window_, an entry mark naming the
function and an exit mark. A read of a byte, of any ordering but not an update's, in a window, its
function's or a caller's, whose first access to the byte is a store of its thread, is an _armed
read_. {name LLVM2Lean.IR.LocViol}`LocViol` holds of a graph with an armed read `r` in a window
`X` and a store `x` to its byte by another thread, in a window of the same function, such that `r`
does not happen before `x` and `x` happens before none of `X`'s stores to the byte before `r`. As in
the run, an update neither arms a window nor counts as the other thread's store.
`LocViol` also holds of an armed atomic read whose bytes come from two different stores of its own
thread: the local answers each byte from its own store, which the model may not accept of an
atomic read of the global, so the argument below does not cover it. The claim judges the exemption
of kept globals through `LocViolK` (`Bind/LocViol.lean`), a `LocViol` whose read is not in a kept
block (`KeptBlk`, `KeptRd`). `LocViolK.toLocViol` turns it into a `LocViol`, so every existing proof
of `¬ LocViol` gives a proof of `¬ LocViolK`.

*Why happens-before.* A check keyed on the store each read reads from, as the registry's is keyed
on the last write, would judge the prefix of a run that ends at the read. LLVM's default model
admits load buffering, so it may accept a run and not such a prefix of it
({ref "memory-model-llvms-default-model"}[LLVM's default model]). Keyed on happens-before, a graph
with the violation is the graph of a whole run, which the judgement keeps.

The check runs over the _localized runs_ of the source: those whose armed reads read the last store
of their own thread, as the local answers, and which the model accepts with those reads left out. A
read of a kept global is neither asked to read its own store nor left out, since GlobalOpt makes no
kept global local. An execution of the program GlobalOpt localized gives such a run. When the run
has no `LocViolK`,
the model accepts its armed reads reading their own stores: coherence does, and so do the _race
rule_, by which a racing read is poison ({ref "memory-model-a-racing-read-is-poison"}[A racing read
is poison]), and the order of `seq_cst` accesses. The execution is then one of the source's.

{name LLVM2Lean.IR.NoLocUnsup}`NoLocUnsup`, that no localized run has `LocViolK`, is the fourth
conjunct of LLVM's safety judgement {name LLVM2Lean.IR.LlvmSafe}`LlvmSafe`.
{name LLVM2Lean.IR.Module.SafeThreadsExact}`Module.SafeThreadsExact`, which sorts modules by their
undefined behaviour, keeps it beside the `unsupported` ends in its last conjunct, since a run that
has it is `unsupported`, not undefined. Its cases beyond LLVM are the run's and three more: an
armed read that races with a plain store, which the source reads as poison anyway; an armed atomic
read whose bytes come from two own stores, even on one thread; and an armed read of any block's
byte, a heap block's or a stack block's too, since the graph does not tell a global's bytes from
others.

*Discharging it.* A proof discharges `NoLocUnsup` in one of two ways. Where every two windows of
one function on two threads are ordered, one's exit happening before the other's entry, as for a
function only one thread runs or two threads a join separates,
{name LLVM2Lean.IR.noLocUnsup_of_winsApart}`noLocUnsup_of_winsApart` gives the conjunct from that
and the absence of mixed own stores, for a happens-before that contains program order and is
transitive. Where two threads run one function at once, a proof shows that no window of a function
two threads run writes a byte before it reads it: such a window reads or updates the byte first, so
it is armed for none of the bytes it reads. The proofs for whole modules follow these two arguments
with no condition on happens-before
({ref "threads-proving-the-cross-thread-links-of-a-module"}[Proving the cross-thread links of a
module]).

## Proving the cross-thread links of a module
%%%
tag := "threads-proving-the-cross-thread-links-of-a-module"
%%%

The chain theorem that derives {name LLVM2Lean.IR.Module.SafeThreads}`Module.SafeThreads` from a
proof of the sequential program ({ref "memory-model-safety-of-a-threaded-run"}[Safety of a
threaded run]) takes as hypotheses two links about the graphs of the module's runs:
{name LLVM2Lean.IR.NoXViol}`NoXViol`, that no run violates a parameter's clause across threads
({ref "threads-activations-across-threads"}[Activations across threads]), and `NoLocUnsup`, that no
localized run has `LocViolK`. For a module whose text meets the conditions this section lists, both
are theorems, at every choice function, every model of the family and the default configuration.
Five case studies meet them: Peterson's lock, a spinlock, `create_join`, a write-only race and the
end-to-end test. Each has a chain theorem that takes neither link
(`LLVM2Lean/Tests/CaseStudies/ThreadWalk/`, `LLVM2Lean/Tests/IR/Concurrency/EndToEndLinks.lean`);
the chain theorems these build on, and the forms at LLVM's default model and under the race rule,
take both. None of the five chain theorems says anything of its program: each program joins the id
that a `pthread_create` whose result it does not test leaves, a failing call leaves that id
unspecified, and a join of an id that is no thread's is UB, so, at a model that accepts that run of
one thread, the safety they conclude does not hold and their hypotheses cannot all hold.
`create_join`, the write-only race and the end-to-end test also reach `printf`, which is
`unsupported` over threaded runs' memory
({ref "limits-unproved-links-for-threaded-programs"}[Unproved links for threaded programs]).

The links also hold for a linked program, the start link's output run from its start function with
no argument, as {name LLVM2Lean.IR.runProgram}`runProgram` runs it
({name LLVM2Lean.IR.ThreadWalk.noXLink_linked}`noXLink_linked`,
{name LLVM2Lean.IR.ThreadWalk.noLocLink_linked}`noLocLink_linked`,
{name LLVM2Lean.IR.ThreadWalk.noLocLink_armed_linked}`noLocLink_armed_linked`). The linked forms of
the five case studies meet the conditions: Peterson's lock and the spinlock without an `errno`
object, `create_join`, the write-only race and the end-to-end test, which declare `printf`, with the
link's. Each has both links but the linked spinlock, which has the cross-thread link only: its
localization rests on an invariant stated of the unlinked module
(`LLVM2Lean/Tests/CaseStudies/ThreadWalk/*Linked.lean`,
`LLVM2Lean/Tests/IR/Concurrency/EndToEndLinked.lean`).

The chain theorem is stated at every model of the family, which gives no fact of happens-before,
such as that it contains program order, so these proofs ask nothing of it. They rest on facts of
the module's text instead, each a Boolean function that `decide` evaluates, so a case study proves
its conditions by computation; the spinlock alone adds an invariant of its runs:

- the module is well formed, declares `pthread_create`, gives every function an entry block and
  defines its entry function;
- its functions use only non-volatile `load`, `store` and `atomicrmw`, `alloca`, integer
  arithmetic and `icmp`, direct calls of its functions and declarations with no `tail`, `musttail`
  or `notail` marker, `br` and `ret`; none is variadic or has a `byval` or `writable` parameter;
  and its only declarations are `pthread_create`, `pthread_join`, `pthread_exit` and `printf`;
- none of its activations is rooted: no definition's parameter carries an attribute that roots it,
  such as `noalias`, `nofree`, `captures` or `readonly`, and no `memory(...)` gives argument memory
  an effect of its own: argument memory has the right of other memory. Its right beyond `errno`
  memory's does not matter: the semantics roots an argument for it only when one points to the
  running thread's `errno` object, and no argument does, since only an `alloca` yields a pointer;
- only an `alloca` yields a pointer: no other instruction returns one and no `phi` holds one, a
  call passes a function of the module only a register or `null` as a pointer, every
  `pthread_create` passes `null` as its thread's argument, the entry function takes no pointer, an
  access's pointer is a register, a global named directly or `null`, and an `alloca`'s count is a
  register or a literal;
- every access to a global is whole: it names the global directly, at offset 0, with the global's
  size; every atomic access is to a global; and no global's address is stored, held by a global's
  initializer, cast, offset, returned or passed on, but a constant global's as a call's argument;
  and a global named `__libc_single_threaded` has one byte, so that `pthread_create`'s read and
  clearing store of it are whole too;
- every `pthread_create` names its start routine directly and is in one function, the creating
  function, which the entry function reaches once: it is the entry function, or the entry function
  calls it at one point of its body, on no cycle of its control flow, and no other function calls
  it, as the start link's start function calls `main`; no function calls the entry function; and
  either each function runs on one thread only, the functions that the entry function and each
  start routine reach being pairwise apart and each start routine created at one site, on no cycle
  of the creating function's control flow; or the functions the entry function reaches are apart
  from those every start routine reaches, and the case proves that no thread but the main one makes
  an armed read.

The conditions ask nothing of the start link's `errno` object or of `__libc_single_threaded`. When
the module declares a function that sets `errno`, such as `printf`, the link adds the initial
thread's object, and every thread the root creates then starts at a set-up of its own object,
which it releases at its end; when the module declares the flag, the link gives it the value `1`,
and the first `pthread_create` reads it and clears it.

*The clauses across threads.* The graph judges a parameter's clauses across threads at two kinds
of event only: a parameter mark, which a rooted activation logs on entry, for `noalias`,
`nofreeobj` and a parameter's `nofree`; and a rooted window's exit, for `captures`. In a module none
of whose activations is rooted, no move logs either, so no graph of its runs violates a clause.
{name LLVM2Lean.IR.ThreadWalk.noXLink_of_rootsNoParam}`noXLink_of_rootsNoParam` proves it for the
instructions the conditions allow, by an automaton over each thread's labels that refuses both
marks.

*The localization.* `LocViol` needs an armed read in a window and another thread's store in a
window of the same function. When each function runs on one thread only, a function's windows all
lie on one thread, so no such pair exists
({name LLVM2Lean.IR.ThreadWalk.noLocLink_of_oneThreadFns}`noLocLink_of_oneThreadFns`). In the
spinlock, two workers run the same functions, so its proof shows instead that no worker makes an
armed read. `@worker`'s window reads `@count` before storing it, and the windows of `@worker` and
`@lockit` first meet `@lk` at an `atomicrmw`, which arms no window; `@unlockit`'s window, which
stores `@lk` first, reads nothing after. An armed read can then only be the main thread's, in a
window of a function no worker runs
({name LLVM2Lean.IR.ThreadWalk.noLocLink_of_armedChildren}`noLocLink_of_armedChildren`, which
takes that invariant of the workers as a hypothesis; the case proves it in
`LLVM2Lean/Tests/CaseStudies/ThreadWalk/SpinlockArm.lean`). Whole accesses settle the other case of
`LocViol`, an armed atomic read whose bytes come from two own stores: a store to a global writes
all its bytes, no register points into a global, and an atomic read reads every byte of one
global, so its bytes' last own store is one store.

*How the proofs read a run.* Both arguments are about each thread's labels in the graph. FVM's
pool lifts an automaton over one thread's labels to every run, once every move of the thread
follows it. So the proofs need what each move appends to the log at every control a thread of the
module can reach: its accesses, with their bytes and groups, its marks and its windows. These are
proved for the instructions the conditions allow, the groups by a walk over every definition a
thread step runs. The automata then record whether a thread logged a mark, which function it is
inside, which own store last wrote each byte and, for the spinlock, which bytes each open window has
seen; the graph facts follow from what they accept.

*What stays a hypothesis.* The clauses' theorem needs fewer conditions than the localization's: the
instructions, entry blocks and a defined entry function, the declaration of `pthread_create`, and no
rooted activation. A module that fails one of these takes both links as hypotheses, though they may
hold of it: one that indexes an array (`getelementptr`) or compares and swaps (`cmpxchg`), or one
with a definition whose parameter is `noalias` or `readonly`. A module that meets them but loads a
pointer, or where two threads run a function, unless the main thread runs none of the workers'
functions and the case proves that no worker makes an armed read, takes `NoLocUnsup` alone as a
hypothesis. The chain's other links stay hypotheses for the five case studies too, the simulations
of their runs by the sequential program's among them
({ref "limits-unproved-links-for-threaded-programs"}[Unproved links for threaded programs]).

## What cross-thread checks miss
%%%
tag := "threads-what-cross-thread-checks-miss"
%%%

The pool program over the whole memory without the registry, {name LLVM2Lean.IR.tprog}`tprog`,
judges each limit on its own thread. Another thread's access or free against a call's limits goes
unjudged, dropping undefined behaviour; another thread's live call looks ended, so an access
through its `captures(none)` argument is undefined behaviour the program does not have, and the
escape stops at a stored copy of that argument, so a block only such a copy leads to stays out of
the environment's reach; and:

- one copy per thread of the environment's held pointers, so one thread's external call does not
  see what another handed the environment;
- the owner of an `alloca`, so `memory(...)`'s exemption counts another thread's `alloca` made
  during the call as the call's own: a defined result where the run over the registry answers
  `unsupported`;
- the last writer of a global's byte, so an armed foreign read runs on: a defined result where the
  run over the registry answers `unsupported`
  ({ref "threads-a-global-read-across-overlapping-activations"}[A global read across overlapping
  activations]).

Over the registry these remain:

- the steps that make several accesses at once
  ({ref "threads-one-instruction-per-pool-step"}[One instruction per pool step]);
- an environment step's reads, which no later `noalias` shadow gets: such a read before an entry,
  unordered with it, of a byte the call modifies through the parameter, is not judged;
- the poison of `dead_on_*` at a call's exit, over the bytes written through the argument: only
  the activations another thread enters after it judge it, never a live or ended one
  ({ref "limits-known-gaps-pinned-by-tests"}[Limits, "Known gaps pinned by tests"]);
- launched GPU threads, which step without the registry
  ({ref "threads-launched-gpu-threads-without-the-registry"}[Launched GPU threads without the
  registry]).

The guessing heap marks a frame a `tail` call hides only when the callee's frame is pushed, and a
declaration pushes none, so it would not judge another thread's access to that frame. Over it, a
`tail` call of a declaration from a frame that holds a block or a `byval` parameter is therefore
`unsupported` while another thread may run: on a thread other than the main one, on the main
thread once it has called `pthread_create`, even after every join, or when the declaration may
itself start a thread ({name LLVM2Lean.IR.Module.declMayStart}`Module.declMayStart`). Before the
first spawn, `main`'s `tail` calls of `malloc` or `pthread_mutex_init` run on. The whole memory
judges such an access itself
({ref "readings-loads-from-a-frame-a-tail-call-hides"}[Loads from a memory frame a tail call
hides]).

The safety claim judges a definition's parameter clauses across threads on the graph of the run,
not with the registry; the modules whose limits it cannot see there, and those whose runs reach an
environment step, have no claim ({ref "memory-model-safety-of-a-threaded-run"}[Safety of a threaded
run]).

# A program that never spawns
%%%
tag := "threads-a-program-that-never-spawns"
%%%

Every other chapter speaks of one thread, and that stays true of a program that never makes a
second: a pool of one thread has that thread's trace
({ref "pool-layer-a-pool-of-one-thread" (remote := "fvm")}[A pool of one thread]). A module that
does not declare `pthread_create` runs in the pool as its sequential loop, its other
thread-library calls, a mutex or a C++ guard, acting on the one thread
({name LLVM2Lean.IR.runThreads_seq}`runThreads_seq`). A module that declares no thread-library
function runs as the LLVM machine alone: the same trace, finite or infinite, the same result or
outcome, the same final state ({name LLVM2Lean.IR.runThreads_single}`runThreads_single`). Both
have twins over the registry, whose sequential run is over the registry's heap: that it equals the
run over the whole memory is not proved.

So the other chapters' statements about a run of `main` hold of such a module's run under
{name LLVM2Lean.IR.tprog}`tprog`; of the interpreter's run over the registry, of a module that
declares a thread-library function, they are not proved.

# GPU kernels in the front end
%%%
tag := "threads-gpu-kernels-in-the-front-end"
%%%

A CUDA kernel compiled for NVIDIA's GPUs is a module of the `nvptx64` target, which the front end
reads under its _GPU mode_ ({ref "intrinsics-gpu-intrinsics"}[GPU intrinsics]). CUDA's _block_ of
threads, PTX's _CTA_, is a _thread group_ here, FVM's word
({ref "gpu-kit" (remote := "fvm")}[GPU kernel launches]), "block" being the memory's word and
LLVM's. The GPU mode records what a launch needs:

- the kernels, definitions of the `ptx_kernel` calling convention that return `void`, each with
  its launch bounds: `nvvm.reqntid`, the exact extents of a thread group, and `nvvm.maxntid`, a
  bound on its number of threads;
- the GPU intrinsics ({name LLVM2Lean.IR.GpuIntrinsic}`GpuIntrinsic`): the special registers that
  give a thread its place, the thread group's barrier, and the tests of a pointer's address space;
- `convergent`, kept on definitions and on calls to definitions or to GPU intrinsics, and required
  on every call of the barrier;
- how each global that the module alone does not give is given: CUDA's built-in variables such as
  `threadIdx`, globals the host writes before the launch (`externally_initialized`), and a thread
  group's shared memory, static or dynamic.

The checker keeps every one of these to the `nvptx64` target
({name LLVM2Lean.IR.Module.gpuOk}`Module.gpuOk`), so a well-formed x86-64 module has none of them
and the GPU mode changes nothing for it. The fragment is kernels that synchronise by the barrier
and by atomics at the system scope, the scope of an atomic with no `syncscope`. A construct a
launch could not give a meaning, such as a warp collective, a PTX fence or an older name of the
barrier, is refused, and every GPU intrinsic is `unsupported` outside
a launch, rather than run wrong
({ref "front-end-what-the-front-end-refuses"}[What the front end refuses]).

## Convergence intrinsics
%%%
tag := "threads-convergence-intrinsics"
%%%

LangRef's convergence intrinsics, `llvm.experimental.convergence.*`, control which threads a
`convergent` operation communicates with ("Convergence Intrinsics"). The front end refuses them as
unknown intrinsics ({ref "intrinsics-how-an-intrinsic-is-recognised"}[How an intrinsic is
recognised]), and the `convergencectrl` operand bundle with them
({ref "attributes-operand-bundles"}[Operand bundles]). `convergent` itself is kept in the GPU mode,
refused on any other call and dropped on a definition outside it
({ref "attributes-attributes-without-effect-on-runs"}[Attributes without effect on runs]), and the
semantics does not read it. The one convergence rule a launch needs, PTX's `.aligned`, is the
barrier's arrival key ({ref "threads-barriers"}[Barriers]), which needs no model of convergence
tokens.

# A launch
%%%
tag := "threads-a-launch"
%%%

A kernel runs in a _launch_, a pool program, {name LLVM2Lean.IR.launchProg}`launchProg`, whose
first thread is the host. The host's steps are those of FVM's library of GPU kernel launches
({ref "gpu-kit-the-hosts-skeleton" (remote := "fvm")}[The host's skeleton]) on LLVM's machine:

1. read the configuration, {name LLVM2Lean.IR.LaunchCfg}`LaunchCfg`, CUDA's
   `<<<grid, block, shmem>>>`, from the environment, since the host program is not modelled;
2. check it against PTX's limits and the kernel's launch bounds;
3. set up the module's memory as a launch does: a global the host writes holds the environment's
   bytes, a built-in variable such as `threadIdx` is null, Clang reading a thread's place only
   through the special registers, and each thread group gets its own shared blocks;
4. if the module calls the barrier, create one barrier per thread group;
5. spawn the grid's threads, group after group, each calling the kernel, then join them.

A configuration outside the limits is a _launch failure_: the launch gives the host program its
failure status before any thread runs, an error that CUDA reports, not undefined behaviour.
Otherwise the launch's status is `0` once every thread has ended; the kernel itself returns
`void`.

A thread's place, its index in its group, the group's extents and index and the grid's extents,
is a read-only parameter of its steps: no step changes it, a sequential run has none, and every
special-register read lands in the `range` that LLVM gives the intrinsic.

The interpreter runs a launch under `--gpu --launch GX,…:BX,…[:DYN]`, with a fresh zero-filled
buffer for each pointer parameter, and answers `launch-failure` for a failed launch. It runs one
schedule under sequential consistency without the race rule, so its result is LangRef's only for a
race-free kernel ({ref "fidelity-verdicts-of-runners-and-facades"}[Verdicts of runners and
facades]); `--races` reports that run's races and `--race-rule` samples the rule
({ref "memory-model-sampling-runs-under-the-race-rule"}[Sampling runs under the race rule]).

A launch of one thread, in a module that calls no barrier and declares no thread-library
function, runs as the kernel's own loop of machine steps from the state where the thread runs: the
same result, error or divergence, in the same state
({name LLVM2Lean.IR.launch_one}`launch_one`).

## Launched GPU threads without the registry
%%%
tag := "threads-launched-gpu-threads-without-the-registry"
%%%

No registry runs for launched threads, so nothing would judge a launched thread's frees and
`noalias` accesses against the other launched threads'. A registry would need the barrier's edges in
its happens-before: without them, `noalias` would make a `__restrict__` buffer that threads share
across a barrier undefined. Instead, the launch's heap answers `unsupported` to what a registry
would judge, before its own checks of the request ({name LLVM2Lean.IR.launchGuard}`launchGuard`): a
launched thread's free, by `free`, `operator delete`, an exception's release or a `realloc` that
succeeds; its `pthread_exit` when its stack holds a block; and, in the default configuration
({ref "semantics-the-machine"}[The machine]), which checks `noalias`, a launched thread's activation
with a `noalias` parameter, at its entry. A `pthread_exit` first judges its stack's free against
the thread's own live activations, so that undefined behaviour comes before the guard's answer
({ref "threads-the-thread-library"}[The thread library]).

A kernel with a `__restrict__` parameter is thus `unsupported` by default; under the interpreter's
`--relaxed`, `noalias` is the caller's unchecked assumption and the kernel runs
({ref "attributes-noalias-as-a-caller-assumption"}[`noalias` as a caller assumption]). The host,
which frees before its spawns or after its joins, is not guarded, and a return's end of a stack
block is not a free, in a launch or outside one.

# The regions of a launch's memory
%%%
tag := "threads-the-regions-of-a-launchs-memory"
%%%

In a launch each block belongs to a _region_ ({name LLVM2Lean.IR.Region}`Region`): every thread;
the threads of one thread group, for the group's shared globals and dynamic shared memory; or one
thread, for its `alloca`s and `byval` copies. An access to a block whose region does not admit the
accessing thread is undefined behaviour, through any address space, the generic one included.
PTX's generic address of another group's shared variable, or of another thread's local one, names
a location in the accessing thread's own window of that space, so LLVM gives such an access no
meaning.

The rule runs on every content request
({ref "memory-model-the-heaps-the-semantics-runs-over"}[The heaps the semantics runs over]), the
requests through which a step reads or writes the bytes of memory: a load, a store, a
read-modify-write, a copy, a `memset`, a C string read, a `byval` copy's read
({name LLVM2Lean.IR.regionCheckReq}`regionCheckReq`). Only
the step knows which thread runs, and the address-space checks
({ref "modules-targets-and-address-spaces"}[Targets and address spaces]) see only loads and
stores, so the rule cannot live there.

A thread's `alloca`s are told by its memory frames, on the thread's stack. A dead `alloca` outside
the running thread's memory frames is either its own, popped, whose load reads poison, or another
thread's, whose access is undefined. The memory cannot tell which, so the request's own checks
decide first, and an access they let pass is `unsupported`.

The environment's steps, an external call or `printf`'s format, read memory outside the requests,
so in a launch they are `unsupported`, `printf` in a kernel included. Outside a launch every block
admits every thread, so nothing changes.

```lean -show
/-- A configuration of one thread group of `n` threads. -/
def oneGroup (n : Nat) : LaunchCfg :=
  { grid := { x := 1, y := 1, z := 1 }, block := { x := n, y := 1, z := 1 } }

/-- How a launch of `src`'s first kernel at configuration `c` ends, its pointer parameter given a
buffer of four zero bytes, under the schedule `sched`. -/
def launchEnds (src : String) (c : LaunchCfg) (sched : Nat → Nat := fun _ => 0) : String :=
  match parseModule src >>= elaborateWith { gpu := true } with
  | .error e => s!"refused: {e}"
  | .ok m =>
    match m.wf, m.kernels.head? with
    | .error e, _ => s!"refused: {e}"
    | .ok (), none => "no kernel"
    | .ok (), some kn =>
      let args : MG (Regioned Mem) (List Val) := do return [← launchBuffer [0, 0, 0, 0]]
      match FVM.Concurrency.run (launchProg (H := Mem) {} m kn.fn) (launchPOrc c [] sched)
          (launchInit args { mem := Mem.empty }) with
      | .div _ => "diverges"
      | .ret _ (.ok (), _) => "every thread ends"
      | .ret _ (.error (_, f), _) =>
        let kind := match f.kind MemInst.kind launchKinds with
          | .ub => "undefined behaviour"
          | .unsupported => "unsupported"
          | _ => "another end"
        match f with
        | .bar _ .diverge => s!"{kind}: arrivals with different keys"
        | .bar _ .exit => s!"{kind}: a thread ended while another waits"
        | _ => kind

/-- The launch's schedules: lowest thread first, round robin, and one more. -/
def gpuScheds : List (Nat → Nat) := [fun _ => 0, fun n => n, fun n => n % 3]
```

# Barriers
%%%
tag := "threads-barriers"
%%%

`llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)`, what Clang emits for `__syncthreads()`,
synchronises the threads of a thread group. A launch of a module that calls it gives each group
one barrier of FVM's pool, _strict_, which faults when its members disagree on the barrier's
instance, and keeping _exit order_, which faults when one leaves while others wait
({ref "pool-layer-barriers" (remote := "fvm")}[Barriers]). Each call is an arrival: the thread
waits until its whole group has arrived, and each arrival of a phase happens before each leave of
it, so a group's accesses on either side of a barrier are ordered.

PTX makes `.aligned` a requirement on the program: every thread of the group executes the same
barrier instruction, and in conditionally executed code the threads must "evaluate the condition
identically, otherwise behavior is undefined" (PTX ISA 9.5, §9.7.15.1). To judge it, each arrival
carries an _arrival key_ ({name LLVM2Lean.IR.barKey}`barKey`;
{ref "gpu-kit-the-arrival-key" (remote := "fvm")}[The arrival key]) that names the barrier's
dynamic instance: for the running frame and each suspended frame below it, its site and its
activation's iteration vector, the iteration count of each natural loop around the site
({ref "gpu-kit-counting-iterations" (remote := "fvm")}[Counting iterations]). Arrivals of one phase
with different keys are undefined behaviour: threads at two barrier calls, at one call through two
call sites, or in different iterations of a loop around it.

The iteration vector tells every visit of a site apart only in a reducible function, where each
cycle runs through a natural loop's header
({ref "frontend-kit-natural-loops-and-reducibility" (remote := "fvm")}[Natural loops and
reducibility]); a launch of a module with a barrier and an irreducible function is `unsupported`.
The other rules:

- a barrier id other than `0` is `unsupported`, and a poison one undefined behaviour;
- an arrival inside a live `nosync` activation is undefined behaviour, since a barrier
  synchronises;
- a pool stuck with a thread waiting at the barrier, and none waiting on a condition, is undefined
  behaviour.

The key misses threads that disagree on a condition around a barrier and all skip it, since none
arrives: it reads PTX's clause as about the barrier's executions.

Uniform arrivals are proved too: a launch reaches no divergence fault when each launched thread
keeps, step by step, an invariant that ties the number of its arrivals to the key of each
({name LLVM2Lean.IR.launch_no_diverge_frame}`launch_no_diverge_frame`;
{ref "pool-layer-uniform-arrivals" (remote := "fvm")}[Uniform arrivals]); an instance for whole
stacks carries it below direct calls, recursion included.

*Example.* In the kernel `@split`, thread `0` of its group waits at one barrier call and the
other threads at another:

```lean
def splitSrc : String := "
target datalayout = \"e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64\"
target triple = \"nvptx64-nvidia-cuda\"
define ptx_kernel void @split(ptr %out) {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %z = icmp eq i32 %t, 0
  br i1 %z, label %a, label %b
a:
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  br label %done
b:
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  br label %done
done:
  ret void
}
declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()
attributes #0 = { convergent nocallback nounwind }
"
```

Launched as one thread group of two threads, it is undefined behaviour under each of the three
schedules the check samples, lowest thread first, round robin and one more, though both calls name
the group's one barrier:

```lean
#guard gpuScheds.all fun s =>
  launchEnds splitSrc (oneGroup 2) s == "undefined behaviour: arrivals with different keys"
```

## Barrier exit-order breaches
%%%
tag := "threads-barrier-exit-order-breaches"
%%%

When a launched thread's kernel returns, the thread leaves its group's barrier (FVM's slot), and
counts as arrived in this phase and every later one. The leave orders nothing, as in PTX, where a
barrier waiting only on exited threads is released to guarantee progress (PTX ISA 9.5, §9.7.14.7)
({ref "from-fvm-barriers-and-a-threads-exit"}[Barriers and a thread's exit]).

A launch's barrier keeps exit order, though: a leave while another member has arrived in the
phase is a fault, and so is any later arrival once a member has gone, so after a leave the others
may only leave too. The launch classifies every barrier fault as
undefined behaviour ({name LLVM2Lean.IR.launchKinds}`launchKinds`); FVM's default makes this one
`unsupported`, since a language may leave unclear what a member's end does to the others
({ref "pool-layer-errors-and-their-kinds" (remote := "fvm")}[Errors and their kinds]). That is a
reading: PTX's barrier waits "for all non-exited threads", but `.aligned` restricts the program,
and a thread that returns early never executes the barrier the others do.

In the kernel `@early`, thread `0` returns at once and the others wait at the barrier:

```lean
def earlySrc : String := "
target datalayout = \"e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64\"
target triple = \"nvptx64-nvidia-cuda\"
define ptx_kernel void @early(ptr %out) {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %z = icmp eq i32 %t, 0
  br i1 %z, label %done, label %wait
wait:
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  br label %done
done:
  ret void
}
declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()
attributes #0 = { convergent nocallback nounwind }
"
```

With two threads in the group it is undefined behaviour, whichever comes first; with one, the
thread is the whole group, and the launch ends normally:

```lean
#guard gpuScheds.all fun s =>
  launchEnds earlySrc (oneGroup 2) s ==
    "undefined behaviour: a thread ended while another waits"
#guard launchEnds earlySrc (oneGroup 1) == "every thread ends"
```

# Coverage and readings
%%%
tag := "threads-coverage-and-readings"
%%%

The chapter's rows sit in two sub-tables of the generated table: the thread library among
{ref "coverage-c-library-functions"}[C library functions], and the convergence intrinsics and
NVPTX's kernels among {ref "coverage-intrinsic-functions"}[Intrinsic functions]. The status words
are those of {ref "semantics-runs-and-outcomes"}[Runs and outcomes]. The exceptions:

:::table +header
*
  * construct
  * status
*
  * `pthread_create`, `pthread_join`, `pthread_exit`, `pthread_self`
  * modelled, at glibc's x86-64 prototypes
*
  * `pthread_mutex_init`, `_destroy`, `_lock`, `_trylock`, `_unlock`; `pthread_cond_init`,
    `_destroy`, `_wait`, `_signal`, `_broadcast`; `__cxa_guard_acquire`, `_release`, `_abort`
  * modelled; an attribute object, an initialisation over a nonzero kind word, a use of a mutex
    whose kind word is not `0`, `2` or `3`, an unlock or a condition wait of an adaptive mutex
    (`3`) by a thread that does not hold it, and, under `nosync` in a module that may run another
    thread, every call but an initialisation or a destruction, `unsupported`
*
  * `pthread_exit` in `main`, freeing a block older than a live `nofree` call, under `nosync`, or
    with a frame suspended in an `invoke`; `exit` or `atexit` in a thread other than `main`
  * `unsupported`
*
  * over the guessing heap, a `tail` call of a declaration from a frame that holds a block or a
    `byval` parameter while another thread may run
  * `unsupported` ({ref "threads-what-cross-thread-checks-miss"}[What cross-thread checks miss])
*
  * a read of a global's byte that the reader's live activation of a function wrote first, last
    written by another thread inside an activation of the same function, the globals GlobalOpt
    leaves alone aside; a launch of a module with a writable global of address space 0, `llvm.`
    ones aside
  * `unsupported` ({ref "threads-a-global-read-across-overlapping-activations"}[A global read
    across overlapping activations])
*
  * every other `pthread_*` function, `pthread_cond_timedwait` included; `thrd_create`, `clone`,
    the runtime of `std::thread`, the OpenMP runtimes
  * `unsupported` when called
*
  * a volatile access in a module that targets `nvptx64`; `thread-model` `single` in a module that
    declares `pthread_create` or targets `nvptx64`
  * refused ({ref "memory-volatile-accesses"}[Volatile accesses],
    {ref "metadata-module-flags"}[Module flags])
*
  * kernels, special registers, the barrier with id `0`, the address-space tests
  * modelled in a launch, `unsupported` outside one
*
  * a barrier id other than `0`; a barrier with irreducible control flow; a launched thread's free,
    its stack's at `pthread_exit` included; a launched thread's `noalias` parameter in the default
    configuration
  * `unsupported`
*
  * target synchronisation scopes (`block`, `cluster`, `device`)
  * refused on every target, GPU mode included
    ({ref "memory-model-synchronisation-scopes-and-unordered"}[Synchronisation scopes and
    `unordered`])
*
  * warp collectives, PTX fences, the barrier's other forms and older names, other NVPTX
    intrinsics
  * refused ({ref "intrinsics-gpu-intrinsics"}[GPU intrinsics])
*
  * alias metadata to judge, in a module that declares a thread-library function or a launch
  * `unsupported` ({ref "metadata-the-alias-judgement"}[The alias judgement])
*
  * LangRef's "Convergence Intrinsics", `convergencectrl` bundles
  * refused ({ref "threads-convergence-intrinsics"}[Convergence intrinsics])
:::

The readings of this chapter, each explained in its section:

- mutex kind words
  ({ref "threads-mutexes-condition-variables-and-one-time-initialisation"}[Mutexes, condition
  variables and one-time initialisation]);
- another thread's `alloca`, not a call's own
  ({ref "threads-a-calls-own-allocas-across-threads"}[A call's own allocas across threads]);
- two activations of one function at once on two threads: defined, as LangRef reads `norecurse`,
  and `unsupported` where GlobalOpt's local might answer a read differently
  ({ref "threads-a-global-read-across-overlapping-activations"}[A global read across overlapping
  activations]);
- a free only a function's `nofree` forbids: undefined behaviour on the call's own thread where the
  heap places the block, `unsupported` otherwise
  ({ref "threads-nofree-when-a-blocks-age-is-undecided"}[`nofree` when a block's age is
  undecided]);
- the arrival key's reading of `.aligned` ({ref "threads-barriers"}[Barriers]);
- exit-order breaches at a barrier, undefined behaviour
  ({ref "threads-barrier-exit-order-breaches"}[Barrier exit-order breaches]).

Two named assumptions belong to this chapter: `external-threads`
({ref "threads-threads-started-outside-the-module"}[Threads started outside the module]) and
`sync-zero-initialiser`
({ref "threads-mutexes-condition-variables-and-one-time-initialisation"}[Mutexes, condition
variables and one-time initialisation]);
{ref "limits-assumptions-about-the-environment"}[Assumptions about the environment] gathers them
with the others.

```lean -show
end LLVM2LeanManual.ThreadsChapter
```
