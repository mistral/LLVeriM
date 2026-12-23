import VersoManual
import FVM.Core
import FVM.Libraries.OS
import FVMManual.Libraries.OS.Table
import FVMManual.Libraries.OS.KernelReadings

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Operating system" =>
%%%
tag := "os"
%%%

A program that runs as a process makes system calls, and the operating system's kernel answers them
from its state of the process: the descriptors and the open files behind them, the pipes, the
working directory, the signals, the futex queues. This library gives every language whose programs
run as processes that state, the answers of the outside world that the state cannot give, and
thirteen of x86-64 Linux's system calls, each specified as one or more _kernel critical sections_: steps of
the calling thread that touch the kernel's locations as Linux's code does, so that the calls of two
threads are ordered where the kernel orders them. It also makes the state a memory model, so that a
program logic owns the kernel's objects as it owns a program's memory. Without it, each language
would model the kernel again, and choose again where calls synchronise. The kernel in this chapter
is Linux's, not Lean's proof checker. The library builds on the core's
{ref "effects-layer"}[effects layer] and {ref "memory-layer"}[memory layer], for the semantic monad,
the lens and the memory model; on the {ref "pool-layer"}[pool], for thread ids; on
{ref "graph-models"}[Weak memory models], for C11's orderings; and on
{ref "sync-objects"}[Synchronisation objects], for the wait queue's state. None of them imports it.
The library is _provisional_: it may change in any release of FVM, without a deprecated alias.

:::table +header
*
  * part
  * what it gives
*
  * What a language supplies
  * an instance that runs sections, the OS state's extension, and the steps around a call
*
  * What it offers
  * the kernel's table and its lookup, the runner, the section's specification, and the OS state
    as a memory model
*
  * A write on a toy instance
  * one call of the table run section by section, with its touches, questions and events checked
*
  * What it guarantees
  * touches that fit their words, versions, fresh ids, the model's laws and the table's laws,
    proved; the runner's order, whole calls and the kernel readings, tested
*
  * Limits
  * provisional; the tier-1 calls only, what their rows do not model, what the instance must keep,
    and no row yet a request of the model
*
  * Known wrong answers of this release
  * the cases in which the library answers otherwise than Linux does
*
  * How it works
  * the kernel locations, the state, the answers, the sections, the runner, the state as a memory,
    the kernel's table and the kernel readings
:::

# What a language supplies
%%%
tag := "os-what-a-language-supplies"
%%%

A language whose programs make system calls supplies:

- *an instance* ({name}`FVM.OS.OSOps`) in FVM's semantic monad ({name}`FVM.SemM`) over its errors
  `ε`, state `σ` and events `E`, with shared memory `μ`, pointers `P` and the OS state's extension
  `X`. It says where the OS state lives, read and replaced without an access, and how to read it off
  a shared memory for the conditions on which blocked calls wait. It copies the caller's bytes in
  and out plainly, under the language's own access check; it draws the environment's answers from
  its oracle, only those that fit the question; and it emits the events for the outside world. An
  instance that keeps the OS state in its language state builds this from a lens
  ({name}`FVM.OS.OSOps.ofLens`);
- *how it touches kernel locations*: the defaults are those of an instance whose calls run on one
  thread, and one whose threads share the OS state logs each touch as an access at a location of
  its own, outside what a program reaches ({ref "os-running-a-section"}[Running a section]);
- *the extension `X`*: what the instance keeps in the OS state beside the kernel's objects. The
  memory model asks it to be inhabited, and starts from the state over its default;
- *a thread's own signal state* ({name}`FVM.OS.ThreadSignals`), kept in the thread's own state
  rather than in the OS state ({ref "os-the-os-state"}[The OS state]);
- *a function that turns an argument word into a pointer*, for the table's rows;
- *the steps around a call*. The language runs the start ({name}`FVM.OS.Linux.Process.start`)
  before the first call that needs the OS state, and a new thread's share of the descriptor table
  ({name}`FVM.OS.Linux.Exit.spawn`) when it starts a thread. It runs each section of a call in a
  step of the calling thread, which waits while the runner says that the section cannot run yet.
  And it acts on what a call does next ({name}`FVM.OS.Linux.Next`): return a result, end the thread
  or the process, or reach a case the library does not model, which the language answers as it
  answers what it does not model.

# What it offers
%%%
tag := "os-what-it-offers"
%%%

:::table +header
*
  * name
  * takes
  * gives
*
  * {name}`FVM.OS.Linux.Table.call`
  * a function from words to pointers, a system-call number and its argument words
  * the call's first phase ({name}`FVM.OS.Linux.Call`), or `none` for a number or a form of a call
    outside the table
*
  * {name}`FVM.OS.Linux.Table.spec`
  * a phase of a call
  * its section, whose result says what the call does next: return, go on with another phase, end
    its thread or its process, or reach a case the library does not model
*
  * {name}`FVM.OS.OSOps.run`
  * an instance, a section and its argument
  * `none` when the section cannot run yet; otherwise its result, after its touches, its copies,
    its question and its events, the OS state replaced
*
  * {name}`FVM.OS.Linux.Process.start`, {name}`FVM.OS.Linux.Exit.spawn`
  * the starting or the new thread
  * the start drawn from the environment and installed once; the new thread's share of the table
*
  * {name}`FVM.OS.Spec`
  * the locks, lock-free reads, copies, update, question and transition of a section
  * a section of the language's own, which the runner runs as it runs the table's
*
  * {name}`FVM.OS.Answer.fits`
  * a question and an answer
  * whether the instance may draw that answer
*
  * {name}`FVM.OS.Model.inst`
  * the OS state over an inhabited extension
  * a memory model whose blocks are the kernel's objects, with the requests
    {name}`FVM.OS.Request.read`, {name}`FVM.OS.Request.global` and {name}`FVM.OS.Request.fresh`
:::

{ref "os-the-kernels-table"}[The kernel's table] lists the calls and what each asks, and the
{ref "os-reference"}[reference] gives the signatures.

# A write on a toy instance
%%%
tag := "os-a-write-on-a-toy-instance"
%%%

*The example.* The tests run the table's calls on a toy instance (`FVM.Tests.OS.Linux.Toy`), the
smallest language that makes system calls. Its language state is the OS state itself, reached by
the identity lens. Its extension holds the caller's memory, 64 bytes addressed by number; an oracle
that answers from a list; and a log of every touch, question and event. Its touches keep the
defaults' values and log themselves. Its start installs descriptors `0`, `1` and `2` on outside
streams `0`, `1` and `2`, the first open for reading and the others for writing, as process `42`.
{ref "os-what-it-guarantees"}[What it guarantees] lists what the tests check, and
{ref "os-descriptors"}[Descriptors] explains the sections of a call on a descriptor that the
example names: the lookup, the operation and the put.

*A write from a thread alone.* The call `write(1, 0, 3)` is number `1` with three argument words.
Its row reads the descriptor from the first word's low half and turns the second into the address
`0`, and its first phase is the lookup of descriptor `1`. The table is not shared, so the lookup
lends the description without taking a reference. The next section is the write itself: it copies
the caller's three bytes in, asks the environment how many of them outside stream `1` takes, and the
oracle answers `3`. The call returns `3`; its one event is the three bytes written to stream `1`,
and that was its one question.

*A write on a shared table.* When two threads share the table, `write(2, 0, 1)` looks up
descriptor `2` by taking a reference, a fully ordered increment of the description's reference
count, and the put after the write drops it: the log holds two updates, and the count is back to
one.

*A write after a close.* After `close(1)`, which returns `0`, frees the slot and forgets the
description, the same `write(1, 0, 3)` fails with `EBADF`, and the stream is never asked.
{ref "os-kernel-critical-sections"}[Kernel critical sections] writes a section of the same shape by
hand, to show how a section is specified.

# What it guarantees
%%%
tag := "os-what-it-guarantees"
%%%

Proved, for every instance and every section:

- *distinct words have distinct numbers*: a word's number decodes back to the word
  ({name}`FVM.OS.Word.ofIndex_index`), so distinct words have distinct numbers
  ({name}`FVM.OS.Word.index_inj`), and an instance that places words by their numbers gets
  locations that never meet;
- *a section's touches fit their words*: every touch of a run of a section whose locks, update and
  stores fit their words' classes fits its word ({name}`FVM.OS.Spec.trace_fits`), with one update at
  most ({name}`FVM.OS.Spec.trace_update_le_one`); the runner's count of a run's writes grows each
  written word's version by its number of writes and changes nothing else
  ({name}`FVM.OS.State.version_bumpAll`, {name}`FVM.OS.State.bumpAll_eq`);
- *the OS state is a memory model with the memory layer's three laws*: the frame laws, read
  determinism and coherence ({name}`FVM.OS.Model.lawful`, {name}`FVM.OS.Model.readDet`,
  {name}`FVM.OS.Model.coherent`), for every request, from its confinement alone;
- *the table's laws* ({ref "os-laws-of-the-table"}[Laws of the table]).

Tested, not proved: that the runner issues the touches of a section in the order of
{name}`FVM.OS.Spec.trace`; that the table's calls give the results, copies, events and touches that
their rows describe; and that the rows follow the kernel readings, on chosen cases run on the toy
instance. The readings themselves are checked, case by case, against one recorded run of Linux
6.18.63 ({ref "os-kernel-readings"}[Kernel readings]); no test runs a row on those cases. The rows
do not answer as Linux does everywhere:
{ref "os-known-wrong-answers"}[Known wrong answers of this release] lists where they differ.

The tests are the module `FVM.Tests.OS.Core`, in the namespace `FVM.Tests.OS`, checked when the
tests build: the words' numbers, classes and fitting touches; the state after a start, its values,
versions and counters; the futex queues' finite form; which answers fit; and a toy section run by
{name}`FVM.OS.OSOps.run` over an instance that logs every touch, which issues the touches of
{name}`FVM.OS.Spec.trace` in order, on a write, on an empty slot and on a section that cannot run.
The toy section's touches fit their words ({name}`FVM.OS.Spec.trace_fits`). The module
`FVM.Tests.OS.Linux.X86_64` checks the tables and layouts of `FVM.Libraries.OS.Linux.X86_64`, and
the validation `FVM.Validations.OS` checks the native probe's recorded output
({ref "os-kernel-readings"}[Kernel readings]). The modules `FVM.Tests.OS.Linux.Calls.*`, one per
family, and `FVM.Tests.OS.Linux.Table` run whole calls on the toy instance of
`FVM.Tests.OS.Linux.Toy`, section by section: their results, the caller's memory, the events, the
questions asked, the state after and the touches issued, on a table of one thread and on a shared
one, and a lookup between a last put and its release. The module `FVM.Tests.OS.Model` checks the
OS state as a memory: the cells and lives of the state before the start, a fresh id taken, after
which the description and the pipe that the id would have named are closed, a request
built outside the library that records a clock's reading and creates its cell, and the model beside
the core's toy memory ({ref "memory-products"}[Memory products]).

## Laws of the table
%%%
tag := "os-laws-of-the-table"
%%%

*Each touch fits its word's class* ({name}`FVM.OS.Linux.Table.touchesOk`): every section of every
call locks and stores keyed words only and updates drawn words only, so every run of a section
touches its words as their classes ask ({name}`FVM.OS.Linux.Table.trace_fits`). The proof is the
families' own lemmas, joined by {name}`FVM.OS.Spec.TouchesOk.select`.

*The transitions keep the versions, the ids and the extension*
({name}`FVM.OS.Linux.Table.step_versions`, {name}`FVM.OS.Linux.Table.step_next`,
{name}`FVM.OS.Linux.Table.step_descriptions`, {name}`FVM.OS.Linux.Table.step_extension`). A run's
versions then grow by the runner's count of its writes alone, and no tier-1 call takes an id or
brings a description back: each kernel location belongs to one object's lifetime.

*The rows are the modelled numbers* ({name}`FVM.OS.Linux.Table.numbers_rows`), those of
{name}`FVM.OS.Linux.X86_64.SystemCall.all`, in order. The answers that Linux can give to
`getrandom` fit its question ({name}`FVM.OS.Linux.Random.fits_of_admits`).

# Limits
%%%
tag := "os-limits"
%%%

- *Provisional.* The whole library is provisional: a release may change any of its declarations
  without a deprecated alias.
- *The tier-1 calls only.* The table has the thirteen calls of
  {ref "os-the-kernels-table"}[The kernel's table]. Any other number, and `newfstatat` with flags
  other than `AT_EMPTY_PATH` alone or a negative descriptor, gives `none`, which the language
  answers as it answers what it does not model. The state already holds the pipes, the futex
  queues and the signal state, but no call of the table makes a pipe, waits on a futex or delivers
  a signal yet.
- *The main thread's calls.* A section does not take the calling thread, so `gettid` answers the
  main thread's id, the process id: a language that runs a call of the table from another thread
  gets a wrong id from it.
- *What the rows do not model* ends the call as a case the library does not model: `read` and
  `write` on a pipe, `write` on a regular file opened to append, `SEEK_DATA` and `SEEK_HOLE` on a
  description that can seek, `newfstatat` with `AT_EMPTY_PATH` on a path that is not empty, and the
  clock ids whose answer depends on the configuration beyond the POSIX timers that the rows assume.
  Regular files and directories have no object of their own yet
  ({name FVM.OS.Key.inode}`inode` is reserved for a file-system layer): their bytes and metadata
  are the environment's answers. An `exit` that drops the table's last share ends the thread, and
  the process with it, without the closes of every descriptor that Linux makes then.
- *What the instance must keep.* The runner does not check that an answer fits its question, and
  the library does not place the words' locations: the instance draws only answers that fit, and
  logs distinct words at distinct locations outside what a program reaches, from their numbers. A
  fault in the caller's buffer is the language's to rule on, under its own access check, before the
  kernel would see it.
- *No row is a request yet.* The model's requests are the library's three and those a language
  builds; a section of the table becomes a request once its change is shown confined to its
  objects, and none is shown so. So a program logic over the model does not reason about a system
  call of the table.
- *One kernel, one architecture.* The rows and constants are x86-64 Linux v6.18.66's; the native
  probe ran on Linux 6.18.63 ({ref "os-kernel-readings"}[Kernel readings]).
- *The kernel's order is read, not observed.* Which of the kernel's locations each critical
  section touches, and so where the calls of two threads are ordered, follows readings of Linux's
  source; the native probe runs one thread and observes none of it.

# Known wrong answers of this release
%%%
tag := "os-known-wrong-answers"
%%%

In these cases the library of FVM 0.6.0 answers otherwise than Linux does. Some add runs that Linux
does not have: a report that a run reaches an outcome, such as undefined behaviour, may then be
false on Linux. Others lack runs that Linux has: a proof that no run reaches an outcome may then be
false on Linux. Each bullet says which way it goes.

- *A failing call may report an error number that Linux never returns there.*
  {name}`FVM.OS.Answer.fits` admits a failure with any error number wherever the environment may
  fail the call, and the rows pass the number on. So a failing call may report `0`, a number above
  {name}`FVM.OS.Linux.X86_64.ErrorNumber.MAX_ERRNO`, or a number that Linux never returns for that
  call. Among them, a failing `close` may report one of the restart numbers 512, 513, 514 or 516,
  which Linux's `close` turns into `EINTR` (kernel reading K01,
  {ref "os-kernel-readings"}[Kernel readings]), and a failing `getrandom` one of the kernel's
  internal numbers 512 to 531, where Linux's generator gives only `EAGAIN` and `EINTR` (kernel
  reading K10, {ref "os-kernel-readings"}[Kernel readings]). These add runs.
- *A `getrandom` may return fewer bytes than Linux does.* `fits` admits any number of bytes up to
  the count asked, none included. Linux fills a request of up to 4096 bytes whole, and returns less
  for a longer one only at a multiple of 4096 bytes (kernel reading K10). These add runs. An
  instance can draw `getrandom`'s answers from {name}`FVM.OS.Linux.Random.admits`, which holds the
  answers Linux gives; nothing makes it.
- *The processor-time clocks are drawn apart.* The calling thread's clock,
  `CLOCK_THREAD_CPUTIME_ID`, answers any reading, and the process's, `CLOCK_PROCESS_CPUTIME_ID`,
  answers no earlier than its own last reading
  ({name}`FVM.OS.Linux.Time.monotone`). So a thread's clock may read lower than its previous
  reading, and the process's lower than a thread's read before it, which Linux never shows: these
  runs only add outcomes. And the process's clock never goes back here, though Linux's may while a
  processor-time timer of the process runs: a proof that no run goes wrong may then be false on
  Linux, for a program with one thread too.
- *File positions.* A call that moves the offset of a description without a position lock
  ({name}`FVM.OS.Linux.Descriptor.atomicPosition`) reads and stores the offset in one step here.
  Linux reads the offset and stores it back apart when no position lock covers the description, so
  two such calls on different threads may lose one move. And `lseek` fails with `EINVAL` here only
  past the largest signed offset, while Linux fails it past the file system's largest file size,
  which is smaller on some file systems, such as ext4. Both lack runs that Linux has, the second
  with one thread too.
- *The release of a description does not acquire.* The compare-and-exchange that marks a
  description's reference count dead releases but does not acquire, while Linux's acquires once it
  succeeds. So the thread that ends a description is not ordered after another thread's last use of
  it, and a race may be reported between accesses that Linux orders through the two closes. These
  add runs.
- *A description that a release forgot.* Judged as a whole run, a call of another thread that still
  holds a reference may come after the release in the pool's order of steps, find no description and
  fail with `EBADF`. These add runs.
- *No path-only descriptions.* A start may give a description the flag `O_PATH`, which the state
  keeps as given and no row tests. So `read`, `write` and `lseek` run on it where Linux fails them
  with `EBADF`, and `close` asks the stream's flush, which Linux does not run. This both adds and
  lacks runs, with one thread too.
- *Calls from several threads.* A monotone clock's last reading and a description's file position
  are read at their latest value in the pool's order of steps. When a run is judged in order, that
  order contains happens-before; judged as a whole run, it need not. So a monotone clock may then
  answer below a reading that happens before it, and a position read without its lock may miss a
  move that happens before it. These add runs.

# How it works
%%%
tag := "os-how-it-works"
%%%

A semantics of a program that makes system calls needs the kernel's state, the answers of the
outside world that the state cannot give, and the order that the kernel puts between the calls of
two threads. Under a weak memory model that order is not an interleaving of whole calls: Linux's
code orders two calls only where it synchronises, at a lock, a reference count or a slot of the
descriptor table, and each of those accesses has an ordering of its own. So the library names each
_kernel location_, a location at which the kernel's code orders system calls, and how a call
touches it; it holds the kernel's state of one process; and it specifies a system call as one or
more kernel critical sections, each a step of the calling thread whose touches follow the kernel's
code.

:::table +header
*
  * part
  * what it gives
*
  * {ref "os-objects-and-kernel-locations"}[Objects and kernel locations]
  * one word per kernel location, keyed or drawn, its number, and the four ways to touch it
*
  * {ref "os-the-os-state"}[The OS state]
  * the kernel's state of one process, finite; a thread's own signal state, kept outside it
*
  * {ref "os-the-environments-answers"}[The environment's answers]
  * the questions a section asks the environment, the answers that fit them, and the start
*
  * {ref "os-kernel-critical-sections"}[Kernel critical sections]
  * a section's specification, its touches in five groups, and the theorems on their order
*
  * {ref "os-running-a-section"}[Running a section]
  * what an instance supplies, the exact instance that its defaults make, and the runner
*
  * {ref "os-the-os-state-as-a-memory"}[The OS state as a memory]
  * the state as a memory model with the memory layer's laws, so that a program logic owns the
    kernel's objects
*
  * {ref "os-the-kernels-table"}[The kernel's table]
  * x86-64 Linux's tier-1 calls as sections, from a number and its argument words to the result
*
  * {ref "os-kernel-readings"}[Kernel readings]
  * what Linux answers where its manual pages leave a choice, and how the readings are checked
:::

The first six parts hold no system call itself: each call's sections, the rows of the kernel's
table, are values of the specification type that they define, given in the seventh.

```lean -show
namespace OSChapter

open FVM.OS
```

## Objects and kernel locations
%%%
tag := "os-objects-and-kernel-locations"
%%%

The OS state holds one record per object ({name}`FVM.OS.Key`): the descriptor table, each open file
description, each pipe, the file-system context, the process's signal state, the futex queue of each
address, each waiting thread's queue entry, each clock's last reading, and the instance's extension.
A regular file or a directory, {name FVM.OS.Key.inode}`inode`, is reserved for a file-system layer.

Calls of two threads are ordered only where the kernel's code orders them. Each kernel location is
one word ({name}`FVM.OS.Word`), which belongs to one object ({name}`FVM.OS.Word.key`):

- the descriptor table: its lock {name FVM.OS.Word.tableLock}`tableLock`; each slot `slot k`, whose
  value is one plus the id of the description it holds, `0` when empty; and
  {name FVM.OS.Word.tableSharers}`tableSharers`, the number of threads that share the table;
- open file description `d`: its reference count `referenceCount d`, the lock of its offset
  `offsetLock d` and the lock of its status flags `flagsLock d`;
- pipe `p`: its lock `pipe p`;
- the file-system context: its lock {name FVM.OS.Word.fileSystemLock}`fileSystemLock`, the working
  directory {name FVM.OS.Word.workingDirectory}`workingDirectory`, whose value is the directory's
  id, and the file-mode creation mask {name FVM.OS.Word.umask}`umask`;
- the signal state: its lock {name FVM.OS.Word.signalLock}`signalLock`;
- the futex queue at address `a`: its lock `futexLock a` and its number of waiters `futexWaiters a`;
- waiting thread `t`: `futexQueued t`, whose value is `1` while `t` is queued on a futex, `0`
  otherwise.

A word with a value holds what lock-free readers read ({name}`FVM.OS.State.wordValue`); a lock word
holds none. The clocks, the files and the extension have no word.

*Why one word per kernel location.* A word touched by every call would order every pair of calls
through fences, which Linux's code does not. A word per object would miss that two calls on one open
file description synchronise through its reference count. One word per location, touched as the
kernel's code touches it, is meant to give happens-before the edges that Linux's code gives at
those locations, and no others: the design's argument, from a reading of the code, not a theorem.
The clocks and the files have no word, and their values are read across threads as the pool's order
of steps leaves them ({ref "os-known-wrong-answers"}[Known wrong answers of this release]).

*Keyed and drawn words.* A word that some access reads relaxed as part of an update is _drawn_
({name}`FVM.OS.Word.drawn`): the reference counts `referenceCount d`, the table's sharers' count
{name FVM.OS.Word.tableSharers}`tableSharers`, the futex queues' waiters' counts `futexWaiters a`,
and the file-mode creation mask {name FVM.OS.Word.umask}`umask`, which a call exchanges. Every
access of a drawn word draws its source and its value, as a program's update does, and the word's
value lives in the state's counters
({name FVM.OS.State.counters}`counters`). Every other word is _keyed_: a lock, or a word that a call
stores to under a lock. A keyed word's stores follow its version
({name FVM.OS.State.versions}`versions`), the number of writes to it so far, and its lock-free reads
are drawn.

*Why drawn.* An access fixed by a version reads the write before it in the order of the run's
steps, so its reads-from edges go forward in the run. A relaxed read inside an update orders
nothing, and a model that admits load buffering, such as coherence-only
({ref "graph-models-rc11-and-coherence-only"}[RC11 and coherence-only]), accepts executions whose
program order and reads-from form a cycle through such reads: two relaxed updates of different
words, each reading a write that the other's thread makes after its own update. No order of steps
gives them. Updates fixed by versions would lose those executions of the kernel's code; drawing
every access of such a word keeps them, so that the executions that the kernel's code allows at
its words stay ones that the model generates, by the design's argument.

*How a call touches a word* ({name}`FVM.OS.Touch`). The orderings are C11's
({name}`FVM.Memory.WeakModels.C11Ord`), and the kernel's classes of accesses map onto them:

:::table +header
*
  * touch
  * the kernel's code
  * at
*
  * {name FVM.OS.Touch.lock}`lock`
  * a spinlock or a mutex: an acquire read of the word first in the section, a release write last
  * a keyed word
*
  * {name FVM.OS.Touch.peek}`peek o`
  * a lock-free read, its value drawn: `READ_ONCE` relaxed, `smp_load_acquire` acquire
  * any word
*
  * {name FVM.OS.Touch.put}`put o`
  * a lock-free store: `WRITE_ONCE` relaxed, `smp_store_release` and `rcu_assign_pointer` release
  * a keyed word, at its next version
*
  * {name FVM.OS.Touch.update}`update o fenced`
  * a read-modify-write; a value-returning atomic is a relaxed update between two sequentially
    consistent fences, with `fenced` set
  * a drawn word
:::

A touch fits its word when the last column holds ({name}`FVM.OS.Touch.fits`).

*The word's number* ({name}`FVM.OS.Word.index`) is its constructor's tag, below `16`, plus sixteen
times its argument, a thread's through its encoding. An instance places each word at a location of
its own, computed from the number, outside what a program reaches. The map is injective
({name}`FVM.OS.Word.ofIndex_index`, {name}`FVM.OS.Word.index_inj`), so that the locations of two
words never meet, and a touch of one word never reads or overwrites another's.

```lean
example : (Word.referenceCount 2).index = 35 := rfl

example :
    Touch.fits (.update .relaxed true) (.referenceCount 2) &&
      !Touch.fits .lock (.referenceCount 2) := rfl
```

## The OS state
%%%
tag := "os-the-os-state"
%%%

The OS state ({name}`FVM.OS.State`) is the kernel's state of one process, over an instance's
extension `X`:

- the descriptor table, {name FVM.OS.State.slots}`slots`, slot `k` at index `k`: a slot
  ({name}`FVM.OS.Slot`) is free, reserved by a call that has not installed its description yet, or a
  _descriptor_, closed at an `exec` when marked so;
- the open file descriptions by id, {name FVM.OS.State.descriptions}`descriptions`: an _open file
  description_ ({name}`FVM.OS.Description`) is what one or more descriptors refer to, with a target,
  an access mode, status flags and an offset, shared by the descriptors that a duplication makes and
  by the threads;
- the pipes ({name}`FVM.OS.Pipe`), the file-system context, the signal state
  ({name}`FVM.OS.ProcessSignals`), the futex queues ({name}`FVM.OS.FutexQueues`), each thread's
  credentials and kernel id, each clock's last reading;
- the keyed words' versions, the drawn words' values, the next fresh id, the process's ids, whether
  the start is installed, and the extension.

*Finite maps.* Every map is a list of pairs, so that the state has decidable equality when its
extension has, as an instance whose configurations hold it needs. An entry is set in place
({name}`FVM.OS.setEntry`), so that two equal maps built by the same updates are equal lists. The
wait queue's state ({name}`FVM.SyncObjects.QueueState`) maps every address to its waiters, a
function; the futex queues list only the addresses that have waiters, and convert to and from that
state ({name}`FVM.OS.FutexQueues.state`, {name}`FVM.OS.FutexQueues.ofState`).

*Every field, used or not.* Every field but the extension has a default that says the feature is
absent, and {name}`FVM.OS.State.init` is the state before the start. Signals, the futex queues and
the per-thread records are fields already, empty until a call uses them, so that a new call adds
declarations, not fields.

*Versions, counters and fresh ids.* A keyed word's version ({name}`FVM.OS.State.version`) counts the
writes to it; a drawn word's value is its counter ({name}`FVM.OS.State.counterAt`). A description or
a pipe takes an id never used before ({name}`FVM.OS.State.fresh`), so that each kernel location
belongs to one object's lifetime: a closed description's `referenceCount d` is never the reference
count of another.

*What a thread alone writes* stays out of the state. A step of the pool writes only its own thread's
state and the shared memory ({ref "pool-layer-programs-and-pool-configurations"}[Programs and pool
configurations]). So a record that only the thread's own calls change, its signal mask, its
handlers' contexts, a forced delivery, a saved mask and its alternate stack, forms
{name}`FVM.OS.ThreadSignals`, which an instance keeps in the thread's own state. A signal that
another thread sends to a thread, or a thread's credentials, which a call of another thread may
change, are in the OS state, by thread id.

## The environment's answers
%%%
tag := "os-the-environments-answers"
%%%

What a call cannot compute from the OS state comes from the environment: the bytes an outside
stream gives, how many bytes it takes, a clock's reading, random bytes, a file's metadata or
contents, what a path names, and the state the process starts with. These are environment answers,
drawn from an oracle ({ref "effects-layer-internal-choices-and-environment-answers"}[Internal
choices and environment answers]).

A section asks one question ({name}`FVM.OS.Ask`), the instance draws the answer
({name}`FVM.OS.Answer`), and the section's transition reads it. An answer is admitted when it fits
the question ({name}`FVM.OS.Answer.fits`): it has the question's form, no more bytes than asked, a
count no larger, a clock no earlier than its last reading. A failure, with any error number
({name}`FVM.OS.Errno`), fits a question that the environment may fail
({name}`FVM.OS.Ask.mayFail`): input and output, a close, random bytes, a file's metadata or
contents, a path's resolution. The start, a clock and the parent's id do not fail. This is wider
than Linux: a failure that Linux returns has a number from 1 to
{name}`FVM.OS.Linux.X86_64.ErrorNumber.MAX_ERRNO`, and some calls never fail with some numbers,
such as the restart numbers 512, 513, 514 and 516 for `close`. {name}`FVM.OS.Answer.fits` does not
narrow them, so an instance that draws every answer that fits gives answers that Linux does not
({ref "os-known-wrong-answers"}[Known wrong answers of this release]).

*The start* ({name}`FVM.OS.Start`) is the state the process starts with: its descriptors, each
with a description of its own, its ids, its working directory, its file-mode creation mask and the
starting thread's credentials. It is drawn at the first call that needs the OS state and installed
once ({name}`FVM.OS.State.start`, which sets {name FVM.OS.State.started}`started`): each descriptor
under a fresh id with one reference, and the table shared by one thread. The starting thread, the
main thread, gets the process id as its kernel id, as Linux's main thread does
({name}`FVM.OS.State.kernelTids_start`).

## Kernel critical sections
%%%
tag := "os-kernel-critical-sections"
%%%

A system call runs as one or more kernel critical sections, and each section is one step of its
thread, atomic in the pool. A section's specification ({name}`FVM.OS.Spec`) lists what it does in
the order in which the kernel's code touches its locations:

1. its reads: the locks it takes, in the kernel's lock order, then its lock-free reads, each at an
   ordering;
2. the caller's bytes it copies in;
3. at most one read-modify-write ({name}`FVM.OS.Update`), of a drawn word, by an addition, an
   exchange or a compare-and-exchange ({name}`FVM.OS.UpdateFunction`);
4. the caller's bytes it copies out;
5. its writes: its lock-free stores ({name}`FVM.OS.Put`), then the locks released in reverse order.

*Why that order.* A step's accesses read, update at most once, then write: the shape of step that
the bridge from whole runs to runs in order takes, its reads before its writes with at most one
update between them ({ref "bindings-from-whole-runs-to-runs-in-order"}[From whole runs to runs in
order]). Every section keeps that shape, since the runner issues its touches in that order. A call
splits into several sections where the kernel's code leaves a section to block, or where one section
would need two updates. The copies are plain accesses of the caller's memory, the instance's own,
and no touch of a kernel location.

Each part of a specification reads the call's arguments and the state as the section finds it;
the parts after the lock-free reads also read those reads' values. Every part but the transition has
a default that says the section has none of it, and {name FVM.OS.Spec.ready}`ready` says whether the
section can run now: a call that cannot waits until it can.

*Drawn values decide the transition.* A lock-free read or an update may read an older write than the
latest, as the kernel's code may. So the transition, {name FVM.OS.Spec.step}`step`, takes the values
its reads gave ({name}`FVM.OS.Seen`), with the answer and the state after the update, not the
state's latest values. It returns the next state and what the section does besides
({name}`FVM.OS.Outcome`): its result, its stores, its bytes copied out and its events for the
outside world ({name}`FVM.OS.StreamEvent`). A call's result is a value or an error number
({name}`FVM.OS.Result`), returned as the kernel returns it, the error number negated
({name}`FVM.OS.Result.raw`).

A section that writes `n` bytes to descriptor `k`, under the table's lock: it reads the slot, takes
a fully ordered reference on the description it finds, and writes the caller's bytes to the outside
stream behind it. An empty slot, or a description of another target, fails with error `9`:

```lean
def descriptionOf (v : Int) : Option Nat := if v ≤ 0 then none else some (v.toNat - 1)

def streamOf (s : State Unit) (vs : List Int) : Option Nat :=
  match (vs.head? >>= descriptionOf) >>= s.descriptionAt with
  | some { target := .stream e, .. } => some e
  | _ => none

def writeSection : Spec Unit (Nat × Nat) Unit Result where
  locks _ _ := [.tableLock]
  peeks a _ := [(.slot a.1, .relaxed)]
  copyIn a _ vs := (vs.head? >>= descriptionOf).map fun _ => ((), a.2)
  update _ _ vs := (vs.head? >>= descriptionOf).map fun d =>
    { word := .referenceCount d, ordering := .relaxed, fenced := true, function := .add 1 }
  ask a s vs := match streamOf s vs with
    | some e => .output e a.2
    | none => .none
  step _ ans seen s := match ans, streamOf s seen.peeks with
    | .fail e, _ => (s, { result := .error e })
    | .number n, some e => (s, { result := .value n, events := [.output e (seen.bytes.take n)] })
    | _, _ => (s, { result := .error ⟨9⟩ })
```

Its touches ({name}`FVM.OS.Spec.trace`), where the slot reads description `1`, and where it reads
empty:

```lean
#guard writeSection.trace (1, 3) (State.init ()) [2] { result := Result.value 3 } ==
  [(.tableLock, .lock), (.slot 1, .peek .relaxed), (.referenceCount 1, .update .relaxed true),
    (.tableLock, .lock)]

#guard writeSection.trace (5, 3) (State.init ()) [0] { result := Result.error ⟨9⟩ } ==
  [(.tableLock, .lock), (.slot 5, .peek .relaxed), (.tableLock, .lock)]
```

*Each touch fits its word's class* ({name}`FVM.OS.Spec.TouchesOk`): the locks and the stores at
keyed words, the update at a drawn word. A row of the kernel's table proves it once; then
{name}`FVM.OS.Spec.trace_fits` gives that every touch of a run of the section fits its word, for
every argument, answer and value read. That fixing keyed words' stores by their versions then loses
no execution of the kernel's code is the design's argument (*Why drawn*, in
{ref "os-objects-and-kernel-locations"}[Objects and kernel locations]), not a theorem.
{name}`FVM.OS.Spec.trace_update_le_one` gives that a run's
touches hold at most one update. The keyed words a run writes are its stores' words and its locks
({name}`FVM.OS.Spec.writes`), and writing them grows each one's version by its number of writes and
no other word's ({name}`FVM.OS.State.version_bumpAll`), changing nothing but the versions
({name}`FVM.OS.State.bumpAll_eq`).

## Running a section
%%%
tag := "os-running-a-section"
%%%

An instance runs sections through what it supplies ({name}`FVM.OS.OSOps`), in FVM's semantic monad
({name}`FVM.SemM`) over errors `ε`, state `σ` and events `E`, with shared memory `μ`, pointers `P`
and the OS state's extension `X`:

- the OS state, read and replaced without an access, and read off a shared memory for the
  conditions on which blocked calls wait ({name FVM.OS.OSOps.stateAt}`stateAt`);
- the touches of kernel locations, {name FVM.OS.OSOps.lock}`lock`, `unlock`, `peek`, `put` and
  `update`, which an instance that logs accesses turns into its labels;
- the caller's memory, read and written plainly; the environment's answers, of which an instance
  draws only those that fit the question; and the events for the outside world.

*The defaults are the exact, unlogged instance.* A lock, an unlock and a store log nothing; a
lock-free read reads the state's value ({name}`FVM.OS.State.wordValue`); a read-modify-write updates
the drawn word's counter ({name}`FVM.OS.State.counterAt`) and returns the value it read. An instance
whose OS calls run on one thread keeps them. One whose threads share the OS state logs each touch at
the word's location ({name}`FVM.OS.Word.index`), with the stores and the lock releases at the word's
next version.

*An instance over a lens* ({name}`FVM.OS.OSOps.ofLens`) reads and replaces the OS state through a
lens onto its language state ({ref "memory-layer-a-lens-onto-the-memory"}[A lens onto the memory]),
with the default touches; the rest is the instance's.

*The runner* ({name}`FVM.OS.OSOps.run`) runs one section with an argument. It returns `none` when
the section cannot run yet ({name FVM.OS.Spec.ready}`ready`), for the instance to wait until it can.
Otherwise it takes the locks, makes the lock-free reads, copies in, makes the update, asks the
environment, takes the transition, replaces the state with the transition's, every written keyed
word's version grown by one per write ({name}`FVM.OS.State.bumpAll`), copies out, stores, releases
the locks in reverse order and emits the events. Its touches are those of {name}`FVM.OS.Spec.trace`,
in that order, as the tests check, and it returns the section's result.

*Why the shape of the wait queue's.* The interface follows {name}`FVM.SyncObjects.QueueOps`
({ref "sync-objects-the-wait-queue"}[The wait queue]): a state read and replaced without an access,
the state in a shared memory for blocked calls, and the accesses that order calls.

## The OS state as a memory
%%%
tag := "os-the-os-state-as-a-memory"
%%%

The OS state is a memory model of the {ref "memory-layer"}[memory layer]
({name}`FVM.OS.Model.inst`), with the layer's three laws: the frame laws, read determinism and
coherence ({name}`FVM.OS.Model.lawful`, {name}`FVM.OS.Model.readDet`,
{name}`FVM.OS.Model.coherent`). A program logic then owns the kernel's objects as it owns a
program's memory, and a language that keeps both memories joins them into one
({ref "memory-products"}[Memory products]).

*One block per object, one cell per block.* A block is an object ({name}`FVM.OS.Key`). Its one cell
holds the object's contents ({name}`FVM.OS.Contents`, {name}`FVM.OS.State.contents?`): the
object's own fields ({name}`FVM.OS.Object`) and the versions and counters of its words, those whose
{name FVM.OS.Word.key}`key` it is. A description, a pipe or a clock has a cell while it exists. The
descriptor table, the file-system context, the signal state, the extension, every futex queue and
every thread's queue entry always have one. An inode has none: it is reserved for a file-system
layer.

*A block's record is the object's life* ({name}`FVM.OS.Life`, {name}`FVM.OS.State.lifeAt`). It is
open while the object exists. A description or a pipe that no longer exists, and whose id the state
has given out, is closed. Ids are fresh ({name}`FVM.OS.State.fresh`), and no transition of the
table brings a description back ({name}`FVM.OS.Linux.Table.step_descriptions`). The model's laws do
not forbid a request that writes a closed object's key from making its cell again; the library's
own requests write no cell.

*The global part* ({name}`FVM.OS.Global`, {name}`FVM.OS.State.global`) holds what no object holds:
the next fresh id, the process's ids, whether it has started, and the threads' credentials and
kernel ids. Its rely ({name}`FVM.OS.Global.Rely`) lets the next fresh id only grow, and once the
process has started, keeps it started with the same process id. It does not keep the parent's id,
which changes when the parent ends (K15), as {name}`FVM.OS.Linux.Process.getppid` records: the
rely holds whatever the parent's id becomes ({name}`FVM.OS.Global.Rely.set_ppid`), so a
program logic may assume nothing of it between two calls.

*A request is a confined change* ({name}`FVM.OS.Request`). It carries a change of the state, with
its answer, and the proof that the change is confined to the keys it reads and writes
({name}`FVM.OS.State.Confined`):
- it keeps the cell of every key it does not write;
- its answer, the new global part and the new cells of the keys it writes depend only on the global
  part and the cells of the keys it reads or writes;
- it moves the global part as the rely allows, and keeps the model's invariant
  ({name}`FVM.OS.State.Wf`: every description and pipe that exists has an id below the next fresh
  id).

Its footprint is those keys ({name}`FVM.OS.Request.footprint`), and no request fails. The laws
follow from confinement alone, in one proof for every request. A life can appear outside what a
request writes only as a closed one, when the next fresh id grows past an id; two runs from states
with the same global part give it the same, as read determinism asks. The library's own requests
read a cell ({name}`FVM.OS.Request.read`), read the global part ({name}`FVM.OS.Request.global`) and
take a fresh id ({name}`FVM.OS.Request.fresh`). The tests build one more, which records a clock's
reading.

*Why a request carries its proof.* The kernel's table changes the state by functions of the whole
state ({name FVM.OS.Spec.step}`step`), and which cells a section reads depends on its row. A fixed
set of requests would make every row rewrite its transition through them. A request that carries
its change keeps the row's transition, and the row proves its footprint once. A section of the
table becomes a request when its change is shown confined to its objects; no row is shown so yet.

```lean -show
end OSChapter
```

{include 2 FVMManual.Libraries.OS.Table}

{include 2 FVMManual.Libraries.OS.KernelReadings}

# Reference
%%%
tag := "os-reference"
%%%

The root module `FVM.Libraries.OS` gathers the library's modules. The library imports, of the core,
`FVM.Core.Memory.ProgUnknown`, for the semantic monad and the lens, and `FVM.Core.Memory.Model`,
for the memory model; of the libraries,
`FVM.Libraries.Concurrency.Pool.Tid`, `FVM.Libraries.Memory.WeakModels.C11Ord` and
`FVM.Libraries.SyncObjects.WaitQueue`.

The tests and what they check are listed in
{ref "os-what-it-guarantees"}[What it guarantees].

## `FVM.Libraries.OS.Key`
%%%
tag := "os-fvmlibrariesoskey"
%%%

The objects, the kernel locations and how a call touches them
({ref "os-objects-and-kernel-locations"}[Objects and kernel locations]).

- The objects and the words: {name}`FVM.OS.Key`, {name}`FVM.OS.Word`, {name}`FVM.OS.Word.key`,
  {name}`FVM.OS.Word.drawn`.
- The numbers: {name}`FVM.OS.Word.index`, {name}`FVM.OS.Word.ofIndex`,
  {name}`FVM.OS.Word.ofIndex_index`, {name}`FVM.OS.Word.index_inj`.
- The touches: {name}`FVM.OS.Touch`, {name}`FVM.OS.Touch.fits`.

{docstring FVM.OS.Word}

{docstring FVM.OS.Touch}

## `FVM.Libraries.OS.State`
%%%
tag := "os-fvmlibrariesosstate"
%%%

The OS state and a thread's own signal state ({ref "os-the-os-state"}[The OS state]).

- The records: {name}`FVM.OS.Description`, {name}`FVM.OS.Slot`, {name}`FVM.OS.Pipe`,
  {name}`FVM.OS.ProcessSignals`, {name}`FVM.OS.Credentials`, {name}`FVM.OS.FutexQueues`.
- The state: {name}`FVM.OS.State`, {name}`FVM.OS.State.init`, {name}`FVM.OS.State.version`,
  {name}`FVM.OS.State.bump`, {name}`FVM.OS.State.counterAt`, {name}`FVM.OS.State.setCounter`,
  {name}`FVM.OS.State.wordValue`, {name}`FVM.OS.State.fresh`.
- A thread's own signal state: {name}`FVM.OS.ThreadSignals`.

{docstring FVM.OS.State}

## `FVM.Libraries.OS.Answer`
%%%
tag := "os-fvmlibrariesosanswer"
%%%

The environment's answers and the start
({ref "os-the-environments-answers"}[The environment's answers]).

- Error numbers and metadata: {name}`FVM.OS.Errno`, {name}`FVM.OS.Stat`.
- Questions and answers: {name}`FVM.OS.Ask`, {name}`FVM.OS.Answer`, {name}`FVM.OS.Ask.mayFail`,
  {name}`FVM.OS.Answer.fits`.
- The start: {name}`FVM.OS.Start`, {name}`FVM.OS.State.install`, {name}`FVM.OS.State.start`.

{docstring FVM.OS.Answer.fits}

## `FVM.Libraries.OS.Spec`
%%%
tag := "os-fvmlibrariesosspec"
%%%

A kernel critical section and the theorems on its touches
({ref "os-kernel-critical-sections"}[Kernel critical sections]).

- The parts: {name}`FVM.OS.UpdateFunction`, {name}`FVM.OS.UpdateFunction.apply`,
  {name}`FVM.OS.Update`, {name}`FVM.OS.Put`, {name}`FVM.OS.StreamEvent`, {name}`FVM.OS.Seen`,
  {name}`FVM.OS.Outcome`, {name}`FVM.OS.Result`, {name}`FVM.OS.Result.raw`.
- The section: {name}`FVM.OS.Spec`, {name}`FVM.OS.Spec.trace`, {name}`FVM.OS.Spec.writes`,
  {name}`FVM.OS.Spec.TouchesOk`, {name}`FVM.OS.Touch.isUpdate`.
- Theorems: {name}`FVM.OS.Spec.trace_fits`, {name}`FVM.OS.Spec.trace_update_le_one`; on versions,
  {name}`FVM.OS.State.bumpAll`, {name}`FVM.OS.State.version_bumpAll`,
  {name}`FVM.OS.State.bumpAll_eq`.

{docstring FVM.OS.Spec}

{docstring FVM.OS.Spec.TouchesOk}

{docstring FVM.OS.Spec.trace_fits}

## `FVM.Libraries.OS.Ops`
%%%
tag := "os-fvmlibrariesosops"
%%%

What an instance supplies, and the runner ({ref "os-running-a-section"}[Running a section]).

- The instance: {name}`FVM.OS.OSOps`, {name}`FVM.OS.OSOps.ofLens`.
- The runner: {name}`FVM.OS.OSOps.run`, with {name}`FVM.OS.OSOps.lockAll` and the like.

{docstring FVM.OS.OSOps}

{docstring FVM.OS.OSOps.run}

## `FVM.Libraries.OS.Model`
%%%
tag := "os-fvmlibrariesosmodel"
%%%

The OS state as a memory ({ref "os-the-os-state-as-a-memory"}[The OS state as a memory]).

- The view: {name}`FVM.OS.Object`, {name}`FVM.OS.Contents`, {name}`FVM.OS.Life`,
  {name}`FVM.OS.Life.of`, {name}`FVM.OS.Global`, {name}`FVM.OS.Global.Rely`,
  {name}`FVM.OS.Global.Rely.set_ppid`,
  {name}`FVM.OS.Key.id?`, {name}`FVM.OS.State.objectAt`, {name}`FVM.OS.State.contents?`,
  {name}`FVM.OS.State.lifeAt`, {name}`FVM.OS.State.global`, {name}`FVM.OS.State.Wf`.
- The requests: {name}`FVM.OS.State.Confined`, {name}`FVM.OS.Request`,
  {name}`FVM.OS.Request.footprint`, {name}`FVM.OS.Request.read`, {name}`FVM.OS.Request.global`,
  {name}`FVM.OS.Request.fresh`.
- The model and its laws: {name}`FVM.OS.Model.inst`, {name}`FVM.OS.Model.run_eq`,
  {name}`FVM.OS.Model.run_ok`, {name}`FVM.OS.Model.lawful`, {name}`FVM.OS.Model.readDet`,
  {name}`FVM.OS.Model.coherent`; the lives' lemmas {name}`FVM.OS.State.lifeAt_eq`,
  {name}`FVM.OS.State.lifeAt_kept` and {name}`FVM.OS.State.lifeAt_created`; and
  {name}`FVM.OS.Word.key_ne_clock`.

{docstring FVM.OS.Request}

{docstring FVM.OS.State.Confined}

{docstring FVM.OS.Model.inst}

## `FVM.Libraries.OS.Linux.Calls.Basic`
%%%
tag := "os-fvmlibrariesoslinuxcallsbasic"
%%%

What the calls' sections share ({ref "os-the-kernels-table"}[The kernel's table]).

- What a call does next: {name}`FVM.OS.Linux.Next`, {name}`FVM.OS.Linux.Next.map`.
- Sections joined: {name}`FVM.OS.Spec.select`, {name}`FVM.OS.Spec.mapResult`, with
  {name}`FVM.OS.Spec.TouchesOk.select` and {name}`FVM.OS.Spec.KeepsFrame.select`.
- The arguments: {name}`FVM.OS.Linux.unsigned32`, {name}`FVM.OS.Linux.signed32`,
  {name}`FVM.OS.Linux.signed64`, {name}`FVM.OS.Linux.largestSigned`.
- A description's life: {name}`FVM.OS.Linux.deadCount`, {name}`FVM.OS.slotDescription`,
  {name}`FVM.OS.State.freeSlot`, {name}`FVM.OS.State.setDescription`,
  {name}`FVM.OS.State.dropDescription`; the frame: {name}`FVM.OS.State.KeptFrom`,
  {name}`FVM.OS.Spec.KeepsFrame`.

{docstring FVM.OS.Linux.Next}

## `FVM.Libraries.OS.Linux.Calls.Descriptor`
%%%
tag := "os-fvmlibrariesoslinuxcallsdescriptor"
%%%

The phases of a call on a descriptor ({ref "os-descriptors"}[Descriptors]):
{name}`FVM.OS.Linux.Descriptor.Phase`, {name}`FVM.OS.Linux.Descriptor.Operation`, the sections
{name}`FVM.OS.Linux.Descriptor.lookup`, {name}`FVM.OS.Linux.Descriptor.recheck`,
{name}`FVM.OS.Linux.Descriptor.position`, {name}`FVM.OS.Linux.Descriptor.operate`,
{name}`FVM.OS.Linux.Descriptor.put` and {name}`FVM.OS.Linux.Descriptor.release`, joined by
{name}`FVM.OS.Linux.Descriptor.sectionOf`; {name}`FVM.OS.Linux.Descriptor.sectionOf_touchesOk`,
{name}`FVM.OS.Linux.Descriptor.sectionOf_keepsFrame`.

{docstring FVM.OS.Linux.Descriptor.lookup}

## The operations on a description
%%%
tag := "os-the-operations-on-a-description"
%%%

The modules `FVM.Libraries.OS.Linux.Calls.ReadWrite`, `…Calls.Offset` and `…Calls.Metadata`
({ref "os-descriptors"}[Descriptors]): {name}`FVM.OS.Linux.ReadWrite.read`,
{name}`FVM.OS.Linux.ReadWrite.write`, {name}`FVM.OS.Linux.Offset.lseek`,
{name}`FVM.OS.Linux.Metadata.fstat` and {name}`FVM.OS.Linux.Metadata.emptyPath`, each with its
`_touchesOk` theorem.

## The other calls
%%%
tag := "os-the-other-calls"
%%%

The modules `FVM.Libraries.OS.Linux.Calls.Close`, `…Time`, `…Random`, `…Process` and `…Exit`
({ref "os-calls-of-their-own"}[Calls of their own]): {name}`FVM.OS.Linux.Close.Phase` and
{name}`FVM.OS.Linux.Close.sectionOf`; {name}`FVM.OS.Linux.Time.clock_gettime`;
{name}`FVM.OS.Linux.Random.getrandom`, {name}`FVM.OS.Linux.Random.admits`,
{name}`FVM.OS.Linux.Random.fits_of_admits`; {name}`FVM.OS.Linux.Process.start`,
{name}`FVM.OS.Linux.Process.getpid`, {name}`FVM.OS.Linux.Process.gettid`,
{name}`FVM.OS.Linux.Process.gettid_eq_getpid`, {name}`FVM.OS.Linux.Process.getppid`,
{name}`FVM.OS.Linux.Process.getppid_step`;
{name}`FVM.OS.Linux.Exit.exit`, {name}`FVM.OS.Linux.Exit.exit_group`,
{name}`FVM.OS.Linux.Exit.spawn`.

## `FVM.Libraries.OS.Linux.Table`
%%%
tag := "os-fvmlibrariesoslinuxtable"
%%%

The kernel's table ({ref "os-the-kernels-table"}[The kernel's table]):
{name}`FVM.OS.Linux.DescriptorCall`, {name}`FVM.OS.Linux.Call`,
{name}`FVM.OS.Linux.Table.sectionOf`, {name}`FVM.OS.Linux.Table.spec`,
{name}`FVM.OS.Linux.Table.rows`, {name}`FVM.OS.Linux.Table.call`,
{name}`FVM.OS.Linux.Table.numbers_rows`.

{docstring FVM.OS.Linux.Table.call}

## `FVM.Libraries.OS.Laws`
%%%
tag := "os-fvmlibrariesoslaws"
%%%

The table's laws ({ref "os-laws-of-the-table"}[Laws of the table]):
{name}`FVM.OS.Linux.Table.touchesOk`, {name}`FVM.OS.Linux.Table.trace_fits`,
{name}`FVM.OS.Linux.Table.keepsFrame`, {name}`FVM.OS.Linux.Table.step_versions`,
{name}`FVM.OS.Linux.Table.step_next`, {name}`FVM.OS.Linux.Table.step_extension`,
{name}`FVM.OS.Linux.Table.step_descriptions`.

{docstring FVM.OS.Linux.Table.touchesOk}
