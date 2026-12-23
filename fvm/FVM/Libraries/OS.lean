import FVM.Libraries.OS.Key
import FVM.Libraries.OS.State
import FVM.Libraries.OS.Answer
import FVM.Libraries.OS.Spec
import FVM.Libraries.OS.Ops
import FVM.Libraries.OS.Model
import FVM.Libraries.OS.Linux.X86_64
import FVM.Libraries.OS.Linux.Table
import FVM.Libraries.OS.Laws

/-!
# OS: the operating system under a process

A library over the core's effects and memory layers, the concurrency library `Concurrency.Pool`
for thread ids, the Memory library `Memory.WeakModels` for C11's orderings, and the library
`SyncObjects` for the futex's wait queue; the core does not import it. It holds what a semantics
needs to run a process's system calls against Linux's kernel: the kernel's state of the process, the
kernel locations at which the kernel's code orders calls of two threads and how a call touches them,
the environment's answers to what the state cannot tell, the specification of a kernel critical
section, and what an instance supplies to run one (docs: operating system). Provisional: a release
may change it without an alias (CONTRIBUTING, "Stability tiers"). Its answers differ from Linux's
in the cases that the manual lists (docs: operating system, "Known wrong answers of this
release").

* `FVM/Libraries/OS/Key.lean`: the objects of the state (`Key`), the kernel locations (`Word`),
  which of them are drawn (`Word.drawn`), their numbers (`Word.index`), and how a call touches one
  (`Touch`).
* `FVM/Libraries/OS/State.lean`: the OS state (`State`): the descriptor table, the open file
  descriptions, the pipes, the file-system context, the signal state, the futex queues in finite
  form (`FutexQueues`), the threads' credentials, the versions of keyed words and the counters of
  drawn words; and a thread's own signal state (`ThreadSignals`).
* `FVM/Libraries/OS/Answer.lean`: the environment's answers (`Ask`, `Answer`, `Answer.fits`), the
  start (`Start`, `State.start`) and error numbers (`Errno`).
* `FVM/Libraries/OS/Spec.lean`: a kernel critical section (`Spec`), its touches in order
  (`Spec.trace`), the class discipline of its touches (`Spec.TouchesOk`, `Spec.trace_fits`), its
  one update at most (`Spec.trace_update_le_one`), and the versions its writes grow
  (`State.version_bumpAll`).
* `FVM/Libraries/OS/Ops.lean`: what an instance supplies (`OSOps`), an instance over a lens
  (`OSOps.ofLens`), and the runner of a section (`OSOps.run`).
* `FVM/Libraries/OS/Model.lean`: the OS state as a memory model (`Model.inst`): one block per
  object, its one cell the object's contents (`Contents`), its record the object's life (`Life`),
  the global part what no object holds (`Global`), and the requests the changes confined to their
  keys (`Request`, `State.Confined`), with the three laws (`Model.lawful`, `Model.readDet`,
  `Model.coherent`).
* `FVM/Libraries/OS/Linux/X86_64.lean`: x86-64 Linux's system-call numbers, error numbers, named
  argument values, the layouts of `stat` and `__kernel_timespec`, and `MAX_RW_COUNT`, each Linux
  v6.18.66's.
* `FVM/Libraries/OS/Linux/Calls/*.lean`: x86-64 Linux's tier-1 calls, one module per family: what
  their sections share (`Calls/Basic.lean`: `Next`, `Spec.select`, the arguments' types), the calls
  on a descriptor (`Descriptor`, with `ReadWrite`, `Offset` and `Metadata`), `close` (`Close`), the
  clocks (`Time`), random bytes (`Random`), the process's ids (`Process`) and the ends of a thread
  or a process (`Exit`).
* `FVM/Libraries/OS/Linux/Table.lean`: the kernel's table: a number and its argument words to the
  call's first phase (`Table.call`), and every phase's section as one specification
  (`Table.spec`).
* `FVM/Libraries/OS/Laws.lean`: the table's laws: every touch fits its word's class
  (`Table.touchesOk`), and the transitions keep the versions, the ids and the extension
  (`Table.keepsFrame`).

**Credits.** The kernel's objects, locations, orderings and system calls are those of Linux's
code, read at version 6.18.66, whose memory model gives the classes of its accesses (docs: credits,
"Operating system").
-/
