import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "What LLVM2Lean takes from FVM" =>
%%%
tag := "from-fvm"
%%%

FVM, the framework LLVM2Lean is built on, provides
everything that does not depend on the language: a machine that runs calls frame by frame, runs and
their progress, oracles that make a run's choices, a generic memory with its separation logic, and,
for features only some languages have, libraries for threads, weak memory, locks, GPU launches,
floating point and front ends. FVM depends on a language only through _parameters_ that the
language supplies
({ref "building-a-language-what-a-language-supplies" (remote := "fvm")}[FVM's manual, "What a
language supplies"]).

LLVM2Lean fills these parameters without giving up its own definitions: its memory, its outcomes
and the semantics of its frames stay as the earlier chapters describe them, executable, and each is
shown to be the thing FVM asks for. This chapter says how it fills each parameter and why: first
the libraries it picks, then what it gives FVM's core, how errors are classified, the memory, the
checks beside the memory, threads, progress and the proof kit's generic half. It explains no rule
of LLVM; each section links the chapter that does.

```lean -show
namespace LLVM2LeanManual.FromFVM
open LLVM2Lean LLVM2Lean.IR FVM
```

# The libraries
%%%
tag := "from-fvm-the-libraries"
%%%

FVM comes in two parts. The {ref "core" (remote := "fvm")}[core] is what every language builds
on: the machine, runs and their traces, the semantic monad with its oracles, and the memory with
its program logic. A {ref "libraries" (remote := "fvm")}[library] serves a feature that only some
languages have, and a language picks it by importing it; a language without threads picks none of
the Concurrency libraries
({ref "building-a-language-which-libraries-a-language-picks" (remote := "fvm")}[FVM's manual,
"Which libraries a language picks"]).

LLVM has every feature that FVM has a library for, so LLVM2Lean builds on the whole core and picks
all fourteen libraries. The table pairs each feature with what LLVM2Lean supplies; the terms of the
concurrency rows are defined in {ref "from-fvm-the-concurrency-libraries"}[The Concurrency
libraries].

:::table +header
*
  * LLVM has
  * LLVM2Lean picks
  * and supplies
*
  * floating-point types
  * `IEEEFloat`
  * the format of each type, the rounding of LLVM's default floating-point environment, and the NaN
    an operation returns where IEEE 754 leaves it open ({ref "floating-point"}[Floating point])
*
  * a front end that checks a module before giving it a meaning
  * `FrontendKit`
  * its parser, its checker with the checker's soundness proof, and the dominator tree as the
    checker's certificate ({ref "front-end"}[Reading a module])
*
  * threads that share memory
  * `Concurrency.Pool`, `Concurrency.PoolLogic`
  * a pool program: its frame semantics, run once per thread
    ({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program])
*
  * atomic orderings, judged on the graph of a run's accesses
  * `Concurrency.Graph`, `Concurrency.Model`, `Concurrency.PoolGraph`, `Memory.WeakModels`
  * the classes of its access modes: atomic, releasing, acquiring, sequentially consistent
    ({ref "from-fvm-access-modes-for-the-model-library"}[Access modes for the model library])
*
  * data races
  * `Memory.Races`, `Memory.Binding`
  * LangRef's race rule, and a binding of its byte accesses to the models
    ({ref "memory-model-the-bindings-to-the-memory-models"}[The bindings to the memory models])
*
  * mutexes, condition variables, `__cxa_guard_*`, and heap reuse, which C17 makes a
    synchronisation between a `free` and the allocation that reuses its storage
  * `SyncObjects`
  * the objects' layout in glibc on x86-64, the atomic instructions their protocols execute, their
    errors and a registry of initialised objects; for heap reuse, which of its blocks are heap
    blocks and its view of their liveness
    ({ref "threads-mutexes-condition-variables-and-one-time-initialisation"}[Mutexes, condition
    variables and one-time initialisation])
*
  * GPU kernels and their launches
  * `GpuKit`
  * the host's setup and controls, and each launched thread's step, with the key that names each
    barrier it reaches ({ref "threads-a-launch"}[A launch], {ref "threads-barriers"}[Barriers])
*
  * system calls, through the C library's wrappers and the `syscall` instruction
  * `OS`
  * the instance that runs the kernel's table over LLVM2Lean's state and memory, the process's
    start, and the environment's answers ({ref "from-fvm-the-os-library"}[The OS library])
*
  * two memories in one state, the program's and the kernel's
  * `Memory.Product`
  * the lens onto the memory and the OS state together
    ({ref "from-fvm-the-os-library"}[The OS library])
:::

Of these, `IEEEFloat` only computes, with LLVM's choices passed as arguments: a format, a rounding
mode and the rule for the NaN of a NaN result. The others are parameterised by what LLVM2Lean
supplies, as the core is.

## Imports follow the layers
%%%
tag := "from-fvm-imports-follow-the-layers"
%%%

FVM asks a language to import it through its _entry modules_ only: the core's umbrella modules, a
few lower modules FVM lists, and the root module of each library picked. FVM keeps their names
from one version to the next
({ref "building-a-language-which-libraries-a-language-picks" (remote := "fvm")}[FVM's manual,
"Which libraries a language picks"]). LLVM2Lean does not keep that rule. Of its 106 modules outside
the tests that import FVM, 100 import an FVM module that is not an entry module: 110 such modules
in all, 60 of the libraries and 50 of the core. No gate checks the rule.

Two gates check other rules, both run by LLVM2Lean's gate, `scripts/check.sh`. FVM's layer gate, run
on LLVM2Lean's _row_, the file `llvm2lean/layers.toml` that lists its modules, its tests and the
fourteen libraries it picks, rejects an import of any other library and of FVM's tests
({ref "building-a-language-checking-what-a-language-imports" (remote := "fvm")}[FVM's manual,
"Checking what a language imports"]). LLVM2Lean's own layer gate, `scripts/layers.py`, puts the
_instance_, LLVM2Lean's library of semantics and proofs, in one layer, and the executables, the user
proofs and the kits that import it in another. A table divides the instance into parts, so that no
part that gives the semantics of one thread reaches one that proves things about it: one thread's
semantics never depends on a proof. The threads' semantics is not held to that rule: it imports the
lenses onto the shared part and the stack, which a proof part defines beside the theorems about them
that the threads' pool proofs use. The same script keeps the library FrameWrap apart
({ref "from-fvm-the-frame-wrappers"}[The frame wrappers]): it imports nothing of LLVM2Lean, which
may import it, as its non-local jumps do.

# The core
%%%
tag := "from-fvm-the-core"
%%%

Every language gives the core its frame semantics; the core's theorems about runs and calls then
hold of it, once its primitives are shown never to diverge and, for a frame invariant, to keep the
fact.

## Theorems about runs at one oracle
%%%
tag := "from-fvm-theorems-about-runs-at-one-oracle"
%%%

For runs, LLVM2Lean supplies its _frame semantics_, the three functions that set up, run and resume
one call's frame ({ref "machine-layer-frames-and-primitives" (remote := "fvm")}[FVM's manual,
"Frames and primitives"]), written in FVM's semantic monad ({ref "semantics-the-machine"}[The
machine]); and where its state counts the oracle's reads, the positions its next reads
take ({ref "semantics-oracles"}[Oracles]). From the frame semantics FVM builds a
call's big step, its meaning as a fixpoint, and a machine that runs frames step by step; _adequacy_
says that the two agree ({ref "trace-layer-adequacy-of-the-machine" (remote := "fvm")}[FVM's manual,
"Adequacy of the machine"]).

FVM proves adequacy and its other theorems about runs once, at one fixed oracle, for the machine of
any frame semantics whose primitives never diverge. The machine at an oracle `o` is by definition
that of the frame semantics with `o` fixed, {name FVM.SemM.machineStep_at}`SemM.machineStep_at`,
and LLVM's primitives never diverge ({ref "from-fvm-each-frame-step-terminates"}[Each frame step
terminates]), so LLVM2Lean's adequacy theorems, such as
{name LLVM2Lean.IR.llvm_callBig_run_eq}`llvm_callBig_run_eq`, are FVM's in two lines each. So is
the classification of a call's runs into those that halt, diverge silently or diverge with events,
{name LLVM2Lean.IR.llvm_callBig_classify}`llvm_callBig_classify`
({ref "trace-layer-three-kinds-of-run" (remote := "fvm")}[FVM's manual, "Three kinds of run"]).

## Frame invariants
%%%
tag := "from-fvm-frame-invariants"
%%%

Some facts hold of whole calls: true when a call starts, they are true again when it returns,
whatever it calls. FVM's machine layer proves such a fact of every call once each
_primitive_, a step that sets up, runs or resumes a frame, is shown to keep it, a _frame invariant_
({ref "machine-layer-frame-invariants" (remote := "fvm")}[FVM's manual, "Frame invariants"]), so no
fact needs its own induction over runs. The checker's soundness
({ref "front-end-the-checker-is-sound"}[The checker is sound]) is one, and so is the fact that every
block a memory frame holds exists.

Some facts relate a call's end to its start through a _ghost_, a value fixed when the call starts,
such as the memory's global part at that point (the part no proof owns,
{ref "from-fvm-the-memory-as-an-instance-of-the-generic-layer"}[The memory as an instance of the
generic layer]). When the ghost a
callee needs, such as the global part at its start, is no function of its caller's ghost, the call
and the suspended frame, FVM's frame invariant with _linked ghosts_ relates the two
({ref "machine-layer-linked-ghosts" (remote := "fvm")}[FVM's manual, "Linked ghosts"]). The
proof that every call gives its caller back the memory frames, the stack bytes in use and the
visible blocks it found uses it, {name LLVM2Lean.IR.CallKept.keepInv}`CallKept.keepInv`.

# Outcome kinds
%%%
tag := "from-fvm-outcome-kinds"
%%%

FVM sorts every error into four _error kinds_. A safety claim excludes two: `ub`, undefined
behaviour, and `unsupported`, where the semantics makes no claim. It allows the other two: `trap`, a
defined end of the run such as an exit, and `exhausted`, a resource that ran out
({ref "memory-layer-error-kinds" (remote := "fvm")}[FVM's manual, "Error kinds"]). A language gives
each error its kind through an _error classifier_. LLVM2Lean's errors are its outcomes
({ref "semantics-runs-and-outcomes"}[Runs and outcomes]), and its one classifier,
{name LLVM2Lean.IR.Outcome.kind}`Outcome.kind`, serves the memory model, the pool of threads and the
safety claims. The outcomes every safety claim rules out, its bad outcomes, are exactly those of a
kind not allowed ({name LLVM2Lean.IR.Outcome.isBad_eq}`Outcome.isBad_eq`); the claim within a stack
budget,
`SafeCallWithinAt`, also rules out `stackOverflow`, of the allowed kind `exhausted`. Two mappings
are choices where FVM leaves room:

- FVM lets a language file an ill-formed program as `ub` where its definition makes the program
  undefined. LLVM2Lean files none so: `illFormed`, a dynamic check that the checker rules out
  under two stated hypotheses ({ref "front-end-the-checker-is-sound"}[The checker is sound]), is
  `unsupported`, since LangRef describes only well-formed modules (LangRef
  `c46feed`, "Well-Formedness").
- The outcome `cut` ends a run that breaks the one _named assumption_ about the environment that
  the semantics watches, that a callback stays within the attributes of the external call that
  made it. Such a run is not one
  of the program's, so its kind must be allowed; it is not an end the program asks for, as an exit
  or a trap is, so it is `exhausted`, set aside as a run out of memory is.

The classifier computes both choices; the last line shows that the safety claims do not count a
cut run as bad:

```lean
#guard Outcome.kind (.illFormed "a phi after a non-phi") == .unsupported
#guard Outcome.kind (.cut "callbacks-within-attributes") == .exhausted
#guard (Outcome.cut "callbacks-within-attributes").isBad == false
```

A claim about a result may still rule out an allowed end: a theorem that a call returns a given
value is false of a run that traps. Where the safety claims rule one out is in
{ref "semantics-runs-and-outcomes"}[Runs and outcomes].

A pool, FVM's machine for several threads, decides faults of its own, a bad join or detach and a
failed barrier, and gives them kinds apart from the classifier
({ref "pool-layer-errors-and-their-kinds" (remote := "fvm")}[FVM's manual, "Errors and their
kinds"]). LLVM2Lean keeps FVM's default for a bad join, `ub`, and makes every barrier fault `ub`,
where FVM files a breach of _exit order_, a member ending while others wait at the barrier or
arriving after another has ended, as `unsupported`. FVM's default serves a definition that leaves
unclear what such an end does to the members waiting, or says it in clauses that disagree. PTX, the
instruction set of NVIDIA's GPUs, has two such clauses for the one barrier LLVM2Lean runs: the
barrier waits only for the threads that have not exited, but every thread of the group must
execute an `.aligned` barrier, "otherwise behavior is undefined" (PTX ISA 9.5, §9.7.15.1).
LLVM2Lean reads the second as deciding
({ref "threads-barrier-exit-order-breaches"}[Barrier exit-order breaches]).

# The memory as an instance of the generic layer
%%%
tag := "from-fvm-the-memory-as-an-instance-of-the-generic-layer"
%%%

LLVM's memory is not rewritten for FVM. A view presents the memory and its functions
({ref "memory"}[Memory]) as one of FVM's memory models, whose handler calls those functions
unchanged, but for the allocation and the free of a `byval` copy, which run behind a guard. What
FVM asks of a memory model is the type class
{name FVM.Memory.MemModel}`MemModel` ({ref "memory-layer-memory-models" (remote := "fvm")}[FVM's
manual, "Memory models"]):

- _items_, what an assertion can own: _cells_, the units of content, grouped into blocks, and a
  _block record_ per block, what can be owned of a block apart from its cells;
- a _global part_, the rest of the state, which no one owns, and a _rely_, how any operation may
  move it;
- _operations_, which FVM calls requests, answered by a deterministic _handler_, each with a
  _footprint_, the items it may read and write
  ({ref "memory-layer-operations-and-the-handler" (remote := "fvm")}[FVM's manual, "Operations and
  the handler"]);
- an invariant that every operation keeps, and an error classifier.

LLVM2Lean's instance, {name LLVM2Lean.IR.MemInst.instMemModel}`instMemModel`, makes these choices;
the last column says whether each reason is a requirement of FVM's or a fact about LLVM:

:::table +header
*
  * parameter
  * LLVM2Lean's choice
  * why
*
  * cell
  * one offset of one block, less than its size; its content a byte, or nothing where none was
    stored
  * LLVM: LLVM's memory keeps no entry for a byte never stored, which reads as poison; "nothing"
    is that absence, so the cells, records and global part say all of the memory
*
  * block record
  * the block's lifecycle: alive, dead or freed
  * LLVM: an access needs its block alive and a free changes that, so a proof owns the lifecycle
    with the bytes it uses
*
  * global part
  * each block's fixed fields (size, alignment, address, kind) and flags, and whether it is alive;
    the memory frames; the stack in use and its peak; the `byval` copies
  * FVM: what an operation reads must be an item or global, for read determinism. LLVM: an
    allocation computes the new block's address from the oracle's answer and every alive block, in
    the order of their ids, and `alloca` and a memory frame's pop read the memory frames
*
  * operations
  * 35, {name LLVM2Lean.IR.MemInst.Op}`Op`: accesses and observers, allocation and freeing, `byval`
    copies, memory frames and the stack's charge, bulk intrinsics, flags, poison writes, a global's
    initialisation, reads of records and of the global part
  * FVM: the handler is deterministic, so the address the allocator picks and whether `malloc`
    succeeds are arguments, which the oracle answers before the call
    ({ref "memory-layer-read-determinism-and-transport" (remote := "fvm")}[FVM's manual, "Read
    determinism and transport"])
*
  * footprint
  * {name LLVM2Lean.IR.MemInst.fpG}`fpG`, a function of the arguments and the global part
  * FVM: read determinism asks two states with the same global part to give an operation the same
    footprint; computed from the global part, it does
*
  * invariant
  * the memory's own, whose clauses fix the layout and who owns which block
    ({ref "memory-the-memory-invariant-and-its-laws"}[The memory invariant and its laws])
  * FVM: every operation keeps it (the frame laws). LLVM: its clauses are what the laws need of a
    state
*
  * rely
  * the block count and the stack's peak only grow, fixed fields stay, a block whose address has
    escaped stays so, and an existing block no memory frame holds stays so
  * FVM: a proof assumes it of the steps it does not see. LLVM: these facts hold across every
    operation
*
  * errors
  * the outcomes, classified by `Outcome.kind`
  * FVM: one classifier for every part ({ref "from-fvm-outcome-kinds"}[Outcome kinds])
:::

## The laws of LLVM's memory
%%%
tag := "from-fvm-the-laws-of-llvms-memory"
%%%

FVM's separation logic needs nothing of a memory model but its laws, three type classes that a
model proves once ({ref "memory-layer-the-laws" (remote := "fvm")}[FVM's manual, "The laws"]).
LLVM's memory proves all three:

- the _frame laws_, {name LLVM2Lean.IR.MemInst.instLawful}`instLawful`: the empty memory satisfies
  the invariant and every operation that succeeds keeps it; an operation changes no existing cell
  and no existing record outside the items it writes; it moves the global part within the rely;
- _read determinism_, {name LLVM2Lean.IR.MemInst.instReadDet}`instReadDet`: two memories that
  satisfy the invariant, have the same global part and agree on what an operation reads give it the
  same footprint and the same response: the same error, or the same answer with the same new global
  part, the same values on the items it writes and the same items created;
- _coherence_, {name LLVM2Lean.IR.MemInst.instCoherent}`instCoherent`: a cell lies in a block that
  has a record, and an operation creates cells only in a new block.

The frame laws give locality (next section); read determinism gives _transport_, by which a
specification proved at one state holds at another that agrees on the global part and the items
read; coherence gives facts about the items a proof does not hold. The invariant is the memory's
own, so every operation as FVM sees it keeps the layout: alive blocks disjoint, at aligned
addresses.

Read determinism asks in particular that created cells be the same on both sides. It holds for LLVM
because creation reads only what the global part fixes: a new block's id is the block count, its
address is computed from the oracle's answer and the alive blocks, and its cells hold no byte, or
bytes that the arguments give or that the operation read. A test derives from the store's local
specification and read determinism that a store leaves unchanged a load from cells it does not
write, without unfolding the load or the store's effect.

## Local specifications of memory operations
%%%
tag := "from-fvm-local-specifications-of-memory-operations"
%%%

FVM states for an operation a _guarded local specification_, {name FVM.Memory.LocalG}`LocalG`: what
the operation needs of the items it owns and, as a _guard_, of the global part, and what it leaves,
whatever else the memory holds. FVM derives it from the frame laws once the operation's effect is
proved at every state ({ref "memory-layer-from-the-laws-to-locality" (remote := "fvm")}[FVM's
manual, "From the laws to locality"]). LLVM2Lean states it for `load`, `store`, `free` and
`alloca`, for a read-modify-write, for the bulk `memset`, `memmove` and `memcpy`, and for a
memory frame's pop and the stack's charge, all from the frame laws without read determinism.

A store, {name LLVM2Lean.IR.MemInst.store_localG}`store_localG`, owns in full the cells it writes,
and owns the block's record, alive, at any share, a fraction of an item: a full share lets a proof
change the item, any share lets it read it
({ref "memory-layer-permissions-and-resources" (remote := "fvm")}[FVM's manual, "Permissions and
resources"]). Its guard asks of the global part what LLVM checks at run time: a pointer that is not
null, into a block that is not read-only and not hidden (a `tail` call hides its caller's memory
frame), in
bounds and aligned. The local triples of LLVM2Lean's ownership logic are
built from these specifications ({ref "ownership-local-triples"}[Owned memory, "Local triples"]).

## A stack per thread beside the shared part
%%%
tag := "from-fvm-a-stack-per-thread-over-a-shared-heap"
%%%

With threads, FVM gives each thread a state of its own beside the memory that all threads share
({ref "memory-layer-the-running-threads-state" (remote := "fvm")}[FVM's manual, "The running
thread's state"]), and LLVM's memory has a part of each kind. The _shared part_, `Heap`, shared
since any block may be reached through an escaped pointer, holds the blocks, their contents, the
address mark and the condition variables' wait queues. The _stack_, a thread's own, holds its memory
frames, the stack in use and its peak, its `byval` copies. LLVM's memory is exactly the shared part
put on a stack ({name LLVM2Lean.IR.Mem.split}`Mem.split`).

Each thread's stack lives in its state, behind a _lens_, a getter and a setter for one component of
a state ({ref "memory-layer-a-lens-onto-the-memory" (remote := "fvm")}[FVM's manual, "A lens onto
the memory"]), disjoint from the shared part's. In the shared memory, another thread's step, writing
the memory through its own lens, would overwrite it; in the shared part's model but neither an item
nor global, it would break read determinism for `popFrame`, `alloca` and `lifetime`, which read it.

Which operations touch the stack is LLVM's choice: `alloca`, the stack's charge, a memory frame's
push and pop, a `tail` call's hiding of its caller's memory frame, `stacksave`, `stackrestore` and
`lifetime` are _threaded_; every other operation is _plain_, but the read of the global part, which
over the shared part answers the shared part's. FVM's _lowering_ builds the shared part's model from
the whole memory's ({ref "memory-layer-a-memory-over-the-shared-part" (remote := "fvm")}[FVM's
manual, "A memory over the shared part"]): a plain operation runs on the shared part put on the
empty stack, a threaded one on the shared part put on the thread's stack, passed as an argument and
returned updated.

The shared part's model, {name LLVM2Lean.IR.MemInst.instHeapModel}`instHeapModel`, is that
construction,
and its three laws are FVM's transfer theorems applied to the whole memory's laws, which assume only
the invariant's clauses about the shared part. LLVM2Lean proves anew only that the split fits,
including that each threaded operation keeps those clauses on any stack.

## The joint invariant of the shared part and a stack
%%%
tag := "from-fvm-the-joint-invariant-of-heap-and-stack"
%%%

The memory's invariant splits too: its clauses about the shared part are that model's invariant,
and its frame clauses, about the blocks the memory frames hold, read the shared part and one
thread's stack together. They are the
_joint invariant_ {name LLVM2Lean.IR.MemInst.HJ}`HJ`, which FVM has a thread's accesses keep beside
the model's own ({ref "memory-layer-the-running-threads-state" (remote := "fvm")}[FVM's manual]);
the whole invariant is the shared part's with `HJ`
({name LLVM2Lean.IR.MemInst.wf_iff_split}`wf_iff_split`).

Each thread's proofs need `HJ` at its own stack, whichever thread steps. A plain operation keeps it
at every stack, since it reads and writes none. A threaded operation keeps it at its own stack, by
the whole memory's law, and at another thread's when the two stacks own disjoint blocks
({name LLVM2Lean.IR.MemInst.keepsJ_other}`keepsJ_other`), since it writes only the records of blocks
its own memory frames hold, or leaves the memory as it was. That the stacks stay disjoint is a
hypothesis no theorem discharges along a run, though memory frames register only fresh blocks; a
proof about threads states it.

Besides `free` and `realloc`, which end only heap blocks, one plain operation ends a block: the
free of a `byval` copy, the callee's private copy of an argument passed by value, freed when the
caller resumes. Reading no stack, it might seem able to end
another thread's `alloca`. It cannot: it frees only a block marked as a copy when allocated, and
`HJ` keeps every marked block out of the stack's memory frames.

Over the shared part, the plain operations' local specifications carry over from the whole memory.
Those of the threaded ones do not, since they assume the whole memory's invariant, `HJ` included,
which a guard over the shared part cannot state.

## The semantics' memory steps through the lens
%%%
tag := "from-fvm-the-semantics-memory-steps-through-the-lens"
%%%

FVM's program logic reaches a memory inside a language's state through a lens, and runs an
operation there as {name FVM.Memory.memOp}`memOp`, the operation through the lens. LLVM2Lean's lens
is {name LLVM2Lean.IR.MemInst.stL}`stL`, the memory field of its state. A triple proved with FVM's
rules is about `memOp`, while the semantics runs its own adapters; three kinds of equality make the
triple about the program the semantics runs:

- *Requests.* The semantics issues its memory accesses as requests. One map,
  {name LLVM2Lean.IR.CReq.toOp}`CReq.toOp`, takes each request to the operation it is, where it is
  one, and one theorem says that such a request runs as `memOp` of that operation through `stL`, so
  a site that issues a request needs no lemma of its own. The adapters that requests are built on
  are `memOp` too.
- *Composite steps.* A step made of several operations is their sequence: a memory frame's push
  under the stack budget is the push, then the charge; an `alloca` charges the thread's stack, then
  requests its block. An `atomicrmw` or a `cmpxchg` is one operation, a read-modify-write, so that a
  binding to a concurrency model sees one update rather than a read and a write.
- *Whole calls.* When the caller resumes after a call, the semantics frees the call's `byval`
  copies directly, while the model's free of a copy first checks the copy's mark. A second frame
  semantics differs from LLVM's only there, freeing each copy as `memOp` of the model's free. From
  any state in which every block a memory frame holds exists, a call runs exactly as in it
  ({name LLVM2Lean.IR.Module.call_eq_layer}`Module.call_eq_layer`).

The next section lists the memory steps that stay outside the model.

## Memory steps outside the layer
%%%
tag := "from-fvm-memory-steps-outside-the-layer"
%%%

A step that touches memory without being an operation of the model needs another argument than
FVM's rules. The module `IR/Spec/MemModel/Coverage.lean` lists such steps by class:

- the access policy's checks and the writes their answers select, which have triples of their own
  ({ref "from-fvm-the-access-policy"}[The access policy]);
- an external call's effects on memory, the environment's step, which runs only over a heap that
  offers the whole memory;
- writes that are not operations as they stand: a stack charge, written to the thread's stack
  (over the whole memory, the model's charge); its release and the free of a thread's stack at
  `pthread_exit`, which have no operation; the free of a `byval` copy, whose guard reads the
  memory; a launched thread's region mark, a field the rely keeps fixed;
- `printf`'s format, whose `%s` reads and `%n` stores may reach every block;
- the thread library's wake-up conditions, which are not steps of the semantic monad;
- the interpreter's driver and a launch's host-side setup, which are out of scope.

A `fence`, the interpreter's heap cap and the thread library's test of a fresh mutex or condition
variable have rows of their own. The table is not complete: the stack writes that note and drop a
`byval` copy and the request that marks a call's exit have no row.

# The access policy
%%%
tag := "from-fvm-the-access-policy"
%%%

LLVM checks some accesses against more than the memory: against the `memory(...)` effects of the
functions running, the `noalias` parameters of their _activations_ (an activation is one run of a
function, from its call to its return, {ref "glossary-a" (remote := "fvm")}[FVM's glossary]), the
bytes an `initializes` parameter has still to write, a `writable` argument's store-back and
`nofree` ({ref "attributes-the-effect-check"}[The effect check]). FVM has a place for such checks,
an _access policy_: a deterministic check of a _policy request_, such as an access or a free,
against state of the language's own, made before the memory's handler runs the operation the
check's answer selects
({ref "memory-layer-access-policies" (remote := "fvm")}[FVM's manual, "Access policies"]).
LLVM2Lean's checks form one policy, {name LLVM2Lean.IR.MemInst.pol}`pol`.

The reason is FVM's: inside the memory, every check that updates the policy's state would be an
operation that writes the memory, whose laws would be proved again, and LLVM's checks do update it,
recording in the activations' shadows what an access did.

The policy's state, {name LLVM2Lean.IR.MemInst.PolSt}`PolSt`, holds the running thread's activations
with their parameters' shadows, the pointers the environment holds, the next activation's
identifier, and a flag that says whether a pointer may carry a root, behind a lens disjoint from
the memory's. Its policy requests are the check of an environment access against the activations,
the effect check of an access by the module or a built-in, which contains that check, the effect
checks of a read and of an atomic or volatile write, a store-back's read, a free, the free of a
thread's stack, and an activation's exit, after which an `initializes` return that poisons bytes
makes one effect check per poisoned run, as a store through the argument, where no limit forbids
that write; where one does, the return is `unsupported` outside the policy
({ref "attributes-the-initializes-attribute"}[The `initializes` attribute]). Every refusal of the
policy is undefined behaviour.

The policy reads the memory through one _observer_: the fixed fields of the block a request names.
Those are in the global part, so a check reads no item that a proof could own, and a triple about
owned memory passes the check unchanged. LLVM2Lean's _ownership logic_, its own separation logic
over FVM's, keeps a triple across a check that the policy, at its current state, passes
({ref "ownership-the-effect-check-over-owned-memory"}[The effect check over owned memory]).

Some writes of the policy's state are not policy steps: noting a pointer the environment now
holds, after a `ptrtoint` or an external call's capture, and pushing an activation, binding its
parameters' roots and shadows, or popping one. A proof that carries a fact about the policy's state
across one needs it as a policy request, or, for a call, the ownership logic's call rule. The poison
that `dead_on_unwind` and `dead_on_return` leave is no policy step: the callee's exit reads the
bytes its activation's record holds as written through the argument, and writes the poison as an
operation of the memory.

# The OS library
%%%
tag := "from-fvm-the-os-library"
%%%

A system call runs against FVM's model of the kernel, its OS library
({ref "os" (remote := "fvm")}[FVM's manual, "Operating system"]): the kernel's state of a process,
x86-64 Linux's tier-1 calls as a table whose rows run as kernel critical sections, the runner of a
section, and the state as a memory model. The library knows nothing of LLVM. A language supplies
an instance that says where the state lives, how a section reaches the caller's memory, how the
environment answers, and what the trace records
({ref "os-what-a-language-supplies" (remote := "fvm")}[FVM's manual, "What a language supplies"]).
What the calls do for an LLVM program is in {ref "library-system-calls"}[System calls].

LLVM2Lean's instance, {name LLVM2Lean.IR.Sys.osOps}`Sys.osOps`, answers each of these:

- *The state* is a field of the semantic state beside the memory, reached through a request of the
  heap ({ref "memory-model-the-heaps-the-semantics-runs-over"}[The heaps the semantics runs over]),
  so that a heap that logs its accesses could log these too. A section's
  touches of the kernel's locations log nothing while only the main thread calls the kernel
  ({ref "library-only-the-main-thread-calls-the-kernel"}[Only the main thread calls the kernel]):
  there is no other thread for them to order.
- *The caller's memory* is read and written by the C library's byte reads and stores, under their
  access checks, so a buffer the call may not touch is undefined behaviour or `unsupported` as a
  library call's is. The raw entry copies as `llvm.memcpy` does instead, since its addresses are
  words.
- *The answers* come from the environment oracle, each built to fit its question
  ({ref "os-the-environments-answers" (remote := "fvm")}[FVM's manual, "The environment's
  answers"]), so the zero oracle gives a run in which the outside world refuses no call.
- *The trace* records the bytes exchanged with an outside stream as `out` and `inp` events, and
  nothing else of a call.

The OS state is also a second memory. FVM's library makes it a memory model with one block per
kernel object, whose one cell holds the object's contents
({ref "os-the-os-state-as-a-memory" (remote := "fvm")}[FVM's manual, "The OS state as a memory"]),
and FVM's `Memory.Product` joins two memory models of one state into one, through a lens onto both
({ref "memory-products" (remote := "fvm")}[FVM's manual, "Memory products"]). LLVM2Lean's lens onto
the OS state is disjoint from its lenses onto the memory and the heap, so the two pair into
{name LLVM2Lean.IR.MemInst.stOsL}`stOsL`, one lens onto the memory and the OS state together. A
local triple through the memory alone, of a program that keeps the OS state, is a local triple
through the pair ({name LLVM2Lean.IR.MemInst.LTriple.withOs}`LTriple.withOs`). So the proofs about
programs that make no system call need no change, and a contract of a system call owns the kernel
objects it touches beside the memory it reads ({ref "ownership-system-calls"}[System calls]).

# The Concurrency libraries
%%%
tag := "from-fvm-the-concurrency-libraries"
%%%

For threads, LLVM2Lean supplies what FVM's Concurrency and Memory libraries ask. Four of FVM's
notions carry the rest of this part:

- a _pool_ runs a program's threads, one step of one thread at a time, each running the _pool
  program_ ({ref "pool-layer-a-frame-semantics-as-a-pool-program" (remote := "fvm")}[FVM's manual,
  "A frame semantics as a pool program"]);
- a _graph model_ judges a run by the graph of its memory accesses and the relations between them
  ({ref "graphs-and-models-graph-models" (remote := "fvm")}[FVM's manual, "Graph models"]);
- a _binding_ runs the program over a memory that leaves each read's value to an oracle's guess,
  which the model then accepts or rejects; a _byte binding_ does so byte by byte, one event per byte
  of an access ({ref "bindings-byte-bindings" (remote := "fvm")}[FVM's manual, "Byte bindings"]);
- a run is judged _whole_ when its graph is judged once the run ends, and _in order_ when the graph
  of each prefix is judged as the run goes; a bridge is a theorem that undefined behaviour
  reported of a whole run is reported in order too, so that a proof that follows the run step by
  step carries over ({ref "bindings-from-whole-runs-to-runs-in-order" (remote := "fvm")}[FVM's
  manual, "From whole runs to runs in order"]).

The table gives LLVM2Lean's choices and their reasons, each explained in
{ref "threads"}[Threads and GPU launches] or {ref "memory-model"}[The memory model and atomic
orderings]. SC is sequential consistency; RC11, the repaired form of C11's model from the
literature; _coherence-only_, RC11 without its ban on load buffering.

:::table +header
*
  * FVM asks for
  * LLVM2Lean supplies
  * why
*
  * a pool program
  * each thread runs LLVM's machine, with the thread library's steps
  * a thread runs the same functions as a program without threads
    ({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program])
*
  * the classes of the access modes
  * the classes of LLVM's orderings, as another thread sees the mode
  * {ref "from-fvm-access-modes-for-the-model-library"}[Access modes for the model library]
*
  * the labels of accesses
  * the byte binding's labels at LLVM's modes, blocks and bytes
  * LangRef reads memory byte by byte
    ({ref "from-fvm-execution-graphs-and-access-labels"}[Execution graphs and access labels])
*
  * a race rule
  * LangRef's, with poison for its `undef`: a read in a data race returns poison in each byte
  * LLVM2Lean reads `undef` as poison
    ({ref "memory-model-a-racing-read-is-poison"}[A racing read is poison])
*
  * a graph model
  * coherence-only under C++20's release sequences by default; SC and RC11 beside it
  * the only choice that reports at least LangRef's undefined behaviour: SC and RC11 drop runs
    LangRef allows ({ref "memory-model-llvms-default-model"}[LLVM's default model])
*
  * what follows a thread's undefined behaviour
  * in the judgement of whole runs, letter-first: the thread makes no further move and the others
    go on; a pool program's run ends there
  * the closest reading to LangRef's text
    ({ref "memory-model-what-follows-undefined-behaviour"}[What follows undefined behaviour])
*
  * the conditions of the bridges
  * one proved, that each thread reads its oracles at its own counters; the others stated; none
    applies under the race rule
  * {ref "memory-model-from-whole-runs-to-in-order-runs"}[From whole runs to in-order runs]
*
  * the synchronisation objects' layout, accesses and errors
  * glibc's on x86-64, and the atomic instructions the protocols execute
  * {ref "threads-mutexes-condition-variables-and-one-time-initialisation"}[Mutexes, condition
    variables and one-time initialisation]
*
  * a launch's host and its barriers
  * a strict barrier per thread group, keeping exit order
  * PTX's `.aligned` barrier ({ref "from-fvm-barriers-and-a-threads-exit"}[Barriers and a thread's
    exit])
:::

## Access modes for the model library
%%%
tag := "from-fvm-access-modes-for-the-model-library"
%%%

A graph model reads a language's access modes only through _classifiers_, the type class
{name FVM.Concurrency.ModeClass}`ModeClass`
({ref "graphs-and-models-access-modes" (remote := "fvm")}[FVM's manual, "Access modes"]). Four of
them have no default: whether a mode is atomic, releasing, acquiring, sequentially consistent.
LLVM2Lean reads all four off the mode as another thread sees it,
{name LLVM2Lean.IR.AccMode.across}`AccMode.across`: an ordering at the system scope is itself,
atomic and classed as the ordering of C11, the memory model of the 2011 C and C++ standards, that
it stands for, and every other mode a plain access. That is exact for the `singlethread`
fences that reach the models, which synchronise only within their thread; `singlethread` accesses,
which would race as plain ones, and target scopes, which no model LLVM2Lean binds reads, are
refused where they would matter
({ref "memory-model-synchronisation-scopes-and-unordered"}[Synchronisation scopes and
`unordered`]).

```lean
#guard FVM.Concurrency.ModeClass.rel (AccMode.atom .release .system)
#guard !FVM.Concurrency.ModeClass.rel (AccMode.atom .release .singleThread)
#guard FVM.Concurrency.ModeClass.atomic (AccMode.atom .unordered .system)
```

The same `release` ordering releases at the system scope and not at `singlethread`. The last line
shows `unordered` atomic, as every ordering at that scope is: judged as plain, two `unordered`
accesses would race where LangRef says they do not. The models then give it `monotonic`'s
coherence, which LangRef denies it, so where a model would judge it, on the heaps that log, poison
or guess in a module that spawns and in a GPU launch's runs, it is
{name FVM.Memory.ErrKind.unsupported}`unsupported`
({ref "memory-model-synchronisation-scopes-and-unordered"}[Synchronisation scopes and
`unordered`]).

The other classifiers keep FVM's defaults: only atomic accesses are untorn, and no two of LLVM's
modes are _apart_, a pair whose accesses do not act atomically together even when both are atomic.
Apartness enters at the byte binding: each byte of an access gets a _byte mode_ that keeps the
access's mode and its _extent_, the bytes it covers, and byte modes of different extents are apart
({ref "graphs-and-models-accesses-wider-than-a-location" (remote := "fvm")}[FVM's manual,
"Accesses wider than a location"]). Two atomic accesses of different extents to overlapping bytes
thus never synchronise, and race when happens-before orders neither, as LangRef says.

## Execution graphs and access labels
%%%
tag := "from-fvm-execution-graphs-and-access-labels"
%%%

A graph model judges the graph of a run's events, each with a _label_ that gives its kind, mode,
location and values ({ref "graphs-and-models-events-and-graphs" (remote := "fvm")}[FVM's manual,
"Events and graphs"]). LLVM2Lean's labels are the byte binding's, at LLVM's modes, blocks and
bytes: each access instruction that runs gives a read, a write or an update with the bytes it read
and wrote, and a fence a fence label ({name LLVM2Lean.IR.Inst.label?}`Inst.label?`). The pool
records in the graph the order that spawns, joins and barriers put on a run; LLVM2Lean picks only
the kind of a thread's drop at a barrier ({ref "from-fvm-barriers-and-a-threads-exit"}[Barriers and
a thread's exit]).

FVM's other route to a graph, a type class that lists the accesses of each memory operation
({name FVM.Concurrency.MemEvents}`MemEvents`), is unused. A binding builds the graph from the log of
its own memory, so the accesses need not be listed apart: LLVM2Lean's graphs come through the
binding, or, for a proof in the pool logic, through each step's logged accesses. What the labels say
of LLVM's accesses is in {ref "memory-model-accesses-as-labels"}[Accesses as labels].

## Oracles read at a thread's own counters
%%%
tag := "from-fvm-oracles-read-at-a-threads-own-counters"
%%%

A _report_ is a judgement's finding that a run reaches undefined behaviour. One bridge, for SC and
RC11 without the race rule, moves a report on a whole run to a run in order at a _re-labelled
oracle_, whose answers are the whole run's, indexed anew
({ref "pool-layer-re-labelled-oracles" (remote := "fvm")}[FVM's manual, "Re-labelled oracles"]).
Among the move's conditions is that the moves' oracles assemble into one oracle of the pool, which
FVM proves of a program whose threads each read their oracles at counters of their own: a thread's
answers then do not depend on how the other threads' steps interleave with its own
({ref "pool-layer-oracles-read-at-a-threads-own-counters" (remote := "fvm")}[FVM's manual, "Oracles
read at a thread's own counters"]).

A thread's _control_ is what it is about to run: a state of LLVM's machine, a step of a call into
the thread library, or, for the main thread, the _setup_ that initialises the module. LLVM2Lean
proves that its thread program reads at its own counters on the controls its runs reach, over
every heap whose own requests do, {name LLVM2Lean.IR.tprogG_tickLocalOn}`tprogG_tickLocalOn`, by
one induction over the semantics. Not on every control
({name LLVM2Lean.IR.tprogG_not_tickLocal}`tprogG_not_tickLocal`): a setup may be any computation
and read its oracle anywhere, but the start's setup reads at its counters, and no step starts
another.

## Data races and DRF-SC
%%%
tag := "from-fvm-data-races-and-drf-sc"
%%%

_DRF-SC_ says that a program whose sequentially consistent runs have no data race has no other
runs, so a proof about a well-synchronised program never meets the weak model. FVM's byte binding
gives it in two steps, race freedom from a proof in the pool logic, FVM's program logic for a pool
({ref "pool-logic" (remote := "fvm")}[the pool logic]), and sequential consistency from race
freedom
({ref "bindings-from-the-pool-logic-to-drf-sc" (remote := "fvm")}[FVM's manual, "From the pool
logic to DRF-SC"]). LLVM2Lean exports FVM's theorems for its byte labels,
{name FVM.Memory.Binding.race_free_bytes}`race_free_bytes` and
{name FVM.Memory.Binding.drf_sc_bytes}`drf_sc_bytes` among them. Race freedom holds of a program:

- proved with the pool logic's guard discipline;
- whose atomic accesses to each byte all have one extent, as a mutex's lock word has, taken by
  `i32` compare-exchanges and released by `i32` exchanges;
- whose runs never reuse a byte's storage.

The step to sequential consistency asks more of each graph: that every synchronising event be
sequentially consistent and no two atomic bytes of different extents sit at one cell; and of the
program, that its runs realise the SC graphs, which no theorem gives. The tests apply the
chain to LLVM's own mutex, in a counter that several threads increment: race freedom holds of its
runs, but the step to sequential consistency does not reach them, since the mutex takes and gives
back its lock with `acquire` and `release`.

Nor does it reach the allocator's synchronisation, a `free`'s release and the acquire of the
allocation that reuses its block. The byte that marks a heap block's end is written once, so its
atomic accesses are ordered in every well-formed graph; restating the step for such bytes, which
would let the allocator through, is open.
At LLVM's default model the step holds on one graph, under a condition on updates that read no
write ({name LLVM2Lean.IR.llvmDrfScNoTear}`llvmDrfScNoTear`;
{ref "memory-model-llvms-default-model"}[LLVM's default model]).

## Barriers and a thread's exit
%%%
tag := "from-fvm-barriers-and-a-threads-exit"
%%%

A GPU launch gives each thread group one barrier of FVM's pool
({ref "pool-layer-barriers" (remote := "fvm")}[FVM's manual, "Barriers"]), created by the host of
FVM's GPU kit, {name FVM.GpuKit.hostCreate}`hostCreate`, which takes both choices below as
arguments, with no default: LLVM2Lean asks a strict barrier that keeps exit order. _Strict_: the
arrivals of one phase carry the same key, the barrier's dynamic instance
({ref "threads-barriers"}[Barriers]). _Keeping exit order_: a member's end in a phase others wait
at, or an arrival after it, is a fault, undefined behaviour ({ref "from-fvm-outcome-kinds"}[Outcome
kinds] gives the reason).

When a launched thread's kernel returns, the thread drops out of its group's barrier, and the drop
is of kind {name FVM.Concurrency.DropKind.unsync}`unsync`: it lets the phase stop waiting for the
thread and orders nothing, so the run's graph has no edge from it
({ref "graphs-and-models-the-causal-order" (remote := "fvm")}[FVM's manual, "The causal order"]).
PTX releases a barrier that waits only on exited threads (PTX ISA 9.5, §9.7.14.7), and LLVM2Lean
reads that release as a guarantee of progress only: an edge from the exit would order accesses that
PTX leaves unordered.

# Progress
%%%
tag := "from-fvm-progress"
%%%

FVM's theory of progress judges the runs of an _event step_, a step that emits the events a run
shows to the outside ({ref "trace-layer-event-steps" (remote := "fvm")}[FVM's manual, "Event
steps"]), against the activations that owe progress or a return
({ref "trace-layer-activations-that-owe-progress" (remote := "fvm")}[FVM's manual, "Activations
that owe progress"]). LLVM2Lean's choices, explained in {ref "progress"}[Termination and progress]:

- *Events*: the return of a call to an external function whose `memory(...)` lets it write; a
  `sideeffect`, which `llvm.sideeffect` and every volatile access the semantics runs emit; output
  to a file descriptor, and input from one connected outside the program.
- *Who owes progress*: an activation whose function or call site is `mustprogress` or `willreturn`;
  a `willreturn` activation also owes a return.
- *Who excuses*: a callee that does not owe progress and never returns _excuses_ its caller, as
  LangRef says of a `mustprogress` function that calls one
  ({ref "trace-layer-excuses" (remote := "fvm")}[FVM's manual, "Excuses"]).
- *Progress without an event*: an atomic access or a fence emits nothing, yet some of them count.

LangRef leaves two of these open, and each is read two ways: which callees excuse, and which silent
steps count. The _literal_ reading takes the narrow answer to both and finds more undefined
behaviour: only the direct callee excuses, and only an atomic access that may synchronise counts,
no fence ({name LLVM2Lean.IR.progAt}`progAt`). The _transitive_ reading takes the wide one: any
callee deeper in the chain excuses, and every atomic access and fence counts, as does a call of a
built-in that may synchronise, the allocation functions excepted
({ref "progress-what-counts-as-progress"}[What counts as progress]).

{name LLVM2Lean.IR.SafeCallAt}`SafeCallAt`, the safety claim before the alias metadata's judgement,
is FVM's _safe run_ at the LLVM instance under the literal reading
({ref "effects-layer-safe-runs" (remote := "fvm")}[FVM's manual, "Safe runs"]), since that reading
finds every undefined behaviour any reading finds: safety under it holds under each. LLVM2Lean adds
LLVM's rule for loops whose latch carries `llvm.loop.mustprogress`
({name LLVM2Lean.IR.safeCallAt_iff}`safeCallAt_iff`), which binds one loop of an activation. FVM's
safe run has a parameter for such a region, but LLVM2Lean takes it at its default, the whole
activation, and states the loop rule with its own definitions
({ref "progress-loops-that-owe-progress"}[Loops that owe progress]).

## Each frame step terminates
%%%
tag := "from-fvm-each-frame-step-terminates"
%%%

FVM states three rules for a frame semantics; the machine layer's theorems hold of any frame
semantics, and the rules make them say what a language needs
({ref "machine-layer-three-rules-for-a-frame-semantics" (remote := "fvm")}[FVM's manual, "Three
rules for a frame semantics"]). LLVM's keeps rule 1, one frame semantics per setting, since its
budget is a field of the configuration it takes as an argument, and rule 3, a basic block entered
only at its start and a call resumed after itself
({ref "semantics-a-jump-enters-its-block-at-the-start"}[A jump enters its basic block at the
start]). Rule 2 asks that the primitives neither call nor loop, and FVM's theorems about runs assume
only the part of it they use: the primitives never diverge, at every oracle
({ref "effects-layer-primitives-that-never-diverge-at-every-oracle" (remote := "fvm")}[FVM's manual,
"Primitives that never diverge at every oracle"]). LLVM's meets that part for every module and
configuration, {name LLVM2Lean.IR.sem_total}`sem_total`, so FVM's theorems about runs hold of its
machine at every oracle ({ref "semantics-the-explicit-stack-machine"}[The explicit-stack machine]).

A primitive makes no call: it returns the call to
the machine, which pushes the callee's frame. Nor does it use {name FVM.iter}`iter`,
`partial_fixpoint` or {name FVM.Stuck.stuck}`stuck`, through which a definition in the semantic
monad diverges. Its `for` loops break the letter of rule 2, but they always end, as its structural
recursion does, so the primitives meet the part of the rule that FVM's theorems use
({ref "trace-layer-loop-free-primitives" (remote := "fvm")}[FVM's manual, "Loop-free
primitives"]).

The proof is one lemma per definition that runs in the monad, each by unfolding and a tactic that
walks it. The same lemmas show that without a stack
budget no step raises `stackOverflow`, since only a charge of the stack raises it and a charge with
no budget never fails; so no run ends in it
({name LLVM2Lean.IR.not_haltsOverflow}`not_haltsOverflow`,
{ref "progress-the-stack-never-runs-out"}[The stack never runs out]).

# The proof kit's generic half
%%%
tag := "from-fvm-the-proof-kits-generic-half"
%%%

One of LLVM2Lean's two proof kits is not about LLVM. ProofKit, the Lake library whose modules are
under `LLVM2Lean.ProofKit`, imports only Lean's own libraries and FVM's core: its tactics, commands
and lemmas serve sequential proofs over any frame semantics in FVM's semantic monad. The library
`LLVM2Lean` never imports it; only LLVMKit, the two kits' tests, the case studies and this manual
do. The other, about LLVM's own memory, values and calls, is LLVMKit,
the Lake library whose modules are under `LLVM2Lean.Kit`, which imports it; both are explained in
{ref "kits"}[The proof kits].

# The frame wrappers
%%%
tag := "from-fvm-the-frame-wrappers"
%%%

FrameWrap, the Lake library whose modules are under `LLVM2Lean.FrameWrap`, is written in FVM's
terms. It holds `withJump F H`, a wrapper of a frame
semantics for jumps that leave several frames at once. A frame carries its activation's records
beside it, a result may be a jump in flight, and a call that names a jump primitive runs in the
calling activation. When no call names a primitive and the bookkeeping before each frame step leaves
a new activation's jump state as it is, the wrapped call is the plain call with its
result on the left (`callBig_withJump_noPrim`). On a part of the semantics that reaches no
primitive, the two refine each other frame-wise. A records layer compiles jumps through buffers to
the wrapper's hooks, and a step simulation carries FVM's progress claims through it.
It also holds `withEntry F I`, a wrapper for calls the environment pushes above the frame on top
before one of its steps, whose primitives run as frames of the wrapper's own. When it never
enters and names no primitive, the wrapped call is the plain call (`callBig_withEntry_never`). On
states where it enters nothing, which the plain semantics keeps, for a part of the semantics whose
calls reach no primitive and whose steps are relocatable, the two refine each other frame-wise, and
the step simulation holds from those states.

Like ProofKit, FrameWrap imports only Lean's own libraries and FVM's core, and names no LLVM
notion. Unlike ProofKit, the library `LLVM2Lean` may import it. Its tests run on a toy of their
own.

# Coverage and choices
%%%
tag := "from-fvm-coverage-and-readings"
%%%

This chapter covers no section of LangRef; its coverage is FVM's parameters, each supplied, set or
left at FVM's default:

:::table +header
*
  * FVM's parameter
  * LLVM2Lean
  * section
*
  * the frame semantics; the oracle's counters
  * supplied
  * {ref "from-fvm-theorems-about-runs-at-one-oracle"}[Theorems about runs at one oracle]
*
  * the error classifier
  * supplied, one for every part
  * {ref "from-fvm-outcome-kinds"}[Outcome kinds]
*
  * the kinds of a pool's own faults
  * set: every barrier fault `ub`; a join fault at FVM's default, `ub`
  * {ref "from-fvm-outcome-kinds"}[Outcome kinds]
*
  * the memory model, its three laws, its lens
  * supplied, over LLVM's memory unchanged
  * {ref "from-fvm-the-memory-as-an-instance-of-the-generic-layer"}[The memory as an instance of
    the generic layer]
*
  * the thread's state and the lowering to the shared part
  * supplied
  * {ref "from-fvm-a-stack-per-thread-over-a-shared-heap"}[A stack per thread beside the shared
    part]
*
  * the access policy
  * supplied; some writes of its state are outside it
  * {ref "from-fvm-the-access-policy"}[The access policy]
*
  * the classifiers of access modes
  * four set, the others at FVM's defaults
  * {ref "from-fvm-access-modes-for-the-model-library"}[Access modes for the model library]
*
  * the accesses of memory operations (`MemEvents`)
  * not supplied: the graphs come through the binding
  * {ref "from-fvm-execution-graphs-and-access-labels"}[Execution graphs and access labels]
*
  * the pool program, the race rule, the synchronisation objects, the GPU kit
  * supplied
  * {ref "from-fvm-the-concurrency-libraries"}[The Concurrency libraries]
*
  * the progress parameters
  * supplied, with LLVM's own rule for loops
  * {ref "from-fvm-progress"}[Progress]
:::

Where FVM leaves a choice open and LangRef does not settle it, LLVM2Lean made these choices:

- a cut run is `exhausted`: not the program's run, nor an end it asks for
  ({ref "from-fvm-outcome-kinds"}[Outcome kinds]);
- every barrier fault is undefined behaviour, since every thread of a group must reach PTX's
  `.aligned` barrier ({ref "from-fvm-outcome-kinds"}[Outcome kinds]);
- a launched thread's exit is a drop that orders nothing, since PTX releases a barrier on exited
  threads for progress only ({ref "from-fvm-barriers-and-a-threads-exit"}[Barriers and a thread's
  exit]);
- the safety claim judges `mustprogress` under the literal reading, which finds every undefined
  behaviour that any reading finds ({ref "from-fvm-progress"}[Progress]).

LangRef's own readings are in {ref "readings"}[Readings of LangRef], and what the semantics does
not give in {ref "limits"}[Limits].

```lean -show
end LLVM2LeanManual.FromFVM
```
