import VersoManual
import FVMManual.Libraries.IEEEFloat
import FVMManual.Libraries.FrontendKit
import FVMManual.Libraries.TestKit
import FVMManual.Libraries.Concurrency
import FVMManual.Libraries.Memory
import FVMManual.Libraries.SyncObjects
import FVMManual.Libraries.GpuKit
import FVMManual.Libraries.OS

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "Libraries" =>
%%%
tag := "libraries"
%%%

A _library_ is a part of FVM that a language built on FVM need not use; the {ref "core"}[core] is
what every such language uses. FVM is for low-level languages, whose semantics always have a memory,
so the memory layer is part of the core. A sequential language uses no concurrency, so the execution
graphs and the graph models that judge them, the pool of threads, its program logic and the graph
read off its runs are libraries. So are a floating-point arithmetic, a front end's toolkit, the kit
of a compiled test runner, a weak memory model, a pass that finds a run's races, the binding of a
model to a language's runs, synchronisation objects, a GPU kernel's launch and the operating system
under a process. A
library builds on some of the core's layers, on earlier libraries, or on none, and the core's
theorems never depend on one.

Each library has its own root module, its own tests and a chapter in this part, which two libraries
close to each other may share; the chapter's opening names the core's layers and the libraries it
builds on. A library with experiments against an outside reference also has a _validation_
({ref "maintaining-tests-and-validation"}[Tests and validation]). The libraries, in the order of
their chapters, with what each may import itself; a library also builds on what the libraries it
imports build on, so one whose row names no layer of the core may still use the core through them:

:::table +header
*
  * library
  * gives
  * the core's layers
  * other libraries
*
  * {ref "ieee-float"}[IEEE floating point], `IEEEFloat`
  * IEEE 754 binary arithmetic in every rounding mode, with the exception flags
  * none
  * none
*
  * {ref "frontend-kit"}[The front-end toolkit], `FrontendKit`
  * for a front end that checks a program before giving it a meaning: a digest that names a program
    text, the dominators and loops of a control-flow graph, a checking monad, programs handed
    to a proof file as literals, and facts about literal tables checked by the kernel
    (provisional)
  * none
  * none
*
  * {ref "test-kit"}[The test kit], `TestKit`
  * for a package's heavy checks, a compiled runner that runs them with a time for each: a check
    as a value with a place, the driver of the runner, `#guard_case`, which turns a `#guard` into
    such a check in place, and a lint of the runner's imports; provisional
  * none
  * none
*
  * {ref "graphs-and-models"}[Graphs and models], `Concurrency.Graph`, in the group
    {ref "concurrency-libraries"}[Concurrency libraries]
  * execution graphs: each thread's events in order, the write each read takes its value from, the
    order of the writes to each location, program order across threads, and the causal edges, the
    order every run puts on events that order nothing; what a graph model is, and which of the
    graphs it accepts can be built one event at a time
  * up to the {ref "trace-layer"}[trace layer]
  * none
*
  * {ref "graphs-and-models"}[Graphs and models], `Concurrency.Model`, in the group
    {ref "concurrency-libraries"}[Concurrency libraries]
  * the type class of access modes, graph models written in a relational language, sequential
    consistency, the causal axiom that every model of the libraries carries, the checks and the
    lift for accesses wider than a location, no tearing in coherence among the checks, and the
    extension of a consistent graph that judging a run in order needs
  * none
  * `Concurrency.Graph`
*
  * {ref "pool-layer"}[The pool], `Concurrency.Pool`, in the group
    {ref "concurrency-libraries"}[Concurrency libraries]
  * threads over one shared memory: their interleaved runs, models of runs, what follows undefined
    behaviour and the exact verdict over the readings of what a faulting move did, re-orderings of
    runs, also those that keep the order of each facet of a thread (its own entry, or the claim to
    join or detach it) rather than of each thread, barriers, and a run that compiled code updates
    in place
  * up to the {ref "memory-layer"}[memory layer]
  * `Concurrency.Graph`, for how a drop, an arrival or a spawn synchronises
*
  * {ref "pool-logic"}[The pool logic], `Concurrency.PoolLogic`, in the group
    {ref "concurrency-libraries"}[Concurrency libraries]
  * a program logic for the pool's threads, proved adequate once for any number of threads, also
    for threads that meet at barriers, at rendezvous or at both
  * up to the {ref "memory-layer"}[memory layer]
  * `Concurrency.Pool`
*
  * {ref "pool-graph"}[The graph of a pool run], `Concurrency.PoolGraph`, in the group
    {ref "concurrency-libraries"}[Concurrency libraries]
  * the graph read off a pool run, whose causal edges go forward in the run, graph models as models
    of runs, and when checking the model at each step loses no consistent graph and admits no
    inconsistent one, for labelled runs; for the pool's own runs, that a run passes the check at
    every prefix exactly when its graph is well formed and consistent and its order follows program
    order and reads-from (that the pool loses no consistent graph is not proved)
  * up to the {ref "memory-layer"}[memory layer]
  * `Concurrency.Graph`, `Concurrency.Pool`
*
  * {ref "graph-models"}[Weak memory models], `Memory.WeakModels`, in the group
    {ref "memory-libraries"}[Memory libraries]
  * four models that allow outcomes that no interleaving of the threads gives: RC11 ("repaired
    C11") and coherence-only, for the atomic accesses of C and C++, RVWMO (RISC-V weak memory
    ordering), for the RISC-V instruction set, and TSO (total store order), for x86 processors and
    RISC-V processors with the Ztso extension; the orderings of C11, the 2011 standards of C and
    C++; a suite of litmus tests
  * none
  * `Concurrency.Graph`, `Concurrency.Model`
*
  * {ref "races"}[Races along a run], `Memory.Races`, in the group
    {ref "memory-libraries"}[Memory libraries]
  * the clock pass, which computes a happens-before along a pool run one event at a time, and the
    races it finds; tested, not proved
  * none
  * `Concurrency.Model`, for the type class of access modes; `Concurrency.Pool`, for the pool's
    events
*
  * {ref "bindings"}[Bindings], `Memory.Binding`, in the group
    {ref "memory-libraries"}[Memory libraries]
  * the binding of a graph model to a language's runs: what a program does under it, on whole runs
    or in order, and the bridge from the first to the second: proved for programs that request no
    barrier and no rendezvous and start with one thread, whose runs are closed under re-orderings
    that keep each facet's order, under a truncation-exact model that reads only events and a
    binding that gives distinct threads distinct model threads; and for runs that create barriers or
    rendezvous only under conditions on the run that the pool's runs are not all proved to meet;
    what a race does as one parameter, the DRF-SC theorems, race freedom from a proof in the pool
    logic, the safety of a program from a proof over its sequential memory, and the exact safety
    judgement over the readings of what a faulting move did, which every proof of safety gives
  * up to the {ref "memory-layer"}[memory layer]
  * `Concurrency.Graph`, `Concurrency.Model`, `Concurrency.Pool`, `Concurrency.PoolLogic`,
    `Concurrency.PoolGraph`, `Memory.WeakModels`
*
  * {ref "memory-products"}[Memory products], `Memory.Product`, in the group
    {ref "memory-libraries"}[Memory libraries]
  * one lens onto two disjoint components of a language state, the product of two memory models
    with its laws, and local triples lifted from one memory to the pair; provisional
  * up to the {ref "memory-layer"}[memory layer]
  * none
*
  * {ref "sync-objects"}[Synchronisation objects], `SyncObjects`
  * the mutex, the condition variable, the one-time-initialisation guard and the wait queue, as
    protocols over a language's atomic operations, and for the wait queue over its queue
    operations too; a registry of initialised objects for the misuses that their words cannot
    show; and C's and C++'s rule for reusing heap storage
  * up to the {ref "memory-layer"}[memory layer]
  * `Concurrency.Pool`, `Concurrency.PoolLogic`; `Memory.WeakModels`, for C11's orderings;
    `Memory.Races`, for the clock pass, which orders the wait queue's events by its ghost updates;
    `Memory.Binding`, for its judgement of address reuse
*
  * {ref "gpu-kit"}[GPU kernel launches], `GpuKit`
  * the language-free half of a GPU kernel's launch: a launch's geometry and its threads' places, a
    launched thread's bookkeeping of its barriers and rendezvous and the key of an arrival, the
    host's launch skeleton, and the launch rule, which proves a launch run by the library's host
    program free of barrier, rendezvous and join faults from a specification of its threads and a
    protocol per barrier and rendezvous
  * none
  * `Concurrency.Graph`, `Concurrency.Model`, `Concurrency.Pool`, `Concurrency.PoolGraph`,
    `Concurrency.PoolLogic`
*
  * {ref "os"}[Operating system], `OS`
  * the kernel's state of a process, the kernel locations at which Linux's code orders the system
    calls of two threads and how a call touches each, the environment's answers, a kernel critical
    section's specification and its runner, and the OS state as a memory model; provisional
  * up to the {ref "memory-layer"}[memory layer]
  * `Concurrency.Pool`, for thread ids; `Memory.WeakModels`, for C11's orderings; `SyncObjects`,
    for the wait queue's state
:::

Three rules keep the libraries apart from the core and from one another:

- the core never imports a library, so every layer builds and is checked without the libraries;
- a library imports the core's layers only up to the one its row names, and only the libraries its
  row names, each before it in the table, so that the table orders the libraries as the layers
  order the core;
- a library's tests and its validation may also import the core's tests of those layers and the
  tests of those libraries, and its tests a library that they compare it with or join it to, which
  the library itself does not import: those of `Memory.Races` import `Memory.WeakModels`, those of
  `OS` import `Memory.Product`.

Libraries on one subject form a group, with a sub-part of this part and a folder of the code. The
layer gate, `scripts/layers.py`, enforces the rules: it checks every import against the layers and
against its own table of the libraries, which this table follows.
{ref "maintaining-libraries-and-imports"}[Libraries and imports] says how, and what a new library
changes.

{include 0 FVMManual.Libraries.IEEEFloat}

{include 0 FVMManual.Libraries.FrontendKit}

{include 0 FVMManual.Libraries.TestKit}

{include 0 FVMManual.Libraries.Concurrency}

{include 0 FVMManual.Libraries.Memory}

{include 0 FVMManual.Libraries.SyncObjects}

{include 0 FVMManual.Libraries.GpuKit}

{include 0 FVMManual.Libraries.OS}
