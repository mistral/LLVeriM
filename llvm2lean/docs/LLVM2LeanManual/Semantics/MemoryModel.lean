import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The memory model and atomic orderings" =>
%%%
tag := "memory-model"
%%%

When threads share memory, LangRef says what a read returns axiomatically, as the C++ memory model
does (LangRef `c46feed`, "Memory Model for Concurrent Operations"). Every read may in principle see
every write to its bytes, and constraints over a _happens-before_ order cut down the writes a read
may see.
Happens-before contains each thread's program order and the synchronisation that thread creation,
joins, locks and atomic instructions add.

Two accesses to overlapping bytes, one of them a write, form a data race when happens-before orders
neither, unless both are atomic accesses of exactly the same bytes that meet their `syncscope`'s
requirements. A byte of a read that a race involves returns `undef`, a value that may differ at each
use, which LLVM2Lean reads as poison, the value below every other
({ref "types-and-values-undef"}[Undef], {ref "types-and-values-poison"}[Poison]). The atomic
orderings, from `monotonic` to `seq_cst`, decide which atomic accesses synchronise; `Atomics.md`
relates them to the atomics of C11 and C++11, whose model C++20 specifies. The field calls such
definitions weak memory models.

That definition is about whole executions, not steps: whether a read races can depend on a write
that comes later in the run, so a machine that runs one step at a time cannot apply it as it goes.
LLVM2Lean keeps the sequential machine of the earlier chapters and moves the judgement into the
memory. Each thread runs the same step over a memory that records every access it makes, and a graph
model, which judges a run by the graph of its accesses and the relations between them, from FVM's
library {ref "graph-models" (remote := "fvm")}[Weak memory models], judges the record of the whole
run. Safety of a threaded program is then a judgement over every run that any guess of the memory's
answers and any schedule allow. The interpreter's ordinary run is one sequentially consistent
interleaving without LangRef's rule; its `--race-rule` samples one schedule's run under the rule.

The status words are those of {ref "semantics-runs-and-outcomes"}[Runs and outcomes]. One thread's
instructions are the subject of {ref "memory-access"}[Memory access and addressing operations].
This chapter borrows from {ref "threads"}[Threads and GPU launches] the pool that interleaves the
threads, its schedules, GPU launches and the module tests, such as whether a module spawns,
which {ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program] tabulates.

```lean -show
namespace LLVM2LeanManual.MemoryModel
open LLVM2Lean LLVM2Lean.IR LLVM2Lean.Frontend FVM
```

*Running example: a flag of another size.* A thread stores 1 to `@x`, then stores 1 to the `i32`
flag `@f` with `release`; `main` reads the flag's low byte with an `i8` `acquire` load (the byte at
`@f` on x86-64) and, if it reads 1, loads `@x`. It is message passing, and recurs in
{ref "memory-model-tearing-mixed-sizes-and-scopes"}[Tearing mixed sizes and scopes],
{ref "memory-model-a-racing-read-is-poison"}[A racing read is poison] and
{ref "memory-model-sampling-runs-under-the-race-rule"}[Sampling runs under the race rule], which
show that its branch is undefined.

```lean
def mixedMp : String := "
@x = global i32 0, align 4
@f = global i32 0, align 4

define ptr @t(ptr %a) {
entry:
  store i32 1, ptr @x, align 4
  store atomic i32 1, ptr @f release, align 4
  ret ptr null
}

define i32 @main() {
entry:
  %th = alloca i64, align 8
  %r = call i32 @pthread_create(ptr %th, ptr null, ptr @t, ptr null)
  %v = load atomic i8, ptr @f acquire, align 1
  %c = icmp eq i8 %v, 1
  br i1 %c, label %rd, label %end
rd:
  %y = load i32, ptr @x, align 4
  br label %end
end:
  %h = load i64, ptr %th, align 8
  %j = call i32 @pthread_join(i64 %h, ptr null)
  ret i32 0
}

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)"
```

# The heaps the semantics runs over
%%%
tag := "memory-model-the-heaps-the-semantics-runs-over"
%%%

A memory model must see every access, and a proof about one thread must not have to. LLVM2Lean
serves both with one semantics whose state and step are generic in the heap they run over. Almost
every place where the semantics reads or writes memory issues a request to the heap through one type
class, {name LLVM2Lean.IR.LHeap}`LHeap`, whose operation answers a request inside the semantic
monad, so that a heap may draw its answer from an oracle ({ref "semantics-oracles"}[Oracles]), or
record the access before it fails. The exceptions are the
thread's stack, read and written through a lens, an interim reader of blocks for the checks of
attributes, the thread library's wake-up conditions, and the steps that need the whole memory.

A request ({name LLVM2Lean.IR.CReq}`CReq`) is a _content request_, which reads or writes bytes, or a
_record request_, which reads or writes what is kept of a block besides its bytes. The content
requests are the accesses, a `load`, a `store`, a read-modify-write and a `fence`, and the steps
that move bytes in bulk, such as a copy, a `memset` or a C string's read. The record requests read a
block's fixed fields (address, size, alignment, kind and a few more) and its liveness, make or end
blocks, and keep the marks of activations, of the memory frames a `tail` call hides
({ref "calls-tail-calls"}[Tail calls]) and of escapes. Each request carries what another heap needs,
such as an access's ordering and scope.

Over the whole memory, the heap of sequential runs, answering a request runs the code that the
issuing site would run on its own ({name LLVM2Lean.IR.memAccess}`memAccess`): by `rfl` for one
request, and by an equation of its own for a site that combines several. So every sequential theorem
keeps its statement. The alternative, a flag in the configuration a run starts with that switched
each access site to concurrent code, would have made each sequential theorem a statement about one
value of the flag. Four heaps answer the requests:

:::table +header
*
  * heap
  * what it holds
  * what uses it
*
  * the whole memory
  * the blocks and their bytes; a request is its site's own code
  * the interpreter, evaluation in the kernel, every sequential proof
*
  * the logging heap
  * the whole memory, and a log of its requests' accesses with their labels
  * finding the races of one interleaving of the threads
*
  * the poisoning heap
  * the logging heap, with the reads it must make read poison
  * the interpreter's runs in which racing reads read poison
*
  * the guessing heap
  * the log alone; each read takes its bytes, and the write they come from, from an oracle
  * judging runs by a memory model, and the safety claim
:::

A run of the logging heap is _sequentially consistent_: one interleaving of the threads' accesses,
each read seeing the last write before it. This is the model of Lamport's 1979 paper on
multiprocessors, SC for short
({ref "graphs-and-models-sequential-consistency" (remote := "fvm")}[Sequential consistency]). The
logging heap extends FVM's logging memory
({ref "pool-graph-the-logging-memory" (remote := "fvm")}[The logging memory]), and every heap serves
{ref "pool-layer" (remote := "fvm")}[the pool], FVM's interleaving of the threads' steps, as
{ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program] describes.

The logging and poisoning heaps log the writes a call's end makes, since LangRef makes them writes
(LangRef `c46feed`, "Parameter Attributes"): the poison over the `initializes` bytes no store
through the argument marked, at a normal return, and over the memory its `dead_on_*` arguments
leave dead, for a defined function the bytes written through them during the call. Each is a plain
write of the exiting thread, of exactly the bytes made poison. The registry's clocks keep it with
the other accesses ({name LLVM2Lean.IR.Reg.hist}`Reg.hist`), so the activations another thread
enters after it judge it. The other live and ended activations judge the `initializes` poison too,
as a store through the argument, where no limit on the returning thread forbids that write (where
one does, the return is `unsupported`, {ref "attributes-the-initializes-attribute"}[The
`initializes` attribute]); they do not judge the `dead_on_*` poison, a known gap
({ref "limits-known-gaps-pinned-by-tests"}[Limits, "Known gaps pinned by tests"]).

The steps that act on memory as a whole issue no request, and their accesses go unlogged:
`printf`'s format reads and `%n` writes, and an external call's effects other than the poison its
return writes over its `initializes` bytes and `dead_on_return` memory.
`--races` and `--race-rule` miss the races of those accesses; over the guessing heap, which the
safety claim uses, such a step is `unsupported`.

The guessing heap is the one the memory models need. It keeps no memory to read from: the log is
all the threads share, and each read draws its bytes, and the write they come from, from an oracle.
A run is then a guess, which a memory model judges: it accepts a run whose log a consistent
execution explains, and drops the others
({ref "bindings-programs-over-requests" (remote := "fvm")}[Programs over requests];
{ref "memory-model-the-bindings-to-the-memory-models"}[The bindings to the memory models]).

Blocks raise a problem there. A thread given a pointer to another thread's block has no shared table
to look up its size or address in. So over the guessing heap a block's id encodes its fixed fields,
with the thread that made it and its index among that thread's blocks: the fields are a function of
the pointer, no access reads them, and nothing races on them.

Some steps need what the guessing heap does not have, and over it they answer `unsupported`.
`printf`'s format reads and the environment's step, which runs code outside the module, act on
memory as a whole; a C string's read has an extent that depends on the bytes it reads; `realloc`
reads the old block whole; the end of a call writes the `initializes` and `dead_on_*` poison; and
a mutex or condition-variable call cannot tell whether another thread initialised its object (a
C++ guard call has no initialisation to check, and runs). So do an `unordered` access in a module
that spawns ({ref "memory-model-synchronisation-scopes-and-unordered"}[Synchronisation scopes and
`unordered`]); a read of a dead block, or of another thread's memory frame that a `tail` call hides,
unless the frame's `alloca` is one LLVM reads the call as not accessing, which makes the read UB as
the callee's is ({ref "calls-tail-calls"}[Tail calls]); a `tail` call of a declaration from a frame
that holds a block, while another thread may run, since the heap marks a hidden frame only when a
callee's frame is pushed ({ref "threads-what-cross-thread-checks-miss"}[What cross-thread checks
miss]); a read of the address of a pointer based on a parameter of another thread's call, whose
`captures` the heap does not know ({ref "pointers-address-capture-on-definitions"}[Address
capture]); an access or a free that only the age of another thread's block could allow
({ref "threads-a-calls-own-allocas-across-threads"}[A call's own allocas across threads],
{ref "threads-nofree-when-a-blocks-age-is-undecided"}[`nofree` when a block's age is undecided]); a
`nofree` promise drawn as broken ({ref "memory-model-the-bindings-to-the-memory-models"}[The
bindings to the memory models]); and a few blocks whose fields the id cannot encode. What that
costs the safety claim is in {ref "memory-model-safety-of-a-threaded-run"}[Safety of a threaded
run].

# Accesses as labels
%%%
tag := "memory-model-accesses-as-labels"
%%%

To a memory model, an executed access is its _label_: a mode, the bytes it touches, and the values
it reads and writes. FVM's graphs are built from such labels
({ref "graphs-and-models-events-and-graphs" (remote := "fvm")}[Events and graphs]), and LLVM2Lean
reads each one off the instruction and the memory before and after it
({name LLVM2Lean.IR.Inst.label?}`Inst.label?`). A `load` is a read, a `store` a write, a `fence` a
fence. A `cmpxchg` that writes and an `atomicrmw` are each one _update_, a read and a write in one
event, so that no other thread's access falls between them. A `cmpxchg` that fails is a read at its
failure ordering, since LangRef makes it "equivalent to an atomic load" (LangRef `c46feed`,
"'cmpxchg' Instruction").

The mode ({name LLVM2Lean.IR.AccMode}`AccMode`) is plain, or atomic with an ordering and a
synchronisation scope ({ref "graphs-and-models-access-modes" (remote := "fvm")}[Access modes]). The
scope sits inside the mode, and the models read a mode only as another thread sees it: to another
thread, an access at a scope narrower than the system's is plain
({ref "memory-model-synchronisation-scopes-and-unordered"}[Synchronisation scopes and `unordered`]).
The bytes are a range, a block with an offset and the store size of the type, rather than one cell,
because LangRef reads memory byte by byte. How the models classify these modes is LLVM2Lean's
instance of FVM's mode classes
({ref "from-fvm-access-modes-for-the-model-library"}[Access modes for the model library]).

FVM's models are those of C11, the memory model of the 2011 C and C++ standards (ISO/IEC 9899:2011
and ISO/IEC 14882:2011), so LLVM2Lean must say which C11 ordering each of LLVM's stands for
({ref "graph-models-the-orderings-of-c11" (remote := "fvm")}[The orderings of C11]). LangRef says it
for five of the six (LangRef `c46feed`, "Atomic Memory Ordering Constraints"), as the table shows.
`unordered` has no counterpart ({name LLVM2Lean.IR.AtomicOrd.c11?}`AtomicOrd.c11?`): LangRef makes
it atomic but gives it none of the coherence that C11's weakest ordering has, so that it can stand
for Java's non-volatile shared variables. The six orderings, with the names `Atomics.md` gives them
(`Atomics.md` `c46feed`, "Atomic orderings"):

:::table +header
*
  * LangRef
  * `Atomics.md`
  * C11
*
  * `unordered`
  * Unordered
  * none
*
  * `monotonic`
  * Monotonic
  * `memory_order_relaxed`
*
  * `acquire`
  * Acquire
  * `memory_order_acquire`
*
  * `release`
  * Release
  * `memory_order_release`
*
  * `acq_rel`
  * AcquireRelease
  * `memory_order_acq_rel`
*
  * `seq_cst`
  * SequentiallyConsistent
  * `memory_order_seq_cst`
:::

```lean
#guard [AtomicOrd.unordered, .monotonic, .acquire, .release, .acqRel, .seqCst].map
    AtomicOrd.c11? ==
  [none, some .relaxed, some .acquire, some .release, some .acqRel, some .seqCst]
```

# Atomic accesses and read-modify-writes
%%%
tag := "memory-model-atomic-accesses-and-read-modify-writes"
%%%

The semantics runs every atomic instruction of LangRef on scalars: atomic `load` and `store`,
`cmpxchg`, `atomicrmw` and `fence`, each as one request
({ref "memory-access-cmpxchg-and-atomicrmw"}[`cmpxchg` and `atomicrmw`]). Which forms are modelled,
and what an ordering does on one thread, follow (`Atomics.md` `c46feed`, "Atomic instructions").

## Which atomic accesses are modelled
%%%
tag := "memory-model-which-atomic-accesses-are-modelled"
%%%

The semantics models atomic `load` and `store` at every ordering LLVM allows them, `cmpxchg`,
strong or `weak`, `atomicrmw`, and `fence`, at the system scope and at `singlethread`, on the
scalar types LLVM's verifier allows an atomic access, in address space 0. The front end checks the
types as the verifier does ({name LLVM2Lean.Frontend.Elab.atomicTy}`atomicTy`): integers of a
power-of-two width of at least 8 bits, pointers, and floating-point types of a power-of-two width,
with `cmpxchg` on integers and pointers only. An ordering an instruction may not take, a `release`
load or an `unordered` read-modify-write, is invalid IR.

The front end refuses the rest with an `unsupported` message:

- a vector atomic `load`, `store` or `atomicrmw`, and the element-wise atomics of LangRef
  `c46feed`, "Elementwise Atomic Operations";
- a target `syncscope`, on every target, GPU targets included
  ({name LLVM2Lean.Frontend.Elab.elabScope}`elabScope`);
- the `atomicrmw` operations `fmax`, `fmin`, `fmaximum`, `fminimum`, `fmaximumnum` and
  `fminimumnum`;
- an atomic access through a pointer in another address space.

A vector `cmpxchg`, and `elementwise` on a scalar, are invalid IR, as LLVM's verifier says. The
element-wise atomic memory intrinsics (LangRef `c46feed`, "Element Wise Atomic Memory Intrinsics")
are refused where they are called, as intrinsics the front end does not know.

Vector atomics and atomics in another address space are outside the fragment the semantics covers,
whose atomic accesses are scalars in address space 0: this is a limit of the fragment, not a reading
of LangRef, which gives a vector atomic a meaning. The other refusals mark places where the
semantics could not be exact. An element-wise access is a set of per-element accesses that LangRef
leaves unordered among themselves, even in program order, which the label of one access cannot
carry. A target scope means what its target says, and no model LLVM2Lean binds reads one. The `fmax`
family is not covered as atomic updates, although the semantics models the `llvm.maxnum` intrinsics
whose rules those operations take ({ref "intrinsics-floating-point-intrinsics"}[Floating-point
intrinsics]).

An `atomicrmw` `fadd` or `fsub` computes its value as `fadd` or `fsub` without flags: one internal
choice, drawn before the access, takes a member of the floating-point candidates
({ref "floating-point-floating-point-results-as-choices"}[Floating-point results as choices]).

A `cmpxchg` whose comparison involves poison, in the value it reads or in the one it compares with,
is accepted, and answers `unsupported` when it runs, since LangRef does not say what it does
({ref "memory-access-cmpxchg-and-atomicrmw"}[`cmpxchg` and `atomicrmw`]).

```lean -show
/-- The front end's verdict on the module `src`: `"accepted"`, or its message. -/
def frontEnd (src : String) : String :=
  match elaborateText src with
  | .ok _ => "accepted"
  | .error e => e

/-- A call of an element-wise atomic memory intrinsic. -/
def elementwiseCopy : String := "
@a = global [4 x i32] zeroinitializer, align 4
@b = global [4 x i32] zeroinitializer, align 4
declare void @llvm.memcpy.element.unordered.atomic.p0.p0.i64(ptr, ptr, i64, i32)
define i32 @main() {
  call void @llvm.memcpy.element.unordered.atomic.p0.p0.i64(ptr align 4 @a,
    ptr align 4 @b, i64 16, i32 4)
  ret i32 0
}"

-- Called, it is refused, at the call.
#guard ((frontEnd elementwiseCopy).splitOn "unsupported intrinsic @llvm.memcpy.element").length > 1
-- Declared and not called, it is accepted.
#guard frontEnd ((elementwiseCopy.splitOn "define").head!) == "accepted"
```

## Atomic accesses on one thread
%%%
tag := "memory-model-atomic-accesses-on-one-thread"
%%%

On one thread an ordering changes nothing: an atomic load or store reads and writes as the plain one
does, and its ordering and scope only label it for the models. Over the whole memory the request
carries the ordering, and {name LLVM2Lean.IR.memAccess}`memAccess` ignores it. The reason is
LangRef's own. Every ordering constrains which writes of other threads a read may see and which
accesses synchronise, and on one thread happens-before already contains program order, so each read
sees the last write before it whatever its ordering.

Two rules still read the ordering on one thread. The first is `nosync`'s: a `nosync` function
promises not to synchronise with another thread, and an atomic access stronger than `monotonic`, at
a scope wider than the thread, may synchronise ({name LLVM2Lean.IR.Atomic.maySync}`Atomic.maySync`).
({ref "attributes-attributes-across-threads"}[Attributes across threads] states the rule.) When such
an access runs under a `nosync` function, nothing happens in a module that cannot run another
thread, since there is no thread to synchronise with. In one that can, test (f) of
{ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program], the run is
`unsupported`, or ends in `cut` in a callback of a `nosync` external call: whether the access
synchronises depends on what another thread does, which the step does not see (the section
{ref "memory-access-fence"}[`fence`] of Memory access). The second is forward progress, which counts
some atomic accesses as progress according to their ordering
({ref "readings-progress-through-atomics-and-built-ins"}[Progress through atomics and built-ins]).

# Tearing mixed sizes and scopes
%%%
tag := "memory-model-tearing-mixed-sizes-and-scopes"
%%%

LangRef reads memory byte by byte, and makes two atomic accesses race unless they access the exact
same set of bytes, a clause C11 does not have. FVM's models compare whole locations. A binding of
LLVM to them therefore turns each access into a _group_ of byte events, one per byte
({ref "bindings-byte-bindings" (remote := "fvm")}[Byte bindings]). Each byte keeps, in its mode
({name LLVM2Lean.IR.ByteMode}`ByteMode`), the mode of its access, the group, the access's whole
extent and its own index in it
({ref "graphs-and-models-accesses-wider-than-a-location" (remote := "fvm")}[Accesses wider than a
location]).

Two byte events whose accesses have different extents are _apart_. Apart events race even when
both are atomic, and neither synchronises with the other, as LangRef asks: only "perfectly
overlapping" atomic accesses act atomically, and a `release` store synchronises only with a
perfectly overlapping `acquire` load that reads it (LangRef `c46feed`, "Atomic Memory Ordering
Constraints"). FVM lets a language make some of its access modes apart as well; LLVM makes none, so
for LLVM apart means exactly different extents
({name LLVM2Lean.IR.ByteMode.apart_eq}`ByteMode.apart_eq`).

*The flag.* The thread's `release` store writes the four bytes of `@f`, and `main`'s `acquire` load
reads one of them. The two accesses are apart: when the load reads the 1 the store wrote, it still
synchronises with nothing, so the store of `@x` does not happen before its load, and both pairs,
the flag's and `@x`'s, race. With an `i32` load the flag's two accesses are the same bytes: the
load synchronises with the store when it reads 1, and nothing races.

A read must not tear either. LangRef asks that when one byte of a read reads a write, every other
byte of the read that may see that write read it too, or read `undef`. A load whose two bytes two
`i8` stores wrote does not tear: neither byte could see the other's store.

In LLVM's default model ({ref "memory-model-llvms-default-model"}[LLVM's default model]) an atomic
read never takes a byte from a write that coherence orders before the write another of its bytes
reads, and all the bytes of an atomic write take one position in coherence. So of two atomic `i32`
stores to one location, coherence puts one before the other at all four bytes, and an atomic `i32`
load that takes a byte from the later one takes none from the earlier. How much tearing to allow is
a choice among the models LLVM2Lean binds ({name LLVM2Lean.IR.LlvmTear}`LlvmTear`).

Without the byte view, the flag's two accesses would look to the models like two atomic accesses of
one location, `@f`, and the load would synchronise. The alternatives cover less: refusing mixed-size
atomics rejects programs, a byte read of a word-sized flag among them, whose meaning LangRef
defines; and one event per access over a range of bytes does not fit models whose reads-from and
coherence relate events at one location.

Bytes also carry a block's life: past its content bytes, two liveness bytes are written as its
lifetime starts and ends and as it is freed, and its end also writes poison over its contents, so an
access unordered with the end races with it ({ref "bindings-block-liveness" (remote := "fvm")}[Block
liveness]).

## Synchronisation scopes and `unordered`
%%%
tag := "memory-model-synchronisation-scopes-and-unordered"
%%%

To the models, an access at a scope narrower than the system's is plain
({name LLVM2Lean.IR.AccMode.across}`AccMode.across`): to another thread it synchronises with
nothing, as LangRef says of `singlethread`, which "only synchronizes with" operations of its own
thread (LangRef `c46feed`, "Atomic Memory Ordering Constraints"). Across threads, only
`singlethread` fences reach the models this way, and for them that is exact; a `singlethread` access
would race as a plain one, so the front end refuses such accesses in every module that may start a
thread or be launched ({ref "memory-model-singlethread-accesses-in-threaded-modules"}[`singlethread`
accesses in threaded modules]). Target scopes are refused on every target: no model LLVM2Lean binds
reads scopes ({ref "graphs-and-models-scopes-places-and-proxies" (remote := "fvm")}[Scopes, places
and proxies]).

An `unordered` access is atomic for the race rule, and the models cannot judge it
({ref "graphs-and-models-accesses-outside-coherence" (remote := "fvm")}[Accesses outside
coherence]). They give every atomic access `monotonic`'s coherence, one order of the writes to each
location that every thread's reads follow, which LangRef denies `unordered`: judged as `monotonic`,
a run in which two `unordered` reads see another thread's writes out of that order would be dropped,
with the undefined behaviour it reaches. Judged as plain, two of them would race where LangRef says
they do not.

So an `unordered` load or store is `unsupported` at run time, and only where a model would judge it:
on the logging, poisoning and guessing heaps, in a module that _spawns_, one that declares
`pthread_create` at its prototype, the one thread starter a module's code can call (the others are
`unsupported` when called, before a second thread exists), and in a GPU launch's runs over the
poisoning heap (`--races` and `--race-rule`), whose threads the launch starts. The access's own
undefined behaviour is reported first. On one thread, and in the interpreter's ordinary run, the
access runs as the plain one, exactly, so the module is not refused.

## `singlethread` accesses in threaded modules
%%%
tag := "memory-model-singlethread-accesses-in-threaded-modules"
%%%

An atomic access, not a fence, at `syncscope("singlethread")` is refused by the front end in a
module that _may start a thread_
({name LLVM2Lean.Frontend.Elab.checkSingleThreadScope}`checkSingleThreadScope`), a static test of
the functions it declares or defines and of its target
({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]). A module that runs
one thread keeps the access, which program order orders; a `singlethread` fence is kept everywhere.

The reason is LangRef's race rule, which leaves whether such an access races with another thread's
to "the target-specific requirements for that `syncscope`"
({ref "memory-model-a-racing-read-is-poison"}[A racing read is poison]). The semantics has no answer
to that question in any run where another thread exists, so it refuses every module in which one
could; the narrower boundary, `unsupported` at a racing pair, is not drawn. An `unordered` access
differs: it has an exact meaning everywhere but in a model's judgement, so only the heaps that judge
runs answer `unsupported`, and only in a module that can start a thread.

# A racing read is poison
%%%
tag := "memory-model-a-racing-read-is-poison"
%%%

LLVM2Lean states LangRef's race rule over the byte events of
{ref "memory-model-tearing-mixed-sizes-and-scopes"}[Tearing mixed sizes and scopes] (LangRef
`c46feed`, "Memory Model for Concurrent Operations"). A byte of a read _may see_ a write to that
byte unless the read happens before the write, or another write to the byte comes between them in
happens-before. Two accesses form a _data race_ when at least one of them writes, they overlap,
happens-before orders neither, and they are not two atomic accesses of the same bytes. At the level
of bytes, that is FVM's data race, which exempts atomic pairs, or a race of two apart events.

A byte of a read reads poison when two accesses among the read and the writes that byte may see
race. The two need not include the read: if two writes to a byte race with each other and both
happen before a read, the read races with neither, yet its byte reads poison. A race is not
undefined behaviour: only a use of the poison can be. Poison is per byte, so the bytes of a read
that do not race keep their values.

LangRef also gives `undef` to a byte that no write happens before. The bindings state that case
apart from the rule: a byte that does not race reads one of the writes the model lets it see,
which for an atomic read may be an atomic write that does not happen before it, or, reading none,
its initial content, which is poison in every block (a global's initializer is a write). Where
LangRef says `undef`, LLVM2Lean reads poison or such a write's value, a value `undef` may take.
Since LangRef lets `undef` replace poison, poison is the less defined, and the reading only adds
undefined behaviour where the operations respect the order of values
({ref "types-and-values-refinement-of-values"}[Refinement of values];
{ref "readings-undef-read-as-poison"}[`undef` read as poison]).

A racing volatile read's value LangRef leaves to the target ("If R is volatile, the result is
target-dependent"). The judgement reads it as poison too: every value a target returns refines
poison, so a run safe with poison is safe with that value. Poison may also reach a check the
target's value passes, so a module with a volatile access gets no verdict of undefined behaviour
across threads ({name LLVM2Lean.IR.Module.noVolatile}`Module.noVolatile`). The front end refuses
volatile accesses in a module that targets `nvptx64`
({ref "threads-the-machine-as-a-pool-program"}[The machine as a pool program]).

The rule cannot be checked one step at a time. Whether a read races can depend on a write logged
after it, so the rule belongs to the judgement of a whole run's log
({ref "bindings-the-whole-run-judgement" (remote := "fvm")}[The whole-run judgement],
{ref "bindings-the-race-rule" (remote := "fvm")}[The race rule]). Happens-before is measured as RC11
measures it, whatever the base model, because under SC's own order, which places a read after the
write it reads, a read from a racing write would look ordered by the very edge it reads. RC11,
"repaired C11", is the model of Lahav, Vafeiadis, Kang, Hur and Dreyer ("Repairing sequential
consistency in C/C++11", PLDI 2017), which repairs C11's model
({ref "graph-models-rc11-and-coherence-only" (remote := "fvm")}[RC11 and coherence-only]).

Poison, rather than a value some write wrote or undefined behaviour, is LangRef's rule read exactly,
and each alternative misses in one direction. A racing read that got a written value would hide
undefined behaviour LangRef has: a branch on `undef` is undefined, a branch on a value is not. A
race made undefined would add undefined behaviour that compiled code does not have. At `-O2`, Clang
loads a message after the `acquire` load of its flag whatever the flag holds, and discards the value
with a `select` when the flag is 0, and then the load races, though the C program does not; under
the rule its poison is dropped ({ref "fidelity-litmus-suites-and-threaded-c-programs"}[Litmus suites
and threaded C programs]).

*The flag.* The flag's `i8` load races with the `i32` store, so it reads poison, and `main`'s branch
on it is undefined behaviour. A racing read the program never uses is defined: a module whose only
race is such a load returns normally.

The rule enters the bindings, the ties between LLVM and a model
({ref "memory-model-the-bindings-to-the-memory-models"}[The bindings to the memory models]), as what
a race does ({name LLVM2Lean.IR.llvmRaceRule}`llvmRaceRule`), over SC, RC11 or LLVM's default
({ref "bindings-what-a-race-does" (remote := "fvm")}[What a race does]). A log is _consistent as a
whole_ when the binding accepts its whole graph; under the rule, every racing read of such a log has
no source, no write it reads from, and reads poison
({name LLVM2Lean.IR.llvmPoison_racy}`llvmPoison_racy`). On a log with no data race and no race of
apart events, the rule's judgement is the model's, for a model that judges a graph by its events
alone ({name LLVM2Lean.IR.llvmPoison_wcons_iff}`llvmPoison_wcons_iff`): on a race-free run the rule
changes nothing. Bindings without the rule give a racing read a value the model allows; they exist
because they can be judged in order ({ref "memory-model-from-whole-runs-to-in-order-runs"}[From
whole runs to in-order runs]).

# The bindings to the memory models
%%%
tag := "memory-model-the-bindings-to-the-memory-models"
%%%

A _binding_, in FVM's library Bindings, ties a language to a graph model
({ref "bindings-what-a-binding-is" (remote := "fvm")}[What a binding is]). LLVM2Lean supplies FVM's
byte binding at LLVM's modes, blocks and bytes:

- byte requests, one per access, a read, a write, an update or a fence, none of which fails: the
  checks that can fail are the thread's own, made before or after the request;
- a guessing memory without state, which chooses each byte's value and the write it comes from,
  and one position in coherence for all the bytes of an atomic write;
- a sequential memory, a map from bytes to bytes at LLVM's initial values: content bytes poison,
  liveness bytes live;
- a model, from the family the next paragraph describes.

Here a _heap_ is LLVM2Lean's (`LHeap`), and a _memory_ the binding's component, in FVM's sense. The
guessing heap of {ref "memory-model-the-heaps-the-semantics-runs-over"}[The heaps the semantics runs
over] runs these requests: it turns each access's content request into one byte request, beside a
read of its block's liveness bytes, and every log it makes is one the guessing memory can make, so
the binding's theorems apply to its runs. The models are indexed by three coordinates
({name LLVM2Lean.IR.LlvmIx}`LlvmIx`), and a binding adds what a race does
({name LLVM2Lean.IR.LlvmRace}`LlvmRace`). In the table, _coherence-only_ is RC11 without its axiom
that program order and reads-from form no cycle, and a _release sequence_ is the writes after a
`release` store through which an `acquire` load still synchronises with it:

:::table +header
*
  * choice
  * options
  * LLVM's default
*
  * base model
  * SC; RC11 or coherence-only, over a release sequence such as C++11's or C++20's
  * coherence-only, over C++20's
*
  * update atomicity
  * atomic at every byte; atomic towards some or all of the writes it reads, read in two parts
    otherwise
  * atomic towards every write it reads
*
  * tearing
  * torn atomic reads allowed; no tearing among atomic writes of the read's extent; no tearing in
    coherence; no tearing among atomic writes of any extent, which the proofs do not admit
  * no tearing in coherence
*
  * what a race does
  * nothing beyond the model; the race rule; the rule with a condition on the whole run
  * the rule, with a condition on updates that read no write
:::

Over the index LLVM2Lean proves the binding's obligations once
({ref "graph-models-what-a-binding-needs-of-the-models" (remote := "fvm")}[What a binding needs of
the models]). The guess a run made can be read back off its log, for every model; some guess answers
every request, for every index the proofs admit; one thread's run agrees with the sequential memory;
and the bindings meet FVM's laws, on whole runs for every index the proofs admit, and in order for
SC and RC11 without the rule. A family, because the models serve different ends: SC a proof, RC11
the C11 orderings, and coherence-only LangRef's `monotonic`
({ref "graph-models-choosing-a-model" (remote := "fvm")}[Choosing a model]).

The model alone does not judge everything LLVM needs, so LLVM2Lean intersects it with two judgements
of the graph ({name LLVM2Lean.IR.llvmWhole}`llvmWhole`). Address reuse: no two alive blocks overlap,
and an allocation that reuses a heap block's address reads that block's end, as C17 makes each
deallocation synchronise with the next allocation (ISO/IEC 9899:2018, 7.22.3p2). And `nofree`: no
block allocated before a `nofree` function's entry is freed during its activation. Both judge
guesses: the guessing heap draws each address, and at a `nofree` function's exit whether that
promise held, from its oracle, and only the graph tells whether a draw was right. The clauses that
bind a parameter's attributes across threads, of `noalias`, `nofreeobj`, a parameter's `nofree` and
`captures` ({ref "threads-activations-across-threads"}[Activations across threads]), are judged
beside them, on the same graph, by the model's happens-before.

## From whole runs to in-order runs
%%%
tag := "memory-model-from-whole-runs-to-in-order-runs"
%%%

A proof in FVM's pool logic reasons about a run in order, one step after another, while the race
rule judges whole runs. A _bridge_ links the two: a theorem that undefined behaviour a whole run
reports is reported in order too, so that a proof in order carries over
({ref "bindings-from-whole-runs-to-runs-in-order" (remote := "fvm")}[From whole runs to runs in
order]). The converse holds for every module: a report of a run judged in order is a report of the
whole run ({name LLVM2Lean.IR.llvm_reports_whole_of_runModel}`llvm_reports_whole_of_runModel`).
The direction a proof needs holds only under conditions, by two routes, and does not apply under
the race rule:

- *Re-ordering whole steps*
  ({name LLVM2Lean.IR.llvm_reports_stop_whole_iff_logShape}`llvm_reports_stop_whole_iff_logShape`),
  for SC and RC11 without the rule. The log of a whole run is re-ordered, one thread's step at a
  time, into a log consistent in order. That works for steps that read before they write: a step
  that writes, then reads, may have no such re-ordering
  ({ref "pool-layer-common-thread-re-orderings" (remote := "fvm")}[Common-thread re-orderings]).
  Over the guessing heap a call's store-back of a `writable` argument reads, after the call's
  checks, the bytes it writes back. So {name LLVM2Lean.IR.Module.logOk}`Module.logOk` rejects,
  among others, a call that passes two `writable` arguments, a `byval` argument before a `writable`
  one, or a `byval` argument with a result that asks for `dereferenceable` bytes, each checked
  against every function the module declares. Two hypotheses stay stated: that a module's runs are
  closed under these re-orderings, proved for no module, and a condition on their graphs.
- *A re-labelled oracle*, for SC and RC11 without the rule: a report on a whole run is a report in
  order at some other oracle. It needs each thread to read its oracles at its own counters, proved
  for the controls of the threads that runs reach
  ({ref "from-fvm-oracles-read-at-a-threads-own-counters"}[Oracles read at a thread's own
  counters]), and the moves of the run to be acyclic together with an order of address reuse,
  which no theorem gives, and which a run described in the code breaks.
- *Under the race rule* the bridge does not apply, since the rule is not closed under prefixes.
  With `T1 = [x := 1; ld x]` and `T2 = [x := 2]`, all plain, the load races with `T2`'s store in
  the whole run and reads poison; in the prefix without that store it does not race, and its
  poison is no longer allowed.

So a proof in the pool logic does not by itself give safety under the race rule: the chain of
{ref "memory-model-safety-of-a-threaded-run"}[Safety of a threaded run] goes through DRF-SC instead,
the theorem that race-free runs are sequentially consistent.

# LLVM's default model
%%%
tag := "memory-model-llvms-default-model"
%%%

LLVM2Lean takes LangRef's model to be one member of the family, its default
({name LLVM2Lean.IR.llvmDefault}`llvmDefault`): coherence-only over C++20's release sequences, under
the race rule, with every update atomic towards whatever write it reads, no tearing in coherence,
and one condition on updates that read no write, stated after the table. Under coherence-only the
writes to each location are in one order that every thread's accesses respect, but load buffering is
allowed. In load buffering, thread 1 loads `x` and stores 1 to `y`, thread 2 loads `y` and stores 1
to `x`, all `monotonic`; the run in which both loads read 1 is kept by coherence-only and dropped by
RC11 ({ref "graph-models-what-each-model-allows" (remote := "fvm")}[What each model allows]). A
case study proves both for that run's graph, not for the module's runs (`lb_rlx_11_allowed_default`,
`lb_rlx_11_forbidden_rc11`, `LLVM2Lean/Tests/CaseStudies/F8/Lb.lean`).

Among the bases, the release sequences and what a race does, the default is the only choice that
reports at least LangRef's undefined behaviour. Each other choice drops runs LangRef allows, and the
undefined behaviour in them:

:::table +header
*
  * instead of the default
  * what it drops
*
  * SC
  * the weak runs LangRef allows `monotonic`, `acquire` and `release` accesses, such as message
    passing through `monotonic` flags
*
  * RC11
  * load buffering, which LangRef allows `monotonic` accesses, having no clause against it
*
  * C++11's release sequences
  * runs with races: they continue through later stores of the releasing thread, where LangRef's
    continue only through read-modify-writes, so they synchronise where LangRef does not
*
  * no race rule
  * the runs in which a racing read reads `undef`: it gets a value instead, which hides undefined
    behaviour
:::

An update is atomic towards whatever write it reads, a plain write, a global's initializer or an
atomic write of another extent included, so two first locks of a freshly initialised mutex cannot
both succeed. An update that _reads no write_ reads poison, LangRef's `undef` for a byte that no
write happens before. It is read in two parts, its read before its write, so other writes may come
before it in coherence, and the condition asks that once such an update reads its predecessor in
coherence, no other write happen before it.

Take two threads' exchanges of memory nothing wrote. With `monotonic`, the second's predecessor is
the first's write, which does not happen before it, so both may read no write, as LangRef allows.
With `seq_cst`, reading the first's write synchronises with it; a write then happens before the
second, which may not read no write. The safety claim at the default is
{name LLVM2Lean.IR.Module.SafeThreadsDefault}`Module.SafeThreadsDefault`.

The default's RC11 variant is the same with RC11 as its base. DRF-SC holds at the default itself, on
one graph: a race-free graph whose synchronising accesses are `seq_cst` and with no two atomic
bytes of different extents at one cell (`Graph.ScSync`), which the default's model accepts and
which meets the condition on updates that read no write, is sequentially consistent
({name LLVM2Lean.IR.llvmDrfScNoTear}`llvmDrfScNoTear`, from FVM's theorem for coherence-only,
{ref "bindings-drf-sc" (remote := "fvm")}[DRF-SC]). The condition is needed: without it, the two
`seq_cst` exchanges above may both read no write, a race-free run that the model accepts and that
is not sequentially consistent. The rule judges a log by giving
each racing read some value and source that the model accepts; the variant agrees with the default
on every log where such a choice leaves no cycle of program order and reads-from, but not on every
log ({ref "bindings-where-coherence-only-and-rc11-agree" (remote := "fvm")}[Where coherence-only and
RC11 agree]). For a module, the two safety claims agree under a stated hypothesis on its racing
reads, and the variant's claim follows from the default's for every module.

## Sampling runs under the race rule
%%%
tag := "memory-model-sampling-runs-under-the-race-rule"
%%%

The interpreter's `--race-rule` samples one schedule's run under the rule, over the poisoning heap
({name LLVM2Lean.IR.ruleRun}`ruleRun`). It runs the module, finds the racing reads of the log by
FVM's happens-before pass ({ref "races" (remote := "fvm")}[Races along a run]), runs again with
those reads poisoned, and repeats until the reads it poisoned are the run's racing reads
({name LLVM2Lean.IR.ruleFix}`ruleFix`), within six rounds by default. Each round runs letter-first
({ref "pool-layer-letter-first" (remote := "fvm")}[Letter-first]): a thread whose move is undefined
is silenced and the others go on. Its sibling `--races` poisons nothing: it runs each schedule
over the poisoning heap with no read poisoned, which logs as the logging heap does, stops at the
first undefined behaviour as the ordinary run does, and reports the pairs of accesses that race.

A run with no fixpoint within its rounds answers `unsupported`, and so does one whose
interpretations disagree. An _interpretation_ is one answer to what a faulting move's own events
keep
({ref "readings-what-a-faulting-instruction-keeps"}[What a faulting instruction keeps];
{ref "memory-model-what-follows-undefined-behaviour"}[What follows undefined behaviour]); when a
move that logged an access faults, the sampler runs the interpretations and compares their verdicts.
A run with two faulting moves that logged an access answers `unsupported` too, whatever its
interpretations give, since an interpretation may judge the two moves differently.

Rounds are needed because poisoning a read changes the run, whose racing reads must be found again.
Threads are silenced rather than the run stopped at its first undefined behaviour because a write
that another thread logs after a read's undefined behaviour can make that read racing. A run stopped
at the fault would lose the write, and the rounds would oscillate.

A verdict under the rule is that run's, not the program's: one schedule, sequentially consistent,
with no weak behaviour, and no theorem ties it to the default binding. The sampler finds races per
logged access, so a load of which some bytes race reads poison in every byte, where the bindings
poison only the racing bytes: a sample may report undefined behaviour the bindings do not. A racing
read-modify-write is reported, not poisoned, so a sample may also miss undefined behaviour its
poison would cause. A racing read that the heap cannot poison answers `unsupported`: a C string's
read, `realloc`'s read, a failed compare-exchange, or a volatile load's or copy's read, whose value
is the target's and which poison does not stand for in a sample.

In a module that never spawns, no read races. A GPU launch is sampled the same way
({ref "threads-a-launch"}[A launch]). On the litmus programs from FVM's suites, the samples agree
with expectations computed apart ({ref "fidelity-litmus-suites-and-threaded-c-programs"}[Litmus
suites and threaded C programs]).

A sample's schedule comes from a seed: seed 0 picks, at every pool step, the ready thread created
first, and another seed draws the index at each pool step pseudo-randomly
({ref "threads-a-threads-error-ends-the-run"}[A thread's error ends the run]).

*The flag.* Under seed 0, `main` loads the flag before the thread stores it. The first round poisons
nothing, and the store races with the load; the second poisons the load, `main` is silenced at its
branch on poison, and the thread goes on and stores, so the load races again: a fixpoint in two
rounds, and undefined behaviour. With an `i32` load (`sameMp`, the example's variant), under seed 1,
where the thread runs first and the load reads 1, nothing races, and the run returns 0.

```lean -show
/-- The run of `main` of the module `src` under the race rule, at the schedule of seed `N`. -/
def ruleOut (src : String) (N : Nat := 0) : RuleOut :=
  match elaborateText src with
  | .error e => { verdict := "refused", detail := e }
  | .ok m =>
    match m.wf, m.funcs.findIdx? (·.name == "main") with
    | .ok (), some f => ruleRun m f N
    | _, _ => { verdict := "refused" }

/-- The running example with an `i32` load of the flag. -/
def sameMp : String :=
  (mixedMp.replace "load atomic i8, ptr @f acquire, align 1"
    "load atomic i32, ptr @f acquire, align 4").replace "icmp eq i8" "icmp eq i32"
```

```lean
#guard let o := ruleOut mixedMp
  o.verdict == "ub" && o.detail == "br on poison" && o.poison.length == 1 &&
    o.rounds == 2 && o.fixed
#guard let o := ruleOut sameMp 1
  o.verdict == "ret" && o.value == 0 && o.poison.isEmpty && o.fixed
```

# Safety of a threaded run
%%%
tag := "memory-model-safety-of-a-threaded-run"
%%%

The safety claim a proof about a threaded program establishes is
{name LLVM2Lean.IR.Module.SafeThreads}`Module.SafeThreads`, stated at any model of the family, a
parameter; `Module.SafeThreadsDefault` is the claim at LLVM's default
({ref "memory-model-llvms-default-model"}[LLVM's default model]). It holds of a module and its entry
when, for every redrawable choice function `pick`, which decodes each oracle answer into a guess,
and every pool oracle, the oracle of schedules and internal choices
({ref "semantics-oracles"}[Oracles]), no run that the whole-run judgement accepts, with LLVM's
judgements of the graph, reports undefined behaviour, ends `unsupported`, or violates a parameter's
clause across threads ({ref "threads-activations-across-threads"}[Activations across threads]), and
no localized run has a read that GlobalOpt's localization of a global might answer differently, a
run that is `unsupported` too ({ref "threads-a-global-read-across-overlapping-activations"}[A global
read across overlapping activations]). It also asks four things
of the module, each where the judgement cannot see:

- its alias metadata makes no statement: the judgement has no alias judgement across threads;
- its declarations carry no `noalias`, `nofree` or `nofreeobj` on a parameter, and those of the
  thread library and the C++ runtime no access limit on a parameter: these functions' steps do not
  judge them across threads;
- in a module that spawns, no thread-library function, nor a call that may reach one, carries
  `nofree`: the thread library logs no activation around `pthread_join`'s synchronisation for the
  graph's `nofree` judgement to read;
- it has no progress duty, no `mustprogress`, `willreturn` or `llvm.loop.mustprogress`: the
  judgement reads finite prefixes of runs, and a progress duty is broken only by a run that never
  ends ({ref "progress"}[Termination and progress]).

The guesses and the schedule are a run's unknowns, so the claim quantifies over both
({ref "semantics-safety-at-every-oracle"}[Safety at every oracle]). A choice function is
_redrawable_ ({name LLVM2Lean.IR.Pick.Redraw}`Pick.Redraw`) when every choice of every request is
drawn, from every log, at some answer of the oracle, and the claim ranges over those alone. The
judgement drops the events of a faulting move that is undefined behaviour whatever its oracle, and
reads "whatever its oracle" as "whatever its reads return"; that holds only when the choice function
reaches every guess at some answer. A choice function that ignores its oracle could make a check
fail at every answer though other values pass it: one that answers every read with poison makes
every load and store a use after free, and the claim would then fail for every module whose run
reads memory. A refutation evaluates its run at {name LLVM2Lean.IR.pickSCO}`pickSCO`, the
redrawable choice function that behaves as the sequentially consistent one where the oracle answers
0. The claim names no heap, so a change of the guessing heap changes the definition, not the
statements proved from it.

{name LLVM2Lean.IR.Module.safeThreads_of_chain}`Module.safeThreads_of_chain` derives the claim from
a proof about a program over a sequential memory that logs LLVM's byte accesses, as FVM's chain does
({ref "bindings-safety-from-a-proof-of-the-sequential-program" (remote := "fvm")}[Safety from a
proof of the sequential program]). In place of a bridge, it goes through DRF-SC, and takes each
link that depends on the choice function at redrawable choice functions only. Its guarded form,
for a program proved in the pool logic, makes three links theorems: the sequential program's freedom
from undefined behaviour and from `unsupported` ends, and its race freedom, races of apart events
included, for a program whose atomic accesses to each byte all have one extent and that never makes
a byte that an earlier access of its run touched ({ref "from-fvm-data-races-and-drf-sc"}[Data races
and DRF-SC]). Five links are hypotheses of the chain:

- realisation: the program's runs realise the SC executions of the logs the claim judges;
- DRF-SC for the model: each log of the race-free program that the model accepts is one a
  sequentially consistent memory explains, which FVM proves under RC11, and under the race rule
  under coherence-only, for programs whose synchronising accesses are `seq_cst`;
- the simulations: every accepted run of the guessing heap that reports undefined behaviour, or
  ends `unsupported`, has a run of the sequential program that does;
- no run violates a parameter's clause across threads;
- no localized run has a read that GlobalOpt's localization might answer differently.

The last two are theorems for a module whose text meets conditions that `decide` checks and, where
two threads run a function, with a proof that no worker makes an armed read; five case studies are
among them ({ref "threads-proving-the-cross-thread-links-of-a-module"}[Proving the cross-thread
links of a module]). The first three stay stated hypotheses.

The exclusion of `unsupported` ends bounds every such claim. So `Module.SafeThreads` holds of no
module whose runs reach a step that the guessing heap answers `unsupported`
({ref "memory-model-the-heaps-the-semantics-runs-over"}[The heaps the semantics runs over]), a
module that calls `printf` or locks a mutex among them
({ref "limits-unproved-links-for-threaded-programs"}[Unproved links for threaded programs] gathers
what stays open). The end-to-end test `LLVM2Lean.Tests.IR.Concurrency.EndToEnd` states each link of
the chain for `create_join`, a program that spawns a thread, joins it and prints the value it
stored, and `LLVM2Lean.Tests.IR.Concurrency.EndToEndLinks` proves the two cross-thread links for
it; since `main` calls `printf`, the simulation of its runs that end `unsupported` cannot hold
there.

LangRef leaves open what a faulting instruction's own events keep
({ref "readings-what-a-faulting-instruction-keeps"}[What a faulting instruction keeps]).
{name LLVM2Lean.IR.Module.SafeThreadsExact}`Module.SafeThreadsExact` sorts modules by these
interpretations ({ref "memory-model-what-follows-undefined-behaviour"}[What follows undefined
behaviour]): a module with no volatile access is undefined when under every interpretation some
run, at some redrawable choice function, reports undefined behaviour; a module is undecided when
some interpretation reports and the module is not undefined, and otherwise claimed
exactly, with its `unsupported` conjunct taken at every redrawable choice function.
`Module.SafeThreads` implies the exact claim, since it rules out undefined behaviour under every
interpretation ({ref "bindings-the-exact-safety-judgement" (remote := "fvm")}[The exact safety judgement],
{ref "pool-layer-readings-and-the-exact-verdict" (remote := "fvm")}[Readings and the exact
verdict]).

# What follows undefined behaviour
%%%
tag := "memory-model-what-follows-undefined-behaviour"
%%%

The judgement of whole runs reads a thread's undefined behaviour letter-first, closest to LangRef's
text: the thread makes no further move and the others go on, where the pool programs end the run
({ref "threads-a-threads-error-ends-the-run"}[A thread's error ends the run])
({ref "pool-layer-after-undefined-behaviour" (remote := "fvm")}[After undefined behaviour]). What
the faulting move itself did is less clear. Over the guessing heap, a move may log accesses before
the check that fails:

- a content request logs the reads it made before it fails;
- a call ends its `byval` copies before the checks of its result;
- a call's arguments write nothing before their checks, since the pass that writes them follows
  every check.

LangRef's example of a division by zero says that one may "assume that the operation does not
execute at all" (LangRef `c46feed`, "Undefined Values"); read so, its writes are no defined write,
which other threads' reads should neither see nor race with. LLVM's judgement therefore takes each
faulting move's events three ways
({ref "pool-layer-the-events-of-a-faulting-move" (remote := "fvm")}[The events of a faulting move]):
whole, with its writes dropped, and, when the move is undefined whatever its oracle returns, with
all its accesses dropped. It reports undefined behaviour when the model accepts the run with any of
these, so a claim it supports holds under every interpretation. A read may be dropped only in the
last case, because a fault that depends on what the read returned would otherwise be judged on a
read that never happened.

The judgement contains LLVM2Lean's reading of LangRef's letter, each faulting operation
unexecuted, by a theorem ({name LLVM2Lean.IR.llvm_letter_toU}`llvm_letter_toU`); that the reading
is LangRef's is argued, since LangRef has no formal semantics.

That last case is why it matters that, over the guessing heap, the fixed fields a thread checks are
its own, decoded from the block's id ({ref "memory-model-the-heaps-the-semantics-runs-over"}[The
heaps the semantics runs over]). A request that these fields refuse fails before it logs anything,
whatever its oracle, so its accesses may be dropped. LLVM2Lean proves such a move undefined whatever
its oracle for a load, a `cmpxchg` and an `atomicrmw`, and the check of a `byval` argument
undefined, each under the conditions its theorem states.

# Coverage and readings
%%%
tag := "memory-model-coverage-and-readings"
%%%

The status of each construct is in the coverage table: the rows of "Memory Model for Concurrent
Operations" and "Atomic Memory Ordering Constraints" in
{ref "coverage-high-level-structure"}[High Level Structure], those of `Atomics.md` in
{ref "coverage-atomics"}[Atomics], and the element-wise atomic memory intrinsics in
{ref "coverage-intrinsic-functions"}[Intrinsic Functions]. The exceptions, with the section that
gives each reason:

:::table +header
*
  * construct
  * status
  * reason
*
  * a target `syncscope`, on every target
  * refused
  * {ref "memory-model-synchronisation-scopes-and-unordered"}[Synchronisation scopes and
    `unordered`]
*
  * a `singlethread` access in a module that may start a thread
  * refused
  * {ref "memory-model-singlethread-accesses-in-threaded-modules"}[`singlethread` accesses in
    threaded modules]
*
  * vector atomic `load`, `store` and `atomicrmw`; `elementwise` atomics; the `atomicrmw` `fmax`
    family; an atomic access in another address space
  * refused
  * {ref "memory-model-which-atomic-accesses-are-modelled"}[Which atomic accesses are modelled]
*
  * `llvm.memcpy.element.unordered.atomic`, `llvm.memmove.element.unordered.atomic`,
    `llvm.memset.element.unordered.atomic`
  * refused where called
  * {ref "memory-model-which-atomic-accesses-are-modelled"}[Which atomic accesses are modelled]
*
  * a volatile access in a module that targets `nvptx64`; a racing volatile read in a module that
    spawns
  * refused; poison in the judgement, with no verdict of undefined behaviour, and `unsupported`
    under `--race-rule`
  * {ref "memory-model-a-racing-read-is-poison"}[A racing read is poison]
*
  * an `unordered` load or store in a module that spawns, over the logging, poisoning and guessing
    heaps, and in a GPU launch's runs over the poisoning heap (`--races` and `--race-rule`)
  * `unsupported`
  * {ref "memory-model-synchronisation-scopes-and-unordered"}[Synchronisation scopes and
    `unordered`]
*
  * `printf`, the environment step, a C string's read, `realloc`, the exit poison of
    `initializes` and `dead_on_*` parameters, every mutex and condition-variable call, a `tail`
    call of a declaration while another thread may run, and the rarer cases listed there, over the
    guessing heap
  * `unsupported`
  * {ref "memory-model-the-heaps-the-semantics-runs-over"}[The heaps the semantics runs over]
*
  * under `--race-rule`: a racing C string read, `realloc` read or failed compare-exchange; no
    fixpoint; interpretations that differ
  * `unsupported`
  * {ref "memory-model-sampling-runs-under-the-race-rule"}[Sampling runs under the race rule]
*
  * a signal handler: `signal`, `raise` and `sigaction` are library functions without a built-in
  * `unsupported` when called
  * {ref "library-standard-library-functions-without-a-built-in"}[Standard library functions
    without a built-in]
:::

The readings this chapter takes, each with the section that gives its reason:

- a racing read, and a byte that reads no write, read poison where LangRef says `undef`
  ({ref "readings-undef-read-as-poison"}[`undef` read as poison]);
- the race rule, under which a race is not undefined behaviour
  ({ref "memory-model-a-racing-read-is-poison"}[A racing read is poison]);
- `unordered` outside the models' coherence, and the scopes
  ({ref "memory-model-synchronisation-scopes-and-unordered"}[Synchronisation scopes and
  `unordered`],
  {ref "memory-model-singlethread-accesses-in-threaded-modules"}[`singlethread` accesses in
  threaded modules]);
- coherence-only for `monotonic`, C++20's release sequences, the atomicity of updates and no
  tearing in coherence ({ref "memory-model-llvms-default-model"}[LLVM's default model]);
- what a faulting move keeps: a claim holds under every interpretation, the letter's among them
  ({ref "readings-what-a-faulting-instruction-keeps"}[What a faulting instruction keeps]).
