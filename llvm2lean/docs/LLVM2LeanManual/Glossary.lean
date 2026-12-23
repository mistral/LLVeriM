import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Glossary" =>
%%%
tag := "glossary"
%%%

This glossary defines LLVM2Lean's terms, and LLVM's where the manual fixes one meaning;
{ref "credits"}[Credits] gives the sources. Words in _italics_ have entries here or in
{ref "glossary" (remote := "fvm")}[the glossary] of FVM, the framework LLVM2Lean is built on,
whose terms the last section glosses.

# A
%%%
tag := "glossary-a"
number := false
htmlSplit := .never
%%%

: access guard

  Of an access in _owned memory_: what it needs besides its _cells_ and its block's record, read
  from the _global part_: its range must lie within one block that is not _hidden_ and be aligned,
  and a write needs a writable block. See {ref "ownership-owned-arrays"}[Owned arrays]. Declaration:
  {name LLVM2Lean.IR.MemInst.AccessOK}`AccessOK`.

: activation's record

  A record pushed beside an _activation_'s _frame_ until the frame ends: the _limits_ the call runs
  under, its attributes met with the call site's, and, per pointer argument that needs one, its
  _shadow_. Not FVM's _record_. See {ref "attributes-terms-used-throughout"}[Terms used
  throughout]. Declaration: {name LLVM2Lean.IR.Act}`Act`.

: address without provenance

  A pointer value with an address and no provenance, which may carry the pointer its integer
  came from and its cast's stamp, the blocks exposed by then; `inttoptr` makes one. Past three UB
  checks on the address alone, an access through it reaches the block that holds the address if
  that block was exposed before the cast and holds the cast's address too; it is UB where blocks of
  the module contain the address but none that holds it was exposed by then, and _unsupported_
  where exposure gives it no block. See
  {ref "pointers-accesses-through-an-address-without-provenance"}[Accesses through an address
  without provenance]. Declaration: {name LLVM2Lean.IR.PPtr.noprov}`PPtr.noprov`.

: alias table

  The module's alias metadata (`!tbaa`, `!noalias`, …), checked and kept beside the module; the
  safety claim with alias metadata asks that no run breaks it. Not the `noalias` attribute. See
  {ref "front-end-what-the-front-end-drops"}[What the front end drops]. Declaration:
  {name LLVM2Lean.IR.AATable}`AATable`.

: allocation size

  Of a type: its _store size_ rounded up to its ABI alignment, the distance between two elements of
  an array. See {ref "modules-the-data-layout"}[The data layout]. Declaration:
  {name LLVM2Lean.IR.Layout.allocSize}`Layout.allocSize`.

# B
%%%
tag := "glossary-b"
number := false
htmlSplit := .never
%%%

: block

  An allocated object, FVM's _memory block_: an identity, fixed fields set at allocation (size,
  alignment, base address, kind, _home space_, flags) and a _lifetime_, its _record_ in FVM's sense;
  a pointer is a block and an offset. Not a basic block, {name LLVM2Lean.IR.Block}`Block`, nor FVM's
  _block_, a loop-free program ending in a control decision. See {ref "memory-blocks"}[Blocks].
  Declarations: {name LLVM2Lean.IR.Fixed}`Fixed`, {name LLVM2Lean.IR.BlockMeta}`BlockMeta`.
  Textbook name: block memory, as in CompCert.

: block injection

  Of a refinement: a map from each source block to a target block or to none; a source pointer is
  refined by the pointer at its offset in its block's image. The memory relation,
  {name LLVM2Lean.IR.MemRel}`MemRel`, asks mapped blocks for equal metadata, base address included.
  See {ref "refinement-block-injections"}[Block injections]. Declaration:
  {name LLVM2Lean.IR.Inj}`Inj`. Textbook name: memory injection, in CompCert.

: built-in

  A library function whose behaviour the semantics gives itself, from the standard, instead of
  asking the environment. See {ref "library-built-in-c-library-functions"}[Built-in C library
  functions]. Declaration: {name LLVM2Lean.IR.Libc.Fn}`Libc.Fn`.

# C
%%%
tag := "glossary-c"
number := false
htmlSplit := .never
%%%

: candidate

  Of a floating-point operation: one of the results it may return, such as each NaN a NaN result
  allows. Not a _candidate block_. See
  {ref "floating-point-floating-point-results-as-choices"}[Floating-point results as choices].

: candidate block

  A block that code outside the module can reach during a call to it: one that is live, not
  _hidden_, not read-only and not a C++ exception object, and that has _escaped_, is a pointer
  argument's block or is held by a live _environment frame_. See
  {ref "calls-what-an-external-call-does-to-memory"}[What an external call does to memory].
  Declaration: {name LLVM2Lean.IR.Mem.envCandidate}`Mem.envCandidate`.

: card

  A validation program: a small C or C++ program with a file that states, before any run, its
  purpose, its expected behaviour and what judges it. See {ref "fidelity-the-validation-cards"}[The
  validation cards].

: cell

  In _owned memory_, one offset of one block: a byte, or nothing where none was stored; FVM's
  _cell_ for LLVM's memory. See {ref "ownership-local-triples"}[Local triples].

: checker

  LLVM2Lean's _well-formedness checker_: the Lean function every elaborated module must pass, on
  which proofs rely; it reports the first error with its position. Not the _gate_. See
  {ref "front-end-the-checker"}[The checker]. Declaration: {name LLVM2Lean.IR.Module.wf}`Module.wf`.
  Textbook name: LLVM's verifier.

: concretisation

  Of a value: a defined value that may replace it, itself for a defined value and any value of its
  type for poison. See {ref "types-and-values-poison"}[Poison]. Declaration:
  {name LLVM2Lean.IR.PVal.Concr}`PVal.Concr`. Textbook name: after abstract interpretation's
  concretisation.

: configuration

  The parameters fixed for a run: the stack budget and its cost model, the `noalias` check,
  floating-point settings, bounds on the heap and bulk operations, the opt-in target fact
  `ctype-signed-char` and where the system calls' answers come from. The default, written `{}` in
  Lean, is `SemCfg.exact`; the relaxed one leaves `noalias` unchecked and differs in nothing else.
  Not FVM's _configuration_, the machine's state. See {ref "semantics-the-machine"}[The machine].
  Declarations: {name LLVM2Lean.IR.SemCfg}`SemCfg`, {name LLVM2Lean.IR.SemCfg.exact}`SemCfg.exact`,
  {name LLVM2Lean.IR.SemCfg.relaxed}`SemCfg.relaxed`.

: content request, record request

  The two kinds of message the semantics sends to the memory: a content request reads or writes
  bytes; a record request reads or changes a block's records, such as its liveness, or makes or
  ends a block. A _heap_ answers them. See
  {ref "memory-model-the-heaps-the-semantics-runs-over"}[The heaps the semantics runs over].
  Declaration: {name LLVM2Lean.IR.CReq}`CReq`.

: contraction

  LLVM's licence, by the flag `contract`, to fuse a multiplication and an addition into one
  operation rounded once; each pattern the semantics models, within one function, adds its fused
  result as a possible result, and those a later pass of the optimiser creates are not modelled. See
  {ref "floating-point-contractions"}[Contractions]. Declaration:
  {name LLVM2Lean.IR.Contraction}`Contraction`. Textbook name: floating-point contraction (ISO/IEC
  9899:2018, 6.5, paragraph 8).

: cut

  Of a run: ended in the outcome `cut`, because code outside the module broke the one _named
  assumption_ the semantics watches, that callbacks stay within an external call's attributes. Its
  _outcome kind_ is `exhausted`, so no safety claim counts the run as bad. Not a _cut map_, FVM's
  block-entry assertions. See {ref "limits-assumptions-about-the-environment"}[Assumptions about the
  environment]. Declaration: {name LLVM2Lean.IR.Outcome.cut}`Outcome.cut`.

# D
%%%
tag := "glossary-d"
number := false
htmlSplit := .never
%%%

: death by a signal

  The end of a process by the default action of a signal, which the trace records as the event
  `signaled n`, with the signal's number `n`, just before the run's `trap`: `abort` and
  `std::terminate` end the run so, with `signaled 6`. See
  {ref "library-allocation-and-the-ends-of-the-program"}[Allocation and the ends of the program].
  Declaration: {name LLVM2Lean.IR.Event}`Event`.

: deferred UB

  See _immediate UB_.

: dropped

  Of a construct: checked by the front end, then removed, so that no run sees it. See
  {ref "front-end-what-the-front-end-drops"}[What the front end drops].

: dynamic value

  A value a run computes with, of any LLVM type that has values, as one Lean type: an integer with
  its width, a pointer, a byte type's bytes, a vector, an aggregate or `unit`;
  it may be or hold _poison_. See {ref "types-and-values-values-and-their-types"}[Values and their
  types]. Declaration: {name LLVM2Lean.IR.Val}`Val`.

# E
%%%
tag := "glossary-e"
number := false
htmlSplit := .never
%%%

: effect check

  The one check of every access by the module and the built-ins, except a volatile access outside
  the module's memory; environment steps follow its rules. It judges the access against its
  pointer's _roots_ and the live _activations' records_: a write through a live call's `readonly`
  argument is UB. See {ref "attributes-the-effect-check"}[The effect check]. Declaration:
  {name LLVM2Lean.IR.checkEffect}`checkEffect`.

: entry function

  The function a run calls: `main` for the interpreter, any defined function for a proof. See
  {ref "modules-initialisation-constructors-and-destructors"}[Initialisation, constructors and
  destructors].

: environment step

  One step of an _environment frame_: from the environment oracle it reads an answer per byte of
  each _candidate block_, which may write the byte where the callee may, one per candidate heap
  block, which may free it, then the call's action: return, exit, abort, spin, call back, or unwind,
  which is `unsupported`. The environment writes memory at no other time: the _named assumption_
  `external-threads` excludes a thread started outside the module that would. See
  {ref "calls-external-calls-are-environment-frames"}[External calls are environment frames].
  Declaration: {name LLVM2Lean.IR.EnvFrame.step}`EnvFrame.step`. Textbook name of its writes: a
  havoc, as in Boogie.

: escaped

  Of a block: marked for good as reachable by code outside the module, at each environment step and
  when a `ptrtoint` exposes its address. Stored in memory, a pointer the environment may use only
  while an _environment frame_ runs does not make its block escape. See
  {ref "calls-escape-what-the-environment-can-reach"}[Escape: what the environment can reach].
  Declarations: {name LLVM2Lean.IR.Mem.envEscape}`Mem.envEscape`,
  {name LLVM2Lean.IR.Mem.escape}`Mem.escape`. Textbook name: escape, as in escape analysis.

: executable run

  The run the interpreter computes, the machine's steps in FVM's _executable driver_; one that ends
  within its _fuel_ is the program's run at the same oracles. See
  {ref "semantics-the-executable-run"}[The executable run]. Declaration:
  {name LLVM2Lean.IR.Exec.run}`Exec.run`.

: exposure reading

  LLVM's reading of a pointer made from an integer: a block whose address a `ptrtoint` or the
  environment exposed before the cast may give it provenance, where LangRef bases it on the
  pointers its value comes from. The semantics follows it at each use, past the UB the address
  decides alone; llubi runs a stricter form, which binds a cast to the first block it reaches. See
  {ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
  integer]. Textbook name: PNVI-ae; ISO/IEC TS 6010:2025 adopts its variant PNVI-ae-udi.

# F
%%%
tag := "glossary-f"
number := false
htmlSplit := .never
%%%

: fragment, the

  The _modelled_ constructs. Not FVM's _fragment_, a map from items to entries of a resource, nor a
  pointer's fragment, one of the eight bytes a stored pointer takes. See
  {ref "semantics-runs-and-outcomes"}[Runs and outcomes].

# G
%%%
tag := "glossary-g"
number := false
htmlSplit := .never
%%%

: gate, the

  `scripts/check.sh`, the checks every change must pass; its stages run FVM's _layer gate_ and
  LLVM2Lean's own, and with `--build` the axiom gate, `scripts/axioms.sh`. Not the _checker_. See
  {ref "fidelity"}[Fidelity].

: GPU mode

  The front end's option, `llvm2lean-run --gpu`, which also accepts GPU kernels' constructs, for the
  `nvptx64` target. See {ref "threads-gpu-kernels-in-the-front-end"}[GPU kernels in the front end].

# H
%%%
tag := "glossary-h"
number := false
htmlSplit := .never
%%%

: heap

  A memory the semantics can run over, an instance of one type class: the _whole memory_, for the
  interpreter and sequential proofs; the logging and poisoning heaps, for sampling races; the
  guessing heap, for the safety claim about threads. Not a heap block, one an allocator made, nor
  the _shared part_ of `Mem.split`. See {ref "memory-model-the-heaps-the-semantics-runs-over"}[The
  heaps the semantics runs over]. Declaration: {name LLVM2Lean.IR.LHeap}`LHeap`.

: hidden

  Of a stack block: its function's, while a `tail` or `musttail` call it made runs, a call that
  promises not to access the caller's stack. A write to it is UB; a read is `unsupported`, or UB
  where a _reading_ follows LLVM's alias analysis. An access of no byte to it that breaks no other
  rule is `unsupported`, and so is a volatile one, unless that analysis reads the call as not
  accessing the block. See {ref "memory-access-load-and-store"}[`load` and `store`].

: home space

  Of a block or a global: the address space it is allocated in. See
  {ref "modules-addrspacecast-and-accesses-through-a-space"}[`addrspacecast` and accesses through a
  space]. Declaration: {name LLVM2Lean.IR.Fixed.space}`Fixed.space`.

# I
%%%
tag := "glossary-i"
number := false
htmlSplit := .never
%%%

: immediate UB, deferred UB

  LLVM's two forms of undefined behaviour: immediate UB, such as a division by zero, is an
  _outcome_ that the step committing it raises; deferred UB is a value, `undef` or _poison_, until
  a use that LangRef makes UB. See
  {ref "semantics-undefined-behaviour-is-an-outcome"}[Undefined behaviour is an outcome].
  Declaration: {name LLVM2Lean.IR.ub}`ub`.

: invalid IR

  A module that LLVM's parser or verifier rejects, with no meaning in LangRef; the front end refuses
  most of it. See {ref "readings-invalid-ir-the-front-end-accepts"}[Invalid IR the front end
  accepts]. Textbook name: not well formed, as LangRef says.

# K
%%%
tag := "glossary-k"
number := false
htmlSplit := .never
%%%

: kept state

  Of a call: what it gives back to its caller unchanged. `St.Kept` keeps the blocks, their
  contents, the memory frames, the activations' records, the active functions, the root flag, the
  stack's usage and the address of `errno`; `St.GlobKept`, implied by it, all but the blocks and
  their contents, and lets the root flag be set. See
  {ref "program-logic-function-contracts"}[Function contracts].
  Declarations: {name LLVM2Lean.IR.St.Kept}`St.Kept`, {name LLVM2Lean.IR.St.GlobKept}`St.GlobKept`.

: known gap

  A case where the semantics is defined where LangRef, POSIX or a reading that follows LLVM has UB,
  or where it should answer `unsupported`; tests pin most at their defined verdict. Not a _named
  deviation_. See {ref "limits-known-gaps-pinned-by-tests"}[Known gaps pinned by tests].

# L
%%%
tag := "glossary-l"
number := false
htmlSplit := .never
%%%

: label block, label address

  A block of size zero per basic block of a definition; its address, a `blockaddress`'s value, is a
  label address, which only an `indirectbr` or a comparison with null may use. Not a block address,
  a memory block's. See {ref "modules-globals-functions-and-labels-as-blocks"}[Globals, functions
  and labels as blocks] and {ref "operations-block-addresses-and-indirectbr"}[Label addresses and
  `indirectbr`]. Textbook name: LangRef's address of a basic block.

: level

  See _value environment_.

: lifetime: alive, dead, freed

  Of a block: alive, dead or freed. A stack block is dead outside its lifetime markers' span
  and once released, as at its memory frame's pop; it keeps its fixed fields and address but
  occupies none. A store to it is UB; a load reads poison, or is `unsupported` once an alive block
  holds its addresses. A deallocated heap block and an ended thread's stack blocks are freed: any
  access is UB. See {ref "memory-lifetime"}[Lifetime]. Declaration: {name LLVM2Lean.IR.Live}`Live`.

: limit

  A promise from an attribute about what may happen while a function runs, callees included, such
  as `memory(...)` on the memory it accesses, `nofree` on what it frees and `readonly` on writes
  through a parameter; it lives in the _activation's record_ while it holds. Not the chapter
  Limits. See {ref "attributes-limits-on-the-callee"}[Limits on the callee].

# M
%%%
tag := "glossary-m"
number := false
htmlSplit := .never
%%%

: may run another thread, spawns

  Of a module, two of the six thread tests ({ref "threads-the-machine-as-a-pool-program"}[The
  machine as a pool program]): it _spawns_ when it declares `pthread_create` at its prototype; it
  _may run another thread_ when it declares `pthread_create`, targets nvptx64 or declares an
  external function run as an _environment frame_. Declarations:
  {name LLVM2Lean.IR.Module.spawns}`Module.spawns`,
  {name LLVM2Lean.IR.Module.mayRunThreads}`Module.mayRunThreads`.

: memory frame

  The memory's list of the stack blocks one _activation_ holds, on a stack of such lists; its pop
  ends those blocks. LangRef's stack frame. It holds its blocks, but does not own them. Not FVM's
  _frame_, the state of an activation, nor the back end's frame. See
  {ref "memory-frame-ownership-in-one-record"}[Memory frames]. Declaration:
  {name LLVM2Lean.IR.Frame}`Frame`.

: modelled

  Of a construct: given its meaning by the semantics. See {ref "semantics-runs-and-outcomes"}[Runs
  and outcomes].

: modifies clause, write set

  A callee's promise when it writes or allocates and cannot keep its caller's state: a relation
  between the states before and after the call that names the bytes it may write, its write set, and
  keeps every other byte of the blocks that existed before. Not FVM's _modifies relation_, how a
  request moves the never-owned state. See {ref "program-logic-modifies-clauses"}[Modifies clauses].
  Declaration: {name LLVM2Lean.IR.St.WritesOnly}`St.WritesOnly`. Textbook name: modifies clause, or
  frame condition, as in Dafny.

# N
%%%
tag := "glossary-n"
number := false
htmlSplit := .never
%%%

: named assumption

  A fact about what surrounds the module, such as the C library, linked modules or the target, that
  the semantics takes as given and the user checks. No run breaks one, save the one the semantics
  watches: a callback beyond an external call's attributes ends the run in a _cut_. Not a _stated
  hypothesis_. See {ref "limits-assumptions-about-the-environment"}[Assumptions about the
  environment].

: named deviation

  A rule under which the semantics departs from LLVM's code, kept for a stated reason: UB or poison
  where neither LangRef nor LLVM's code has it, such as `undef` read as poison; `unsupported`, for
  volatile accesses of other sizes, and of other alignments on a target other than x86-64. A safety
  proof under it holds under LangRef's rules where, for a deviation that gives poison, each
  operation respects the order of values, which is unproved for some
  ({ref "limits-unproved-obligations"}[Unproved obligations]). Not a _known gap_. See
  {ref "readings-deviations-that-add-undefined-behaviour"}[Deviations that add undefined
  behaviour].

: native contract, whole-state statement

  A native contract: a function's specification proved as a _local triple_ through the lens
  {name LLVM2Lean.IR.MemInst.stL}`stL`. A whole-state statement: a triple of the whole-state program
  logic, such as a native contract lifted with the memory invariant as a hypothesis
  ({name LLVM2Lean.IR.Own.triple_of_ltripleL}`triple_of_ltripleL`). See
  {ref "ownership-local-triples"}[Local triples] and
  {ref "ownership-back-to-whole-state-statements"}[Back to whole-state statements].

: not about semantics

  Of a construct: defining nothing a run could reach, such as LangRef's notation. See
  {ref "semantics-runs-and-outcomes"}[Runs and outcomes].

: null block

  Block 0, of size 0 at address 0, which holds no object; the null pointer is block 0 at offset 0.
  See {ref "memory-blocks"}[Blocks].

# O
%%%
tag := "glossary-o"
number := false
htmlSplit := .never
%%%

: OS state

  The kernel's state of the process, FVM's `OS.State`: its descriptor table, the open file
  descriptions behind it, its ids. A field of the semantic state beside the memory, empty until the
  run's first system call installs the start, and a second memory for the program logic. See
  {ref "library-system-calls"}[System calls] and {ref "from-fvm-the-os-library"}[The OS library].
  Declaration: {name LLVM2Lean.IR.StG.os}`StG.os`.

: outcome kind

  Of an _outcome_: its FVM _error kind_: `ub` for `ub`; `unsupported` for `unsupported` and
  `illFormed`; `exhausted` for `oom`, `stackOverflow` and `cut`; `trap` for `exit` and `trap`.
  Safety claims rule out the first two; one under a stack budget, `stackOverflow` too. See
  {ref "semantics-runs-and-outcomes"}[Runs and outcomes] and {ref "from-fvm-outcome-kinds"}[Outcome
  kinds]. Declaration: {name LLVM2Lean.IR.Outcome.kind}`Outcome.kind`.

: outside stream

  A channel between the process and the world outside it, numbered as the start descriptor that
  reaches it: the trace's `out k` and `inp k` events carry the bytes written to and read from
  stream `k`. See {ref "library-output-as-trace-events"}[Output as trace events].

: owes progress

  Of an _activation_, in FVM's sense of _owe_: its function or call carries `mustprogress` or
  `willreturn`, so staying live forever without progress is UB. A loop whose latch carries
  `llvm.loop.mustprogress` owes it too, while it runs. See
  {ref "progress-activations-that-owe-progress"}[Activations that owe progress] and
  {ref "progress-loops-that-owe-progress"}[Loops that owe progress]. Declaration:
  {name LLVM2Lean.IR.mpAt}`mpAt`. Textbook name: forward progress (ISO/IEC 14882:2020,
  \[intro.progress\]).

: owned memory

  The memory a proof in FVM's program logic speaks of: the _cells_ and block records a contract
  owns, while whatever else the memory holds passes the program with no clause about it. See
  {ref "ownership"}[Owned memory].

: ownership library

  The modules under `LLVM2Lean.IR.Own`: LLVM's program logic over FVM's ownership, its resources,
  the local triples of steps and calls, the walks and the way back to whole-state statements. See
  {ref "ownership"}[Owned memory]. Declaration: {name LLVM2Lean.IR.Own.ownInts}`ownInts`.

# P
%%%
tag := "glossary-p"
number := false
htmlSplit := .never
%%%

: poison

  LLVM's deferred UB as a value: it flows through most operations and is UB only at a use LangRef
  makes UB, such as a branch on it; it is the bottom of the order of values. The semantics also
  reads `undef` as poison, a _named deviation_. See {ref "types-and-values-poison"}[Poison].
  Declaration: {name LLVM2Lean.IR.PVal.poison}`PVal.poison`.

: POSIX entry

  The ten built-ins `read`, `write`, `close`, `lseek`, `fstat`, `clock_gettime`, `getrandom`,
  `getpid`, `getppid` and `_exit`, each running its system call's row of the kernel's table, one
  kernel critical section per step. See {ref "library-the-posix-entry"}[The POSIX entry].
  Declaration: {name LLVM2Lean.IR.Libc.PosixFn}`Libc.PosixFn`.

: proof kits

  Two Lake libraries of tactics and lemmas: ProofKit (`LLVM2Lean.ProofKit`) for what needs no
  notion of LLVM, LLVMKit (`LLVM2Lean.Kit`) for LLVM2Lean's own definitions and a module's text.
  They are kernel-only: the axiom gate accepts no `bv_decide` certificate in them, and no kit
  tactic emits one; a proof that uses `bv_decide` itself adds its certificate's axiom
  ({ref "limits-compiler-trusting-tactics-and-the-axiom-gate"}[Compiler-trusting tactics and the
  axiom gate]). See
  {ref "kits"}[The proof kits].

# R
%%%
tag := "glossary-r"
number := false
htmlSplit := .never
%%%

: raw entry

  A system call by number on machine words, which the intrinsic `syscall` (from recognised inline
  assembly) and C's `syscall()` make. See {ref "library-system-calls-by-number"}[System calls by
  number]. Declarations: {name LLVM2Lean.IR.Sys.raw}`Sys.raw` (the intrinsic),
  {name LLVM2Lean.IR.Sys.syscallStart}`Sys.syscallStart` (`syscall()`).

: reading

  The semantics' answer where LangRef is unclear or leaves a case open, with the text it reads, its
  reason and evidence. Not an interpretation, one of the alternatives a judgement quantifies over,
  though those of `mustprogress` keep the names literal and transitive reading; nor lifting, the
  step from a local triple to a whole-state one. See {ref "readings"}[Readings of LangRef].

: reference, the

  llubi, LLVM's interpreter that detects UB, against which the differential test compares the
  semantics; `APFloat` in the value tables. An oracle in the testing sense, not FVM's _oracle_. See
  {ref "fidelity-llubi-as-the-reference-oracle"}[`llubi` as the reference oracle]. Textbook name:
  the test oracle of differential testing.

: refined

  Of two values: `a ⊑ b` when `b` may replace `a`; poison is at the bottom. See
  {ref "types-and-values-refinement-of-values"}[Refinement of values] and FVM's _refinement_.
  Declaration: {name LLVM2Lean.IR.Val.Refines}`Val.Refines`.

: refused

  Of a construct: the front end rejects a module that uses it, before any run. In an unreachable
  block it _skips_ such a statement instead, but for invalid IR and a call of an undeclared `llvm.*`
  name the front end does not know. See
  {ref "front-end-what-the-front-end-refuses"}[What the front end refuses] and
  {ref "front-end-unreachable-blocks"}[Unreachable blocks].

: registry

  The _activations' records_, shared by the threads, of each live activation whose pointer
  arguments carry _roots_ or that is `nofree`, which judge each thread's accesses and frees. It also
  holds FVM's _registry of initialised objects_, of the mutexes and condition variables met. See
  {ref "threads-activations-across-threads"}[Activations across threads].
  Declaration: {name LLVM2Lean.IR.Reg}`Reg`.

: root, root set, root flag

  A tag a pointer carries, naming what it is based on, kept through memory but never through an
  integer: a parameter of an _activation_ whose attributes need it, an `inrange` window, or the
  environment. A pointer the environment holds has a root set, the roots it may stand for; the root
  flag is set at the first root, for good. Not the blocks an environment step escapes first, nor a
  type-based alias metadata's type-tree root. See
  {ref "pointers-roots-what-a-pointer-is-based-on"}[Roots: what a pointer is based on] and
  {ref "calls-the-environments-approximate-root-sets"}[The environment's approximate root sets].
  Declaration: {name LLVM2Lean.IR.Root}`Root`. Textbook name: LangRef's "based on".

# S
%%%
tag := "glossary-s"
number := false
htmlSplit := .never
%%%

: safety claim

  That a call, whatever the oracles answer, ends in no outcome of _outcome kind_ `ub` or
  `unsupported` and breaks no rule judged over the whole run, such as `mustprogress` under its
  literal reading, so no run is _undecided_; a _cut_ run does not count. See
  {ref "semantics-safety-at-every-oracle"}[Safety at every oracle] and
  {ref "progress-the-safety-claims"}[The safety claims]. Declaration:
  {name LLVM2Lean.IR.SafeCallAt}`SafeCallAt`. Textbook name, for its choices: demonic
  nondeterminism.

: shadow

  A ledger per pointer argument with provenance outside the null block whose parameter carries a
  _limit_ or `dead_on_*`, or whose callee's `memory(...)`
  tells argument memory apart: the parameter's attributes and what the call has done through the
  argument. The _activation's record_ keeps it. See {ref "attributes-terms-used-throughout"}[Terms
  used throughout]. Declaration: {name LLVM2Lean.IR.ParamShadow}`ParamShadow`.

: signal state

  Of a thread: the part of the signal state that only the thread's own steps write, FVM's
  `OS.ThreadSignals`: its mask, the contexts of the handlers it is running, a forced delivery, the
  mask a call that waits for a signal saves, and its alternate signal stack. A field of the
  semantic state; a thread that `pthread_create` starts keeps its creator's mask and nothing else.
  What other threads' steps write, such as the dispositions and the pending sets, is in the _OS
  state_. See {ref "semantics-the-semantic-monad"}[The semantic monad]. Declaration:
  {name LLVM2Lean.IR.StG.sig}`StG.sig`.

: skipped

  Of a statement of an unreachable block: removed by the front end where a reachable one would be
  refused. Not a _status_. See {ref "front-end-unreachable-blocks"}[Unreachable blocks].

: slot

  A resource of _owned memory_ that an `alloca` makes: the new block's _cells_, owned in full, with
  its record, unwritten or holding an integer. Not FVM's _slot_, a count of a thread's arrivals at
  a barrier. See {ref "ownership-the-body-walk"}[The body walk]. Declarations:
  {name LLVM2Lean.IR.Own.slotU}`slotU`, {name LLVM2Lean.IR.Own.slotI}`slotI`.

: spawns

  See _may run another thread_.

: start frame

  The one _environment frame_ that belongs to no call, below the _entry function_ of a whole
  program's run; it runs the exit handlers, then ends the run. See
  {ref "semantics-the-llvm-frame"}[The LLVM frame]. Declaration:
  {name LLVM2Lean.IR.EnvFrame.start}`EnvFrame.start`.

: stated hypothesis

  A premise that a theorem states, which its user discharges or carries into a theorem of their own.
  Not a _named assumption_. See {ref "limits"}[Limits].

: status

  Of a construct: what the semantics does with it, one of _modelled_, _refused_, _unsupported_,
  _dropped_ and _not about semantics_, or several, told apart by site, mode or operand. Not
  _skipped_. See
  {ref "semantics-runs-and-outcomes"}[Runs and outcomes] and
  {ref "coverage-how-each-construct-is-classified"}[How each construct is classified].

: store size

  Of a type: its size in bits rounded up to whole bytes, the bytes a store writes. See
  {ref "modules-the-data-layout"}[The data layout]. Declaration:
  {name LLVM2Lean.IR.Ty.storeSize}`Ty.storeSize`.

: store-back

  The load and store of a `writable` argument's bytes that the semantics makes at the call, after
  LangRef's "loaded and stored back on entry". See
  {ref "calls-a-calls-arguments-in-three-passes"}[A call's arguments in three passes].

# T
%%%
tag := "glossary-t"
number := false
htmlSplit := .never
%%%

: target

  What a module is compiled for: x86-64 Linux, by default, or nvptx64 in the _GPU mode_. See
  {ref "modules-the-one-supported-target"}[The two targets]. Declaration:
  {name LLVM2Lean.IR.Target}`Target`.

# U
%%%
tag := "glossary-u"
number := false
htmlSplit := .never
%%%

: UB/control pair

  Two programs: one must end in UB, or in `unsupported` at a boundary of the semantics, with a
  message naming the check; its near variant must return a known value. They pin a check llubi does
  not see, a _named deviation_ or an `unsupported` boundary. See
  {ref "fidelity-llubi-as-the-reference-oracle"}[`llubi` as the reference oracle].

: undecided

  Of a run: one that a rule judged over the whole run neither blames nor clears, such as a run only
  the literal reading of `mustprogress` blames. The semantics does not say whether it is UB, and the
  safety claims rule it out. See
  {ref "progress-violations-of-mustprogress-and-willreturn"}[Violations of `mustprogress` and
  `willreturn`].

: `undef`

  LLVM's value that may be any bit pattern, chosen afresh at each use. The semantics reads it as
  _poison_, its first _named deviation_. See {ref "readings-undef-read-as-poison"}[`undef` read as
  poison].

: unspecified byte

  A byte whose bits the semantics does not choose; a `load` whose value depends on one is
  _unsupported_. See {ref "memory-bytes"}[Bytes] and {ref "memory-reads-of-unspecified-bytes"}[Reads
  of unspecified bytes]. Declaration: {name LLVM2Lean.IR.Byte.unspec}`Byte.unspec`.

: unsupported

  Of a construct: accepted without an exact meaning, so that a run that reaches it ends in the
  outcome `unsupported`, about which the semantics claims nothing. See
  {ref "semantics-runs-and-outcomes"}[Runs and outcomes]. Declaration:
  {name LLVM2Lean.IR.Outcome.unsupported}`Outcome.unsupported`.

# V
%%%
tag := "glossary-v"
number := false
htmlSplit := .never
%%%

: value environment, level

  Of a basic block: the values its code may name, its dominators' then its own, each at a _level_
  counted from the bottom. Not the environment, the code outside the module, nor the floating-point
  environment; a level is not FVM's _level_, which orders barriers. See
  {ref "front-end-dominator-scoped-environments"}[Dominator-scoped environments]. Declaration:
  {name LLVM2Lean.IR.Env}`Env`.

: value flags, rewrite-based flags

  Of LangRef's fast-math flags: `nnan`, `ninf` and `nsz` give an instruction a set of results and
  are modelled, but refused on `select`, phi and calls; the rewrite-based `reassoc`, `arcp`, `afn`
  and `contract` license rewrites. The semantics makes only `contract`'s, for LLVM's multiply-add
  patterns; the front end refuses the others and `fast`, with exceptions. See
  {ref "floating-point-fast-math-flags"}[Fast math flags].

: value function, criterion

  Of an operation: its total function on operands that may be poison, which passes poison on and
  adds the poison its flags call for; the few operations that can be undefined, among the integer
  ones division and remainder, have besides a criterion of UB. See
  {ref "operations"}[Terminators and value operations]. Declarations:
  {name LLVM2Lean.IR.IBinOp.eval}`IBinOp.eval`, {name LLVM2Lean.IR.IBinOp.UB}`IBinOp.UB`.

: verdict

  A tool's report on a run or a file: the interpreter's (`ret`, `ub`, `unsupported` …), the
  verdict table's on a pair of runs, `--assumptions`' on a file. Not an _outcome_. See
  {ref "fidelity-the-interpreter"}[The interpreter].

: verified text

  The module printed again without its alias metadata, named by its SHA-256; a claim that leaves
  the _alias table_ out holds for a binary built from it. See
  {ref "front-end-the-verified-text"}[The verified text]. Declarations:
  {name LLVM2Lean.Frontend.verifiedText}`verifiedText`,
  {name LLVM2Lean.Frontend.verifiedDigest}`verifiedDigest`.

# Z
%%%
tag := "glossary-z"
number := false
htmlSplit := .never
%%%

: zero oracle

  The _oracles_ that answer every choice with 0, the interpreter's default mode `det`; they make
  llubi's deterministic choices where both allow several, such as 0 for a `freeze` of poison, though
  not its layout. A run at them is one run, not a claim about every oracle. See
  {ref "fidelity-seeded-runs-of-the-interpreter"}[Seeded runs of the interpreter].

# FVM's terms
%%%
tag := "glossary-fvms-terms"
number := false
htmlSplit := .never
%%%

The manual uses these terms of FVM's, among others; each links the letter of FVM's glossary that
defines it, beside a gist: {ref "glossary-a" (remote := "fvm")}[activation], one run of a function,
call to return; {ref "glossary-b" (remote := "fvm")}[binding], judging a language's runs by a graph
model; {ref "glossary-b" (remote := "fvm")}[body view], a local triple proved over the whole state;
{ref "glossary-b" (remote := "fvm")}[budget], the most of a resource a run may use;
{ref "glossary-c" (remote := "fvm")}[cell], one item of a memory's content;
{ref "glossary-c" (remote := "fvm")}[contract], a triple for every call of a function;
{ref "glossary-e" (remote := "fvm")}[environment frame], the frame of a call into code outside the
module; {ref "glossary-e" (remote := "fvm")}[error kind], `ub`, `unsupported`, `trap` or
`exhausted`; {ref "glossary-e" (remote := "fvm")}[executable driver], a fuelled loop that runs a
semantics; {ref "glossary-f" (remote := "fvm")}[footprint], the items a request may read or write;
{ref "glossary-f" (remote := "fvm")}[frame], one activation's state;
{ref "glossary-f" (remote := "fvm")}[frame invariant], a property of every run, proved per
primitive; {ref "glossary-f" (remote := "fvm")}[frame law], a law a memory model proves of its
requests; {ref "glossary-f" (remote := "fvm")}[front end], what turns a text into a checked program;
{ref "glossary-f" (remote := "fvm")}[fuel], the most steps a run may take;
{ref "glossary-g" (remote := "fvm")}[ghost], a value a proof uses and the program does not;
{ref "glossary-g" (remote := "fvm")}[global part], the memory state no one owns;
{ref "glossary-g" (remote := "fvm")}[graph model], a predicate on a run's execution graph;
{ref "glossary-i" (remote := "fvm")}[item], a cell or a record;
{ref "glossary-l" (remote := "fvm")}[layer gate], the check that imports go down the layers;
{ref "glossary-l" (remote := "fvm")}[lens], a get and a set onto a component of a state;
{ref "glossary-l" (remote := "fvm")}[local triple], a triple over owned memory that keeps the rest;
{ref "glossary-l" (remote := "fvm")}[logging memory], a memory that logs its accesses;
{ref "glossary-m" (remote := "fvm")}[memory block], a group of cells, which may have a record;
{ref "glossary-m" (remote := "fvm")}[memory model], an instance of FVM's class `MemModel`;
{ref "glossary-o" (remote := "fvm")}[oracle], the answers a run's choices read;
{ref "glossary-o" (remote := "fvm")}[outcome], a stop without a result;
{ref "glossary-o" (remote := "fvm")}[owe], of an activation, to have to make progress or return;
{ref "glossary-p" (remote := "fvm")}[permission], the share of an item a resource holds;
{ref "glossary-p" (remote := "fvm")}[pool], threads run over one shared memory;
{ref "glossary-r" (remote := "fvm")}[record], what is owned of a memory block besides its cells;
{ref "glossary-r" (remote := "fvm")}[refinement], target runs matched by source runs;
{ref "glossary-r" (remote := "fvm")}[rely], how a request may move the global part;
{ref "glossary-s" (remote := "fvm")}[shared part], the part of a split state all threads share;
{ref "glossary-w" (remote := "fvm")}[well-formedness checker], a language's decidable test of a
program; and {ref "glossary-w" (remote := "fvm")}[whole memory], the memory of a whole state.
