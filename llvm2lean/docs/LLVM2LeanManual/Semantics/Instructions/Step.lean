import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "How an instruction runs" =>
%%%
tag := "instructions-how-an-instruction-runs"
%%%

The chapters of this part give each instruction its rule. This chapter says what the rules share:
how one instruction runs as one step of its function, the outcomes a step may end in and the
order in which it checks for them, and, for the memory instructions, which failures LLVM2Lean
makes undefined behaviour and which poison. Its terms are those of
{ref "semantics"}[The semantics] and of FVM, linked at their first use.

# The instruction step
%%%
tag := "instructions-the-instruction-step"
%%%

One run of a function, from its call to its return, is an _activation_ in FVM's terms, and its
state is its _frame_ ({ref "glossary-a" (remote := "fvm")}[FVM's glossary, "activation"]). The
frame of a defined function holds the basic block that runs, the position of the next instruction
in it, and its _value environment_, the values that the basic block can read, one per _level_,
read by position ({ref "semantics-the-llvm-frame"}[The LLVM frame];
{ref "front-end-dominator-scoped-environments"}[Dominator-scoped environments]). The frame's step
runs the instruction at that position and pushes the instruction's value at a new level, `unit`
for an instruction without a result, such as `store`. A _block_, alone, is a block of memory
({ref "memory-blocks"}[Blocks]); the blocks that an activation's `alloca`s allocate are held by
its _memory frame_, which the memory keeps apart from the frame
({ref "memory-frame-ownership-in-one-record"}[Memory frames]).

Most instructions run in one function, {name LLVM2Lean.IR.Inst.exec}`Inst.exec`, which reads the
operands from left to right and computes. The frame's step runs it after the effect check, which
judges what the instruction reads and writes against the attributes of the running activations,
such as `memory(...)` ({ref "attributes-the-effect-check"}[The effect check]). Three kinds of
instruction are steps of the frame instead. A call other than an intrinsic's suspends the frame
and starts the callee's ({ref "calls-a-call"}[A call]), and an intrinsic runs within the step
({ref "intrinsics-an-intrinsic-runs-in-its-callers-frame"}[An intrinsic runs in its caller's
frame]); an `alloca` is charged to the stack before its block is placed
({ref "memory-access-alloca"}[alloca]); a terminator ends the basic block
({ref "operations-terminators"}[Terminators]). A `phi` is no step at all: the front end makes it a
parameter of its basic block, bound by the jump that enters it ({ref "conversions-phi"}[`phi`]).

A step ends in a value or in an _outcome_, an end of the whole run. Three outcomes matter most
here: `ub`, immediate undefined behaviour; `unsupported`, a construct the semantics does not
model; and `illFormed`, the failure of a check that the checker guarantees never fails
({ref "semantics-runs-and-outcomes"}[Runs and outcomes]). A module that the front end refuses
never runs, so no step meets it.

A step checks in one order, first the undefined behaviour that LangRef decides for this step from
the operands it has read, then `unsupported`, then the value
({ref "semantics-refusals-come-after-decided-ub"}[Refusals come after decided UB]), but for a few
exceptions, listed there. The order matters when one step does both, as a call may: an attribute
makes its poison argument undefined behaviour, and another attribute of the same call is not
modelled. Answering `unsupported` first would turn a real bug into no claim at all, which the tool
would then fail to report. Undefined behaviour that a step only makes possible belongs to the later
step that meets it: a `ret` ends the blocks of its memory frame, and a later `store` to one of them
is that `store`'s undefined behaviour.

Some steps need a number that LangRef leaves to the implementation: the value `freeze` gives
poison, the bits of a NaN, the address of a new block. The step reads it from the _internal
oracle_, and each such reading is an _internal choice_; a claim about every run is a claim at every
oracle ({ref "semantics-oracles"}[Oracles]).

The instruction type, {name LLVM2Lean.IR.Inst}`Inst`, records each operand with its declared type.
With operands of those types, as the checker guarantees, the step of an instruction never ends in
`illFormed` and returns a value of its result type
({name LLVM2Lean.IR.Sound.instOk}`Sound.instOk`; {ref "front-end-the-checker-is-sound"}[The
checker is sound]). A proof about a program then never meets a value of the wrong shape.

FVM asks a frame's step neither to call nor to loop: a call goes back to FVM, and a loop is the
step taken again ({ref "machine-layer-three-rules-for-a-frame-semantics" (remote := "fvm")}[FVM's
rules for a frame semantics]). Handing a call back to the machine meets the first rule,
and a step that runs one instruction and contains no loop meets the second; one instruction per
step also makes the steps of a run the instructions of the program, the unit in which LangRef
states its rules. The work of a step is split in two layers. The value layer, the modules under
`LLVM2Lean.IR.Value`, holds pure functions on values, so that the proofs about operations do not
mention a state; the step layer, under `LLVM2Lean.IR.Sem`, adds memory, internal choices and
outcomes.

## UB and poison of each memory instruction
%%%
tag := "instructions-ub-and-poison-of-each-memory-instruction"
%%%

Where LangRef lets an instruction fail, the semantics chooses between undefined behaviour, which a
safe run never reaches, and poison, which a run may carry until something uses it. For the value
operations the choice is one table, in {ref "operations-poison-and-ub-of-integer-operations"}[Poison
and UB of integer operations]. The memory instructions spread over five chapters, so their summary
sits here, in the chapter on what every step shares. Read it as an index: each row names the main
cases, in terms that the linked section defines, and that section gives every case and its reason.
A row's "afterwards" is the result of a later step that the instruction prepares.

:::table +header
*
  * instruction
  * immediate undefined behaviour
  * poison
  * `unsupported`
  * explained in
*
  * `alloca`
  * a poison count; a size of 2^63 bytes or more
  * the contents, until written
  * none (over the stack budget, the run ends in `stackOverflow`)
  * {ref "memory-access-alloca"}[alloca]
*
  * `load`
  * a poison pointer; a block that is null, freed or absent; out of bounds; misaligned; `!noundef`
    on a value with poison
  * bytes never written; a dead block's bytes; a value that breaks its `!range`, `!nonnull` or
    `!align`
  * an address without provenance that does not resolve to a block; a dead block whose addresses
    another block has taken; some reads of a caller's block during a `tail` call
  * {ref "memory-access-load-and-store"}[load and store],
    {ref "memory-access-metadata-on-a-load"}[Metadata on a load]
*
  * `store`
  * a poison pointer; a block that is null, freed or absent; out of bounds; misaligned; a write
    to a dead block or to read-only memory
  * none
  * an address without provenance that does not resolve to a block
  * {ref "memory-access-load-and-store"}[load and store]
*
  * `cmpxchg`, `atomicrmw`
  * as for `store`, the access check of a failed `cmpxchg` as for `load`; a `cmpxchg` that
    compares a label address with a pointer other than null
  * `atomicrmw`: the value read, as for `load`, and an integer operation's result when the value
    read or the operand is poison
  * a `cmpxchg` comparison that involves poison; bytes that a `memory(write)` or `initializes`
    attribute makes it read as poison; some comparisons of pointers
  * {ref "memory-access-cmpxchg-and-atomicrmw"}[cmpxchg and atomicrmw]
*
  * `getelementptr`
  * none
  * a poison operand; a broken `inbounds`, `nusw` or `nuw` promise
  * some `inbounds` computations from an address without provenance
  * {ref "memory-access-getelementptr"}[getelementptr]
*
  * `icmp` on pointers
  * a label address, or a pointer computed from one, compared with a pointer other than null
  * a poison operand; `samesign` with sign bits that differ; an `inrange` window
  * the address of an `unnamed_addr` object compared with a pointer other than null
  * {ref "conversions-comparing-pointers-with-icmp"}[Comparing pointers with icmp]
*
  * `ptrtoint`, `ptrtoaddr`, `inttoptr`
  * none
  * a poison operand; a pointer with an `inrange` window
  * the address of a label or of an `unnamed_addr` object; an address that a `captures` attribute
    keeps unread
  * {ref "conversions-pointers-and-integers"}[Pointers and integers]
*
  * `llvm.lifetime.start`, `llvm.lifetime.end`
  * a pointer without provenance; a freed block, or a live block that is not an `alloca` of the
    innermost memory frame
  * `start` makes the contents poison
  * `start` on an `alloca` that `llvm.stackrestore` popped (`end` there does nothing)
  * {ref "memory-llvmlifetimestart-and-llvmlifetimeend"}[llvm.lifetime.start and
    llvm.lifetime.end]
*
  * `llvm.memcpy`, `llvm.memmove`, `llvm.memset`
  * a poison length; a range that an access would reject; overlapping ranges of a `memcpy`,
    unless they are equal
  * none of their own: poison bits are copied as they are
  * as for `load` and `store`
  * {ref "intrinsics-standard-c-library-intrinsics"}[Standard C library intrinsics]
*
  * `ret`, `resume`
  * none of their own; afterwards, a `store` to one of the `alloca` blocks of their memory
    frame, which they end
  * afterwards, a `load` from one of those blocks
  * afterwards, a `load` from one whose addresses another block has taken
  * {ref "calls-how-a-frame-ends-return-or-unwind"}[How a frame ends: return or unwind]
:::

# Operation vocabularies
%%%
tag := "instructions-operation-vocabularies"
%%%

The names of the operations and their flags, such as {name LLVM2Lean.IR.IBinOp}`IBinOp` for the
integer binary operations and {name LLVM2Lean.IR.IFlags}`IFlags` for their flags, are in one file
with no meaning attached, `LLVM2Lean.IR.Ops`. The syntax and the values both import it, so an
instruction and the function that gives its value name the same operation. Which flags an
operation may carry is a rule of the checker,
{name LLVM2Lean.IR.IFlags.legalFor}`IFlags.legalFor`, as in LLVM: `nsw` and `nuw` on `add`, `sub`,
`mul` and `shl`, `exact` on the divisions and right shifts, `disjoint` on `or`.
