import VersoManual
import LLVM2Lean
import LLVM2LeanManual.Semantics.Machine
import LLVM2LeanManual.Semantics.FrontEnd
import LLVM2LeanManual.Semantics.Modules
import LLVM2LeanManual.Semantics.Attributes
import LLVM2LeanManual.Semantics.Memory
import LLVM2LeanManual.Semantics.Pointers
import LLVM2LeanManual.Semantics.MemoryModel
import LLVM2LeanManual.Semantics.Threads
import LLVM2LeanManual.Semantics.FloatingPoint
import LLVM2LeanManual.Semantics.TypesAndValues
import LLVM2LeanManual.Semantics.Metadata
import LLVM2LeanManual.Semantics.Instructions
import LLVM2LeanManual.Semantics.Intrinsics
import LLVM2LeanManual.Semantics.Library
import LLVM2LeanManual.Semantics.Jumps
import LLVM2LeanManual.Semantics.Coverage
import LLVM2LeanManual.Semantics.Readings

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "The semantics" =>
%%%
tag := "semantics"
%%%

This part gives LLVM IR its meaning in Lean. Its chapters follow LLVM's Language Reference
(LangRef) in its order, so that a reader who knows LangRef finds each rule where they would look
for it. LangRef's Abstract and Introduction set what it describes: one IR in three equivalent
forms, an in-memory representation inside the compiler, an on-disk bitcode and a human-readable
assembly language, of which LangRef describes the third. That text is what LLVM2Lean reads
({ref "front-end"}[Reading a module]). Two companion documents of LangRef, `UndefinedBehavior.md`
and `Atomics.md`, are part of the specification too.

The meaning is built on {ref "fvm" (remote := "fvm")}[FVM], the formal virtual machine: a Lean
library that gives programs a meaning and proves once the rules for reasoning about them. One Lean
definition is both the specification of a program's runs and the interpreter that runs it.

The first chapter, {ref "semantics-runs-and-the-machine"}[Runs and the machine], says what every
other chapter stands on: how a run ends, the machine that runs a call, and the oracles that make the
choices LangRef leaves open. Each chapter, with the LangRef sections it takes:

:::table +header
*
  * chapter of this part
  * LangRef sections
  * subject
*
  * {ref "front-end"}[Reading a module]
  * Well-Formedness, Syntax, Identifiers, Debug Records
  * how text becomes a checked module
*
  * {ref "modules"}[Modules and global values]
  * Module Structure, Linkage Types, Global Variables, Functions, Aliases, Data Layout, Target
    Triple, Intrinsic Global Variables
  * globals, functions, the data layout and the two targets
*
  * {ref "attributes"}[Attributes and operand bundles]
  * Parameter Attributes, Function Attributes, Call Site Attributes, Operand Bundles
  * what an attribute promises, and how a run checks it
*
  * {ref "memory"}[Memory]
  * Allocated Objects, Object Lifetime, Volatile Memory Accesses, Memory Use Markers
  * memory blocks, bytes and lifetimes
*
  * {ref "pointers"}[Pointers]
  * Pointer Aliasing Rules, Pointer Capture
  * provenance, aliasing and capture
*
  * {ref "memory-model"}[The memory model and atomic orderings]
  * Memory Model for Concurrent Operations, Atomic Memory Ordering Constraints; `Atomics.md`
  * what a read may return when threads share memory
*
  * {ref "threads"}[Threads and GPU launches]
  * Convergence Intrinsics
  * threads, locks and kernel launches
*
  * {ref "floating-point"}[Floating point]
  * Floating-Point Environment, Behavior of Floating-Point NaN values, Floating-Point Semantics,
    Fast-Math Flags, the floating-point intrinsics
  * formats, NaNs, the environment and fast-math
*
  * {ref "types-and-values"}[Types and values]
  * Type System, Constants, Undefined Values, Poison Values, Constant Expressions;
    `UndefinedBehavior.md`, Deferred UB
  * types, constants, `undef`, `poison` and `freeze`
*
  * {ref "metadata"}[Metadata]
  * Named Metadata, Metadata, Module Flags Metadata
  * the metadata a run reads
*
  * {ref "instructions"}[Instructions], in five chapters:
    {ref "instructions-how-an-instruction-runs"}[How an instruction runs],
    {ref "operations"}[Terminators and value operations],
    {ref "memory-access"}[Memory access and addressing operations],
    {ref "conversions"}[Conversion and other operations], {ref "calls"}[Calls]
  * Instruction Reference; Personality Function, Variable Argument Handling Intrinsics, Exception
    Handling Intrinsics
  * terminators and value operations, memory accesses, conversions, calls and exceptions
*
  * {ref "intrinsics"}[Intrinsic functions]
  * Intrinsic Functions and its sections
  * the intrinsics no other chapter takes
*
  * {ref "library"}[Library functions]
  * none: C17 and POSIX.1-2024
  * the C library functions the semantics runs itself
*
  * {ref "jumps"}[Non-local jumps]
  * none: C17 7.13, the `returns_twice` attribute
  * `setjmp` and `longjmp`, and what memory holds at the second return
*
  * {ref "coverage"}[Coverage]
  * every section
  * the status of every construct
*
  * {ref "readings"}[Readings of LangRef]
  * every section
  * where LangRef is unclear, the reading chosen and its reason
:::

Later parts take up what this one leaves: {ref "from-fvm"}[What LLVM2Lean takes from FVM], the
machine, memory and libraries the semantics builds on; {ref "fidelity"}[Fidelity], how the semantics
is tested against LLVM; {ref "proofs"}[Proofs], how programs are proved, with the program logic, the
safety claims of {ref "progress"}[Termination and progress], and refinement; {ref "limits"}[Limits],
what neither proofs nor tests cover; and the {ref "reference"}[Reference], the modules, each with
the chapter that explains it.

{include 0 LLVM2LeanManual.Semantics.Machine}

{include 0 LLVM2LeanManual.Semantics.FrontEnd}

{include 0 LLVM2LeanManual.Semantics.Modules}

{include 0 LLVM2LeanManual.Semantics.Attributes}

{include 0 LLVM2LeanManual.Semantics.Memory}

{include 0 LLVM2LeanManual.Semantics.Pointers}

{include 0 LLVM2LeanManual.Semantics.MemoryModel}

{include 0 LLVM2LeanManual.Semantics.Threads}

{include 0 LLVM2LeanManual.Semantics.FloatingPoint}

{include 0 LLVM2LeanManual.Semantics.TypesAndValues}

{include 0 LLVM2LeanManual.Semantics.Metadata}

{include 0 LLVM2LeanManual.Semantics.Instructions}

{include 0 LLVM2LeanManual.Semantics.Intrinsics}

{include 0 LLVM2LeanManual.Semantics.Library}
{include 0 LLVM2LeanManual.Semantics.Jumps}

{include 0 LLVM2LeanManual.Semantics.Coverage}

{include 0 LLVM2LeanManual.Semantics.Readings}
