import VersoManual
import LLVM2LeanManual.Semantics.Instructions.Step
import LLVM2LeanManual.Semantics.Instructions.Operations
import LLVM2LeanManual.Semantics.Instructions.MemoryAccess
import LLVM2LeanManual.Semantics.Instructions.ConversionsAndOther
import LLVM2LeanManual.Semantics.Instructions.Calls

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Instructions" =>
%%%
tag := "instructions"
%%%

LangRef's instruction reference sorts the instructions into ten groups and ends with debug records
(LangRef `c46feed`, "Instruction Reference"). This part's first chapter,
{ref "instructions-how-an-instruction-runs"}[How an instruction runs], says what the step of every
instruction shares. The next four take LangRef's groups in its order, so that a reader who knows
where LangRef states a rule finds LLVM2Lean's reading of it in the same place. One group, Other
Operations, holds instructions of several subjects, and its rows below split it:

:::table +header
*
  * LangRef's group
  * chapter
*
  * Terminator Instructions
  * {ref "operations"}[Terminators and value operations]
*
  * Unary Operations, Binary Operations, Bitwise Binary Operations
  * {ref "operations"}[Terminators and value operations]
*
  * Byte Operations, Vector Operations, Aggregate Operations
  * {ref "operations"}[Terminators and value operations]
*
  * Memory Access and Addressing Operations
  * {ref "memory-access"}[Memory access and addressing operations]
*
  * Conversion Operations
  * {ref "conversions"}[Conversion and other operations]
*
  * Other Operations: `icmp`, `fcmp`, `phi`, `select`, `freeze`
  * {ref "conversions"}[Conversion and other operations]
*
  * Other Operations: `call`, `va_arg`, `landingpad`
  * {ref "calls"}[Calls], with the terminators `invoke` and `resume`
*
  * Other Operations: `catchpad`, `cleanuppad`
  * {ref "operations-terminators"}[Terminators], which lists them among the refused
*
  * Debug Records
  * none: the front end drops them
    ({ref "front-end-what-the-front-end-drops"}[What the front end drops])
:::

Some rules hold for many instructions, and each is explained once.
{ref "types-and-values"}[Types and values] defines poison and `undef`, and the order "more defined
than" under which replacing poison by any value is sound. LangRef names two
instructions that stop poison from passing on: `select`, whose poison arm does not matter when the
condition picks the other ({ref "types-and-values-poison"}[Poison]), and `freeze`, which turns
poison into some value ({ref "types-and-values-freeze"}[Freeze]). The floating-point instructions
share one account of their results, NaNs and flags
({ref "floating-point-floating-point-instructions"}[Floating-point instructions]), and the calls
of LLVM's own functions have a chapter of their own ({ref "intrinsics"}[Intrinsic functions]).

{include 0 LLVM2LeanManual.Semantics.Instructions.Step}

{include 0 LLVM2LeanManual.Semantics.Instructions.Operations}

{include 0 LLVM2LeanManual.Semantics.Instructions.MemoryAccess}

{include 0 LLVM2LeanManual.Semantics.Instructions.ConversionsAndOther}

{include 0 LLVM2LeanManual.Semantics.Instructions.Calls}
