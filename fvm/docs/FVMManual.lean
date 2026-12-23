import VersoManual
import FVMManual.Core
import FVMManual.Libraries
import FVMManual.Maintaining
import FVMManual.BuildingALanguage
import FVMManual.Credits
import FVMManual.Glossary

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "FVM documentation" =>
%%%
tag := "fvm"
shortTitle := "FVM"
%%%

FVM, the formal virtual machine, is a Lean 4 library that gives programs a meaning and proves
theorems about them once, for every language that supplies a few parameters: at least a monad, the
types of its calls, frames and results, and a description of its functions
({ref "ideas-what-a-language-supplies"}[What a language supplies]). FVM names no language itself:
each language built on it is a package of its own.

The design is a _pipeline_ of four _stages_: commands, blocks, the fixpoint and verification
conditions. A language's single _commands_ are actions in its monad. They compose into _blocks_,
loop-free programs that end by saying what runs next. A program of many blocks, or of functions
that call each other, is brought to one step, which a loop repeats
({ref "ideas-control-flow-graphs"}[Control-flow graphs], {ref "ideas-calls"}[Calls]). The loop is a
_least fixpoint_: the solution of the equation "one step, then the loop again" that gives a result
only where the equation forces one
({ref "background-a-loop-as-a-least-fixpoint"}[A loop as a least fixpoint]). On that fixpoint,
Lean's tactic `vcgen` turns a correctness claim into _verification conditions_, plain goals to
prove.

FVM's core is what every language built on FVM uses. It is built in layers, each importing only
the lower ones: the lowest build the pipeline, and the higher ones extend it to more programs and
runs, up to programs that reach a memory, which every low-level language has. Beside the core,
libraries hold what a language may do without, such as a floating-point arithmetic, a weak memory
model, or the meaning of threads that share the memory, which a sequential language never needs.
No theorem of the core depends on a library ({ref "libraries"}[Libraries] gives the criterion).

The manual has a numbered part for each, {ref "core"}[The core] and {ref "libraries"}[Libraries],
then four chapters that serve both: {ref "maintaining"}[Working on FVM],
{ref "building-a-language"}[Building a language on FVM], {ref "credits"}[Credits] and the
{ref "glossary"}[Glossary].

*Who it is for.* This manual is for people who review or maintain FVM, or build a language on it.
It explains what each part does, why it is built that way, and what its main theorems say, with
examples that the build checks. It assumes Lean 4, monads and monad transformers, and triples of a
precondition and a postcondition. It teaches the rest: least fixpoints and the proofs about them,
Lean's library `Std.WP` and its tactic `vcgen`, and the project's vocabulary, which the glossary
collects.

*Where to start.* The pipeline carries the design and every layer builds on it, so read in this
order:

1. {ref "ideas"}[The main ideas], from {ref "ideas-commands"}[Commands] to
   {ref "ideas-verification-conditions"}[Verification conditions]: the pipeline, in six short
   sections. The sections after them sum up what the machine layer, each higher layer and the
   Concurrency libraries add, one follows undefined behaviour from one thread to a pool, and the
   last lists what a language supplies.
2. The layers' chapters, from the lowest up, since each layer builds only on the lower ones. The
   {ref "base-layer"}[base layer's chapter] teaches the order theory that the layers rely on, by
   example, and the {ref "logic-layer"}[logic layer's chapter] opens with Lean's program logic.
   {ref "bases"}[The bases], between the machine and trace chapters, is not a layer: it describes
   the three bases (`Option`, the log base and the trace base), the four monads over which FVM
   states its theorems about runs, and how a language chooses a base.
3. A library's chapter, after the chapters of the layers and libraries it builds on, which its
   opening names.

The chapter of a layer or a library explains it, then gives the declarations of its modules in a
`Reference` part, with the docstrings of the main ones. To change the code, read
{ref "maintaining"}[Working on FVM], then `CONTRIBUTING.md` at the root of FVM's package. To build
a language on FVM, as a package of its own, read
{ref "building-a-language"}[Building a language on FVM].

{include 0 FVMManual.Core}

{include 0 FVMManual.Libraries}

{include 0 FVMManual.Maintaining}

{include 0 FVMManual.BuildingALanguage}

{include 0 FVMManual.Credits}

{include 0 FVMManual.Glossary}
