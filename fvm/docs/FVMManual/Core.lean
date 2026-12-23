import VersoManual
import FVM.Core
import FVMManual.Ideas
import FVMManual.Base
import FVMManual.Iteration
import FVMManual.Logic
import FVMManual.Machine
import FVMManual.Bases
import FVMManual.Trace
import FVMManual.Effects
import FVMManual.Choice
import FVMManual.Memory

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "The core" =>
%%%
tag := "core"
%%%

The _core_ of FVM is what every language built on FVM uses: its {ref "fvm"}[pipeline] and the
layers that extend it. The lowest layers, from the base to the machine, build the pipeline. The
trace, effects and choice layers extend it to runs that never end, to commands that read oracles,
and to choices and refinement; the memory layer, to programs that reach a memory. FVM is for
low-level languages, whose semantics always have a memory, so the memory layer is part of the core.

What some languages do without sits beside the core, in {ref "libraries"}[libraries]; the part on
them gives the criterion. The meaning of threads that share the memory is left to the
{ref "concurrency-libraries"}[Concurrency libraries], since a sequential language runs no threads.

Besides one chapter per layer, this part has {ref "ideas"}[The main ideas], a tour of the whole
design, and {ref "bases"}[The bases], a chapter that is not a layer, on the monads over which FVM
states its theorems about runs. The {ref "base-layer"}[base layer's chapter] also teaches the order
theory that the layers rely on, and the {ref "logic-layer"}[logic layer's chapter] recalls Lean's
program logic. The layer gate, `scripts/layers.py`, checks that each layer imports only the
lower ones ({ref "maintaining-layers-and-imports"}[Layers and imports]). The layers, lowest first:

:::table +header
*
  * layer
  * modules
  * gives
*
  * {ref "base-layer"}[base]
  * `FVM.Core.Order`, `FVM.Core.Iter`, `FVM.Core.IterMorph`
  * the loop operator {name}`FVM.iter`, the type class {name}`FVM.BindAdm` and the order facts
    behind them, and changes of monad that commute with loops
*
  * {ref "iteration-layer"}[iteration]
  * `FVM.Core.Iteration`
  * equations between loops, loops run for at most a given number of steps, and recursive calls
    under an error handler
*
  * {ref "logic-layer"}[program logic]
  * `FVM.Core.Logic`
  * control-flow graphs run as one loop, and the proof rules that `vcgen` applies to loops, graphs
    and recursive functions
*
  * {ref "machine-layer"}[machine]
  * `FVM.Core.Machine`
  * calls: a big step and a step-by-step machine from one description of a language's functions,
    proved equal; budgets; theorems about how runs end
*
  * {ref "trace-layer"}[trace]
  * `FVM.Core.Trace`, whose event steps, `FVM.Core.Trace.Step*`, are a lower part
  * the trace base, whose runs keep their events even when they never end; the kinds of run;
    runs read as the steps of an event step
*
  * {ref "effects-layer"}[effects]
  * `FVM.Core.Effects`
  * the semantic monad {name FVM.SemM}`SemM`, whose reader holds two oracles: one for internal
    choices, one for the answers from outside the program; FVM's budget theory
*
  * {ref "choice-layer"}[choice]
  * `FVM.Core.Choice`
  * commands that take a choice, with their triples, and refinement between two programs
*
  * {ref "memory-layer"}[memory]
  * `FVM.Core.Memory`
  * memory models with footprints and laws, a separation logic over any of them, a program logic
    for programs that reach the memory through a lens, and requests that compiled code runs in
    place
:::

{include 0 FVMManual.Ideas}

{include 0 FVMManual.Base}

{include 0 FVMManual.Iteration}

{include 0 FVMManual.Logic}

{include 0 FVMManual.Machine}

{include 0 FVMManual.Bases}

{include 0 FVMManual.Trace}

{include 0 FVMManual.Effects}

{include 0 FVMManual.Choice}

{include 0 FVMManual.Memory}
