import VersoManual
import FVMManual.Libraries.Memory.WeakModels
import FVMManual.Libraries.Memory.Races
import FVMManual.Libraries.Memory.Binding
import FVMManual.Libraries.Memory.Product

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "Memory libraries" =>
%%%
tag := "memory-libraries"
%%%

The _Memory libraries_ are about threads that share a memory, beyond the core's
{ref "memory-layer"}[memory layer] and the {ref "concurrency-libraries"}[Concurrency libraries].
Their first two members answer two questions about a run, and a language may use either or both.
{ref "graph-models"}[Weak memory models] says which outcomes a program's runs may have: each of its
models judges a run's execution graph. {ref "races"}[Races along a run] says which accesses of a run
race: its clock pass reads the run in order, one event at a time, and needs no graph. The third,
{ref "bindings"}[Bindings], ties a graph model to a language's runs: how the model judges them,
what a race leads to, and the theorems that a race-free program behaves as under sequential
consistency; it builds on the weak models. The fourth, {ref "memory-products"}[Memory products],
is of another kind: it makes two memories of one language state, such as its memory and an
operating system's state, one memory, and lifts a proof about either to the pair; it imports no
library.

The first two are independent: neither imports the other, and no theorem relates the pass's
happens-before to a weak model's. On a memory whose reads need not take the latest write, the
pass's races may differ from the weak model's ({ref "races-limits"}[Limits] of Races along a run);
which races a language reports belongs to its binding. The group has a folder in each part of the
code, `FVM/Libraries/Memory/`, `FVM/Tests/Memory/` and `FVM/Validations/Memory/`, and a namespace
prefix, `Memory`, but no module of its own.

{include 0 FVMManual.Libraries.Memory.WeakModels}

{include 0 FVMManual.Libraries.Memory.Races}

{include 0 FVMManual.Libraries.Memory.Binding}

{include 0 FVMManual.Libraries.Memory.Product}
