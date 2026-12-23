import VersoManual
import FVMManual.Libraries.Concurrency.Graphs
import FVMManual.Libraries.Concurrency.Pool
import FVMManual.Libraries.Concurrency.PoolLogic
import FVMManual.Libraries.Concurrency.PoolGraph

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "Concurrency libraries" =>
%%%
tag := "concurrency-libraries"
%%%

The _Concurrency libraries_ give a meaning to threads that share the memory of the core's
{ref "memory-layer"}[memory layer], and the means to prove what holds in their runs. A sequential
language uses none of them, and a language whose programs run threads uses those it needs. The
five, in the order of their chapters, each import, among them, only earlier ones:

- `Concurrency.Graph` and `Concurrency.Model`, in {ref "graphs-and-models"}[Graphs and models],
  record what a run's threads did in an execution graph and judge the graph by a graph model, with
  no scheduler and no memory to run;
- `Concurrency.Pool`, in {ref "pool-layer"}[The pool], runs threads over one shared memory
  and judges each whole run by a model of runs;
- `Concurrency.PoolLogic`, in {ref "pool-logic"}[The pool logic], proves what holds in every
  interleaving of the pool's threads from proofs about each thread's steps;
- `Concurrency.PoolGraph`, in {ref "pool-graph"}[The graph of a pool run], reads a graph off a pool
  run, so that a graph model judges the pool's runs.

The {ref "memory-libraries"}[Memory libraries] other than the memory products,
{ref "sync-objects"}[Synchronisation objects], {ref "gpu-kit"}[GPU kernel launches] and the
{ref "os"}[Operating system] build on them. The group has a folder for its libraries,
`FVM/Libraries/Concurrency/`, and one for their tests, `FVM/Tests/Concurrency/`, but no module of
its own; its libraries declare in one namespace, `FVM.Concurrency`, apart from lemmas that extend a
type of the core for dot notation.

{include 0 FVMManual.Libraries.Concurrency.Graphs}

{include 0 FVMManual.Libraries.Concurrency.Pool}

{include 0 FVMManual.Libraries.Concurrency.PoolLogic}

{include 0 FVMManual.Libraries.Concurrency.PoolGraph}
