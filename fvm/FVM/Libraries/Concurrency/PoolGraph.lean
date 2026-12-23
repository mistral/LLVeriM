import FVM.Libraries.Concurrency.PoolGraph.Logged
import FVM.Libraries.Concurrency.PoolGraph.OfTrace
import FVM.Libraries.Concurrency.PoolGraph.OneThread
import FVM.Libraries.Concurrency.PoolGraph.Ann
import FVM.Libraries.Concurrency.PoolGraph.Basic
import FVM.Libraries.Concurrency.PoolGraph.Exact
import FVM.Libraries.Concurrency.PoolGraph.Infinite
import FVM.Libraries.Concurrency.PoolGraph.Reach
import FVM.Libraries.Concurrency.PoolGraph.Snoc
import FVM.Libraries.Concurrency.PoolGraph.Take
import FVM.Libraries.Concurrency.PoolGraph.Run
import FVM.Libraries.Concurrency.PoolGraph.Judged

/-!
# The graph of a pool run

The graph of a pool run, read off the run, so that a graph model judges the pool's runs
(docs: graph of a pool run). Everything is in the namespace `FVM.Concurrency`.

* `PoolGraph.Logged`: accesses (`Access`), the accesses of a memory operation (`MemEvents`) and
  their laws (`LawfulMemEvents`), and the logging memory (`Logged`), a memory model that appends
  every operation's accesses to a log, with its hook `Logged.delta`; it keeps the frame laws
  (`Logged.lawful`) and read determinism (`Logged.readDet`);
* `PoolGraph.OfTrace`: the run of a computation of the trace base (`Run.ofT`), through the known
  part of its stream (`known`, `Run.ofStr`); its finite prefixes are the stream's known prefixes
  (`Run.ofStr_isPrefix`), so a safety model judges it by them (`IsSafety.ofStr_iff`);
* `PoolGraph.OneThread`: the graph of one thread's labels (`oneThread`, `oneThread_po`) and of a
  trace (`Graph.ofTrace`);
* `PoolGraph.Ann`: labelled runs (`LabRun`, `labelRun`), the graph with reads-from and coherence
  read off the keys the events carry (`poolGraph`, `poolGraph_wf`, `poolGraph_of_sameThreads`),
  and the run order on its events (`LabRun.idAt`, `obsSeq_ids`);
* `PoolGraph.Basic`: the graph of a pool run over the logging memory (`poolRunGraph`,
  `Reach.obsSeq`), its program-order and causal edges forward in the run
  (`poolRunGraph_poStep_lt`, `poolRunGraph_cau_lt`), and the log of a logging memory along a run
  (`Reach.log_eq`);
* `PoolGraph.Exact`: a memory that checks the model at each step is exact: for a prefix-closed
  model, every linearization of a well-formed consistent graph is a run it accepts (`linExact`);
  for a prefix-closed porf-acyclic model, among well-formed graphs, the consistent ones are the
  graphs of the runs it accepts that respect them (`corresponds`);
* `PoolGraph.Infinite`: the graph of a run that may not end (`poolRunIG`), and graph models as
  models of runs (`GraphModel.runModel`, `GraphModel.runModel_fin`);
* `PoolGraph.Reach`: the log image of a prefix-closed porf-acyclic graph model is prefix-reachable
  (`logCons_prefixReachable`);
* `PoolGraph.Snoc`, `PoolGraph.Take`: the graph of a log extended by one entry (`poolGraph_snoc`)
  and of a prefix of a log (`poolGraph_take`);
* `PoolGraph.Run`: the per-thread graph of a run of the trace base, a continuous projection of its
  trace (`PG.ofRun_csup`, `runGraph_csup`);
* `PoolGraph.Judged`: judged runs, whose faulting moves keep a sublist of their plain events, are
  runs of arbitrary continuation with plain events left out (`ReachJ.thin`), so they have the pool's
  shape (`RunJ.logShape`, `RunJ.slotsFirst`) and acyclic program order and causal edges
  (`RunJ.poolRunGraph_po_cau_acyclic`).

The library imports the core's trace and memory layers, `Concurrency.Graph` and `Concurrency.Pool`,
and nothing of the pool logic. The clock pass, happens-before along a run, is the library
`Memory.Races`.
-/
