import FVM.Libraries.Concurrency.Graph.DropKind
import FVM.Libraries.Concurrency.Graph.Basic
import FVM.Libraries.Concurrency.Graph.Prefix
import FVM.Libraries.Concurrency.Graph.Construct
import FVM.Libraries.Concurrency.Graph.Lin
import FVM.Libraries.Concurrency.Graph.Infinite
import FVM.Libraries.Concurrency.Graph.Ext
import FVM.Libraries.Concurrency.Graph.NoLeave

/-!
# Execution graphs

Graphs are views of runs: per-thread label sequences, reads-from and coherence, finite, partial
or infinite (docs: graphs and models, "Graphs"). Everything is in the namespace
`FVM.Concurrency`.

* `DropKind`: how a drop from a barrier, an arrival at one or a spawn synchronises (`DropKind`:
  `sync` or `unsync`), which a drop's, an arrival's and a spawn's label carry, as do the pool's
  drop, arrival and spawn events;
* `Basic`: labels `Lab` (accesses, fences, observable events, `spawn` with its `DropKind`, `join`,
  failed joins, `detach`, a barrier's `arrive` and `drop` with their `DropKind`, and `leave`),
  `Eid`, `Graph`; relations `Rel`, `Acyclic`; program order `po` with creation, join, spawn-join,
  failed-join and barrier edges (`sb`, `spawnE`, `joinE`, `sjE`, `badE`, `barE`, `poStep`), defined
  from names and labels (`Lab.poEdge`; by kind, `poStep_iff_union`), `rfE`, `fr`, `porf`,
  `porfStep`, `acyclic_porf_iff`; the causal edges, with no visibility (`Lab.cauEdge`, `cau`,
  `porfc`, `porfcStep`, `acyclic_porfc_iff`, `cau_eq_empty_of`, `not_cau_of_lab`); `Wf`, `ValOk`,
  `SyncWf`,
  `po_eq_of_lab`; thread `0` first, `InitFirst`, `InitThread`; `IsLin`, `obsSeq`, `obsThread`;
* `Prefix`: `restrict`, `RfClosed`, `PorfClosed`, `dropLast`, `lastOf`, `size`; `Wf.restrict`,
  `ValOk.restrict`, `SyncWf.restrict`, `porfStep_restrict`, `po_restrict`, `size_dropLast`;
  `InitFirst.whole`;
* `Construct`: `GraphModel`, `GraphModel.PorfAcyclic`, `GraphModel.PrefixClosed`; `Built`,
  `Built.porf_acyclic`, `drop_maximal`, `built_iff_porf`, `built_iff`;
* `Lin`: `IsLin.acyclic`, `topo_sort`, `exists_lin`;
* `Infinite`: partial graphs `PG` (`PG.csup_apply`, `PG.prefix_of_le`, `PG.adm_gapFree`); possibly
  infinite graphs `IG` (`IG.instCCPO`), their edges `IG.porfStep` and well-formedness `IG.Wf`
  (`IG.adm_wf`); `IG.ofGraph`, `IG.ofGraph_wf`, closed finite prefixes `PrefixOf`
  (`IG.ofGraph_restrict_prefix`, `PrefixOf.porfClosed`), `compact`; `ConsistentInfWf`,
  `ConsistentInf`, `adm_consistentInf`, `ReadsEvents`, `consistentInf_ofGraph`;
* `Ext`: `Graph.snoc` (one label appended to a thread), `Graph.next`, `snocThr`; how labels,
  locations, reads-from and coherence of the extended graph relate to the original's (`lab_snoc`,
  `rf_snoc_ne`, …);
* `NoLeave`: thread ends and the causal edges: `NoLeave` (no unsynchronised spawn, no detach, no
  leave of a phase at which an unsynchronised arrival is logged, nor of the first phase an
  unsynchronised drop counts in), `cau_empty_of_noLeave`,
  `NoLeave.of_noCausal`, `NoLeaveLabs`, `NoLeave.of_labs`.

`DropKind` imports nothing, `Basic` only `DropKind`, and `Prefix`, `Construct`, `Lin`, `Ext` and
`NoLeave` only `Basic` and each other; `Infinite` imports the trace layer's streams (`FVM.Core.Trace.Classify`),
the highest layer of the core that the library imports. The per-thread graph of a run of the trace
base, which also needs the pool's thread selector, is the graph of a pool run's (`PoolGraph.Run`).
-/
