import FVM.Libraries.Concurrency.Model.Modes
import FVM.Libraries.Concurrency.Model.Cat
import FVM.Libraries.Concurrency.Model.Split
import FVM.Libraries.Concurrency.Model.SC
import FVM.Libraries.Concurrency.Model.Infinite
import FVM.Libraries.Concurrency.Model.Init
import FVM.Libraries.Concurrency.Model.Sink
import FVM.Libraries.Concurrency.Model.NoTear
import FVM.Libraries.Concurrency.Model.Lift
import FVM.Libraries.Concurrency.Model.Extension
import FVM.Libraries.Concurrency.Model.Barrier
import FVM.Libraries.Concurrency.Model.Kinds
import FVM.Libraries.Concurrency.Model.Coherent
import FVM.Libraries.Concurrency.Model.Scope
import FVM.Libraries.Concurrency.Model.Check
import FVM.Libraries.Concurrency.Model.Litmus
import FVM.Libraries.Concurrency.Graph

/-!
# Models of execution graphs

The library `Concurrency.Model`: its root imports the models listed here and the library
`Concurrency.Graph`. Models are defined once, over generic labels whose modes a type class
classifies, in a fragment of the cat language, and are `GraphModel`s of the graphs (docs: graphs and
models, "Models"). Everything is in the namespace `FVM.Concurrency`, the checks of `Check` in
`FVM.Concurrency.Check`. The models beyond SC (RC11, coherence-only, RVWMO, TSO) and C11's
orderings are the weak memory models library's (`Memory.WeakModels`), which imports these
modules; nothing here imports it.

* `Modes`: `ModeClass` (atomic, release, acquire, sequentially consistent, apart; for ordering
  models the fence classifier `orders` over `AccKind`, exclusive `excl`, dependencies `deps` of a
  `DepKind`, the pairing `pair?`; for instruction sets the event's kind `kind` (an `EventKind`),
  `contextSynchronising`, `instruction?`; `coherent`, `bookkeeping`; for scopes `scope`, `place`
  (a `Place`), `proxy`, `bridges`; each with a default); `Lab.apart`, `Lab.apart_of_noApart`,
  `Lab.apart_mapMd`; the law `ModeClass.ApartSymm` (apartness is symmetric), `Lab.apart_comm`;
  `ModeClass.PreservesOrd` (a mode map keeping what an ordering model reads),
  `Preserves.toOrd`; label predicates `Lab.isF`, `Lab.isU`, `Lab.isMem`, the mode filter
  `Lab.md`, and on the newer classifiers `Lab.kind?`, `Lab.isExplicit`, `Lab.isImplicit`,
  `Lab.isSystem`, `Lab.ofKind`, `Lab.sameInstruction`, `Lab.isCoherent`, `Lab.isBookkeeping`;
  `Lab.mapMd`, `ModeClass.Preserves`;
* `Cat`: sourceless reads: `Graph.frNone`, the rule `Sourceless` (`forbidden`, `anyValue`);
  `Graph.Sees`, `Graph.Wf.sees_of_not_fr`; relational expressions `RE` (`den`, `po` with `den_po`,
  `sb`, `filt`, `loc`, `com`, `atomicity`, synchronising reads-from `rfS` with `den_rfS`,
  `rfS_of_mem`, `rfS_of_noApart`, …), `RE.den_restrict`; axioms `Ax`; `Cat`, `Cat.cons`,
  `Cat.toModel`, `Cat.prefixClosed`, `Cat.porfAcyclic_of`; the causal axiom `Cat.causalAx` over
  `RE.cau` (`den_cau`), `Graph.causalAx_iff`, `Graph.acyclic_porfc_of`,
  `Cat.cons_append_causalAx_iff`; changing the mode type: `Graph.mapMd`,
  `RE.comap`, `RE.den_comap`, `Cat.comap`, `Cat.cons_mapMd`; ordering models: `RE.int`, `rfi`,
  `coe`, `fre`, `acc`, `fenced`, `dep` (`den_dep`, `sb_of_dep`), `rmw` (`sb_of_rmw`); flags: `Flag`,
  `Cat.flags`, `Cat.Raises`, `Cat.cons_flags`, `Cat.Raises.of_restrict`, `Cat.filterFlags`,
  `Cat.cons_filterFlags`, `Flag.comap`, `Cat.raises_mapMd`;
* `Split`: `SplitModel` (`pre ∧ fin`), `built_pre_of_cons`, `safety_of_pre`, `built_iff_of_fin`,
  `cons_iff_built_pre`, `Built.toPre`, `TruncExact`, `TruncExact.built_iff`,
  `TruncExact.porfc_acyclic`; `ofCat`, `truncExact_ofCat`;
* `SC`: `SC.cat`, `SC.porfAcyclic`, `SC.built_iff`, `SC.truncExact`, `SC.sees_of_po`;
* `Init`: initial values: `Graph.InitVal`, `SplitModel.withInit`, `TruncExact.withInit`; SC over
  memories that start at given values, `SC.splitInit`, `SC.truncExact_init`, `SC.cons_split_iff`,
  `SC.pre_of_forbidden`, and for any cat model `Cat.preInit_of_forbidden`;
* `Sink`: a new sink keeps a cat model consistent: `Leaving`, `Rel.SubOff`, `NewSink`, the syntactic
  bound `RE.Leaves` and `RE.Leaves.sound`, `Ax.Leaves`, `Ax.holds_of_sink`, `Cat.cons_of_sink`;
  `PoSink` (no barrier edge leaves the sink: `not_barE_of_lab`, `not_barE_of_arrive`);
  `SC.axs_leaves`; the causal axiom where no causal edge leaves the sink (`RE.leaves_cau`,
  `Cat.causalAx_leaves`);
* `NoTear`: no tearing: `Lab.agrp`, `Lab.aacc`, `Graph.agrp`, `Graph.aacc`, `Graph.srcAcc`,
  `Graph.NoTear`, `Graph.NoTear.restrict`, `SplitModel.withNoTear`, `TruncExact.withNoTear`,
  `SplitModel.cons_restrict_withNoTear`; among joint sources, `Lab.jacc`, `Graph.NoTearJ`,
  `SplitModel.withNoTearJ`, `TruncExact.withNoTearJ`, `SplitModel.cons_restrict_withNoTearJ`;
* `Lift`: whole accesses in a model's order: `Lab.group`, `RE.sameAccess`, `RE.otherAccess`, the
  lift `RE.liftAccess`, `RE.mem_of_den`, `RE.acyclic_liftAccess_iff`, `RE.den_liftAccess_of_none`,
  `RE.liftAccess_sub`, `RE.comap_liftAccess`; single-copy atomicity `Graph.Wf.sees_of_liftAccess`,
  `Graph.Wf.untorn_of_liftAccess`;
* `Infinite`: `RE.den_congr`, `Cat.cons_empty`, `Cat.readsEvents`, `Cat.adm_consistentInf`,
  `Cat.consistentInf_ofGraph`; `SplitModel.InfCons`, `adm_ofCat`, `infCons_ofGraph`; `SC.adm`; a cat
  model with initial values on closed prefixes and reading only events (`Cat.cons_restrict_init`,
  `Cat.readsEvents_init`);
* `Barrier`: a barrier's phases in the models: barrier edges are in program order, hence in SC's
  order (`bar_sub_ord`, `SC.sees_across_bar`);
* `Kinds`: events of an instruction set: the classes a fence orders read off the events' kinds
  (`RE.ofKind`, `RE.fencedOfKind`, which are `RE.acc` and `RE.fenced` on a graph of explicit events,
  `Graph.AllExplicit`), explicit, implicit and system events, context synchronisation, and the
  events of one instruction (`RE.sameInstruction`, `RE.otherInstruction`);
* `Coherent`: accesses outside coherence: `RE.coherentOn`, `RE.ecoCoherent`,
  `RE.atomicityCoherent` and the visibility axioms `Cat.visibilityAxioms`, which give the unfiltered
  model when every mode is coherent (`Graph.AllCoherent`, `RE.den_ecoCoherent`); bookkeeping
  accesses (`RE.bookkeepingEvents`, `RE.programEvents`);
* `Scope`: scopes, places and proxies: `Place.includes`, `ModeClass.inScope`, the law
  `ModeClass.ScopedApart`, the scoped modes `Scoped`; `Graph.PlacesAgree` and
  `RE.den_inScope_of_placesAgree`; proxies, `RE.viaProxy`, `RE.bridgedBy`;
* `Check`: a model decided on a finite graph by evaluation, in the namespace
  `FVM.Concurrency.Check`: the rows of an expression (`ev`, `evS`, `ev_spec`), the decided
  consistency `consB` (`consB_iff`) with its closure checks `okB` and both at once `checkB`; graphs
  from lists `mkG`, their well-formedness decided `wfB` (`wfB_iff`), `cons_of_check`,
  `not_cons_of_check`, and one axiom's check `holds_of_check`, `not_holds_of_check`;
* `Litmus`: litmus outcomes decided with `Check`, in the namespace `FVM.Concurrency.Check`: an
  outcome `Allowed`, its `verdict`, and `allowed_of_verdict`, `not_allowed_of_verdict`; the
  enumeration of the choices (`rfChoices`, `coChoices`, `complete`) and the judgement of each
  (`judge`) in `FVM.Concurrency.Check.Litmus`.

`Modes`, `Cat`, `Split`, `SC`, `Init`, `Sink`, `NoTear` and `Lift` import the graphs' modules but
`Graph.Infinite` only; `Infinite` imports `Graph.Infinite`, `Barrier` imports `SC`, and `Kinds`,
`Coherent` and `Scope` import `Cat` only, `Check` imports `Cat` and `Lift`, and `Litmus` imports
`Check`. The extension lemmas (`Model.Extension`, which the root imports) import only these modules
and each other. The library imports no module of the core directly, only the graphs' modules.
-/
