import FVM.Libraries.Memory.WeakModels.C11Ord
import FVM.Libraries.Memory.WeakModels.RC11
import FVM.Libraries.Memory.WeakModels.Coh
import FVM.Libraries.Memory.WeakModels.CohFrag
import FVM.Libraries.Memory.WeakModels.Rvwmo
import FVM.Libraries.Memory.WeakModels.Tso
import FVM.Libraries.Memory.WeakModels.Sink
import FVM.Libraries.Memory.WeakModels.Infinite
import FVM.Libraries.Memory.WeakModels.Barrier
import FVM.Libraries.Memory.WeakModels.Extension.RC11
import FVM.Libraries.Memory.WeakModels.Extension.Coh
import FVM.Libraries.Memory.WeakModels.Extension.Update
import FVM.Libraries.Memory.WeakModels.Extension.Group
import FVM.Libraries.Memory.WeakModels.Extension.JointUpd
import FVM.Libraries.Memory.WeakModels.Extension.Fit

/-!
# Weak memory models

Weak memory models over the execution graphs of `Concurrency.Graph` (docs: graphs and models,
"Models"; weak memory models), beside the core: the library imports the models of
`Concurrency.Model` (`Model.Cat`, `Model.Barrier`, …), and the core never imports it.

* `C11Ord`: the five orderings of C11's atomic accesses and their classification,
  `ModeClass C11Ord` and, plain at `none`, `ModeClass (Option C11Ord)`;
* `RC11`: RC11 with either release sequence (`RC11.cat`, `RC11.rs11`, `RC11.rs20`, `RC11.cat11`,
  `RC11.cat20`), its happens-before, construction and mode-map theorems;
* `Coh`: coherence only, RC11 without no-thin-air (`Coh.cat`, `Coh.rc11_iff`, `Coh.locCat`);
* `CohFrag`: where coherence-only and RC11 coincide (`Graph.CohFrag`, `Coh.rc11_iff_of_frag`);
* `Rvwmo`: an instruction set's ordering model (`Rvwmo.cat`, `Rvwmo.rule2`, `Rvwmo.cons_mapMd`),
  and over whole accesses, for mixed sizes (`Rvwmo.catAcc`, `Rvwmo.sees_of_catAcc`);
* `Tso`: total store order, RVWMO with every load acquiring and every store releasing, for x86 and
  RISC-V's Ztso (`Tso.cat`, `Tso.cons_rvwmo`, `Tso.acyclic_porf`);
* `Sink`, `Infinite`, `Barrier`: RC11's and coherence-only's axioms are sinks
  (`RC11.axs_leaves`, `Coh.axs_leaves`), their lifts to infinite graphs are admissible (`RC11.adm`,
  `Coh.adm`), and a barrier's edges are happens-before (`RC11.bar_sub_hb`, `RC11.sees_across_bar`,
  `Coh.sees_across_bar`);
* `Extension`: what binding a language to RC11 or coherence-only needs: extension by a sink and
  by a group (`RC11.snoc_pre`, `Coh.snoc_pre`, `ExtList.snocs_pre_rc11`), one thread
  (`RC11.seesLatest_of_graph`), updates (`not_pre_snoc_upd_rc11`), update atomicity among joint
  sources (`RC11.catJ`, `Coh.catJ`) and fitness (`RC11.fit`, `Coh.fitW`, `RC11.fitJ`, `Coh.fitWJ`).

Everything is in the namespace `FVM.Memory.WeakModels`, except the lemmas that extend a type of
graphs and models and are called with dot notation, which keep its namespace `FVM.Concurrency`:
`Rel.acyclic_union_of_frag`, `Graph.UnreadFrom`, `Graph.CohFrag` and its lemmas, and the
`ExtList.*_rc11` and `ExtList.*_coh` lemmas.
-/
