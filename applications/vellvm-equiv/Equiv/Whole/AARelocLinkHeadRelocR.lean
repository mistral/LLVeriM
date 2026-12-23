import Equiv.Whole.AARelocObsLogged
import Equiv.Whole.RelocLoggedF0
import Equiv.Whole.RelocNotGlobalAA

/-!
# `RelocLinkHead` at the glue's `relocR`

The op-head link `AARelocSink.RelocLinkHead R p F` (an `R` id that a reached, `LogClosedAt` head
observes is `RelocAid` there) holds at the glue's set `R := relocR p e.1` at every entry table
`e.1` of an `InF6` program (`relocLinkHead_relocR`), and so at `F0 p` (`relocLinkHead_relocR_F0`).

**Proof.** `AARelocObsLogged.relocLinkHead_of_closed` from:
* `hRLg`: `RelocLogged (relocR p F)` at every reached position
  (`RelocMappedRun.relocLogged_relocR`);
* `hNG`: no `relocR` id is a global's (`RelocTestAA.relocR_notGlobal`, per entry).

No premise is left: the link is a theorem at the glue's `R`. The reached heap_gap.ll instance at a
non-empty `R` (the relocated block's `ptrtoint` head) is in `AARelocLinkHeadRelocRExamples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6 Entry6)

namespace Equiv.Whole.AARelocSink

/-- **The op-head link at the glue's set** `relocR p e.1`, at an entry table `e.1` of an `InF6`
program. -/
theorem relocLinkHead_relocR {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e} (he : Entry6 p e) : RelocLinkHead (RelocTestAA.relocR p e.1) p e.1 :=
  AARelocObsLogged.relocLinkHead_of_closed hp (RelocMappedRun.relocLogged_relocR hp)
    fun _ hx => RelocTestAA.relocR_notGlobal hp he hx

/-- **The op-head link at the glue's `R := relocR p (F0 p)`, `F := F0 p`** (no premise beyond
`InF6`). -/
theorem relocLinkHead_relocR_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    RelocLinkHead (RelocTestAA.relocR p (RelocTestAA.F0 p)) p (RelocTestAA.F0 p) :=
  AARelocObsLogged.relocLinkHead_of_closed hp (RelocMappedRun.relocLogged_relocR hp)
    fun x hx => RelocTestAA.relocR_notGlobal_F0 hp x hx

section NotGlobalTie
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Implementations.ParamsV
open Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `RelocTestAA.relocR_notGlobal_F0` is `relocLinkHead_of_closed`'s `hNG` premise
`AARelocObsLogged.RNotGlobal` at `relocR p (F0 p)`, by name. -/
example {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    ∀ x, Reach6 p (RelocTestAA.F0 p) x →
      AARelocObsLogged.RNotGlobal (Equiv.Corr.lower p) (RelocTestAA.relocR p (RelocTestAA.F0 p)) x :=
  RelocTestAA.relocR_notGlobal_F0 hp

end NotGlobalTie

end Equiv.Whole.AARelocSink
