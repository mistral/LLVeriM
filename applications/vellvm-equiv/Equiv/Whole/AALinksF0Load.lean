import Equiv.Whole.GlueF6AALeavesRA
import Equiv.Whole.AARelocObsLogged
import Equiv.Whole.RelocNotGlobalAA

/-!
# `AALeaves.hFHR` at `F0 p`

The load class's `R` half of `AALeaves`, `LoadFragHead (RA p) p (F0 p)`, in the guarded
(`hLC`) form. It is assembled from:

* `RelF6.ReadersAALift.loadFragHead_R`: `LoadFragHead R` from `NoRelocObs` and the
  head-local link `LoadLinkHead R`;
* `AARelocObsLogged.loadLinkHead_of_closed`: `LoadLinkHead R` from `RelocLogged R` at every
  reached position and `RNotGlobal` at every reached position;
* `RelocMappedRun.relocLogged_F0` at `RA p` (premise-free beyond `InF6 p`);
* `RNotGlobal` at `RA p`: `RelocTestAA.relocR_notGlobal_F0`. `RA p` is
  `relocR p (F6EntryF0.F0 p)` and `F6EntryF0.F0 p = RelocTestAA.F0 p` by `rfl`
  (`GlueF6AALeaves.F0_eq`).

`NoRelocObs p` is `RunHypF6AA p`'s second conjunct, so `loadFragHead_RA_of_runHyp` is the field
exactly as `equiv_F6F_aa_of_leaves` has it in scope.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.AALinksF0Load

open Equiv.Whole.GlueF6AALeaves (RA)

set_option autoImplicit false

/-- **The load link at `RA p`, `F0 p`**: `loadLinkHead_of_closed` from `relocLogged_F0` and
`relocR_notGlobal_F0`. -/
theorem loadLinkHead_RA {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.RelF6.ReadersAALift.LoadLinkHead (RA p) p (Equiv.Whole.F6EntryF0.F0 p) :=
  Equiv.Whole.AARelocObsLogged.loadLinkHead_of_closed hp
    (Equiv.Whole.RelocMappedRun.relocLogged_F0 hp)
    (fun x hx => Equiv.Whole.RelocTestAA.relocR_notGlobal_F0 hp x hx)

/-- **`AALeaves.hFHR`** (row 1c, the load class's `R` half): `LoadFragHead (RA p) p (F0 p)` from
`NoRelocObs p` and `InF6 p`, by `loadFragHead_R` at `loadLinkHead_RA`. -/
theorem loadFragHead_RA {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (hNR : Equiv.Whole.F6FullAA.NoRelocObs p) :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead (RA p) p (Equiv.Whole.F6EntryF0.F0 p) :=
  Equiv.Whole.RelF6.ReadersAALift.loadFragHead_R hNR (loadLinkHead_RA hp)

/-- `loadFragHead_RA` from the headline's hypotheses (`hr.2 : NoRelocObs p`). -/
theorem loadFragHead_RA_of_runHyp {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (hr : Equiv.Whole.F6FullAA.RunHypF6AA p) :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead (RA p) p (Equiv.Whole.F6EntryF0.F0 p) :=
  loadFragHead_RA hp hr.2

end Equiv.Whole.AALinksF0Load
