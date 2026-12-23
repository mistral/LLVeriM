import Equiv.Whole.AARelocObsLogged
import Equiv.Whole.RelocNotGlobalAA
import Equiv.Whole.RelocLoggedF0
import Equiv.Whole.AAStmtProvisional
import Equiv.Whole.F6EntryF0

/-!
# The `free` arm's `R` half at `F0 p`

`AALeaves`' field `hZR` as a term: `FreeZeroOk p (F0 p) (relocR p (F0 p)) Bx`, the
`R`-only half of the zero-address `free` arm's exemption obligation, at the chosen entry's table
and for every `Bx` (`Bad6AA` in `AALeaves`).

* `freeZeroOk_R`: at any table and any `R`, from `NoRelocObs p` and the head-local link
  `FreeLinkHead R p F`. It is `RelF6ReadersAALift.freeZeroOk_AA`'s `R` branch without its `ArgvAid`
  half (so without `ArgvSealedOpd`): `notReloc_free0_run` at the position's own set `R ∧ RelocAid x`,
  into which the link puts the freed id.
* `freeZeroOk_closed`: the link from the guarded pieces, `AARelocObsLogged.freeLinkHead_of_closed`
  (`RelocLogged R` at every reached position, and `RNotGlobal`).
* `hZR_F0`: at `F0 p` and `R := relocR p (F0 p)`, from `InF6 p` and `RunHypF6AA p` only.
  `RelocLogged` is the premise-free `RelocMappedRun.relocLogged_F0`; `RNotGlobal` is
  `relocR_notGlobal_F0`, which is `RNotGlobal` unfolded.

The `LogClosedAt` guard is `FreeZeroOk`'s own premise at the head and is
passed to the link; nothing here discharges it.

Rule 6 is in `AALinksF0FreeExamples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.AALinksF0Free

open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.RelF6.ReadersAALift (FreeLinkHead)
open Equiv.Whole.AAStmtProvisional (Bad6AA)

/-- **The `free` arm's `R` half from the head-local link**: at any table and any `R`, for every
`Bx`. `¬ Bx x` is not read; the `LogClosedAt` guard goes to the link. -/
theorem freeZeroOk_R {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hNR : Equiv.Whole.F6FullAA.NoRelocObs p) (hRL : FreeLinkHead R p F) {Bx : VPos → Prop} :
    Equiv.Whole.FreeSiteF6.FreeZeroOk p F R Bx := by
  intro x t y addr aid hR hLC _ hhf hly hz hr
  have hv : Equiv.Whole.RunHypF3.EvalTo F (some t) (.EXP_Ident (.ID_Local y)) x.st
      (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) :=
    Equiv.Whole.RelF4.evalTo_atom4 (by
      simp [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2,
        Equiv.Sim.VInstr.atomVal, hly])
  exact Equiv.Whole.AARelocSink.notReloc_free0_run (x := x)
    (R := fun b => R b ∧ Equiv.Whole.F6FullAA.RelocAid x b) hR hNR (fun _ h => h.2) hhf hv hz rfl
    ⟨hr, hRL x t y addr aid hR hLC hhf hly hz hr⟩

/-- **The `free` arm's `R` half from the guarded link**: `RelocLogged R` and `RNotGlobal` at every
reached position (`AARelocObsLogged.freeLinkHead_of_closed`). -/
theorem freeZeroOk_closed {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hNR : Equiv.Whole.F6FullAA.NoRelocObs p)
    (hRLg : ∀ x, Reach6 p F x → Equiv.Whole.AARelocSink.RelocLogged R x)
    (hNG : ∀ x, Reach6 p F x → Equiv.Whole.AARelocObsLogged.RNotGlobal (Equiv.Corr.lower p) R x)
    {Bx : VPos → Prop} :
    Equiv.Whole.FreeSiteF6.FreeZeroOk p F R Bx :=
  freeZeroOk_R hNR (Equiv.Whole.AARelocObsLogged.freeLinkHead_of_closed hRLg hNG)

/-- **`AALeaves.hZR` as a term**: the `free` arm's `R` half at the chosen entry's table and
`R := relocR p (F0 p)`, for every `Bx`, from `InF6 p` and `RunHypF6AA p` only. -/
theorem hZR_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (hr : Equiv.Whole.F6FullAA.RunHypF6AA p) {Bx : VPos → Prop} :
    Equiv.Whole.FreeSiteF6.FreeZeroOk p (Equiv.Whole.F6EntryF0.F0 p)
      (Equiv.Whole.RelocTestAA.relocR p (Equiv.Whole.F6EntryF0.F0 p)) Bx :=
  freeZeroOk_closed hr.2 (Equiv.Whole.RelocMappedRun.relocLogged_F0 hp)
    (Equiv.Whole.RelocTestAA.relocR_notGlobal_F0 hp)

/-- `hZR_F0` at `AALeaves`' `Bx := Bad6AA (lower p) (F0 p)`. -/
theorem hZR_F0_bad {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (hr : Equiv.Whole.F6FullAA.RunHypF6AA p) :
    Equiv.Whole.FreeSiteF6.FreeZeroOk p (Equiv.Whole.F6EntryF0.F0 p)
      (Equiv.Whole.RelocTestAA.relocR p (Equiv.Whole.F6EntryF0.F0 p))
      (Bad6AA (Equiv.Corr.lower p) (Equiv.Whole.F6EntryF0.F0 p)) :=
  hZR_F0 hp hr

end Equiv.Whole.AALinksF0Free
