import Equiv.Whole.F6FullAAMReloc
import Equiv.Whole.OtherIntrFreeAA

/-!
# The `free` reader at `NoRelocObsM`

`OtherIntrFreeAA`'s closed `free` arm (`freeHeadArm6AA_NR` / `otherIntrStep6AA_NR`) takes
`NoRelocObs p` through `RelF6.ReadersAALift.freeZeroOk_AA`. `F6FullAAM` narrows the
hypothesis to `NoRelocObsM p`, at `MallocAid p F x := RelocAid x ∧ MallocMade p F`. This file moves the
`free` reader to `NoRelocObsM`. It is the `free` item of the readers' `M` adapters that
`F6FullAAMReloc` uses. Load and puts are in `F6FullAAMReaders`,
and this file does not import that one.

* `notMalloc_free0`: the address-`0` `free` arm of the sink at `MallocAid p F x`. At a reached `free`
  head whose operand is `(addr, some [aid])` with `addr.toInt = 0`, `¬ BadAddrObsAA (MallocAid p F x)`
  gives `¬ MallocAid p F x aid`. A `MallocAid` is a `RelocAid`, whose logged base is `8 mod 16`, so it
  is not `0`. The `free` is then off the block's base, and `BadAddrObsFree` fires.
* `freeZeroOk_RM`: `FreeZeroOk p F R Bx` (the `R` half) from `NoRelocObsM p`, the head-local link
  `hRL : FreeLinkHead R p F` (`R` ⇒ `RelocAid x` at the freed id) and `hR : R ⊆ MallocMade p F`. With
  `hR`, the freed id is `MallocAid`.
* `freeZeroOk_AAM`: the same at the route's exemption `ArgvAid ∨ R`. The `ArgvAid` half is
  `FreeSiteF6.freeZeroOk_of_sealed` (`hAS`). This is `ReadersAALift.freeZeroOk_AA` with
  `NoRelocObsM` for `NoRelocObs` and the extra premise `hR`.
* `freeHeadArm6AAM_NR` / `otherIntrStep6AAM_NR`: `OtherIntrFreeAA.freeHeadArm6AA_NR` /
  `otherIntrStep6AA_NR` at `NoRelocObsM`, with `hZ := freeZeroOk_AAM`.
* At the glue's `R := relocR p (F0 p)`, `F := F0 p`:
  * `freeLinkHead_relocR_F0 (hp)`: `AARelocObsLogged.freeLinkHead_of_closed` from
    `RelocMappedRun.relocLogged_F0` and `RelocTestAA.relocR_notGlobal_F0`.
  * `freeZeroOk_AAM_F0`: `hR` there is `relocR_mallocMade`, so only `InF6`, `ArgvSealedOpd` and
    `NoRelocObsM` are premises.
  * `otherIntrStep6AAM_F0`: the class step with `hRc := RelocTestAA.relocTest_relocR hp`.

Rule 6 is in `F6FullAAMFreeExamples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP CorrWith FnWit)
open Equiv.Whole.RunHypF3 (VPos FTab EvalTo)
open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.F6FullAA (RelocAid BadAddrObsAA)
open Equiv.Whole.RelF6 (AdAA ArgvAid)
open Equiv.Whole.F6OracleAA (Rq6AA)
open Equiv.Whole.RelF6.Reloc (relocK)
open Equiv.Whole.OtherIntrF6 (FreeHeadArm6)
open Equiv.Whole.WalkStepF6 (OtherIntrStep6)
open Equiv.Whole.RelocTestAA (relocR F0)
open Equiv.Whole.RelF6.ReadersAALift (FreeLinkHead)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6FullAAM

/-! ## The `R` half of `FreeZeroOk` at `NoRelocObsM` -/

/-- **The address-`0` `free` arm of the sink at `MallocAid`**: at a `free` head whose operand is a
pointer at Vellvm address `0` with the provenance `aid`, if the position is not the sink at
`MallocAid p F x` then `aid` is not `MallocAid p F x`. The `free` would be off the block's logged base,
which is `8 mod 16` (`AARelocSink.relocAid_base_ne_zero`). -/
theorem notMalloc_free0 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hB : ¬ BadAddrObsAA (MallocAid p F x) F x)
    {t : dtyp} {e : exp dtyp} (hh : GlueF4.headFree x = some (t, e)) {a : ptr}
    (hv : EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer a))) (hz : a.1.toInt = 0) {aid : N}
    (hpa : a.2 = some [aid]) : ¬ MallocAid p F x aid := fun hm =>
  hB (.inr (.inr (.inr ⟨t, e, a, aid, hh, hv,
    fun _ hl heq => AARelocSink.relocAid_base_ne_zero hm.1 hl (heq ▸ hz),
    AARelocSink.ptrOf_one hpa, hm⟩)))

/-- **`FreeZeroOk`'s `R` half from `NoRelocObsM`**: for a set `R` of ids that the run produced at a
`malloc` (`hR`), with the head-local link `hRL` at the freed id, no `R` id is freed at Vellvm address
`0` at a reached `free` head. `¬ Bx x` is not read. -/
theorem freeZeroOk_RM {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hNR : NoRelocObsM p) (hRL : FreeLinkHead R p F) (hR : ∀ aid, R aid → MallocMade p F aid)
    {Bx : VPos → Prop} : FreeSiteF6.FreeZeroOk p F R Bx := by
  intro x t y addr aid hx hLC _ hhf hly hz hr
  have hv : EvalTo F (some t) (.EXP_Ident (.ID_Local y)) x.st
      (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) :=
    Equiv.Whole.RelF4.evalTo_atom4 (by
      simp [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2,
        atomVal, hly])
  exact notMalloc_free0 (not_bad_of hNR hx) hhf hv hz rfl
    (mallocAid_of_sub hR hr (hRL x t y addr aid hx hLC hhf hly hz hr))

/-- **`FreeZeroOk` at the route's exemption `ArgvAid ∨ R` from `NoRelocObsM`**
(`RelF6.ReadersAALift.freeZeroOk_AA` with `NoRelocObsM` for `NoRelocObs`, and `R ⊆ MallocMade p F`).
The `ArgvAid` half is `freeZeroOk_of_sealed` (`hAS`), and the `R` half is `freeZeroOk_RM`. -/
theorem freeZeroOk_AAM {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hAS : PtrOpStepF6.ArgvSealedOpd p F) (hNR : NoRelocObsM p) (hRL : FreeLinkHead R p F)
    (hR : ∀ aid, R aid → MallocMade p F aid) {Bx : VPos → Prop} :
    FreeSiteF6.FreeZeroOk p F (fun a => ArgvAid a ∨ R a) Bx := by
  intro x t y addr aid hx hLC hBx hhf hly hz
  rintro (ha | hr)
  · exact FreeSiteF6.freeZeroOk_of_sealed p F hAS Bx x t y addr aid hx hLC hBx hhf hly hz ha
  · exact freeZeroOk_RM hNR hRL hR x t y addr aid hx hLC hBx hhf hly hz hr

/-! ## The `free` arm and the other-intrinsic class at `NoRelocObsM` -/

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : LLVM2Lean.IR.Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
  (genv : rmap dvalue) (o : FVM.Orc)

/-- **The `free` arm at the relocation route from `NoRelocObsM`**: `OtherIntrFreeAA.freeHeadArm6AA`
with `hZ := freeZeroOk_AAM hAS hNR hRL hR`. -/
theorem freeHeadArm6AAM_NR (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p) {wild : Bool}
    {R : N → Prop} (hAS : PtrOpStepF6.ArgvSealedOpd p F) (hNR : NoRelocObsM p)
    (hRL : FreeLinkHead R p F) (hR : ∀ aid, R aid → MallocMade p F aid) :
    FreeHeadArm6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA R relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) :=
  OtherIntrFreeAA.freeHeadArm6AA p ws m F genv o hc hC hp hrun (freeZeroOk_AAM hAS hNR hRL hR)

/-- **The other-intrinsic class at the relocation route from `NoRelocObsM`**:
`OtherIntrFreeAA.otherIntrStep6AA_ofZ` with `hZ := freeZeroOk_AAM hAS hNR hRL hR`. -/
theorem otherIntrStep6AAM_NR (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p)
    (hprov : ProvGe2Defs.ProvGe2 p F) {wild : Bool} {R : N → Prop}
    (hRc : OtherIntrMallocAA.RelocTest p F R)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hAS : PtrOpStepF6.ArgvSealedOpd p F) (hNR : NoRelocObsM p)
    (hRL : FreeLinkHead R p F) (hR : ∀ aid, R aid → MallocMade p F aid) :
    OtherIntrStep6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA R relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) :=
  OtherIntrFreeAA.otherIntrStep6AA_ofZ p ws m F genv o hc hC hp hrun hprov hRc hMPS
    (freeZeroOk_AAM hAS hNR hRL hR)

end

/-! ## At the glue's `R := relocR p (F0 p)` -/

/-- **The `free` head link at the glue's `R := relocR p (F0 p)`**, no premise beyond `InF6`:
`AARelocObsLogged.freeLinkHead_of_closed` from `RelocLogged` (`RelocMappedRun.relocLogged_F0`) and
`RNotGlobal` (`RelocTestAA.relocR_notGlobal_F0`). -/
theorem freeLinkHead_relocR_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    FreeLinkHead (relocR p (F0 p)) p (F0 p) :=
  AARelocObsLogged.freeLinkHead_of_closed (RelocMappedRun.relocLogged_F0 hp)
    fun x hx => RelocTestAA.relocR_notGlobal_F0 hp x hx

/-- **`FreeZeroOk` at the glue's exemption `ArgvAid ∨ relocR p (F0 p)`** from `ArgvSealedOpd` and
`NoRelocObsM`: `hRL := freeLinkHead_relocR_F0 hp`, `hR := relocR_mallocMade`. -/
theorem freeZeroOk_AAM_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (hAS : PtrOpStepF6.ArgvSealedOpd p (F0 p)) (hNR : NoRelocObsM p) {Bx : VPos → Prop} :
    FreeSiteF6.FreeZeroOk p (F0 p) (fun a => ArgvAid a ∨ relocR p (F0 p) a) Bx :=
  freeZeroOk_AAM hAS hNR (freeLinkHead_relocR_F0 hp) (fun _ => relocR_mallocMade)

/-- **The other-intrinsic class at the glue's `R := relocR p (F0 p)`, `F := F0 p`** from
`NoRelocObsM`: `otherIntrStep6AAM_NR` with `hRc := RelocTestAA.relocTest_relocR hp`, the link
`freeLinkHead_relocR_F0 hp` and `hR := relocR_mallocMade`. What is left is `hprov`, `hMPS`, `hAS`,
`NoRelocObsM` and the run hypothesis. -/
theorem otherIntrStep6AAM_F0 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : LLVM2Lean.IR.Module)
    (genv : rmap dvalue) (o : FVM.Orc)
    (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p)
    (hprov : ProvGe2Defs.ProvGe2 p (F0 p)) {wild : Bool}
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p (F0 p) wild)
    (hAS : PtrOpStepF6.ArgvSealedOpd p (F0 p)) (hNR : NoRelocObsM p) :
    OtherIntrStep6 p ws m (F0 p) genv o wild (Rq := Rq6AA) (Ad := AdAA (relocR p (F0 p)) relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) (F0 p)) :=
  otherIntrStep6AAM_NR p ws m (F0 p) genv o hc hC hp hrun hprov (RelocTestAA.relocTest_relocR hp) hMPS
    hAS hNR (freeLinkHead_relocR_F0 hp) (fun _ => relocR_mallocMade)

end Equiv.Whole.F6FullAAM
