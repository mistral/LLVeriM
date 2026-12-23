import Equiv.Whole.PtrOpI2PSimF6
import Equiv.Whole.GepSimWildF6
import Equiv.Whole.F6OracleAA
import Equiv.Whole.RelF6AdCarry
import Equiv.Whole.AAStmtProvisional
import Equiv.Whole.StoreNoBVF6W
import Equiv.Whole.MemPtrsCodeF6W

/-!
# The op class at the relocation route

The op class's wrappers and dispatchers at the relocation route's request map
`F6OracleAA.Rq6AA`, address agreement `RelF6.AdAA R K` (instance `RelF6.adCarry_AA R K`, exemption
`E = ArgvAid ∨ R`) and any excuse `Bx` (at the field: `AAStmtProvisional.Bad6AA (lower p) F`).

The ptrOp arm reads its operand premise at the head only: `hAS : AARelocSink.ExemptHeadOpd (ArgvAid ∨ R)
p F` (the L4 interface), through the `_hd` arms
(`PtrOpStepF6.ptrOpSimNI6_hd`, `PtrOpI2PProofF6.ptrOpSimNIW6_hd`, `PtrOpI2PSimF6.ptrOpSimW6_hd` /
`ptrOpStep6W'_hd`). `ExemptSealedOpd (ArgvAid ∨ R)`, the `_rq` arms' premise, quantifies over every
operand of every instruction and fails on every relocating program that stores or passes a relocated
pointer; `ClassesOpAAExamples` shows a reached program where the head form holds and the sealed form fails.

* `ptrOpStep6W'_AA`: `ptrOpStep6W'_hd` at `Rq6AA`, `AdAA R K`, any `Bx`.
* `ptrOpStep6W'_AA_field`: the `StepParts6F.ptrOp` field at `Rq6AA`, `AdAA R relocK`, `Bad6AA`, from
  `∀ F, ExemptHeadOpd (ArgvAid ∨ R) p F` (with `hMPS` from
  `RunHypF6X`'s `NoWildAccess` and `hSBR` from `storeNoBVR6W_adAA`).
* `opStep6W_AA` / `opStep6W_AA_field`: `opStep6W_rq` with `gepSimW6_of_F6_rq`. The op class reads no
  address, so it has no operand premise.
* `opSim6_of_gep_AA`, `ptrOpSimF6_AA`: the two dispatchers at the same point.

Rule 6 is in `ClassesOpAAExamples`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.ClassesOpAA

open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation
open Vellvm.Syntax.RawIdMaps
open Equiv.Corr (CorrP CorrWith FnWit)
open LLVM2Lean.IR (Module)
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6OracleAA (Rq6AA)
open Equiv.Whole.RelF6 (AdAA ArgvAid)
open Equiv.Whole.RelF6.Reloc (relocK)
open Equiv.Whole.AAStmtProvisional (Bad6AA)
open Equiv.Whole.AARelocSink (ExemptHeadOpd)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

section Classes
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)

/-- **The ptrOp wrapper at the relocation route**: `PtrOpI2PSimF6.ptrOpStep6W'_hd` at `Rq6AA`
(`rqStd_rq6AA`), `AdAA R K` (`adCarry_AA R K`) and any `Bx`, from the head operand premise at
`ArgvAid ∨ R`. -/
theorem ptrOpStep6W'_AA (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (R : N → Prop) (K : Int) (hAS : ExemptHeadOpd (fun a => ArgvAid a ∨ R a) p F)
    {Bx : VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA R K)) :
    Equiv.Whole.WalkStepF6.PtrOpStep6 p ws m F genv o true (Rq := Rq6AA) (Ad := AdAA R K)
      (Bx := Bx) :=
  haveI := Equiv.Whole.RelF6.adCarry_AA R K
  Equiv.Whole.PtrOpI2PSimF6.ptrOpStep6W'_hd p ws m F genv o hC hc hp hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) hAS hMPS hSBR

/-- **The op wrapper at the relocation route**: `OpStepWildF6.opStep6W_rq` with the gep arm
`GepSimWildF6.gepSimW6_of_F6_rq`, at `Rq6AA`, `AdAA R K` and any `Bx`. No operand premise: the op
class reads no address. -/
theorem opStep6W_AA (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (R : N → Prop) (K : Int) {Bx : VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA R K)) :
    Equiv.Whole.WalkStepF6.OpStep6 p ws m F genv o true (Rq := Rq6AA) (Ad := AdAA R K) (Bx := Bx) :=
  Equiv.Whole.OpStepWildF6.opStep6W_rq p ws m F genv o hC hc hp hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) hMPS hSBR
    (Equiv.Whole.GepSimWildF6.gepSimW6_of_F6_rq p ws m F genv o hC hc hp hrun
      (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA))

/-- **The op dispatcher at the relocation route** (`OpSimF6.opSim6_of_gep_rq` with
`gepSimW6_of_F6_rq`), at `wild := true`. -/
theorem opSim6_of_gep_AA (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (R : N → Prop) (K : Int) {Bx : VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .op)
      true Rq6AA (AdAA R K) Bx :=
  Equiv.Whole.OpSimF6.opSim6_of_gep_rq p ws m F genv o hC hc hp hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)
    (Equiv.Whole.GepSimWildF6.gepSimW6_of_F6_rq p ws m F genv o hC hc hp hrun
      (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA))

/-- **The ptrOp dispatcher at the relocation route** (`PtrOpI2PSimF6.ptrOpSimW6_hd`: `ptrOpSimF6` of
`ptrOpSimNIW6_hd` and `i2pSim6_rq`), from the head operand premise at `ArgvAid ∨ R`. -/
theorem ptrOpSimF6_AA (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (R : N → Prop) (K : Int) (hAS : ExemptHeadOpd (fun a => ArgvAid a ∨ R a) p F)
    {Bx : VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .ptrOp) true Rq6AA (AdAA R K) Bx :=
  haveI := Equiv.Whole.RelF6.adCarry_AA R K
  Equiv.Whole.PtrOpI2PSimF6.ptrOpSimW6_hd p ws m F genv o hC hc hp hrun
    (Equiv.Whole.PtrOpStepF6.ptrToIntRange6_of_runHyp hrun)
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) hAS

end Classes

/-- **The `StepParts6F.ptrOp` field on the relocation route**: `ptrOpStep6W'_AA` at `AdAA R relocK`
and `Bx := Bad6AA (lower p) F`, for every `F`, `genv` and oracle, from the head operand premise at
every `F`. `hMPS` comes from `RunHypF6X`'s `NoWildAccess` clause (`memPtrsCode6_of_inF6W`) and `hSBR`
from `storeNoBVR6W_adAA`. -/
theorem ptrOpStep6W'_AA_field (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (R : N → Prop) (hEH : ∀ F, ExemptHeadOpd (fun a => ArgvAid a ∨ R a) p F) :
    ∀ F genv o, (∀ n, FVM.Orc.int o n ≠ 1) →
      Equiv.Whole.WalkStepF6.PtrOpStep6 p ws m F genv o true (Rq := Rq6AA)
        (Ad := AdAA R (relocK : Int)) (Bx := Bad6AA (Equiv.Corr.lower p) F) :=
  fun F genv o _ =>
    ptrOpStep6W'_AA p ws m F genv o hC hc hp hrun R (relocK : Int) (hEH F)
      (Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_inF6W hp hrun.noWild F)
      (Equiv.Whole.StoreNoBVF6W.storeNoBVR6W_adAA hC hp R F genv o true)

/-- **The `StepParts6F.op` field on the relocation route**: `opStep6W_AA` at `AdAA R relocK` and
`Bx := Bad6AA (lower p) F`, for every `F`, `genv` and oracle. No named premise. -/
theorem opStep6W_AA_field (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (R : N → Prop) :
    ∀ F genv o, (∀ n, FVM.Orc.int o n ≠ 1) →
      Equiv.Whole.WalkStepF6.OpStep6 p ws m F genv o true (Rq := Rq6AA)
        (Ad := AdAA R (relocK : Int)) (Bx := Bad6AA (Equiv.Corr.lower p) F) :=
  fun F genv o _ =>
    opStep6W_AA p ws m F genv o hC hc hp hrun R (relocK : Int)
      (Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_inF6W hp hrun.noWild F)
      (Equiv.Whole.StoreNoBVF6W.storeNoBVR6W_adAA hC hp R F genv o true)

end Equiv.Whole.ClassesOpAA
