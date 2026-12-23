import Equiv.Whole.GlueF6AA
import Equiv.Whole.GlueF6FullPartsAA
import Equiv.Whole.GlueF6EntryAA
import Equiv.Whole.F6FullAAMReaders
import Equiv.Whole.GlueF6BxCall
import Equiv.Whole.F6FullAAMFree

/-!
# `equiv_F6F_aam` from the AA route's leaves

The mallocs-only headline `F6FullAAM.equiv_F6F_aam_stmt` (`RunHypF6AAM` for `RunHypF6AA`), on the AA
route (`GlueF6AA.equiv_F6F_aa_at_AA`) at the same relocated set `R := relocR p (F0 p)`
(`⊆ MallocMade`, `F6FullAAMReloc.relocR_mallocMade`).

* `equiv_F6F_aam_at_AA`: `GlueF6AA.equiv_F6F_aa_at_RH` at `RH := RunHypF6AAM`, with the same `R`,
  `hE0`, `hEA` and `hBL` as `equiv_F6F_aa_at_AA`. The glue reads `hr` only through its `RunHypF6X`
  half (`¬ Bad6AA` is `AAStmtProvisional.runHypF6X_not_bad6AA`).
* `stepParts6F_AAM_F0`: `GlueF6FullPartsAA.stepParts6F_AA_at` at `F0 p`, `R := relocR p (F0 p)`, from
  `RunHypF6AAM p`'s `RunHypF6X` half. The three `NoRelocObs` readers become their `NoRelocObsM` forms: op head
  `F6FullAAMReloc.exemptHeadOpd_AAM_F0`, load `F6FullAAM.loadFragHead_RM_F0` and puts
  `F6FullAAM.putsScanOk_RM_F0` (`F6FullAAMReaders`). `hZR` (free) is a named premise here,
  discharged by `hZR_AAM_F0` below. The other leaves are the AA route's
  (`relocTest_relocR`, `relocR_not_alloca`, `callPutchar6_rq`, entry at `hr.1`).
* `equiv_F6F_aam_of_hZR`: `equiv_F6F_aam_stmt` from that one premise.
* `hZR_AAM_F0`: that premise, from `F6FullAAM.freeZeroOk_RM` (`F6FullAAMFree`) at
  `freeLinkHead_relocR_F0` and `relocR_mallocMade`.
* **`equiv_F6F_aam : equiv_F6F_aam_stmt`**, with no premise.

Rule 6 is in `GlueF6AAMLeavesExamples`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.GlueF6AAMLeaves

open LLVM2Lean.IR (Module)
open Equiv.Corr (CorrP CorrWith FnWit)
open Equiv.Fragment (InF6)
open Equiv.Whole.F6 (Reach6 RunHypF6X)
open Equiv.Whole.F6FullAA (AddrAdmissibleAA)
open Equiv.Whole.F6FullAAM (RunHypF6AAM NoRelocObsM equiv_F6F_aam_stmt)
open Equiv.Whole.F6OracleAA (Rq6AA oracleOf6AA)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.RelF6 (AdAA ArgvAid)
open Equiv.Whole.RelF6.Reloc (relocK)
open Equiv.Whole.AAStmtProvisional (Bad6AA)
open Equiv.Whole.GlueF6RqKeyExamples (Ad0AA hAd0_AA)
open Equiv.Whole.GlueF6GeneralAssembly
open Equiv.Bridge (PtrMap)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **The AA glue at one program under `RunHypF6AAM`**: `GlueF6AA.equiv_F6F_aa_at_RH` at
`RunHypF6AAM` (its first conjunct is the `RunHypF6X` the route reads); the premises `hE0`, `hEA`,
`hBL` are `equiv_F6F_aa_at_AA`'s. -/
theorem equiv_F6F_aam_at_AA (p : Equiv.Fragment.Prog) (R : N → Prop)
    (hE0 : ∀ m, CorrP p m → Equiv.Whole.GlueF6.EntryMain0F6 p m (Ad := Ad0AA R))
    (hEA : ∀ m file, CorrP p m → Equiv.Whole.GlueF6.EntryArgcF6 p m file (Ad := Ad0AA R))
    (hBL : ∀ ws m, CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
      Equiv.Whole.GlueF6.BlockLock6At p ws m (Equiv.Whole.F6EntryF0.F0 p) true (Rq := Rq6AA)
        (Ad := AdAA R relocK)
        (Bx := fun F => Bad6AA (Equiv.Corr.lower p) F)) :
    ∀ (ι : PtrMap) (m : LLVM2Lean.IR.Module) (file : String),
      InF6 p → CorrP p m → FileOk file → GlueF3.ArgcFileOk m file → RunHypF6AAM p →
      ∃ f args, startL m file = some (f, args) ∧
        ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6AA p m file))) :=
  Equiv.Whole.GlueF6AA.equiv_F6F_aa_at_RH RunHypF6AAM (fun _ h => h.1) p R hE0 hEA hBL

/-- **The step parts at `F0 p` and `R := relocR p (F0 p)` under `RunHypF6AAM`**, with the free leaf
`hZR` named (`freeZeroOk_AAM_F0`). -/
theorem stepParts6F_AAM_F0 {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hr : RunHypF6AAM p)
    (hZR : Equiv.Whole.FreeSiteF6.FreeZeroOk p (Equiv.Whole.F6EntryF0.F0 p)
      (Equiv.Whole.RelocTestAA.relocR p (Equiv.Whole.F6EntryF0.F0 p))
      (Bad6AA (Equiv.Corr.lower p) (Equiv.Whole.F6EntryF0.F0 p))) :
    Equiv.Whole.GlueF6Full.StepParts6FAt p ws m (Equiv.Whole.F6EntryF0.F0 p) (Rq := Rq6AA)
      (Ad := AdAA (Equiv.Whole.RelocTestAA.relocR p (Equiv.Whole.F6EntryF0.F0 p)) (relocK : Int))
      (Bx := fun F => Bad6AA (Equiv.Corr.lower p) F) :=
  haveI := Equiv.Whole.RelF6.adCarry_AA
    (Equiv.Whole.RelocTestAA.relocR p (Equiv.Whole.F6EntryF0.F0 p)) (relocK : Int)
  have hS0 := Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hc
  Equiv.Whole.GlueF6FullPartsAA.stepParts6F_AA_at hp hc hC hr.1 _ _
    (Equiv.Whole.F6FullAAM.exemptHeadOpd_AAM_F0 hp
      (Equiv.Whole.GlueF6Argv.argvSealedOpd_of_F6 hC hp hS0 hr.1.2.2.2.1) hr.2)
    (Equiv.Whole.F6FullAAM.loadFragHead_RM_F0 hp hr.2) hZR
    (Equiv.Whole.RelocTestAA.relocTest_relocR hp)
    (Equiv.Whole.RelocTestAA.relocR_not_alloca hp)
    (fun genv o => by
      intro μ x w d cv cl
      exact Equiv.Whole.CallLibF6.callPuts6_scan p ws m _ genv o (wild := true) hC hp
        (New := Equiv.Whole.RelF6.NewAA _ (relocK : Int))
        (Equiv.Whole.GlueF6Argv.putsArgv6_of_F6 hC hp hS0 hr.1.2.2.2.1)
        (Equiv.Whole.F6FullAAM.putsScanOk_RM_F0 hp hr.2) (fun _ h => h)
        Equiv.Whole.F6OracleAA.rqStd_rq6AA
        (Equiv.Whole.GlueF6BxCall.hBB_AA p _) (μ := μ) (x := x) (w := w) (d := d) (cv := cv) (cl := cl))
    (fun genv o => Equiv.Whole.CallLibF6.callPutchar6_rq p ws m _ genv o hC hp
      Equiv.Whole.F6OracleAA.rqStd_rq6AA)

/-- **`equiv_F6F_aam_stmt` from the free leaf alone**: `equiv_F6F_aam_at_AA` at `R := relocR p (F0 p)`,
with the entry at `hr.1` and `stepParts6F_AAM_F0`. -/
theorem equiv_F6F_aam_of_hZR
    (hZR : ∀ p, InF6 p → RunHypF6AAM p →
      Equiv.Whole.FreeSiteF6.FreeZeroOk p (Equiv.Whole.F6EntryF0.F0 p)
        (Equiv.Whole.RelocTestAA.relocR p (Equiv.Whole.F6EntryF0.F0 p))
        (Bad6AA (Equiv.Corr.lower p) (Equiv.Whole.F6EntryF0.F0 p))) :
    equiv_F6F_aam_stmt :=
  fun ι p m file hp hc hf ha hr =>
  equiv_F6F_aam_at_AA p (Equiv.Whole.RelocTestAA.relocR p (Equiv.Whole.F6EntryF0.F0 p))
    (fun m' hc' => Equiv.Whole.GlueF6EntryAA.entryMain0F6_Ad0AA p m' hp hc' hr.1.2.1.1
      (Equiv.Whole.GlueF6EntryAA.freshMain0_relocR hp))
    (fun m' file' hc' => Equiv.Whole.GlueF6EntryAA.entryArgcF6_Ad0AA p m' file' hp hc' hr.1.2.1.1
      (Equiv.Whole.GlueF6EntryAA.freshArgc_relocR hp))
    (fun ws m' hc' hC => Equiv.Whole.GlueF6Full.blockLock6At_of_partsAt p ws m' hC
      (stepParts6F_AAM_F0 hp hc' hC hr (hZR p hp hr)))
    ι m file hp hc hf ha hr

/-- **The free leaf `hZR` at `F0 p`, `R := relocR p (F0 p)` under `RunHypF6AAM`**:
`F6FullAAM.freeZeroOk_RM` (`NoRelocObsM`) at the head link `freeLinkHead_relocR_F0` and
`R ⊆ MallocMade` (`relocR_mallocMade`). -/
theorem hZR_AAM_F0 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hr : RunHypF6AAM p) :
    Equiv.Whole.FreeSiteF6.FreeZeroOk p (Equiv.Whole.F6EntryF0.F0 p)
      (Equiv.Whole.RelocTestAA.relocR p (Equiv.Whole.F6EntryF0.F0 p))
      (Bad6AA (Equiv.Corr.lower p) (Equiv.Whole.F6EntryF0.F0 p)) :=
  Equiv.Whole.F6FullAAM.freeZeroOk_RM hr.2 (Equiv.Whole.F6FullAAM.freeLinkHead_relocR_F0 hp)
    (fun _ => Equiv.Whole.F6FullAAM.relocR_mallocMade)

/-- **The mallocs-only headline**: `equiv_F6F_aam_stmt`, from `equiv_F6F_aam_of_hZR` and
`hZR_AAM_F0`. -/
theorem equiv_F6F_aam : equiv_F6F_aam_stmt :=
  equiv_F6F_aam_of_hZR fun _ hp hr => hZR_AAM_F0 hp hr

end Equiv.Whole.GlueF6AAMLeaves
