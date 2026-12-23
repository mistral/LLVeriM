import Equiv.Whole.GlueF6AAMLeaves
import Equiv.Whole.GlueF6FullPartsAAWitRet
import Equiv.Whole.F6FullAAMExamples
import Equiv.Whole.F6FullAAMReadersWitRet
import Equiv.Whole.AALinksF0FreeReached

/-!
# Rule 6 for `GlueF6AAMLeaves`

* **Instance** `stepParts6F_AAM_witness_ret`: `stepParts6F_AAM_F0` on `witness_ret.ll` at
  `F0 witness_retP`, with `RunHypF6AAM` from
  `F6FullAAMReadersWitRet.runHypF6AAM_witness_ret` and `hZR` from this file's `hZR_AAM_witness_ret`
  (the `.free` route). It holds at every `CorrWith` witness, one exists, and the relocated set is
  non-empty (`GlueF6AALeavesWitRet.ra_witness_ret_nonempty`). So the readers' `NoRelocObsM` forms are used at a
  reached `R ≠ ∅`.
* **Instance** `hZR_witness_ret`: `equiv_F6F_aam_of_hZR`'s premise holds at `witness_ret.ll`
  (through the AA producer `AALinksF0Free.hZR_F0_bad`).
* **Instance** `hZR_AAM_witness_ret`: the same premise through this file's route, `hZR_AAM_F0` at
  `runHypF6AAM_witness_ret`. On `witness_ret.ll` both hold vacuously: its two reached `free`
  heads free malloc bases, which are never `0` (`VMainF1.next_key_pos`).
* **Instance** `zw_free0_hZR_AAM_F0` (non-vacuous): `hZR_AAM_F0` applied
  at the reached zero-address `free` of `zw_gep_malloc.ll`
  (`AALinksF0FreeReached.zw_free0_reached_F0`). Under `RunHypF6AAM zwP`, if `Bad6AA` does not
  excuse that head, the freed `malloc` block is not in `relocR zwP (F0 zwP)`, so its Vellvm base is
  not `8 mod 16`. The guard is not vacuous there: `AALinksF0FreeReached.zw_free0_not_freeZeroOk` shows
  that `FreeZeroOk` fails at the same head when the base is `8 mod 16`. The instance is non-vacuous in
  `FreeZeroOk`'s premises, but `RunHypF6AAM zwP` stays a premise: `zw_gep_malloc.ll` observes `%m`'s
  address (`ptrtoint`), so under it the freed block is outside `relocR`. The non-empty-`R` instance is
  `AALinksF0FreeRelocRun.zr_free0_hZR_F0'`: `hZR` at a
  reached zero-address `free` of `zw_gep_malloc_reloc.ll` at `F0`, with `relocR` non-empty, and
  no premise (it is stated for `RunHypF6AA`, not `RunHypF6AAM`).
* **Mutation** `not_runHypF6AAM_heap_gap`: `heap_gap.ll` is outside `RunHypF6AAM`
  (`F6FullAAMExamples.not_noRelocObsM_heap_gap`): the relocated `malloc` block's address is observed.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.GlueF6AAMLeavesExamples

open Equiv.Corr (CorrWith)
open Equiv.Whole.F6OracleAA (Rq6AA)
open Equiv.Whole.RelF6 (AdAA)
open Equiv.Whole.RelF6.Reloc (relocK)
open Equiv.Whole.AAStmtProvisional (Bad6AA)
open Equiv.Whole.F6FullAAM (RunHypF6AAM)
open Equiv.Whole.AARelocWitnessF6More (witness_retP witness_retM inF6_witness_ret corrP_witness_ret)

set_option autoImplicit false

/-- **Instance (rule 6)**: `equiv_F6F_aam_of_hZR`'s premise at `witness_ret.ll`. -/
theorem hZR_witness_ret :
    Equiv.Whole.FreeSiteF6.FreeZeroOk witness_retP (Equiv.Whole.F6EntryF0.F0 witness_retP)
      (Equiv.Whole.RelocTestAA.relocR witness_retP (Equiv.Whole.F6EntryF0.F0 witness_retP))
      (Bad6AA (Equiv.Corr.lower witness_retP) (Equiv.Whole.F6EntryF0.F0 witness_retP)) :=
  Equiv.Whole.AALinksF0Free.hZR_F0_bad inF6_witness_ret Equiv.Whole.AAWitnessRetTplKB.witness_ret_aa.2

/-- **Instance (rule 6)** of `hZR_AAM_F0` (the `.free` route) at `witness_ret.ll`, with no premise.
It holds vacuously there (no reached `free` frees address `0`). -/
theorem hZR_AAM_witness_ret :
    Equiv.Whole.FreeSiteF6.FreeZeroOk witness_retP (Equiv.Whole.F6EntryF0.F0 witness_retP)
      (Equiv.Whole.RelocTestAA.relocR witness_retP (Equiv.Whole.F6EntryF0.F0 witness_retP))
      (Bad6AA (Equiv.Corr.lower witness_retP) (Equiv.Whole.F6EntryF0.F0 witness_retP)) :=
  Equiv.Whole.GlueF6AAMLeaves.hZR_AAM_F0 inF6_witness_ret
    Equiv.Whole.F6FullAAMReadersWitRet.runHypF6AAM_witness_ret

/-- **Instance (rule 6)** of `stepParts6F_AAM_F0` on `witness_ret.ll` at `F0`, with no premise: the
step parts hold at every `CorrWith` witness (one exists), and the relocated set is non-empty. -/
theorem stepParts6F_AAM_witness_ret :
    (∀ ws, CorrWith ws (Equiv.Corr.lower witness_retP) witness_retM →
      Equiv.Whole.GlueF6Full.StepParts6FAt witness_retP ws witness_retM
        (Equiv.Whole.F6EntryF0.F0 witness_retP) (Rq := Rq6AA)
        (Ad := AdAA (Equiv.Whole.RelocTestAA.relocR witness_retP
          (Equiv.Whole.F6EntryF0.F0 witness_retP)) (relocK : Int))
        (Bx := fun F => Bad6AA (Equiv.Corr.lower witness_retP) F)) ∧
    (∃ ws, CorrWith ws (Equiv.Corr.lower witness_retP) witness_retM) ∧
    ∃ aid, Equiv.Whole.RelocTestAA.relocR witness_retP (Equiv.Whole.F6EntryF0.F0 witness_retP) aid :=
  ⟨fun _ hC => Equiv.Whole.GlueF6AAMLeaves.stepParts6F_AAM_F0 inF6_witness_ret corrP_witness_ret hC
      Equiv.Whole.F6FullAAMReadersWitRet.runHypF6AAM_witness_ret hZR_AAM_witness_ret,
    corrP_witness_ret.1, Equiv.Whole.GlueF6AALeavesWitRet.ra_witness_ret_nonempty⟩

section ZW
open ITree Equiv Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Instance (rule 6, non-vacuous)**: `hZR_AAM_F0` at the reached zero-address `free` of
`zw_gep_malloc.ll` (`AALinksF0FreeReached.zw_free0_reached_F0`), under `RunHypF6AAM zwP`. The head
frees `%z = (a', some [aid])` at address `0`, with `aid` the `malloc(8)` block logged at `base`.
`FreeZeroOk`'s other premises hold there, so if `Bad6AA` does not excuse the head, `aid` is not in
`relocR zwP (F0 zwP)` and `base` is not `8 mod 16`. Non-vacuous in `FreeZeroOk`'s premises; the run
hypothesis `hr` stays a premise. -/
theorem zw_free0_hZR_AAM_F0 (hr : RunHypF6AAM Equiv.Whole.AALinksF0FreeReached.zwP) :
    ∃ (x : VPos) (a' : Z) (aid : N) (base : Z),
      Equiv.Whole.F6.Reach6 Equiv.Whole.AALinksF0FreeReached.zwP
        (Equiv.Whole.F6EntryF0.F0 Equiv.Whole.AALinksF0FreeReached.zwP) x ∧
      Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower Equiv.Whole.AALinksF0FreeReached.zwP) x ∧
      GlueF4.headFree x = some (Equiv.Whole.AARelocSinkF6.ptrT,
        EXP_Ident (ID_Local Equiv.Whole.AARelocSinkF6.zId)) ∧
      Maps.lookup Equiv.Whole.AARelocSinkF6.zId (locals x.st) =
        some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) ∧
      a'.toInt = 0 ∧ x.log aid = some (Equiv.Whole.AASinkExamples.mLog base) ∧
      (¬ Bad6AA (Equiv.Corr.lower Equiv.Whole.AALinksF0FreeReached.zwP)
          (Equiv.Whole.F6EntryF0.F0 Equiv.Whole.AALinksF0FreeReached.zwP) x →
        ¬ Equiv.Whole.RelocTestAA.relocR Equiv.Whole.AALinksF0FreeReached.zwP
            (Equiv.Whole.F6EntryF0.F0 Equiv.Whole.AALinksF0FreeReached.zwP) aid ∧
          base.toInt % 16 ≠ 8) := by
  obtain ⟨x, a', aid, base, hR, hLC, hhf, hz, ha0, hl, hT⟩ :=
    Equiv.Whole.AALinksF0FreeReached.zw_free0_reached_F0
  refine ⟨x, a', aid, base, hR, hLC, hhf, hz, ha0, hl, fun hB => ?_⟩
  have hn := Equiv.Whole.GlueF6AAMLeaves.hZR_AAM_F0 Equiv.Whole.AALinksF0FreeReached.inF6_zw hr
    x _ _ a' aid hR hLC hB hhf hz ha0
  exact ⟨hn, fun h8 => hn (hT.2 h8)⟩

end ZW

/-- **Mutation (rule 6)**: `heap_gap.ll` fails `RunHypF6AAM` (its `NoRelocObsM` half). -/
theorem not_runHypF6AAM_heap_gap :
    ¬ RunHypF6AAM Equiv.Whole.F6Corpus.heap_gapP :=
  fun h => Equiv.Whole.F6FullAAMExamples.not_noRelocObsM_heap_gap h.2

end Equiv.Whole.GlueF6AAMLeavesExamples
