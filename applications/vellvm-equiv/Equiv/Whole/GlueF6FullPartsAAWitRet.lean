import Equiv.Whole.GlueF6AALeavesWitRet

/-!
# rule 6 for `stepParts6F_AA_relocR_at`

A reached instance of `GlueF6FullPartsAA.stepParts6F_AA_relocR_at` at one table with a
**non-empty** relocated set. The program is `witness_ret.ll` at
`F := F0 witness_retP` and `R := relocR witness_retP (F0 witness_retP)`:

* every remaining hypothesis (H1 `hRL`, H2 `hFHR`, H3 `hZR`, H6 `hPuts`, H7 `hPutchar`) is
  discharged, with `RunHypF6AA witness_retP` from `AAWitnessRetTplKB.witness_ret_aa`;
* `R` is non-empty there (`GlueF6AALeavesWitRet.ra_witness_ret_nonempty`), so this is not the
  `ret1.ll` instance's empty-code vacuity;
* `CorrWith` has a witness at `witness_retM` (`corrP_witness_ret.1`), so the `∀ ws` form is not
  vacuous either.

`heap_gap.ll` cannot carry this instance: `stepParts6F_AA_relocR_at` takes `RunHypF6AA p`, which
fails there (`GlueF6BxAA.not_runHypF6AA_heap_gap`). It is the mutation witness
(`not_hRc_empty_heap_gap`, `not_exemptHead_heap_gap`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.GlueF6FullPartsAA

open Equiv.Corr (CorrWith)
open Equiv.Whole.F6OracleAA (Rq6AA)
open Equiv.Whole.RelF6 (AdAA)
open Equiv.Whole.RelF6.Reloc (relocK)
open Equiv.Whole.AAStmtProvisional (Bad6AA)
open Equiv.Whole.AARelocWitnessF6More (witness_retP witness_retM inF6_witness_ret corrP_witness_ret)

set_option autoImplicit false

/-- **Instance (rule 6)** of `stepParts6F_AA_relocR_at` on `witness_ret.ll` at `F0`, with no
premise: the step parts hold at every `CorrWith` witness (one exists), and the relocated set is
non-empty. -/
theorem stepParts6F_AA_relocR_witness_ret :
    (∀ ws, CorrWith ws (Equiv.Corr.lower witness_retP) witness_retM →
      Equiv.Whole.GlueF6Full.StepParts6FAt witness_retP ws witness_retM
        (Equiv.Whole.F6EntryF0.F0 witness_retP) (Rq := Rq6AA)
        (Ad := AdAA (Equiv.Whole.RelocTestAA.relocR witness_retP
          (Equiv.Whole.F6EntryF0.F0 witness_retP)) (relocK : Int))
        (Bx := fun F => Bad6AA (Equiv.Corr.lower witness_retP) F)) ∧
    (∃ ws, CorrWith ws (Equiv.Corr.lower witness_retP) witness_retM) ∧
    ∃ aid, Equiv.Whole.RelocTestAA.relocR witness_retP (Equiv.Whole.F6EntryF0.F0 witness_retP) aid := by
  have hp := inF6_witness_ret
  have hr := Equiv.Whole.AAWitnessRetTplKB.witness_ret_aa.2
  refine ⟨fun ws hC => ?_, corrP_witness_ret.1,
    Equiv.Whole.GlueF6AALeavesWitRet.ra_witness_ret_nonempty⟩
  exact stepParts6F_AA_relocR_at hp corrP_witness_ret hC hr _
    (Equiv.Whole.AARelocSink.relocLinkHead_relocR_F0 hp)
    (Equiv.Whole.AALinksF0Load.loadFragHead_RA_of_runHyp hp hr)
    (Equiv.Whole.AALinksF0Free.hZR_F0_bad hp hr)
    (Equiv.Whole.AALinksF0Puts.hPuts_F0 hp hr
      Equiv.Whole.GlueF6AALeavesWitRet.putsArgSingle_witness_ret ws _ corrP_witness_ret hC)
    (fun genv o => Equiv.Whole.CallLibF6.callPutchar6_rq _ ws _ _ genv o hC hp
      Equiv.Whole.F6OracleAA.rqStd_rq6AA)

end Equiv.Whole.GlueF6FullPartsAA
