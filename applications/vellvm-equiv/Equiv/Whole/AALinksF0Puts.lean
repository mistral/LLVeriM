import Equiv.Whole.GlueF6AALeavesRA
import Equiv.Whole.CallLibF6
import Equiv.Whole.PutsScanAA
import Equiv.Whole.F6OracleAA
import Equiv.Whole.AAStmtProvisional
import Equiv.Whole.AARelocObsLogged
import Equiv.Whole.RelocNotGlobalAA
import Equiv.Whole.GlueF6BxCall
import Equiv.Whole.GlueF6Argv
import Equiv.Whole.F6FullAAExamples
import Equiv.Whole.GlueF6AAExamples

/-!
# AALeaves.hPuts at `F0 p`

`AALeaves.hPuts` (GlueF6AALeaves) at the chosen entry's table `F0 p` and `R := RA p`,
assembled from:

* `CallLibF6.callPuts6_scan` at `Ad := AdAA (RA p) relocK` (`adCarry_AA`, `E = ArgvAid ∨ RA p`),
  `Rq6AA` (`rqStd_rq6AA`), `Bx := Bad6AA` (`GlueF6BxCall.hBB_AA`);
* `hargv := GlueF6Argv.putsArgv6_of_F6` (`E₀ := ArgvAid`);
* `hscan := PutsScanAA.putsScanOk_R hr.2` (`E₁ := RA p`, `NoRelocObs`) at the link
  `AARelocObsLogged.relocLinkPuts_of_closed`, with `GlueF6AALeaves.relocLogged_RA` and
  `RNotGlobal` (`RelocTestAA.relocR_notGlobal_F0`).

**Named premise:** `PutsArgSingle p (F0 p)` (`puts`' argument has one provenance).
`PutsByteOwned` is no longer a premise: it is the lemma
`AARelocObsLogged.putsByteOwned_of_single` (via `PutsByteOwnerF6.strByteLoad_owner`), which
`relocLinkPuts_of_closed` applies.

Rule 6: instance `hPuts_F0_ret1` (`ret1.ll` at `F0` through the producer, from `runHypF6AA_ret1`;
`PutsArgSingle` is vacuous there). Mutations, cited:
`CallStepF6AdAAExamples.scan_reloc_fails` (a scanned pointer byte into a relocated allocation fails
`PutsScanByte R`, the input `putsScanOk_RA` supplies), `AARelocObsLoggedExamples.putsObs_unowned_closed`
(the byte-owner premise does not follow from `LogClosedAt` and `RNotGlobal`) and
`AARelocObsLoggedExamples.hown_needed_wild`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.AALinksF0Puts

open LLVM2Lean.IR (Module)
open Equiv.Corr (CorrP CorrWith FnWit)
open Equiv.Fragment (InF6)
open Equiv.Whole.F6FullAA (RunHypF6AA)
open Equiv.Whole.F6OracleAA (Rq6AA)
open Equiv.Whole.RelF6 (AdAA ArgvAid)
open Equiv.Whole.RelF6.Reloc (relocK)
open Equiv.Whole.AAStmtProvisional (Bad6AA)
open Equiv.Whole.GlueF6AALeaves (RA)
open Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`puts`' scan exemption at `RA p`, `F0 p`**: `putsScanOk_R` at the guarded link
`relocLinkPuts_of_closed` (row 2b, `RNotGlobal` at `F0 p`), given `PutsArgSingle`. -/
theorem putsScanOk_RA {p : Equiv.Fragment.Prog} (hp : InF6 p) (hr : RunHypF6AA p)
    (hsg : Equiv.Whole.AARelocObsLogged.PutsArgSingle p (Equiv.Whole.F6EntryF0.F0 p)) :
    Equiv.Whole.PutsStrF6.PutsScanOk (RA p) p (Equiv.Whole.F6EntryF0.F0 p) :=
  Equiv.Whole.PutsScanAA.putsScanOk_R hr.2
    (Equiv.Whole.AARelocObsLogged.relocLinkPuts_of_closed
      (Equiv.Whole.GlueF6AALeaves.relocLogged_RA hp)
      (Equiv.Whole.RelocTestAA.relocR_notGlobal_F0 hp) hp hsg)

/-- **`AALeaves.hPuts` at `F0 p`** (row 1d): `callPuts6_scan` at the route's parameters, with
`E₀ := ArgvAid` (`putsArgv6_of_F6`), `E₁ := RA p` (`putsScanOk_RA`) and `hBB_AA`. The one named
premise is `PutsArgSingle p (F0 p)`. -/
theorem hPuts_F0 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hr : RunHypF6AA p)
    (hsg : Equiv.Whole.AARelocObsLogged.PutsArgSingle p (Equiv.Whole.F6EntryF0.F0 p)) :
    ∀ (ws : List FnWit) (m : Module), CorrP p m → CorrWith ws (Equiv.Corr.lower p) m →
    ∀ genv o, Equiv.Whole.CallStepF6.CallPuts6 p ws m (Equiv.Whole.F6EntryF0.F0 p) genv o true
      (Rq := Rq6AA) (Ad := AdAA (RA p) (relocK : Int))
      (Bx := Bad6AA (Equiv.Corr.lower p) (Equiv.Whole.F6EntryF0.F0 p)) := by
  intro ws m hc hC genv o
  haveI := Equiv.Whole.RelF6.adCarry_AA (RA p) (relocK : Int)
  intro μ x w d cv cl
  exact Equiv.Whole.CallLibF6.callPuts6_scan p ws m _ genv o (wild := true) hC hp
    (Ad := AdAA (RA p) (relocK : Int)) (New := Equiv.Whole.RelF6.NewAA (RA p) (relocK : Int))
    (Equiv.Whole.GlueF6Argv.putsArgv6_of_F6 hC hp
      (Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hc) hr.1.2.2.2.1)
    (putsScanOk_RA hp hr hsg) (fun _ h => h) Equiv.Whole.F6OracleAA.rqStd_rq6AA
    (Equiv.Whole.GlueF6BxCall.hBB_AA p _) (μ := μ) (x := x) (w := w) (d := d) (cv := cv) (cl := cl)

/-! ## Rule 6 -/

open Equiv.Whole.ExamplesRunF1 (ret1P)
open Equiv.Whole.GlueF6AAExamples (code_nil_r1)

/-- `PutsArgSingle` on `ret1.ll` at `F0`: vacuous (no reached position has code). -/
theorem putsArgSingle_ret1 :
    Equiv.Whole.AARelocObsLogged.PutsArgSingle ret1P (Equiv.Whole.F6EntryF0.F0 ret1P) := by
  intro x hR _ _ _ _ _ _ _ _ _ _ _ hc
  rw [code_nil_r1 hR] at hc; cases hc

/-- **Instance (rule 6)**: `hPuts_F0` at `ret1.ll`, from the AA run hypothesis
(`runHypF6AA_ret1`) and `InF6`. It meets `aaLeaves_ret1`'s `hPuts` field through the producer
rather than by the field's own vacuity. -/
theorem hPuts_F0_ret1 :
    ∀ (ws : List FnWit) (m : Module), CorrP ret1P m → CorrWith ws (Equiv.Corr.lower ret1P) m →
    ∀ genv o, Equiv.Whole.CallStepF6.CallPuts6 ret1P ws m (Equiv.Whole.F6EntryF0.F0 ret1P) genv o true
      (Rq := Rq6AA) (Ad := AdAA (RA ret1P) (relocK : Int))
      (Bx := Bad6AA (Equiv.Corr.lower ret1P) (Equiv.Whole.F6EntryF0.F0 ret1P)) :=
  hPuts_F0 Equiv.Whole.GlueF6FullExamples.inF6_ret1 Equiv.Whole.F6FullAAExamples.runHypF6AA_ret1
    putsArgSingle_ret1

end Equiv.Whole.AALinksF0Puts
