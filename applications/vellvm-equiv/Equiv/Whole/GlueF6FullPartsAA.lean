import Equiv.Whole.GlueF6FullParts
import Equiv.Whole.OtherIntrFreeAA
import Equiv.Whole.ProvMonoRunF6
import Equiv.Whole.AARelocSinkExamples
import Equiv.Whole.GlueF6AAExamples
import Equiv.Whole.AllocaF6AA
import Equiv.Whole.RelocRNotAlloc

/-!
# `StepParts6F` on the relocation route

`stepParts6F_AA_at` is the step parts at one function table `F`, as an instance of
`GlueF6FullParts.stepParts6F_of_rq_at`, at the relocation
route's request map, address agreement and excuse: `Rq := F6OracleAA.Rq6AA`,
`Ad := RelF6.AdAA R relocK` (instance `RelF6.adCarry_AA R relocK`, exemption `E = ArgvAid ∨ R`) and
`Bx := fun F => AAStmtProvisional.Bad6AA (lower p) F`, under `F6FullAA.RunHypF6AA p` (its first
conjunct is `RunHypF6X (AddrAdmissibleAA p) p`). `stepParts6F_AA` is its `∀ F` instance.

**Discharged here** (from `InF6`, `CorrP`, `CorrWith` and `RunHypF6AA`):
* `hFH`'s `ArgvAid` half: `ArgvSealedMemF6.argvSealed_mem` through `loadFragHead_of_argvSealedMem`;
* `hSBR`: `StoreNoBVF6W.storeNoBVR6W_of_inF6` at `AdAA`;
* `hBx`: `OtherIntrFreeAA.hBx_bad6AA`;
* `hMal`: `OtherIntrMallocAA.mallocArm6Bad6AA`, with `ProvGe2F6.provGe2_reach6`;
* `hZ`'s `ArgvAid` half: `FreeSiteF6.freeZeroOk_of_sealed` with `argvSealedOpd_of_F6`;
* `hBxA`, `hplace`, `hNew` (alloca): `BadPlaceAlloca` sits in `Bad6AA` through `BadPlaceAA`,
  `RelF6.Reloc.place_allocaAA`, and `RelF6.Reloc.newAA_alloca` at `hnR` (as in
  `allocaStep6W_AA`).
The field wiring itself (`op`, `ptrOp` in head form `ptrOpStep6W'_hd` at `hEH : ExemptHeadOpd
(ArgvAid ∨ R)`, since the sealed form fails on every admitted row; and the other seven classes) is
`stepParts6F_of_rq_at`'s; none is repeated here.
`stepParts6F_AA_link_at` derives `hEH` by `AARelocSink.exemptHeadOpd_AA` from `RunHypF6AA` and the
head-local link `RelocLinkHead R p F` at the same `F`; `stepParts6F_AA_link` is its `∀ F` instance,
kept for the `∀ F` consumer.

**Per `F`.** `stepParts6F_AA_at` concludes
`GlueF6Full.StepParts6FAt p ws m F`, whose excuse is table-indexed, here
`fun F => Bad6AA (lower p) F`, with every named hypothesis at that `F` only. `stepParts6F_AA` is its
`∀ F` instance through `GlueF6Full.stepParts6F_iff_at`.

**The alloca field's** excluded positions contain `BadPlaceAlloca` (the first arm of
`F6OracleAA.BadPlaceAA`, `Bad6AA`'s second disjunct).

**Named hypotheses** (none is a `sorry`). Per program (`p`, `R`, `F`):
* `hEH : ExemptHeadOpd (ArgvAid ∨ R) p F` (in `stepParts6F_AA_link_at`: `hRL : RelocLinkHead R p F`,
  from the guarded `RelocLogged`);
* `hFHR : InstrF6LoadArgv.LoadFragHead R p F`: the `R` half of the load premise
  (`loadFragHead_AA` from the head-local `LoadLinkHead`);
* `hZR : FreeSiteF6.FreeZeroOk p F R (Bad6AA (lower p) F)`: the `R` half of `free`'s zero-address
  arm (`freeZeroOk_AA` from the head-local `FreeLinkHead`; hFree);
* `hRc : OtherIntrMallocAA.RelocTest p F R`: the relocation test at `malloc` heads
  (`relocTest_relocR : RelocTest p F (relocR p F)`, at `R := relocR p F`);
* `hnR`: no reached `alloca` head allocates an id in `R` (`relocR_not_alloca` /
  `hnR_relocR` at `R := relocR p F`).

The log guard `AALogClosed.LogClosedAt` right after `Reach6 p F x` weakens the head-local
hypotheses (`hEH`/`hRL`, `hFHR`, `hZR`, and the `puts` arm's `PutsScanOk`), so their names and
positions here do not change.

Per `(ws, m)`:
* `hPuts`/`hPutchar`: the library-call arms at `Bad6AA` (Bx lift; the
  `puts` arm also needs `PutsArgv6`/`PutsScanOk R`).

**Rule 6.**
* Instance (`stepParts6F_ret1_AA'`): `ret1.ll` through `stepParts6F_AA` (so through
  `stepParts6F_AA_at` at every `F`), at every `R`. All seven named hypotheses are discharged on it,
  since every reached position has empty code (`GlueF6AAExamples.code_nil_r1`,
  `AARelocSinkExamples.exemptHeadOpd_ret1`).
* Mutation (`not_hRc_empty_heap_gap`): `hRc` at `R := ∅` fails on `heap_gap.ll` at its reached
  relocated `malloc` head (`OtherIntrMallocAA.mut_hRc_empty`). So `R` cannot be chosen empty to
  trivialise the `R` halves: the malloc arm forces the relocated id into `R`.
* Mutation (`not_exemptHead_heap_gap`): the head premise fails on `heap_gap.ll` at an exempt set
  that contains the relocated block's id, which its reached `ptrtoint` observes. With the previous
  mutation: `R` must contain the malloc'd relocated id (`hRc`) and `hEH` then needs `NoRelocObs` to
  hold of that id.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.GlueF6FullPartsAA

open Equiv.Corr (CorrP CorrWith FnWit)
open LLVM2Lean.IR (Module)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6OracleAA (Rq6AA)
open Equiv.Whole.RelF6 (AdAA ArgvAid)
open Equiv.Whole.RelF6.Reloc (relocK)
open Equiv.Whole.AAStmtProvisional (Bad6AA)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `FreeZeroOk` combines at a union of exemptions. -/
theorem freeZeroOk_or {A B : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab} {Bx : VPos → Prop}
    (hA : Equiv.Whole.FreeSiteF6.FreeZeroOk p F A Bx) (hB : Equiv.Whole.FreeSiteF6.FreeZeroOk p F B Bx) :
    Equiv.Whole.FreeSiteF6.FreeZeroOk p F (fun a => A a ∨ B a) Bx :=
  fun x t y addr aid hR hLC hBx hf hl h0 h =>
    h.elim (hA x t y addr aid hR hLC hBx hf hl h0) (hB x t y addr aid hR hLC hBx hf hl h0)

/-- **The step parts on the relocation route at one `F`** (module docstring):
`GlueF6Full.StepParts6FAt p ws m F` at `Rq6AA`, `AdAA R relocK` and `fun F => Bad6AA (lower p) F`, as
the instance of `GlueF6FullParts.stepParts6F_of_rq_at`, with every named hypothesis at that `F` only:
`hEH`, `hFHR`, `hZR`, `hRc`, `hnR` (per program) and `hPuts`, `hPutchar` (per `ws`, `m`). The alloca
premises are `place_allocaAA` and `newAA_alloca` at `hnR`, as in `allocaStep6W_AA`. -/
theorem stepParts6F_AA_at {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hrun : Equiv.Whole.F6.RunHypF6X (Equiv.Whole.F6FullAA.AddrAdmissibleAA p) p) (R : N → Prop) (F : FTab)
    (hEH : Equiv.Whole.AARelocSink.ExemptHeadOpd (fun a => ArgvAid a ∨ R a) p F)
    (hFHR : Equiv.Sim.InstrF6LoadArgv.LoadFragHead R p F)
    (hZR : Equiv.Whole.FreeSiteF6.FreeZeroOk p F R (Bad6AA (Equiv.Corr.lower p) F))
    (hRc : Equiv.Whole.OtherIntrMallocAA.RelocTest p F R)
    (hnR : ∀ (x : VPos) (id : Vellvm.Syntax.LLVMAst.raw_id) (dt : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
      Equiv.Whole.F6.Reach6 p F x →
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ¬ R (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance))
    (hPuts : ∀ genv o, Equiv.Whole.CallStepF6.CallPuts6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA R (relocK : Int)) (Bx := Bad6AA (Equiv.Corr.lower p) F))
    (hPutchar : ∀ genv o, Equiv.Whole.CallStepF6.CallPutchar6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA R (relocK : Int)) (Bx := Bad6AA (Equiv.Corr.lower p) F)) :
    Equiv.Whole.GlueF6Full.StepParts6FAt p ws m F (Rq := Rq6AA) (Ad := AdAA R (relocK : Int))
      (Bx := fun F => Bad6AA (Equiv.Corr.lower p) F) := by
  haveI := Equiv.Whole.RelF6.adCarry_AA R (relocK : Int)
  have hRqN : Equiv.Whole.F6.RqStd Rq6AA := Equiv.Whole.F6OracleAA.rqStd_rq6AA
  have hS0 := Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hc
  have hAS0 : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F :=
    Equiv.Whole.GlueF6Argv.argvSealedOpd_of_F6 hC hp hS0 hrun.2.2.2.1
  have hFH : Equiv.Sim.InstrF6LoadArgv.LoadFragHead (fun a => ArgvAid a ∨ R a) p F :=
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead.or
      (Equiv.Sim.InstrF6LoadArgv.loadFragHead_of_argvSealedMem
        (Equiv.Whole.ArgvSealedMemF6.argvSealed_mem hC hp hS0 hrun.2.2.2.1))
      hFHR
  exact Equiv.Whole.GlueF6FullParts.stepParts6F_of_rq_at hp hc hC hrun hRqN
    (Bx := fun F => Bad6AA (Equiv.Corr.lower p) F) F hEH
    (fun _ h => Or.inr (Or.inl (Or.inl h)))
    (fun hM hok => Equiv.Whole.RelF6.Reloc.place_allocaAA hM hok)
    (fun x id dt anns md c hR hcode _ _ _ _ _ hok hbase hka hks _ =>
      Equiv.Whole.RelF6.Reloc.newAA_alloca
        (Equiv.Whole.AllocaSimGlueF6.not_argvAid_next (Equiv.Whole.AllocaSimGlueF6.provGe2_reach6 hR))
        (hnR x id dt anns md c hR hcode) hok hbase hka hks)
    hFH (Equiv.Whole.OtherIntrFreeAA.hBx_bad6AA p F)
    (freeZeroOk_or (Equiv.Whole.FreeSiteF6.freeZeroOk_of_sealed p F hAS0 _) hZR)
    (fun genv o => Equiv.Whole.OtherIntrMallocAA.mallocArm6Bad6AA p ws m F genv o hC hp
      (Equiv.Whole.ProvGe2F6.provGe2_reach6 p F) hRc)
    hPuts hPutchar

/-- **`StepParts6F` on the relocation route** (module docstring): `stepParts6F_AA_at` at every `F`,
through `GlueF6Full.stepParts6F_iff_at`. Named hypotheses: `hEH`, `hFHR`, `hZR`, `hRc`, `hnR` (per program) and
`hPuts`, `hPutchar` (per `ws`, `m`), each `∀ F`. -/
theorem stepParts6F_AA {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hr : Equiv.Whole.F6FullAA.RunHypF6AA p) (R : N → Prop)
    (hEH : ∀ F, Equiv.Whole.AARelocSink.ExemptHeadOpd (fun a => ArgvAid a ∨ R a) p F)
    (hFHR : ∀ F, Equiv.Sim.InstrF6LoadArgv.LoadFragHead R p F)
    (hZR : ∀ F, Equiv.Whole.FreeSiteF6.FreeZeroOk p F R (Bad6AA (Equiv.Corr.lower p) F))
    (hRc : ∀ F, Equiv.Whole.OtherIntrMallocAA.RelocTest p F R)
    (hnR : ∀ F (x : VPos) (id : Vellvm.Syntax.LLVMAst.raw_id) (dt : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
      Equiv.Whole.F6.Reach6 p F x →
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ¬ R (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance))
    (hPuts : ∀ F genv o, Equiv.Whole.CallStepF6.CallPuts6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA R (relocK : Int)) (Bx := Bad6AA (Equiv.Corr.lower p) F))
    (hPutchar : ∀ F genv o, Equiv.Whole.CallStepF6.CallPutchar6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA R (relocK : Int)) (Bx := Bad6AA (Equiv.Corr.lower p) F)) :
    Equiv.Whole.GlueF6Full.StepParts6F p ws m (Rq := Rq6AA) (Ad := AdAA R (relocK : Int))
      (Bx := fun F => Bad6AA (Equiv.Corr.lower p) F) :=
  Equiv.Whole.GlueF6Full.stepParts6F_iff_at.mpr fun F =>
    stepParts6F_AA_at hp hc hC hr.1 R F (hEH F) (hFHR F) (hZR F) (hRc F) (hnR F) (hPuts F) (hPutchar F)

/-- **`stepParts6F_AA_at` with `hEH` from the head-local link, at one `F`** (at the glue,
`F := F0 p` and `R := relocR p (F0 p)`): `AARelocSink.exemptHeadOpd_AA` of
`ArgvSealedOpd` (from `hr`), `NoRelocObs` (`hr.2`) and `RelocLinkHead R p F` at that `F` only
(the guarded `RelocLogged`, through `AARelocSink.relocLinkHead_of_logged`). -/
theorem stepParts6F_AA_link_at {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hr : Equiv.Whole.F6FullAA.RunHypF6AA p) (R : N → Prop) (F : FTab)
    (hRL : Equiv.Whole.AARelocSink.RelocLinkHead R p F)
    (hFHR : Equiv.Sim.InstrF6LoadArgv.LoadFragHead R p F)
    (hZR : Equiv.Whole.FreeSiteF6.FreeZeroOk p F R (Bad6AA (Equiv.Corr.lower p) F))
    (hRc : Equiv.Whole.OtherIntrMallocAA.RelocTest p F R)
    (hnR : ∀ (x : VPos) (id : Vellvm.Syntax.LLVMAst.raw_id) (dt : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
      Equiv.Whole.F6.Reach6 p F x →
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ¬ R (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance))
    (hPuts : ∀ genv o, Equiv.Whole.CallStepF6.CallPuts6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA R (relocK : Int)) (Bx := Bad6AA (Equiv.Corr.lower p) F))
    (hPutchar : ∀ genv o, Equiv.Whole.CallStepF6.CallPutchar6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA R (relocK : Int)) (Bx := Bad6AA (Equiv.Corr.lower p) F)) :
    Equiv.Whole.GlueF6Full.StepParts6FAt p ws m F (Rq := Rq6AA) (Ad := AdAA R (relocK : Int))
      (Bx := fun F => Bad6AA (Equiv.Corr.lower p) F) :=
  stepParts6F_AA_at hp hc hC hr.1 R F
    (Equiv.Whole.AARelocSink.exemptHeadOpd_AA
      (Equiv.Whole.GlueF6Argv.argvSealedOpd_of_F6 hC hp
        (Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hc) hr.1.2.2.2.1) hr.2 hRL)
    hFHR hZR hRc hnR hPuts hPutchar

/-- **`stepParts6F_AA_link_at` at `R := relocR p F`, with H4 and H5 discharged.** `hRc` is
`RelocTestAA.relocTest_relocR` and `hnR` is `RelocTestAA.relocR_not_alloca`, both at the same `F`.
At the glue's seam (`F := F0 p`, `R p := relocR p (F0 p)`) this is the per-F parts, and H1 (`hRL`),
H2 (`hFHR`), H3 (`hZR`), H6 (`hPuts`) and H7 (`hPutchar`) remain. -/
theorem stepParts6F_AA_relocR_at {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hr : Equiv.Whole.F6FullAA.RunHypF6AA p) (F : FTab)
    (hRL : Equiv.Whole.AARelocSink.RelocLinkHead (Equiv.Whole.RelocTestAA.relocR p F) p F)
    (hFHR : Equiv.Sim.InstrF6LoadArgv.LoadFragHead (Equiv.Whole.RelocTestAA.relocR p F) p F)
    (hZR : Equiv.Whole.FreeSiteF6.FreeZeroOk p F (Equiv.Whole.RelocTestAA.relocR p F)
      (Bad6AA (Equiv.Corr.lower p) F))
    (hPuts : ∀ genv o, Equiv.Whole.CallStepF6.CallPuts6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA (Equiv.Whole.RelocTestAA.relocR p F) (relocK : Int))
      (Bx := Bad6AA (Equiv.Corr.lower p) F))
    (hPutchar : ∀ genv o, Equiv.Whole.CallStepF6.CallPutchar6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA (Equiv.Whole.RelocTestAA.relocR p F) (relocK : Int))
      (Bx := Bad6AA (Equiv.Corr.lower p) F)) :
    Equiv.Whole.GlueF6Full.StepParts6FAt p ws m F (Rq := Rq6AA)
      (Ad := AdAA (Equiv.Whole.RelocTestAA.relocR p F) (relocK : Int))
      (Bx := fun F => Bad6AA (Equiv.Corr.lower p) F) :=
  stepParts6F_AA_link_at hp hc hC hr (Equiv.Whole.RelocTestAA.relocR p F) F hRL hFHR hZR
    (Equiv.Whole.RelocTestAA.relocTest_relocR hp) (Equiv.Whole.RelocTestAA.relocR_not_alloca hp)
    hPuts hPutchar

/-- `stepParts6F_AA_link_at` at every `F` (through `GlueF6Full.stepParts6F_iff_at`). The `∀ F` form is
used only for the `∀ F` consumer `GlueF6AA.equiv_F6F_aa_of_parts_AA` (probe/aa-switch); the per-F `_gen`
takes `StepParts6FAt … (F0 p)`; the glue then uses `stepParts6F_AA_link_at` at `F0 p`. -/
theorem stepParts6F_AA_link {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hr : Equiv.Whole.F6FullAA.RunHypF6AA p) (R : N → Prop)
    (hRL : ∀ F, Equiv.Whole.AARelocSink.RelocLinkHead R p F)
    (hFHR : ∀ F, Equiv.Sim.InstrF6LoadArgv.LoadFragHead R p F)
    (hZR : ∀ F, Equiv.Whole.FreeSiteF6.FreeZeroOk p F R (Bad6AA (Equiv.Corr.lower p) F))
    (hRc : ∀ F, Equiv.Whole.OtherIntrMallocAA.RelocTest p F R)
    (hnR : ∀ F (x : VPos) (id : Vellvm.Syntax.LLVMAst.raw_id) (dt : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
      Equiv.Whole.F6.Reach6 p F x →
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ¬ R (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance))
    (hPuts : ∀ F genv o, Equiv.Whole.CallStepF6.CallPuts6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA R (relocK : Int)) (Bx := Bad6AA (Equiv.Corr.lower p) F))
    (hPutchar : ∀ F genv o, Equiv.Whole.CallStepF6.CallPutchar6 p ws m F genv o true (Rq := Rq6AA)
      (Ad := AdAA R (relocK : Int)) (Bx := Bad6AA (Equiv.Corr.lower p) F)) :
    Equiv.Whole.GlueF6Full.StepParts6F p ws m (Rq := Rq6AA) (Ad := AdAA R (relocK : Int))
      (Bx := fun F => Bad6AA (Equiv.Corr.lower p) F) :=
  Equiv.Whole.GlueF6Full.stepParts6F_iff_at.mpr fun F =>
    stepParts6F_AA_link_at hp hc hC hr R F (hRL F) (hFHR F) (hZR F) (hRc F) (hnR F) (hPuts F)
      (hPutchar F)

/-! ## Rule 6 -/

open Equiv.Whole.ExamplesRunF1 (ret1P)
open Equiv.Whole.GlueF6AAExamples (code_nil_r1)

/-- **Instance (rule 6)**: `ret1.ll`'s step parts on the relocation route through `stepParts6F_AA`,
at every `R`, with every named hypothesis discharged (every reached position has empty code). -/
theorem stepParts6F_ret1_AA' (ws : List FnWit) (m : Module) (hc : CorrP ret1P m)
    (hC : CorrWith ws (Equiv.Corr.lower ret1P) m) (R : N → Prop) :
    Equiv.Whole.GlueF6Full.StepParts6F ret1P ws m (Rq := Rq6AA) (Ad := AdAA R (relocK : Int))
      (Bx := fun F => Bad6AA (Equiv.Corr.lower ret1P) F) :=
  stepParts6F_AA Equiv.Whole.GlueF6FullExamples.inF6_ret1 hc hC
    Equiv.Whole.F6FullAAExamples.runHypF6AA_ret1 R
    (fun F => (Equiv.Whole.AARelocSinkExamples.exemptHeadOpd_ret1 _ F).1)
    (fun _ _ _ _ _ _ _ _ _ _ _ hR _ hc _ _ _ _ _ _ _ _ _ => by rw [code_nil_r1 hR] at hc; cases hc)
    (fun _ x _ _ _ _ hR _ _ hf _ _ => by
      simp [Equiv.Whole.GlueF4.headFree, code_nil_r1 hR] at hf)
    (fun _ x hR hm => by simp [Equiv.Whole.GlueF4.headMalloc, code_nil_r1 hR] at hm)
    (fun _ _ _ _ _ _ _ hR hc => by rw [code_nil_r1 hR] at hc; cases hc)
    (fun _ _ _ => by
      intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ _ _ _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc)
    (fun _ _ _ => by
      intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ _ _ _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc)

/-- **Instance (rule 6), `stepParts6F_AA_relocR_at`**: `ret1.ll` at any `F`, at `R := relocR ret1P F`,
with H4/H5 discharged by their producers and the remaining five hypotheses by ret1's empty code. -/
theorem stepParts6F_relocR_ret1_AA (ws : List FnWit) (m : Module) (hc : CorrP ret1P m)
    (hC : CorrWith ws (Equiv.Corr.lower ret1P) m) (F : FTab) :
    Equiv.Whole.GlueF6Full.StepParts6FAt ret1P ws m F (Rq := Rq6AA)
      (Ad := AdAA (Equiv.Whole.RelocTestAA.relocR ret1P F) (relocK : Int))
      (Bx := fun F => Bad6AA (Equiv.Corr.lower ret1P) F) :=
  stepParts6F_AA_relocR_at Equiv.Whole.GlueF6FullExamples.inF6_ret1 hc hC
    Equiv.Whole.F6FullAAExamples.runHypF6AA_ret1 F
    (Equiv.Whole.AARelocSinkExamples.exemptHeadOpd_ret1 _ F).2
    (fun _ _ _ _ _ _ _ _ _ _ hR _ hc _ _ _ _ _ _ _ _ _ => by rw [code_nil_r1 hR] at hc; cases hc)
    (fun x _ _ _ _ hR _ _ hf _ _ => by
      simp [Equiv.Whole.GlueF4.headFree, code_nil_r1 hR] at hf)
    (fun _ _ => by
      intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ _ _ _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc)
    (fun _ _ => by
      intro _ _ _ _ _ _ _ _ _ _ _ hR _ _ _ _ _ _ _ _ hc; rw [code_nil_r1 hR] at hc; cases hc)

/-- **Mutation (rule 6), `hRc`**: at `R := ∅` the relocation test fails on `heap_gap.ll`, at its
reached relocated `malloc(8)` head. -/
theorem not_hRc_empty_heap_gap :
    ∃ F, ¬ Equiv.Whole.OtherIntrMallocAA.RelocTest Equiv.Whole.F6Corpus.heap_gapP F (fun _ => False) := by
  obtain ⟨F, y, hy, hn⟩ := Equiv.Whole.OtherIntrMallocAA.mut_hRc_empty
  obtain ⟨hR, ⟨i, mi, ci, hyc⟩, -⟩ := hy
  refine ⟨F, fun h => hn (h y hR ?_)⟩
  simp only [Equiv.Whole.GlueF4.headMalloc, hyc]
  rw [ite_eq_left_iff.mpr (fun h => absurd (by decide +kernel) h)]; rfl

/-- **Mutation (rule 6), `hEH`**: on `heap_gap.ll`, at the relocated block's id, the head operand
premise fails: its reached `ptrtoint` observes that id (`AARelocSinkExamples.not_exemptHeadOpd_heap_gap`).
So `hEH` is not vacuous on a relocating program: `R` must not contain an observed id. Since .hlc (1)
the failure is conditional on the head's log guard `LogClosedAt` at that position, which is owed with
the cascade's rule 6 (`LogClosedAtExamples`). -/
theorem not_exemptHead_heap_gap : ∃ F aid x, Equiv.Whole.F6.Reach6 Equiv.Whole.F6Corpus.heap_gapP F x ∧
    (Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower Equiv.Whole.F6Corpus.heap_gapP) x →
      ¬ Equiv.Whole.AARelocSink.ExemptHeadOpd (fun a => a = aid) Equiv.Whole.F6Corpus.heap_gapP F) :=
  Equiv.Whole.AARelocSinkExamples.not_exemptHeadOpd_heap_gap

end Equiv.Whole.GlueF6FullPartsAA
