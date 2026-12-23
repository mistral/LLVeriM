import Equiv.Whole.OtherIntrMallocAA
import Equiv.Whole.FreeClassAAExamples
import Equiv.Whole.RelF6ReadersAALift

/-!
# the `free` arm at the relocation route

`OtherIntrF6.FreeHeadArm6` (the `free` head's `LibStep6`) at `Rq6AA`, `AdAA R relocK` and
`Bx := AAStmtProvisional.Bad6AA`. This is the `hFree` that `OtherIntrMallocAA.otherIntrStep6AA`
takes as a hypothesis.

* `freeHeadArm6AA`: the generic `free` arm (`OtherIntrF6.freeHeadArm6RqAd` at `wild := false`,
  `OtherIntrWildF6.freeHeadArm6WRqAd` at `true`) at `AdCarry` instance `RelF6.adCarry_AA R relocK`
  (exemption `ArgvAid ∨ R`). Its three side hypotheses are discharged as follows:
  - `hRqS` by `F6OracleAA.rqStd_rq6AA`;
  - `hBx` by `AAStmtProvisional.not_bad6_of_not_bad6AA`: a `free` head is not a `malloc` head
    (`FreeSiteF6.headMalloc_of_free`), and away from `malloc` `¬ Bad6AA` gives `¬ Bad6`;
  - `hZ : FreeSiteF6.FreeZeroOk p F (ArgvAid ∨ R) Bad6AA` stays a hypothesis. It is the relocation
    side's `freeZeroOk_AA` from `NoRelocObs`.
* `otherIntrStep6AA_ofZ`: `otherIntrStep6AA` with `hFree := freeHeadArm6AA`. The class step at
  `Rq6AA`/`AdAA`/`Bad6AA` then needs only `hRc` and `hZ`. At `wild := true` it is the glue
  wrapper `OtherIntrWildF6.otherIntrStep6W_rq` at the relocation route (`hMal :=
  OtherIntrMallocAA.mallocArm6Bad6AA`, `hBx := hBx_bad6AA`), so the `StepParts6F.otherIntr` field
  and this lemma are one composition.
* `freeHeadArm6AA_NR` / `otherIntrStep6AA_NR`: the same with `hZ` discharged by
  `RelF6.ReadersAALift.freeZeroOk_AA hAS hNR hRL`: the `ArgvAid`
  half from `hAS`, the `R` half from `NoRelocObs` (`hNR`) through the head-local link
  `hRL : FreeLinkHead R p F` (`R` ⇒ `RelocAid x`, asked only for the freed local's id at a reached
  `free` of address `0`). The pointwise link at every reached position is not satisfiable for a
  run-fixed non-empty `R` (`OtherIntrFreeAAExamples`), so it is not used. `freeHeadArm6AA` itself
  keeps `hZ` as a hypothesis; the `_NR` forms discharge it.

## Rule 6

* Instance: `freeHeadArm6AA` at `R := fun _ => False` (no relocated block), with `hZ` from the
  default route's `hAS` alone (`freeZeroOk_of_sealed`).
* Instance at a non-empty `R` (`R := (· = 3)`): `freeHeadArm6AA_NR` from `hAS`, `NoRelocObs` and
  the head-local link at `3` (`RelocAid x 3` only at a reached `free` of `(0, some [3])`), with no
  `hZ`. A reached free of a relocated block: `free0_q_reach_addrObs`.
* Mutation of the pointwise link (`OtherIntrFreeAAExamples.heap_gap_pointwise_link_empty`): on
  `heap_gap.ll`, which relocates a block, `@main`'s entry is reached with an empty log, so
  `∀ x, Reach6 p F x → ∀ aid, R aid → RelocAid x aid` forces `R = ∅`. Hence the head-local form.
* Mutation: `FreeClassAAExamples`' state (allocation `3` relocated; its `K = 4088` is illustrative,
  not `relocK`: the point does not depend on `K`) satisfies both `AdAA` address parts, yet
  `(0, some [3])` relates to address `4088`, not `0`
  (`FreeClassAAExamples.reloc_zero_nonzero`). So `hZ`'s `R` half cannot be dropped: without it a
  relocated zero-address operand would need the null free. Its reached form is
  `AARelocSinkF6.free0_q_reach_addrObs`, where `BadAddrObsFree` fires.

Axioms: every declaration here uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Vellvm.Semantics.Handlers.Local
open Equiv.Bridge (MemMap VState)
open Equiv.Corr (CorrP CorrWith FnWit)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF6 (AdAA ArgvAid)
open Equiv.Whole.F6OracleAA (Rq6AA)
open Equiv.Whole.RelF6.Reloc (relocK)
open Equiv.Whole.OtherIntrF6 (FreeHeadArm6)
open Equiv.Whole.WalkStepF6 (OtherIntrStep6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.OtherIntrFreeAA

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`hBx` at `Bad6AA`**: away from a `malloc` head, `¬ Bad6AA` gives `¬ Bad6`. -/
theorem hBx_bad6AA :
    ∀ x : VPos, GlueF4.headMalloc x = none → ¬ AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F x →
      ¬ GlueF6Step.Bad6 (Equiv.Corr.lower p) F x :=
  fun _ hm hB => AAStmtProvisional.not_bad6_of_not_bad6AA hB hm

/-- **The `free` arm at the relocation route**: `FreeHeadArm6` at `Rq6AA`, `AdAA R relocK` and
`Bad6AA`, for both `wild` values, from `FreeZeroOk` at the exemption `ArgvAid ∨ R`. -/
theorem freeHeadArm6AA (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p) {wild : Bool}
    {R : N → Prop}
    (hZ : FreeSiteF6.FreeZeroOk p F (fun a => ArgvAid a ∨ R a)
      (AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F)) :
    FreeHeadArm6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA R relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) := by
  haveI := RelF6.adCarry_AA R relocK
  cases wild
  · exact @OtherIntrF6.freeHeadArm6RqAd p ws m F genv o Rq6AA hc hC hp Adm hrun _ _ _ this _
      F6OracleAA.rqStd_rq6AA (hBx_bad6AA p F) hZ
  · exact @OtherIntrWildF6.freeHeadArm6WRqAd p ws m F genv o Rq6AA hc hC hp Adm hrun _ _ _ this _
      F6OracleAA.rqStd_rq6AA (hBx_bad6AA p F) hZ

/-- **The other-intrinsic class at the relocation route, `free` arm discharged**:
`OtherIntrMallocAA.otherIntrStep6AA` with `hFree := freeHeadArm6AA`. -/
theorem otherIntrStep6AA_ofZ (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p)
    (hprov : ProvGe2Defs.ProvGe2 p F) {wild : Bool} {R : N → Prop}
    (hRc : OtherIntrMallocAA.RelocTest p F R)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hZ : FreeSiteF6.FreeZeroOk p F (fun a => ArgvAid a ∨ R a)
      (AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F)) :
    OtherIntrStep6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA R relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) := by
  cases wild
  · exact OtherIntrMallocAA.otherIntrStep6AA p ws m F genv o hc hC hp hrun hprov hRc hMPS
      (freeHeadArm6AA p ws m F genv o hc hC hp hrun hZ)
  · -- `wild := true`: the glue's wrapper `otherIntrStep6W_rq` at the relocation route.
    haveI := RelF6.adCarry_AA R relocK
    exact @OtherIntrWildF6.otherIntrStep6W_rq p ws m F genv o Rq6AA _ _ _ this _ hc hC hp Adm hrun
      hMPS F6OracleAA.rqStd_rq6AA (hBx_bad6AA p F) hZ
      (OtherIntrMallocAA.mallocArm6Bad6AA p ws m F genv o hC hp hprov hRc)

/-! ## `hZ` discharged: `freeZeroOk_AA` -/

/-- **The `free` arm at the relocation route, closed**: `freeHeadArm6AA` with
`hZ := ReadersAALift.freeZeroOk_AA hAS hNR hRL`.
The `ArgvAid` half of the exemption is `hAS`; the `R` half is `NoRelocObs` (`hNR`, the AA
statement's conjunct) through the head-local link `hRL : FreeLinkHead R p F` (`R` ⇒ `RelocAid x`
at the freed operand of a reached `free` of address `0`). -/
theorem freeHeadArm6AA_NR (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p) {wild : Bool}
    {R : N → Prop} (hAS : PtrOpStepF6.ArgvSealedOpd p F) (hNR : F6FullAA.NoRelocObs p)
    (hRL : RelF6.ReadersAALift.FreeLinkHead R p F) :
    FreeHeadArm6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA R relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) :=
  freeHeadArm6AA p ws m F genv o hc hC hp hrun (RelF6.ReadersAALift.freeZeroOk_AA hAS hNR hRL)

/-- **The other-intrinsic class at the relocation route, closed on the `free` side**:
`otherIntrStep6AA_ofZ` with `hZ := freeZeroOk_AA hAS hNR hRL` (head-local `hRL`). What is left is `hRc`
(`RelocTest`), `hprov`, `hMPS` and the run hypothesis. -/
theorem otherIntrStep6AA_NR (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p)
    (hprov : ProvGe2Defs.ProvGe2 p F) {wild : Bool} {R : N → Prop}
    (hRc : OtherIntrMallocAA.RelocTest p F R)
    (hMPS : MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hAS : PtrOpStepF6.ArgvSealedOpd p F) (hNR : F6FullAA.NoRelocObs p)
    (hRL : RelF6.ReadersAALift.FreeLinkHead R p F) :
    OtherIntrStep6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA R relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) :=
  otherIntrStep6AA_ofZ p ws m F genv o hc hC hp hrun hprov hRc hMPS
    (RelF6.ReadersAALift.freeZeroOk_AA hAS hNR hRL)

end

/-! ## Rule 6 -/

/-- **Instance**: at the default exemption, `freeZeroOk_of_sealed` gives `FreeZeroOk` at
`ArgvAid ∨ ∅`. So with no relocated block (`R := fun _ => False`), the AA arm follows from the
default route's `hAS` alone. -/
example (p ws m F genv o) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p) {wild : Bool}
    (hAS : PtrOpStepF6.ArgvSealedOpd p F) :
    FreeHeadArm6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA (fun _ => False) relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) :=
  freeHeadArm6AA p ws m F genv o hc hC hp hrun fun x t y addr aid hx hLC hB hf hl h0 hE =>
    FreeSiteF6.freeZeroOk_of_sealed p F hAS _ x t y addr aid hx hLC hB hf hl h0 (hE.resolve_right id)

/-- **Instance at a non-empty `R`** (`R := (· = 3)`, the relocated allocation of the mutation
below): the closed arm needs no `hZ`. Its `R` half comes from `NoRelocObs` and the head-local link,
asked only at a reached `free` whose operand is `(0, some [3])`. -/
example (p ws m F genv o) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : F6.RunHypF6X Adm p) {wild : Bool}
    (hAS : PtrOpStepF6.ArgvSealedOpd p F) (hNR : F6FullAA.NoRelocObs p)
    (hRL : ∀ x t y addr, F6.Reach6 p F x →
      Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
      GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)) →
      Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [3]))) →
      addr.toInt = 0 → F6FullAA.RelocAid x 3) :
    FreeHeadArm6 p ws m F genv o wild (Rq := Rq6AA) (Ad := AdAA (· = 3) relocK)
      (Bx := AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) :=
  freeHeadArm6AA_NR p ws m F genv o hc hC hp hrun hAS hNR
    fun x t y addr aid hx hLC hh hl hz (h : aid = 3) => by subst h; exact hRL x t y addr hx hLC hh hl hz

/-- **Mutation** (`R` half of `hZ` dropped): a relocated allocation satisfies the `AdAA` address
parts, yet `(0, some [3])` is at LLVM2Lean address `4088`, not `0`. -/
example : (LLVM2Lean.IR.PPtr.val (FreeZeroProvF6Examples.q0 8)).addr?
    (Equiv.Ops.MemF3Examples.mem1 (Equiv.Ops.MemF3Examples.blk .stack)) ≠ some 0 :=
  FreeClassAAExamples.reloc_zero_nonzero.2.2.2

end Equiv.Whole.OtherIntrFreeAA
