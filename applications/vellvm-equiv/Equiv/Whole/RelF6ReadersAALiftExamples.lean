import Equiv.Whole.RelF6ReadersAALift
import Equiv.Whole.F6FullAAExamples

/-!
# rule 6 for the head-local links

- `freeLinkHead_ret1`, `loadLinkHead_ret1` (instances at the non-empty `R := fun _ => True`): on
  `ret1.ll` every reached position has empty code (`GlueF6FullRet1.reach_r1_tpl`), so no `free` or
  `load` head is reached and both head-local links hold **vacuously**. These instances only check
  that the producers compose at a non-empty `R`. They are not evidence that the link holds at a real
  head. `freeZeroOk_AA_ret1` and
  `loadFragHead_AA_ret1` then run the producers at that `R`, with `NoRelocObs` from
  `F6FullAAExamples.noRelocObs_ret1`.
- `not_pointwise_ret1` (mutation): the pointwise link that `freeZeroOk_AA` took before
  (`∀ x, Reach6 p F x → ∀ aid, R aid → RelocAid x aid`) fails on the same program at the same `R`,
  at `@main`'s entry, whose log is empty (`F6Mutations.reach6_main0_entry`).
  `OtherIntrFreeAAExamples` has the same mutation on `heap_gap.ll`.

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.RelF6.ReadersAALiftExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
open Equiv.Whole.RelF6.ReadersAALift
open Equiv.Ops.MemInvInitMainExamples (ret1Df ret1_defs)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- Every reached position of `ret1.ll` has empty code. -/
theorem code_ret1 (F : FTab) (x : VPos) (hR : Reach6 Equiv.Whole.ExamplesRunF1.ret1P F x) :
    x.top.code = [] := by
  obtain ⟨-, -, b, hb, k, -, hcode, -⟩ := GlueF6FullRet1.reach_r1_tpl F x hR
  have hb : b ∈ [GlueF6FullRet1.r1B0] := hb
  rw [List.mem_singleton] at hb; subst hb
  rw [hcode, GlueF6FullRet1.r1_facts.2.1]; exact List.drop_nil

/-- **Instance**: `FreeLinkHead` at `R := fun _ => True` on `ret1.ll`, vacuously (no `free` head is reached). -/
theorem freeLinkHead_ret1 (F : FTab) :
    FreeLinkHead (fun _ => True) Equiv.Whole.ExamplesRunF1.ret1P F := by
  intro x t y addr aid hR _ hh
  simp [GlueF4.headFree, code_ret1 F x hR] at hh

/-- **Instance**: `LoadLinkHead` at `R := fun _ => True` on `ret1.ll`, vacuously (no `load` head is reached). -/
theorem loadLinkHead_ret1 (F : FTab) :
    LoadLinkHead (fun _ => True) Equiv.Whole.ExamplesRunF1.ret1P F := by
  intro x id t du e anns md cc addr aid hR _ hc
  rw [code_ret1 F x hR] at hc; cases hc

/-- `ArgvSealedOpd` on `ret1.ll` (no instruction is reached). -/
theorem argvSealedOpd_ret1 (F : FTab) :
    Equiv.Whole.PtrOpStepF6.ArgvSealedOpd Equiv.Whole.ExamplesRunF1.ret1P F := by
  intro x i c op v hR hc
  rw [code_ret1 F x hR] at hc; cases hc

/-- `ArgvSealedMem` on `ret1.ll` (no instruction is reached). -/
theorem argvSealedMem_ret1 (F : FTab) :
    Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem Equiv.Whole.ExamplesRunF1.ret1P F := by
  intro x i c op v hR hc
  rw [code_ret1 F x hR] at hc; cases hc

/-- **Instance** of `freeZeroOk_AA` at the non-empty `R := fun _ => True`. -/
theorem freeZeroOk_AA_ret1 (F : FTab) (Bx : VPos → Prop) :
    Equiv.Whole.FreeSiteF6.FreeZeroOk Equiv.Whole.ExamplesRunF1.ret1P F
      (fun a => RelF6.ArgvAid a ∨ True) Bx :=
  freeZeroOk_AA (argvSealedOpd_ret1 F) F6FullAAExamples.noRelocObs_ret1 (freeLinkHead_ret1 F)

/-- **Instance** of `loadFragHead_AA` at the non-empty `R := fun _ => True`. -/
theorem loadFragHead_AA_ret1 (F : FTab) :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead (fun a => RelF6.ArgvAid a ∨ True)
      Equiv.Whole.ExamplesRunF1.ret1P F :=
  loadFragHead_AA (argvSealedMem_ret1 F) F6FullAAExamples.noRelocObs_ret1 (loadLinkHead_ret1 F)

set_option maxRecDepth 100000 in
/-- **Mutation**: the pointwise link fails on `ret1.ll` at `R := fun _ => True`, at `@main`'s
entry, whose log is empty. -/
theorem not_pointwise_ret1 : ∃ F, ¬ ∀ x, Reach6 Equiv.Whole.ExamplesRunF1.ret1P F x →
    ∀ aid, (fun _ => True) aid → Equiv.Whole.F6FullAA.RelocAid x aid := by
  have hba : mcfg_block_addresses (lower Equiv.Whole.ExamplesRunF1.ret1P) = [] := by
    rw [ExamplesRunF1.lower_ret1]; decide +kernel
  have hglob : (lower Equiv.Whole.ExamplesRunF1.ret1P).m_globals = [] := by
    rw [ExamplesRunF1.lower_ret1]; decide +kernel
  have hdefs : (lower Equiv.Whole.ExamplesRunF1.ret1P).m_definitions = [ret1Df] := by
    rw [ExamplesRunF1.lower_ret1, ret1_defs]
  obtain ⟨F, x, hR, -, -, hlog, -⟩ := F6Mutations.reach6_main0_entry Equiv.Whole.ExamplesRunF1.ret1P
    Equiv.Whole.ExamplesRunF1.ret1M ret1Df GlueF6FullRet1.r1B0 GlueF6FullRet1.modF4_r1 hba
    (by rw [ExamplesRunF1.lower_ret1]; decide +kernel) (by rw [hglob]; decide) (by rw [hglob]; decide)
    (by rw [hdefs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold ret1Df ExamplesRunF1.ret1V; rfl)
    (by unfold ret1Df ExamplesRunF1.ret1V; rfl) GlueF6FullRet1.r1_facts.1
  refine ⟨F, fun h => ?_⟩
  obtain ⟨le, hl, -⟩ := h x hR 0 trivial
  rw [hlog] at hl; cases hl

end Equiv.Whole.RelF6.ReadersAALiftExamples
