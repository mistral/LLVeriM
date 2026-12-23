import Equiv.Ops.MemInvInitF4Log
import Equiv.Ops.MemInvInitF4LowExamples

/-!
# The globals' Bad-log entries on a program (rule-6 instances of `MemInvInitF4Log`)

1. **Instance.** On `entry_f4.ll` (`qP`/`mP` of `MemInvInitF4Examples`; one global `@g = global i32 7`
   with no `align`): `hna_P` discharges the no-`align` premise by evaluation, and
   `memInv_init_F4_log_P` is `memInv_init_F4_main0_log` on the program, for every run of
   `initModule mP`. `memInv_init_F4_log_P_o0` gives the conclusion, `GlobalsLog` included, on an
   actual run (zero oracle, `initModule_P_o0`), with `GlobalsAidInj`.
2. **Mutation.** The premise `hna` is needed for the alignment half: a global of type `i32` (ABI
   alignment 4, Vellvm's `declAlign` 4) with `align 6`, kept by `GlobalRel` (an initialiser, not
   `odr`, not in a section), gets a block aligned to `max 6 4 = 6`, and `4 ∤ 6` (`blockAlign_align6`).
   LLVM's parser rejects `align 6`, but `ModF4` does not record that, so the lemma takes `hna`.

`#print axioms memInv_init_F4_log_P_o0`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Ops.MemInvInitF4LogExamples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples Equiv.Ops.MemInvInitF4Examples
open Equiv.Ops.MemInvInitF4LowExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `entry_f4.ll`'s global has no `align` annotation. -/
theorem hna_P : ∀ g ∈ qP.m_globals,
    Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none := by
  rw [qP_globals]; intro g hg
  simp only [List.mem_singleton] at hg; subst hg
  decide +kernel

/-- `entry_f4.ll`'s global (`i32`) has no tail padding on Vellvm's side. -/
theorem hnt_P : GlobalsNoTail qP := by
  rw [GlobalsNoTail, qP_globals]; intro g hg
  simp only [List.mem_singleton] at hg; subst hg
  decide +kernel

/-- `memInv_init_F4_main0_log` on `entry_f4.ll`. -/
theorem memInv_init_F4_log_P : ∃ s0, VPre qP s0 ∧ ∀ (o : Orc) (sL : St),
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o St.init = .ret [] (.ok (), sL) →
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qP s0.2.2 sL ∧ GlobalsLog μ0 qP s0.2.2 sL.mem ∧
      GlobalsAidInj qP s0.2.2 := by
  obtain ⟨s0, hV, -⟩ := vpre_P
  exact ⟨s0, hV, fun o sL hrun =>
    memInv_init_F4_main0_log modF4_P hba_P hV globalsSmall_P hna_P hnt_P o sL hrun⟩

/-- The conclusion on an actual run (zero oracle). -/
theorem memInv_init_F4_log_P_o0 : ∃ s0 sL μ0, VPre qP s0 ∧
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o0 St.init = .ret [] (.ok (), sL) ∧
    GlobalsRel μ0 qP s0.2.2 sL ∧ GlobalsLog μ0 qP s0.2.2 sL.mem ∧ GlobalsAidInj qP s0.2.2 := by
  obtain ⟨s0, hV, H⟩ := memInv_init_F4_log_P
  obtain ⟨sL, hrun⟩ := initModule_P_o0
  obtain ⟨μ0, -, -, -, -, -, -, -, h1, h2, h3⟩ := H o0 sL hrun
  exact ⟨s0, sL, μ0, hV, hrun, h1, h2, h3⟩

/-- An `i32` global initialised to 7 with `align 6`. -/
def gl6 : Global :=
  { name := "g", ty := .int 32, isConst := false, init := some (.int 32 7), align := some 6 }

/-- **Mutation**: `gl6` (an initialiser, not `odr`, not in a section) gets a block alignment that
the ABI alignment 4 does not divide. -/
theorem blockAlign_align6 : gl6.blockAlign = 6 ∧ gl6.ty.abiAlign = 4 ∧ ¬ (4 ∣ gl6.blockAlign) := by
  decide +kernel

end Equiv.Ops.MemInvInitF4LogExamples
