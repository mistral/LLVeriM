import Equiv.Ops.MemF3InitF4Live
import Equiv.Ops.MemF3InitF4Examples

/-!
# Rule-6 instances of `MemF3InitF4Live`

1. **Instance, `i32 @main()`** (`entry_f4.ll`, `qP`/`mP`, one global `@g`):
   `memF3_P_live` applies `memF3_init_F4_main0_live` on the zero-oracle `initModule` run, with
   Vellvm's real `@main` push and varargs `alloca`/store; `hnp` by `decide` (`noInitPad_P`).
2. **Instance, `i32 @main(i32, ptr)`** (`argc_f4.ll`, `qA`/`mA`): `memF3_A_live` applies
   `memF3_init_F4_argc_live` on the zero-oracle `mainSetupL` run, including `argv`'s block facts.
3. **Mutation.** `hnp` is not vacuous: a module whose global is a `{i8, i32}` has padding at byte 1
   within its store size (`not_noInitPad_pad`), so `GlobalPtrE`'s `∀ o, μ.pad b o = false` fails on
   its block under `padF4` (`padF4_pad`).
-/

namespace Equiv.Ops.MemF3InitF4LiveExamples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples Equiv.Ops.MemInvInitF4Examples
open Equiv.Ops.MemInvInitF4Examples2 Equiv.Ops.MemInvInitF4LowExamples Equiv.Ops.MemF3InitF4
open Equiv.Ops.MemF3InitF4Examples Equiv.Ops.MemF3InitF4Live
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem noInitPad_P : NoInitPad mP := by unfold NoInitPad; decide +kernel
theorem noInitPad_A : NoInitPad mA := by unfold NoInitPad; decide +kernel

/-- **Instance (`i32 @main()`)** on `entry_f4.ll`'s zero-oracle run. -/
theorem memF3_P_live : ∃ s0 sL σ2 μ0, VPre qP s0 ∧
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o0 St.init = .ret [] (.ok (), sL) ∧
    MemF3 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qP s0.2.2 sL ∧ GlobalsLiveE μ0 mP s0.2.2 sL := by
  obtain ⟨s0, hV, -⟩ := vpre_P
  obtain ⟨sL, hrun⟩ := initModule_P_o0
  obtain ⟨σ1, va, ha, σ2, hst, -⟩ :=
    Equiv.Sim.VInstr.va_ok (VState.push s0.1) (Z.ofInt 8, some [N.ofNat 1]) _ _ rfl
  obtain ⟨μ0, h⟩ := memF3_init_F4_main0_live modF4_P hba_P hV globalsSmall_P noInitPad_P o0 sL
    hrun Equiv.Sim.VInstr.mainVaT 1 none (by decide +kernel) (runMemE_of_memM_interp ha) _
    (runMemE_of_memM_interp hst)
  exact ⟨s0, sL, σ2, μ0, hV, hrun, h⟩

/-- **Instance (`i32 @main(i32, ptr)`)** on `argc_f4.ll`'s zero-oracle run, with `argv`'s block. -/
theorem memF3_A_live : ∃ s0 pl sL μ0, VPre qA s0 ∧
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    MemF3 μ0 s0.1 sL.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ NoStack sL.mem ∧ PadG μ0 sL.mem ∧ GlobalsRel μ0 qA s0.2.2 sL ∧
      GlobalsLiveE μ0 mA s0.2.2 sL ∧ (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) := by
  obtain ⟨s0, hV, -⟩ := vpre_A
  obtain ⟨pl, sL, hrun⟩ := mainSetup_A_o0
  obtain ⟨μ0, h⟩ :=
    memF3_init_F4_argc_live modF4_A hba_A hV globalsSmall_A noInitPad_A 0 "todo" rfl o0 pl sL hrun
  exact ⟨s0, pl, sL, μ0, hV, hrun, h⟩

/-- A module whose one global is a `{i8, i32}` (padding at bytes 1-3). -/
def gPad : Global := { (mP.globals[0]!) with ty := .struct false [.int 8, .int 32] }
def mPad : Module := { mP with globals := #[gPad] }

/-- **Mutation**: `hnp` fails on a padded global. -/
theorem not_noInitPad_pad : ¬ NoInitPad mPad := by
  intro h
  have := h gPad (by simp [mPad]) 1 (by decide +kernel)
  revert this; decide +kernel

/-- …and `padF4` marks that byte, so no `μ` with `μ.pad = padF4 mPad` satisfies `GlobalPtrE`'s
padding clause on the global's block 1. -/
theorem padF4_pad : padF4 mPad 1 1 = true := by decide +kernel

end Equiv.Ops.MemF3InitF4LiveExamples
