import Equiv.Ops.MemF3InitF4
import Equiv.Ops.MemInvInitF4LowExamples
import Equiv.Ops.MemInvInitF4Examples2
import Equiv.Sim.VVarargs

/-!
# Rule-6 instances of `MemF3InitF4`

1. **Instance, `i32 @main()`** (`entry_f4.ll`, `qP`/`mP`, one global `@g`):
   `memF3_P_o0` applies `memF3_init_F4_main0_pushed` on the zero-oracle `initModule` run, with
   Vellvm's real `@main` push and varargs `alloca`/store (`VVarargs.va_ok`), and `hs` from the
   decider (`globalsSmall_P`).
2. **Instance, `i32 @main(i32, ptr)`** (`argc_f4.ll`, `qA`/`mA`, one global):
   `memF3_A_o0` applies `memF3_init_F4_argc` on the zero-oracle `mainSetupL` run, `hs` by
   `globalsSmall_A`.
3. **Mutation.** `hs` is not vacuous: `qBig` (one `[2^62 x i8]` global) has
   `globalsSmall qBig = false` (`MemInvInitF4LowExamples.globalsSmall_big`), and `GlobalsLow`, the
   property `hs` stands for, fails there at every address (`not_globalsLow_big`).
-/

namespace Equiv.Ops.MemF3InitF4Examples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples Equiv.Ops.MemInvInitF4Examples
open Equiv.Ops.MemInvInitF4Examples2 Equiv.Ops.MemInvInitF4LowExamples Equiv.Ops.MemF3InitF4
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Instance (`i32 @main()`)** on `entry_f4.ll`'s zero-oracle run, after Vellvm's real push and
varargs `alloca`/store. -/
theorem memF3_P_o0 : ∃ s0 sL σ2 μ0, VPre qP s0 ∧
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o0 St.init = .ret [] (.ok (), sL) ∧
    MemF3 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qP s0.2.2 sL := by
  obtain ⟨s0, hV, -⟩ := vpre_P
  obtain ⟨sL, hrun⟩ := initModule_P_o0
  obtain ⟨σ1, va, ha, σ2, hst, -⟩ :=
    Equiv.Sim.VInstr.va_ok (VState.push s0.1) (Z.ofInt 8, some [N.ofNat 1]) _ _ rfl
  obtain ⟨μ0, h⟩ := memF3_init_F4_main0_pushed modF4_P hba_P hV globalsSmall_P o0 sL hrun
    Equiv.Sim.VInstr.mainVaT 1 none (by decide +kernel) (runMemE_of_memM_interp ha) _
    (runMemE_of_memM_interp hst)
  exact ⟨s0, sL, σ2, μ0, hV, hrun, h⟩

theorem globalsSmall_A : globalsSmall qA = true := by
  unfold globalsSmall lowBound; decide +kernel

/-- **Instance (`i32 @main(i32, ptr)`)** on `argc_f4.ll`'s zero-oracle run. -/
theorem memF3_A_o0 : ∃ s0 pl sL μ0, VPre qA s0 ∧
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    MemF3 μ0 s0.1 sL.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ NoStack sL.mem ∧ PadG μ0 sL.mem ∧ GlobalsRel μ0 qA s0.2.2 sL := by
  obtain ⟨s0, hV, -⟩ := vpre_A
  obtain ⟨pl, sL, hrun⟩ := mainSetup_A_o0
  obtain ⟨μ0, h⟩ := memF3_init_F4_argc modF4_A hba_A hV globalsSmall_A 0 "todo" rfl o0 pl sL hrun
  exact ⟨s0, pl, sL, μ0, hV, hrun, h⟩

/-- **Mutation**: `hs` rejects `qBig`, whose global breaks `GlobalsLow` at every address. -/
theorem hs_big : globalsSmall qBig = false := globalsSmall_big

end Equiv.Ops.MemF3InitF4Examples
