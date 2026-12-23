import Equiv.Ops.MemInvInitF4Low
import Equiv.Ops.MemInvInitF4Examples

/-!
# `globalsSmall` on a program (rule-6 instances of `MemInvInitF4Low`)

1. **Instance.** On `entry_f4.ll` (`qP`/`mP` of `MemInvInitF4Examples`): `globalsSmall qP = true`
   by kernel evaluation (`globalsSmall_P`; `lowBound qP = 21 + 16·2 + (4 + 4) = 61`,
   `lowBound_P`). `globalsLow_of_small` then gives `GlobalsLow` for **every** `VPre qP` state
   (`globalsLow_P'`), without the concrete address computation of `globalsLow_P`.
   `memInv_init_F4_P'` is `memInv_init_F4_main0'` on the program; `memInv_init_F4_P_o0'` gives its
   conclusion on an actual run (zero oracle, `initModule_P_o0`).
2. **Mutation.** `qBig` (one global `[2^62 x i8]`, store size `2^62`) has
   `globalsSmall qBig = false` (`globalsSmall_big`): the decider rejects the module for which
   `GlobalsLow` fails at every address `a ≥ 0` (`not_globalsLow_big`). So the premise
   `globalsSmall q = true` is not vacuous, and it rejects exactly the kind of module that breaks
   the conclusion.

`#print axioms memInv_init_F4_P_o0'`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Ops.MemInvInitF4LowExamples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples Equiv.Ops.MemInvInitF4Examples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- The bound on `entry_f4.ll`: 21, two pointer slots (`putchar`, `main`; the intrinsic is
skipped), and `@g` (`i32`: alignment 4, size 4). -/
theorem lowBound_P : lowBound qP = 61 := by
  unfold qP; rw [conv_P]; decide +kernel

theorem globalsSmall_P : globalsSmall qP = true := by
  unfold globalsSmall; rw [lowBound_P]; decide

/-- **Instance**: every `VPre qP` state satisfies `GlobalsLow`, from the decider. -/
theorem globalsLow_P' (s0 : FusedS) (hV : VPre qP s0) : GlobalsLow qP s0.2.2 :=
  globalsLow_of_small modF4_P hba_P hV globalsSmall_P

/-- `memInv_init_F4_main0'` on `entry_f4.ll`. -/
theorem memInv_init_F4_P' : ∃ s0, VPre qP s0 ∧ ∀ (o : Orc) (sL : St),
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o St.init = .ret [] (.ok (), sL) →
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qP s0.2.2 sL := by
  obtain ⟨s0, hV, -⟩ := vpre_P
  exact ⟨s0, hV, fun o sL hrun => memInv_init_F4_main0' modF4_P hba_P hV globalsSmall_P o sL hrun⟩

/-- The conclusion on an actual run (zero oracle). -/
theorem memInv_init_F4_P_o0' : ∃ s0 sL μ0, VPre qP s0 ∧
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o0 St.init = .ret [] (.ok (), sL) ∧
    MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qP s0.2.2 sL := by
  obtain ⟨s0, hV, H⟩ := memInv_init_F4_P'
  obtain ⟨sL, hrun⟩ := initModule_P_o0
  obtain ⟨μ0, h⟩ := H o0 sL hrun
  exact ⟨s0, sL, μ0, hV, hrun, h⟩

/-- **Mutation**: the decider rejects `qBig`, whose global breaks `GlobalsLow` at every address
`a ≥ 0` (`not_globalsLow_big`). -/
theorem globalsSmall_big : globalsSmall qBig = false := by
  have h : 2 ^ 62 ≤ lowBound qBig := by
    have e : qBig.m_globals = [gBig] := rfl
    have hc : gcost gBig = _ + MainEntryF4.SS gBig.g_typ := rfl
    unfold lowBound; rw [e]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hc, SS_big]; omega
  unfold globalsSmall; simp only [decide_eq_false_iff_not]; omega

end Equiv.Ops.MemInvInitF4LowExamples
