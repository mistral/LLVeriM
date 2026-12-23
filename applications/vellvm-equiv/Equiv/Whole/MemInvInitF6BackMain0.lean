import Equiv.Whole.MemInvInitF6BackCore

/-!
# `memInv_init_F6_main0_back` (proof of `MemInvInitBack6Main0Stmt`)

`MemF6InitF6.memInv_init_F4_main0_back`'s proof: `initModule_run_inv6` (at the final address
table, `hfix` from `initFixes_of_globals`), `vpre_split6`, `entry_a4`, then `post_initG_back6`.
-/

namespace Equiv.Whole.MemInvInitF6Back

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemInvInitF6L Equiv.Whole.EntryF6PtrA
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`i32 @main()`'s entry map with the back map, F6** (`MemInvInitBack6Main0Stmt`). -/
theorem memInv_init_F6_main0_back : MemInvInitBack6Main0Stmt := by
  intro q m hM hgi hGO hba s0 hV hlow o sL hrun
  obtain ⟨ps, mG, mC, hGc, hF, hps, hI⟩ :=
    initModule_run_inv6 (initFixes_of_globals hM.globals) hrun
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpre_split6 hM hgi hba hV
  obtain ⟨μ0, h0, hun0, hpad0, hv01, hv02, g0, hg0⟩ := entry_a4 (padF4 m)
  obtain ⟨μ, h1, h2, h3, h4, h6, h7, h9, hvo, -, hB, hP, hback⟩ :=
    post_initG_back6 hM hGO h0 hun0 hpad0 hg0 hS.toVSplitG6 hlow hps hGc hF hI
  refine ⟨μ, h1, h2, h3, h6, h4, h7, fun i g hg => ?_, hB, hP, hback, fun aid ha => ?_⟩
  · obtain ⟨pv, pl, hp, hpl, hr⟩ := h9 i g hg
    exact ⟨pv, pl, hp, by rw [← Array.getElem?_toList, hps]; exact hpl, hr⟩
  · rcases ha with rfl | rfl
    · exact hvo _ hv01
    · exact hvo _ hv02

end Equiv.Whole.MemInvInitF6Back
