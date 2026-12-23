import Equiv.Whole.MemInvInitF6BackCore
import Equiv.Whole.MemInvInitF6BackPair
import Equiv.Ops.MemInvInitF4

/-!
# `memInv_init_F6_argc_back` (proof of `MemInvInitBack6ArgcStmt`)

`MemF6InitF6.memInv_init_F4_argc_back`'s proof: `mainSetupL_run_inv6` (at the final address
table, `hfix` from `initFixes_of_globals`), `vpre_split6`, `entry_a4`, `post_initG_back6`, then
`argv`'s late pairing without `NoFrag` (`argv_pair_mapped_eq6`).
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

/-- **`i32 @main(i32, ptr)`'s entry map with the back map, F6** (`MemInvInitBack6ArgcStmt`). -/
theorem memInv_init_F6_argc_back : MemInvInitBack6ArgcStmt := by

  intro q m hM hgi hGO hba s0 hV hlow f o pl sL hrun
  obtain ⟨ps, mG, mC, mI, hG, hF, hps, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv6 (initFixes_of_globals hM.globals) hrun
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpre_split6 hM hgi hba hV
  obtain ⟨μs, h0, hun0, hpad0, hv01, hv02, g0, hg0⟩ := entry_a4 (padF4 m)
  obtain ⟨μ, h1, h2, h3, h4, h7, h8, h9, hvo, hst, hB, hP, hback⟩ :=
    post_initG_back6 hM hGO h0 hun0 hpad0 hg0 hS.toVSplitG6 hlow hps hG hF hI
  obtain ⟨μ0, rfl, hkeep, hsize, hpad0', i1, i2, i3, i4, i5, i7, i8⟩ :=
    argv_pair_mapped_eq6 h1 h3 h4 h2 h7 h8 hst (hvo _ hv01) (hvo _ hv02) hS.args e1 e2
  have hOld := fun {b : BlockId} (hb : b < mI.blocks.size) =>
    argv_old (bs2 := encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)) e1 e2 hb
  rw [← e3] at i1 i2 i3 i4 i7 i8 hOld
  refine ⟨_, i1, i2, i3, i5, i7, i4, i8, fun i g hg => ?_, fun i g hg => ?_, hpad0'.trans hP, ?_, ?_,
    ?_⟩
  · obtain ⟨pv, pl', e, hp, hr⟩ := h9 i g hg
    refine ⟨pv, pl', e, by rw [← Array.getElem?_toList, hps]; exact hp, ?_⟩
    cases hr with
    | alloc a aid b base hb => exact .alloc a aid b base (hkeep _ _ hb)
    | nullBlock a => exact .nullBlock a
    | nullBlockWild a => exact .nullBlockWild a
  · obtain ⟨aid, base, k, gl, e, hb, hs, hgl, hk, ha, hks⟩ := hB i g hg
    exact ⟨aid, base, k, gl, e, hkeep _ _ hb, (hsize _ _ hb).trans hs, hgl,
      (hOld (lt_of_meta hk)).1.trans hk, ha, hks⟩
  · intro aid b base hb
    obtain ⟨x1, -, hstr, hm1⟩ := Mem.alloc_eq_ok e1
    obtain ⟨x2, -, harr, hmB⟩ := Mem.alloc_eq_ok e2
    simp only [MemMap.extend] at hb
    by_cases a1 : aid = N.ofNat 1
    · rw [if_pos a1] at hb; cases hb
      refine Or.inr ⟨Or.inl a1, by
        rw [e3, LLVM2Lean.IR.Mem.blocks_writeBytes, hmB, harr]; simp, ?_⟩
      rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hmB, Mem.meta?_push, if_pos (by rw [harr])]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · rw [if_neg a1] at hb
      by_cases a2 : aid = N.ofNat 2
      · rw [if_pos a2] at hb; cases hb
        refine Or.inr ⟨Or.inr a2, by
          rw [e3, LLVM2Lean.IR.Mem.blocks_writeBytes, hmB, LLVM2Lean.IR.Mem.blocks_writeBytes, hm1,
            hstr]; simp, ?_⟩
        have hne : str.blk ≠ (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).blocks.size := by
          rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hm1, hstr]; simp
        rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hmB, Mem.meta?_push, if_neg hne,
          LLVM2Lean.IR.Mem.meta?_writeBytes, hm1, Mem.meta?_push, if_pos (by rw [hstr])]
        exact ⟨_, rfl, rfl, rfl, rfl⟩
      · rw [if_neg a2] at hb
        obtain ⟨j, hj, rfl⟩ := hback _ _ _ hb
        exact Or.inl ⟨j, hj, rfl, by rintro (h | h) <;> contradiction⟩
  · rintro aid (rfl | rfl) <;> simp [MemMap.extend] <;> decide
  · obtain ⟨hstr, hsz1, -, x, hx⟩ := allocGlobal_eq e1
    obtain ⟨-, -, hold2, -⟩ := allocGlobal_eq e2
    have hm : sL.mem.meta? str.blk = some
        { size := "todo".toUTF8.toList.length + 1, align := 8, addr := BitVec.ofNat 64 x,
          kind := (if false then .const else .global), space := 0, region := .all, unnamed := false,
          label := false, copy := false, startsDead := false, live := .alive } := by
      rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes,
        hold2 _ (by rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hsz1, hstr]; simp),
        LLVM2Lean.IR.Mem.meta?_writeBytes, hstr]
      exact hx
    refine ⟨str.blk, Z.ofInt 16, _, ?_, hm, Or.inl rfl, rfl, rfl⟩
    simp only [MemMap.extend]; rw [if_neg (by decide)]; simp

end Equiv.Whole.MemInvInitF6Back
