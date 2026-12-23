import Equiv.Whole.GlueF6General
import Equiv.Ops.MemInvInitF6L

/-! # The narrowed entry statements, proved

Proofs of `GlueF6General.NoStack6Main0Stmt` and `GlueF6General.Argc6BlocksStmt` at every `InF6`
program, pointer-initialised globals included, from the LLVM2Lean half of the F6 entry
(`MemInvInitF6L`):
* `noStack6Main0`: `initModule_run_inv6` inverts the run into the global, function and
  initialiser chains, and `side_L6` gives `NoStack` of the final memory. `hfix` comes from
  `initFixes_of_globals` at `CorrWith.globals`;
* `argc6Blocks`: `mainSetupL_run_inv6` adds `argv`'s two `allocGlobal`s and writes after the
  initialiser chain. `argv`'s block is the second `allocGlobal`'s fresh block (`allocGlobal_eq`):
  a live, visible, writable global with an untagged pointer. `NoStack` follows from `side_L6`
  through the two `allocGlobal`s and the writes (`NoStack.allocGlobal`/`writeBytes`).
  This is `MemF3InitF4Const.memF3_init_F4_argc_const`'s argv part without `heval`.

`Entry6GluePartsN.of_rest` assembles `Entry6GluePartsN` from the five other entry statements.

Rule 6: no definition; the instance is `MemInvInitF6LExamples.initModule_inv6_PB_o0` (a run of the
pointer-global probe `mB`, whose `hfix` is `initFixes_of_globals`). -/

namespace Equiv.Whole.GlueF6GeneralParts

set_option autoImplicit false

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Corr (CorrP lower)
open Equiv.Fragment (InF6)
open Equiv.Ops.MemInvInitMain (NoStack)
open Equiv.Whole.GlueF6General (NoStack6Main0Stmt Argc6BlocksStmt Entry6GluePartsN)

/-- `hfix` of `MemInvInitF6L` for a module related to a Vellvm one (`CorrP`). -/
theorem hfix_of_corrP {p : Equiv.Fragment.Prog} {m : Module} (hc : CorrP p m) :
    ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)) := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  exact Equiv.Ops.MemInvInitF6L.initFixes_of_globals hw.globals

/-- **`NoStack6Main0Stmt`**: `initModule`'s memory has no stack block. -/
theorem noStack6Main0 : NoStack6Main0Stmt := by
  intro p m _ hc o s1 hrun
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ :=
    Equiv.Ops.MemInvInitF6L.initModule_run_inv6 (hfix_of_corrP hc) hrun
  exact (Equiv.Ops.MemInvInitF6L.side_L6 hG hF hI).2

/-- **`Argc6BlocksStmt`**: after `mainSetupL`, `argv`'s block is a live, visible global block, its
pointer is untagged, and the memory has no stack block. -/
theorem argc6Blocks : Argc6BlocksStmt := by
  intro p m _ hc f o pl s1 hrun
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    Equiv.Ops.MemInvInitF6L.mainSetupL_run_inv6 (hfix_of_corrP hc) hrun
  have hNS : NoStack s1.mem := by
    rw [e3]
    exact (((Equiv.Ops.MemInvInitF6L.side_L6 hG hF hI).2.allocGlobal e1).writeBytes _ _ _
      |>.allocGlobal e2).writeBytes _ _ _
  obtain ⟨hpl, -, -, x, hx⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e2
  have hm : s1.mem.meta? pl.blk = some
      { size := 16, align := 8, addr := BitVec.ofNat 64 x, kind := .global, space := 0,
        region := .all, unnamed := false, label := false, copy := false, startsDead := false,
        live := .alive } := by
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hpl]; simpa using hx
  refine ⟨by rw [hm]; rfl, fun k hk => ?_, fun k hk => ?_, by rw [hpl], hNS⟩
  · rw [hm] at hk; cases hk; rfl
  · rw [hm] at hk; cases hk; exact ⟨rfl, rfl⟩

/-- `Entry6GluePartsN` from the five entry statements placed elsewhere (VEntry6, LRet6, LQuiet6,
AllSane6, MemInLogG6); the two narrowed ones are proved here. -/
theorem Entry6GluePartsN.of_rest (hV : Equiv.Whole.EntryF6Ptr.VEntry6Stmt)
    (hR : Equiv.Whole.EntryF6Ptr.LRet6Stmt) (hQ : Equiv.Whole.EntryF6Ptr.LQuiet6Stmt)
    (hA : Equiv.Whole.EntryF6Ptr.AllSane6Stmt) (hL : Equiv.Whole.EntryF6Ptr.MemInLogG6Stmt) :
    Entry6GluePartsN :=
  ⟨hV, hR, hQ, noStack6Main0, argc6Blocks, hA, hL⟩

end Equiv.Whole.GlueF6GeneralParts
