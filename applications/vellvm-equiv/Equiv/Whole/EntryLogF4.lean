import Equiv.Whole.EntryConjF4
import Equiv.Ops.MemInvInitF4Log

/-!
# `GlobalsLogInv` and `ConstGlobals` at `@main`'s entry, for one map

The F4 lock's premises include `GlobalsLogInv`, `MemInLogG`, `ConstGlobals` and `BlockSane4`.
`GlobalsLogInv` and `ConstGlobals` mention the map `μ0`, so they must hold at the `μ0` the entry
gives with `MemF3`, `PadG`, `GlobalsInv`, `GlobalsLive4` and the pad equation. The lemmas here are
`MemF3InitF4Live.memF3_init_F4_main0_liveL`/`_argc_liveL` (the maps `GlueF4.entry_main0_F4`/
`entry_main_argc_F4` use, same proofs) with two more conjuncts at that map:

* `ConstGlobals`, as in `EntryConjF4.entry_main0_padL`/`entry_argc_padL` (`constBlocksGlobal_of_init`);
* `GlobalsLogInv`: `GlobalsLog` and `GlobalsAidInj` from `initModule`'s `GlobalsBlk`
  (`MemInvInitF4Log.globalsLog_of_blk`, no `align` annotation: `InitModuleNoOomF4.noAlign_of_inF4`)
  and `GlobalsAligned` from `VPre` (`MemInvInitF4Align.globalsAligned_of_vpre`); for `i32 @main()`
  carried to the varargs map by `GlueF4.globalsLogInv_mono`.
-/

namespace Equiv.Whole.EntryLogF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain Equiv.Ops.MemF3InitF4
open Equiv.Ops.MemF3InitF4Live Equiv.Ops.MemF3InitF4Const
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`i32 @main()`'s entry map with `ConstGlobals` and `GlobalsLogInv`**: `memF3_init_F4_main0_liveL`'s
conclusion, at the same `μ0`, with the two. -/
theorem memF3_init_F4_main0_log4 {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemF3 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLiveE μ0 m s0.2.2 sL ∧
      μ0.pad = padF4 m ∧ GlueF4.GlobalsLogInv μ0 q s0.2.2 sL.mem ∧
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, hB, hP⟩ :=
    memInv_init_F4_main0_pad hM hba hV hlow o sL hrun
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := initModule_run_inv (heval_of hM) hrun
  have hL := globalsLive_of_blk hM h8 hB (globalsMeta_init hG hF hI) hP hnp
  have hK := constBlocksGlobal_of_init hM h1.rel.inj hB (const_init hG hF hI)
  have hLog : GlueF4.GlobalsLogInv μ q s0.2.2 sL.mem :=
    ⟨globalsLog_of_blk hM hna hnt hB, globalsAligned_of_vpre hM hba hV, globalsAidInj_of_blk hB⟩
  obtain ⟨μ', hle, hι, i1, i2, i3, i4⟩ := main_varargs_F3 h1 h2 h4 h5 dt n align hv hr1 v hr2
  have hP' : PadG μ' sL.mem := by
    intro b o' hp; rw [hle.pad] at hp; exact h7 b o' hp
  exact ⟨μ', ⟨i1, i2, NoCopy.push h3, i3, i4, (NoStack.push h6).nofrag, PadG.push h7 hle⟩,
    initModule_accessFree (heval_of hM) hrun, h6, hP', GlobalsRel.of_ι h8 hι,
    hL.of_ι_pad hι hle.pad, hle.pad.trans hP, GlueF4.globalsLogInv_mono hle hLog,
    EntryConjF4.constGlobals_of_cbgE (hK.of_ι hι)⟩

/-- **`i32 @main(i32, ptr)`'s entry map with `ConstGlobals` and `GlobalsLogInv`**:
`memF3_init_F4_argc_liveL`'s conclusion, at the same `μ0`, with the two. -/
theorem memF3_init_F4_argc_log4 {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemF3 μ0 s0.1 sL.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ NoStack sL.mem ∧ PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧
      GlobalsLiveE μ0 m s0.2.2 sL ∧
      (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) ∧ μ0.pad = padF4 m ∧
      GlueF4.GlobalsLogInv μ0 q s0.2.2 sL.mem ∧ GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem := by
  obtain ⟨μ, h1, h2, h3, hp, h4, h5, h6, h7, h8, hB, hP⟩ :=
    memInv_init_F4_argc_pad hM hba hV hlow f file hfile o pl sL hrun
  have haf := mainSetupL_accessFree (heval_of hM) hrun
  subst hfile
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv (heval_of hM) hrun
  have hOld := fun {b : BlockId} (hb : b < mI.blocks.size) =>
    argv_old (bs2 := encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)) e1 e2 hb
  rw [← e3] at hOld
  have hKm : GlobalsMeta m sL.mem := by
    intro i gl hgl
    obtain ⟨k, hk, hr⟩ := globalsMeta_init hG hF hI i gl hgl
    exact ⟨k, (hOld (lt_of_meta hk)).1.trans hk, hr⟩
  have hc := const_init hG hF hI
  have hconst : ∀ b k, sL.mem.meta? b = some k → k.kind = .const → b ≠ 0 →
      ∃ j gl, b = j + 1 ∧ m.globals.toList[j]? = some gl ∧ gl.isConst = true := by
    intro b k hk hck hb0
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    have hk2 := allocGlobal_rw_const e2 b k hk hck
    rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk2
    exact hc b k (allocGlobal_rw_const e1 b k hk2 hck) hck hb0
  obtain ⟨hstr, hsz1, -, -⟩ := allocGlobal_eq e1
  obtain ⟨hpl, -, -, x, hx⟩ := allocGlobal_eq e2
  have hm : sL.mem.meta? pl.blk = some
      { size := 16, align := 8, addr := BitVec.ofNat 64 x, kind := .global, space := 0,
        region := .all, unnamed := false, label := false, copy := false, startsDead := false,
        live := .alive } := by
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hpl]; simpa using hx
  refine ⟨μ, memF3_of_initF4 h1 h2 h3 h4 h5 h6 h7, hp, haf, h6, h7, h8,
    globalsLive_of_blk hM h8 hB hKm hP hnp, by rw [hm]; rfl, fun k hk => ?_, fun k hk => ?_,
    by rw [hpl], fun o => by rw [hP]; exact padF4_false hnp _ o, hP,
    ⟨globalsLog_of_blk hM hna hnt hB, globalsAligned_of_vpre hM hba hV, globalsAidInj_of_blk hB⟩,
    EntryConjF4.constGlobals_of_cbgE (constBlocksGlobal_of_init hM h1.rel.inj hB hconst)⟩
  · rw [hm] at hk; cases hk; rfl
  · rw [hm] at hk; cases hk; exact ⟨rfl, rfl⟩

end Equiv.Whole.EntryLogF4
