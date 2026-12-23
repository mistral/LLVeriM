import Equiv.Whole.MemF6InitF6Ext6
import Equiv.Whole.InitPorts6
import Equiv.Whole.MemF6InitHelpers6
import Equiv.Whole.EntryF6PtrInit
import Equiv.Whole.MemF6InitF6Ext6ArgcPl

/-!
# (A) at `i32 @main(i32, ptr)`, and (C)'s final forms

The argc half of (A):

* `memF6_init_argc_ext6 : Ext6Argc p m`, with `MemF6InitF6Ext6.memF6_init_main0_ext6`'s premises
  (`hBa` for `hB0`; `NoInitPad`, `GlobalsNoTail` and `accessFree` are discharged inside). Its
  proof is `MemF6InitF6.memF6_init_argc_ext`'s with the replacements listed in `MemF6InitF6Ext6`'s
  module docstring, and the `IChain6` consumer ports of `InitPorts6`.

(C)'s final forms: `MemPtrsEntry6Init.memF6InitMain0_of_ext6`
/ `memF6InitArgc_of_ext6` composed with (A) and `EntryF6PtrInit.globInitPtr6_of_F6`:

* `memF6InitMain0_of_F6' : MemF6InitMain0 p m`;
* `memF6InitArgc_of_F6' : MemF6InitArgc p m`.

Their premises are (A)'s named premises only (no `NoPtrGlob6`, no `ModF4`, no `GlobInitPtr6`).
-/

namespace Equiv.Whole.MemF6InitF6Ext6Argc

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr
open Equiv.Bridge Equiv.Ops
open Equiv.Whole.RelF6 Equiv.Whole.PtrBytesInitF6
open Equiv.Whole.MemF6InitF6Ptr (NullBytesFrag)
open Equiv.Whole.MemPtrsEntry6Init (Ext6Main0 Ext6Argc)
open Equiv.Whole.MemF6InitF6Ext6 (NullEntry6Main0 NullEntry6Argc)
open Equiv.Whole.F6 (Entry6)
open Equiv.Whole.GlueF6 (StartsInit6)
open Equiv.Fragment (InF6)
open Equiv.Corr (CorrP lower)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain Equiv.Ops.MemF3InitF4
open Equiv.Ops.MemF3InitF4Live Equiv.Ops.MemF3InitF4Const
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## (A) at `i32 @main(i32, ptr)` -/

/-- **(A) at `i32 @main(i32, ptr)`, with the back map**: `Ext6Argc`'s conclusion for every `InF6`
program with `CorrP` (premises as `MemF6InitF6Ext6.memF6_init_main0_ext6`'s, with `hBa` for `hB0`),
and the entry map's back map: a mapped id is a global's (block `j + 1`, not `argv`) or `argv`'s, at
one of the last two blocks. `MemF6InitAA` reads the back map for the AA placement regions
(`RegionsR`); `Ext6Argc` keeps only its `unnamedAt`-gated form. -/
theorem memF6_init_argc_ext6_back (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m)
    (hBa : MemInvInitF6Back.MemInvInitBack6ArgcStmt) (hnull : NullEntry6Argc p m) :
    ∀ e, Entry6 p e → ¬ Equiv.Whole.F6.BadPlaceInit (lower p) e.2.2.2.1 → ∀ o : Orc,
    StartsInit6 m e.2.2.2.1 o →
    ∀ (f : FnId) (pl : Ptr) (sL : St), Equiv.Whole.mainIdx m = some f →
    ∀ fn : Func, m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) →
    Equiv.Whole.MemF6InitF6.ArgvBlocksHigh sL.mem →
    ∃ μ0, (Equiv.Whole.RelF6.MemF6 μ0 e.2.2.2.1.1 sL.mem ∧
      Equiv.Bridge.PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ Equiv.Ops.MemInvInitMain.NoStack sL.mem ∧
      Equiv.Whole.GlueF3.PadG μ0 sL.mem ∧
      Equiv.Ops.MemInvInitF4.GlobalsRel μ0 (lower p) e.2.2.2.1.2.2 sL ∧
      GlobalsLiveE μ0 m e.2.2.2.1.2.2 sL ∧
      (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) ∧ μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
      Equiv.Whole.GlueF4.GlobalsLogInv μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
      Equiv.Whole.GlueF4.ConstGlobals μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
      (∃ b r k, μ0.ι.blockOf (N.ofNat 2) = some (b, r) ∧ sL.mem.meta? b = some k ∧
        (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false ∧
        ∀ o, μ0.pad b o = false) ∧
      μ0.ι.Injective ∧ Equiv.Ops.MemInvInitF4.GlobalsBlk μ0 (lower p) m e.2.2.2.1.2.2 sL.mem ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) → sL.mem.unnamedAt b = true →
        ∃ j, j < (lower p).m_globals.length ∧ b = j + 1)) ∧
    (∀ aid b base, μ0.ι.blockOf aid = some (b, base) →
      (∃ j, j < (lower p).m_globals.length ∧ b = j + 1 ∧ ¬ ArgvAid aid) ∨
      (ArgvAid aid ∧ sL.mem.blocks.size ≤ b + 2)) := by
  have hnp := EntryF6NoPad.noInitPad_of_F6 hp hc
  have hnt := EntryF6NoPad.globalsNoTail_of_F6' hp
  intro e he hbad o hstart f pl sL hmi fn hf hty hrun hAH
  have he' := he
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, -, -, hGP, -, hP4⟩ := he
  obtain ⟨hV, -, -, rfl⟩ := hP4
  have hM6 := EntryF6Ptr.modF6_of_F6 EntryF6PtrLow.globalOkD6 hp hc
  have hgi := EntryF6PtrInit.globInitPtr6_of_F6 hp hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  have hR := MemPtrsEntry6Init.hR_of_corr hc.1
  have hfix := MemInvInitF6L.initFixes_of_globals hR
  have hpos := Equiv.Corr.FactsF6.globals_storeSize_pos_F6 p hp
  have hGO : Equiv.Corr.GlobOnly m ((lower p).m_globals.map (·.g_ident)) := by
    obtain ⟨⟨ws, hw⟩, -⟩ := hc
    exact MemInvInitF6Back.globOnly_of_corrWith hw
  obtain ⟨μ, h1, h2, h3, hpr, h5, h6, h7, h8, hB, hP, hback, hszA, b2, r2, k2, hb2, hk2, hg2⟩ :=
    hBa hM6 hgi hGO hba hV (EntryF6PtrLow.globalsLow6At hp hgi s0 hV) f o pl sL hrun
  have haf := EntryF6LSet.mainSetupL_accessFree6 hp hc hrun
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    MemInvInitF6L.mainSetupL_run_inv6 hfix hrun
  have hOld := fun {b : BlockId} (hb : b < mI.blocks.size) =>
    argv_old (bs2 := encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)) e1 e2 hb
  rw [← e3] at hOld
  have hKm : GlobalsMeta m sL.mem := by
    intro i gl hgl
    obtain ⟨k, hk, hr⟩ := InitPorts6.globalsMeta_init6 hG hF hI i gl hgl
    exact ⟨k, (hOld (lt_of_meta hk)).1.trans hk, hr⟩
  have hc6 := InitPorts6.const_init6 hG hF hI
  have hconst : ∀ b k, sL.mem.meta? b = some k → k.kind = .const → b ≠ 0 →
      ∃ j gl, b = j + 1 ∧ m.globals.toList[j]? = some gl ∧ gl.isConst = true := by
    intro b k hk hck hb0
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    have hk2 := allocGlobal_rw_const e2 b k hk hck
    rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk2
    exact hc6 b k (allocGlobal_rw_const e1 b k hk2 hck) hck hb0
  obtain ⟨hmS, hmK, hmL, hpl⟩ := MemF6InitF6Ext6ArgcPl.argvPl_meta6 hfix hrun
  -- addresses and liveness
  obtain ⟨s1, hi1, ha1⟩ := MemF6InitF6.mainSetupL_split hrun
  have hmeta : ∀ b, b < s1.mem.blocks.size → sL.mem.meta? b = s1.mem.meta? b := by
    letI : Who := Who.main
    have := (argvSetupL_inv s1.mem s1.addrs).run (o := o) (s := s1) ⟨rfl, rfl⟩
    rw [ha1] at this
    obtain ⟨-, pl', c', c2', str', m1', mB', -, e1', e2', e3'⟩ := this
    intro b hb
    rw [e3']
    exact (argv_old e1' e2' hb).1
  have hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      (∃ j, ∃ hj : j < (lower p).m_globals.length, b = j + 1 ∧
        Maps.lookup (lower p).m_globals[j].g_ident s0.2.2 = some (vptr (base, some [aid]))) ∨
      (RelF6.ArgvAid aid ∧ ∃ k, sL.mem.meta? b = some k ∧ k.live = .alive) := by
    intro aid b base hb
    rcases hback _ _ _ hb with ⟨j, hj, rfl, -⟩ | hA
    · obtain ⟨aid', base', k, gl, e, hb', -⟩ := hB j _ (List.getElem?_eq_getElem hj)
      obtain rfl := h1.rel.inj.2 aid aid' _ _ _ hb hb'
      rw [hb] at hb'; cases hb'
      exact Or.inl ⟨j, hj, rfl, e⟩
    · exact Or.inr ⟨hA.1, hA.2.2.imp fun _ h => ⟨h.1, h.2.1⟩⟩
  have hsz : ∀ aid e, μ.ι.blockOf aid = some e → 0 < μ.size aid := by
    intro aid e he
    obtain ⟨b, base⟩ := e
    rcases hback _ _ _ he with ⟨j, hj, rfl, -⟩ | ⟨hA, -⟩
    · obtain ⟨aid', base', k, gl, -, hb', hs, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
      obtain rfl := h1.rel.inj.2 aid aid' _ _ _ he hb'
      rw [hs]; exact hpos _ (List.getElem_mem hj)
    · exact hszA aid hA
  obtain ⟨hA, hLA⟩ := InitPorts6.addrLive_entry_argv6 hR hbad hGP hstart hi1 hmeta h1.rel hmap hsz
  -- the frames
  obtain ⟨sD, sA, ysD, ysG, ws, hS, -⟩ := MemF6InitF6Ptr.hini6 hp hgi hV
  have hvc : VFrameCover s0.1 := by
    open MemF6InitF6Cover in
    exact (AllListed.stores hS.stores (AllListed.vallocs hS.allocsG
      (AllListed.vallocs hS.allocsD allListed_a4))).vFrameCover
  -- the glue invariant, no heap block, no stack block
  have hnf : ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → sL.mem.meta? b = some k →
      k.kind ≠ .func := by
    intro aid b base k hb hk
    rcases hback _ _ _ hb with ⟨j, hj, rfl, -⟩ | ⟨-, -, k', hk', -, hkg⟩
    · obtain ⟨-, -, -, gl, -, -, -, hgl, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
      obtain ⟨k', hk', hkk, -⟩ := hKm j gl hgl
      rw [hk'] at hk; cases hk
      rcases hkk with h | h <;> rw [h] <;> decide
    · rw [hk'] at hk; cases hk
      rw [hkg.1]; decide
  have hgl : GlueF6NullBlk.GlueInvF6 μ sL.mem :=
    InitPorts6.glueInvF6_mainSetupL6 hfix hrun fun aid b base hb => by
      rcases hback _ _ _ hb with ⟨j, hj, rfl, -⟩ | ⟨-, -, k, hk, -, -⟩
      · obtain ⟨-, -, -, gl, -, -, -, hgl, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
        obtain ⟨k, hk, -⟩ := hKm j gl hgl
        exact ⟨k, hk, hnf _ _ _ k (by assumption) hk⟩
      · exact ⟨k, hk, hnf _ _ _ k hb hk⟩
  -- the lock: `PtrBytesOk` / `PtrBytesFrag` from `ptrBytesP_F6` and the `null` bytes' premise
  have hPB := MemF6InitF6Ptr.ptrBytesP_F6 hp hgi hV
  have hk : LockF6 μ s0.1 sL.mem :=
    ⟨MemF6InitF6Ptr.ptrBytesOk_of_PN μ hPB, FragsIn.of_wf h1.wf,
      MemF6InitF6Ptr.ptrBytesFrag_of_PN h1.rel hPB hnf
        (hnull _ he' o hstart f pl sL hrun μ h1 hB fun aid b base hb =>
          (hback _ _ _ hb).imp id fun h => ⟨h.1, h.2.1⟩)⟩
  have h4 : PtrFragCanon μ s0.1 sL.mem := LockF6.canon h1.rel hk
  have hhp : HeapMalloc sL.mem :=
    fun b k fam hk hh => absurd hh (Equiv.Ops.noHeap_mainSetupL_run m hrun b k fam hk)
  have hss : StackSized μ sL.mem := fun _ b _ k _ hk hs => absurd hs (h6 b k hk)
  -- the placement invariant: globals at their store sizes, `argv` high
  have hplc : RelF6.PlaceInv μ sL.mem := by
    refine ⟨MemF6InitF6Ext6.placeSize_of_back6 hR hbad hGP h1.rel.inj.2 hB fun aid b base hb hn => ?_,
      fun aid b base k ha hb hk => ?_⟩
    · rcases hback _ _ _ hb with ⟨j, hj, h, -⟩ | ⟨ha, -⟩
      · exact ⟨j, hj, h⟩
      · exact absurd ha hn
    · rcases hback _ _ _ hb with ⟨-, -, -, hn⟩ | ⟨-, hs, -⟩
      · exact absurd ha hn
      · exact hAH _ k hs hk
  refine ⟨μ, ⟨MemF6.of_memF3 (memF3_of_initF4 h1 h2 h3 h4 h5 h6 h7) hk hA hLA
      (RelF6EntryProof.stackOwned_of_noStack h6) hvc hplc hgl hhp hss, hpr, haf, h6, h7, h8,
    MemF6InitHelpers6.globalsLive_of_blk6 hR h8 hB hKm hP hnp, hmS, hmK, hmL, hpl,
    MemF6InitF6Ext6ArgcPl.argvPl_pad6 hnp hP _, hP,
    ⟨MemF6InitF6Ext6.globalsLog_of_blk6 hp hR (EntryF6.noAlign_of_F6 hp) hnt hB,
      MemF6InitF6Ext6.globalsAligned_of_vpre6 hp hgi hV,
      globalsAidInj_of_blk hB⟩,
    EntryConjF4.constGlobals_of_cbgE
      (MemF6InitHelpers6.constBlocksGlobal_of_init6 hR h1.rel.inj hB hconst),
    ⟨b2, r2, k2, hb2, hk2, hg2.1, hg2.2.1, hg2.2.2, MemF6InitF6Ext6ArgcPl.argvPl_pad6 hnp hP _⟩,
    h1.rel.inj, hB, fun aid b base hb hu => ?_⟩,
    fun aid b base hb => (hback _ _ _ hb).imp id fun h => ⟨h.1, h.2.1⟩⟩
  rcases hback _ _ _ hb with ⟨j, hj, h, -⟩ | ⟨-, -, k, hk, -, -, hun⟩
  · exact ⟨j, hj, h⟩
  · simp [Mem.unnamedAt, hk, hun] at hu

/-- **(A) at `i32 @main(i32, ptr)`**: `Ext6Argc` for every `InF6` program with `CorrP`
(premises as `MemF6InitF6Ext6.memF6_init_main0_ext6`'s, with `hBa` for `hB0`).
`memF6_init_argc_ext6_back` without its back-map conjunct. -/
theorem memF6_init_argc_ext6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m)
    (hBa : MemInvInitF6Back.MemInvInitBack6ArgcStmt) (hnull : NullEntry6Argc p m) :
    Ext6Argc p m := by
  intro e he hbad o hstart f pl sL hmi fn hf hty hrun hAH
  obtain ⟨μ0, h, -⟩ :=
    memF6_init_argc_ext6_back p m hp hc hBa hnull e he hbad o hstart f pl sL hmi fn hf hty hrun hAH
  exact ⟨μ0, h⟩

/-! ## (C)'s final forms -/

/-- **`MemF6InitMain0` without `NoPtrGlob6`**: (C)'s core `memF6InitMain0_of_ext6` at (A)'s
`memF6_init_main0_ext6`, with `GlobInitPtr6` from `globInitPtr6_of_F6`. -/
theorem memF6InitMain0_of_F6' (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m)
    (hB0 : MemInvInitF6Back.MemInvInitBack6Main0Stmt) (hnull : NullEntry6Main0 p m) :
    EntryF6.MemF6InitMain0 p m :=
  MemPtrsEntry6Init.memF6InitMain0_of_ext6 p m hp hc (EntryF6PtrInit.globInitPtr6_of_F6 hp hc)
    (MemF6InitF6Ext6.memF6_init_main0_ext6 p m hp hc hB0 hnull)

/-- **`MemF6InitArgc` without `NoPtrGlob6`**: (C)'s core `memF6InitArgc_of_ext6` at
`memF6_init_argc_ext6`, with `GlobInitPtr6` from `globInitPtr6_of_F6`. -/
theorem memF6InitArgc_of_F6' (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m)
    (hBa : MemInvInitF6Back.MemInvInitBack6ArgcStmt) (hnull : NullEntry6Argc p m) :
    EntryF6.MemF6InitArgc p m :=
  MemPtrsEntry6Init.memF6InitArgc_of_ext6 p m hp hc (EntryF6PtrInit.globInitPtr6_of_F6 hp hc)
    (memF6_init_argc_ext6 p m hp hc hBa hnull)

end Equiv.Whole.MemF6InitF6Ext6Argc
