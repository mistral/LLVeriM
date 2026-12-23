import Equiv.Whole.MemPtrsEntry6Init
import Equiv.Whole.MemInvInitF6Back
import Equiv.Whole.MemF6InitF6Ptr
import Equiv.Whole.EntryF6PtrA
import Equiv.Whole.InitPorts6
import Equiv.Whole.EntryF6LSet
import Equiv.Whole.MemF6InitHelpers6
import Equiv.Whole.EntryF6NoPad
import Equiv.Whole.ArgvSealedF6Entry6
import Equiv.Whole.EntryF6PtrInit

/-!
# The entry map without `ModF4`

`MemPtrsEntry6Init.memF6InitMain0_of_ext6` / `memF6InitArgc_of_ext6` take the named
premises `Ext6Main0 p m` / `Ext6Argc p m`: `MemF6InitF6.memF6_init_main0_ext` /
`memF6_init_argc_ext`'s conclusions at an `Entry6` witness. Those two lemmas need `ModF4`, which a
pointer-typed global (`@p = global ptr @g`, `@q = global ptr null`) breaks. This file proves the first
for every `InF6` program with `CorrP` (`memF6_init_main0_ext6 : Ext6Main0 p m`); the second,
`memF6_init_argc_ext6` is in `MemF6InitF6Ext6Argc`, which
reuses this file's helpers.

The proof is `memF6_init_main0_ext` with these replacements:

* the map `μ0` and the back map: `MemInvInitF6Back`'s statements (`hB0`/`hBa`, at `ModF6` and
  `GlobInitPtr6`, discharged by `EntryF6Ptr.modF6_of_F6` and `EntryF6PtrInit.globInitPtr6_of_F6`).
  They have no `PtrFragCanon` conjunct; it is rebuilt from the lock (`PtrFragCanon.of_ptrBytes`);
* the lock: `PtrBytesOk` from `MemF6InitF6Ptr.ptrBytesP_F6` (`PtrOkN`: a global's pointer or
  `null`), and `PtrBytesFrag` from `ptrBytesFrag_of_PN` with the `null` bytes' premise
  `NullEntry6Main0` / `NullEntry6Argc` (`NullBytesFrag` at the entry);
* the LLVM2Lean run: `MemInvInitF6L.initModule_run_inv6` / `mainSetupL_run_inv6` (`IChain6`, under
  `hfix := initFixes_of_globals`), in place of `heval`;
* `accessFree`: `EntryF6LSet.initModule_accessFree6`;
* the address, liveness, glue and block facts of `initModule`'s run: `InitPorts6`'s ports over
  `IChain6`;
* `GlobalsAligned`: `EntryF6PtrA.build_env_split6` in place of `build_env_split`;
* the `ModF4`-only helpers: `globalsLive_of_blk` / `constBlocksGlobal_of_init` by
  `MemF6InitHelpers6`'s `*6` ports, and `globalsLog_of_blk`, `globalsAligned_of_vpre`,
  `allocSize_eq_SS`, `placeSize_of_back` by their `*6` twins below, over `Corr`'s globals relation
  `hR` (and `InF6`'s `memTyD6` for `LayoutMemTy.Good`);
* `LQuiet6`: no longer a premise (the old `hQ`); the proof does not need it.

`NoInitPad m` and `GlobalsNoTail (lower p)` come from
(`EntryF6NoPad.noInitPad_of_F6`, `globalsNoTail_of_F6'`), for general `InF6`.
-/

namespace Equiv.Whole.MemF6InitF6Ext6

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
open Equiv.Whole.F6 (Entry6)
open Equiv.Whole.GlueF6 (StartsInit6)
open Equiv.Fragment (InF6)
open Equiv.Corr (CorrP lower)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.EntryF6Defs (GlobInitPtr6)
open Equiv.Whole.MemF6InitHelpers6 (globalsLive_of_blk6 constBlocksGlobal_of_init6)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The `null` bytes' premises -/

/-- **`NullBytesFrag` at `i32 @main()`'s entry** (named premise of `memF6_init_main0_ext6`): at an
`Entry6` witness, an `initModule` run at a `StartsInit6` oracle and `@main`'s varargs
`alloca`/`store` (`Ext6Main0`'s binders), every map `μ` related to Vellvm's `s0` (`MemInv`) that
places global `j` at block `j + 1` (`GlobalsBlk`) and maps only globals has `NullBytesFrag` at the
entry (`σ2`, `sL.mem.pushFrame`): each Vellvm `null` byte of a global faces an LLVM2Lean fragment.
`NullBytesFrag` reads `μ` only through `μ.ι`, which the varargs push keeps. Its proof uses
`initGlobal` at `.ptr (.val Ptr.null)`, which writes `Ptr.null`'s
fragments. -/
def NullEntry6Main0 (p : Equiv.Fragment.Prog) (m : Module) : Prop :=
  ∀ e, Entry6 p e → ∀ o : Orc, StartsInit6 m e.2.2.2.1 o →
    ∀ sL : St, (letI : Who := Who.main; (initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL) →
    ∀ (σ1 σ2 : state) (va : ptr),
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS e.2.2.2.1.1.state_memory_stack) e.2.2.2.1.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) →
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Store mainVaT (DVALUE_Base (DVALUE_Pointer va))
          (canonicalize_agg mainVaT (List.map Prod.snd e.2.2.1)))) σ1 =
          Ret (σ2, ()) →
    ∀ μ : MemMap, MemInv μ e.2.2.2.1.1 sL.mem →
      MemInvInitF4.GlobalsBlk μ (lower p) m e.2.2.2.1.2.2 sL.mem →
      (∀ aid b base, μ.ι.blockOf aid = some (b, base) →
        ∃ j, j < (lower p).m_globals.length ∧ b = j + 1) →
      NullBytesFrag μ σ2 sL.mem.pushFrame

/-- **`NullBytesFrag` at `i32 @main(i32, ptr)`'s entry** (named premise of `memF6_init_argc_ext6`):
`NullEntry6Main0` after `mainSetupL` (file `"todo"`), at `s0` and `sL.mem`, for a map that also
relates `argv` (ids 1/2) to two blocks at the end of `sL.mem`. -/
def NullEntry6Argc (p : Equiv.Fragment.Prog) (m : Module) : Prop :=
  ∀ e, Entry6 p e → ∀ o : Orc, StartsInit6 m e.2.2.2.1 o →
    ∀ (f : FnId) (pl : Ptr) (sL : St),
    (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) →
    ∀ μ : MemMap, MemInv μ e.2.2.2.1.1 sL.mem →
      MemInvInitF4.GlobalsBlk μ (lower p) m e.2.2.2.1.2.2 sL.mem →
      (∀ aid b base, μ.ι.blockOf aid = some (b, base) →
        (∃ j, j < (lower p).m_globals.length ∧ b = j + 1 ∧ ¬ ArgvAid aid) ∨
        (ArgvAid aid ∧ sL.mem.blocks.size ≤ b + 2)) →
      NullBytesFrag μ e.2.2.2.1.1 sL.mem

/-! ## The `ModF4`-only helpers over `Corr`'s globals relation -/

section Helpers
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain Equiv.Ops.MemF3InitF4
open Equiv.Ops.MemF3InitF4Live Equiv.Ops.MemF3InitF4Const

/-- `Corr`'s globals relation (`ModF4.globals`, `ModF6.globals`). -/
abbrev GRel (q : mcfg dtyp) (m : Module) : Prop :=
  Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList

/-- **`LayoutMemTy.Good` at an F6 global** (`GepF6.good6_of` at `TyRel` and `memTyD6`). -/
theorem good_of_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hR : GRel (lower p) m) {j : Nat} {g : global dtyp} {gl : Global}
    (hg : (lower p).m_globals[j]? = some g) (hgl : m.globals.toList[j]? = some gl) :
    Equiv.Ops.LayoutMemTy.Good g.g_typ gl.ty := by
  have hr := forall2_getElem? hR hg hgl
  have hd := (EntryF6PtrLow.globalOkD6 p hp g (List.mem_of_getElem? hg)).2
  obtain ⟨t, ht⟩ := EntryF6PtrInit.good6 g.g_typ hd
  obtain rfl := hr.2.1.unique (Equiv.Bridge.toTy?_eq_some_iff.mp ht.1)
  exact ht

/-- **`MemInvInitF4.globalsLog_of_blk` at F6** (`good_of_F6` for `global_init`'s `Good`). -/
theorem globalsLog_of_blk6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hR : GRel (lower p) m)
    (hna : ∀ g ∈ (lower p).m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail (lower p))
    {μ : MemMap} {genv : rmap dvalue} {mem : Mem} (h : GlobalsBlk μ (lower p) m genv mem) :
    GlobalsLog μ (lower p) genv mem := by
  intro g hg pv hpv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have hgi : (lower p).m_globals[i]? = some (lower p).m_globals[i] := List.getElem?_eq_getElem hi
  obtain ⟨aid, base, k, gl, e, hb, hs, hgl, hk, ha, hks⟩ := h i _ hgi
  rw [e] at hpv; cases hpv
  have hr := forall2_getElem? hR hgi hgl
  obtain ⟨-, -, -, -, -, ⟨-, c, -, hc, -⟩, -, hal, -, -, -, -, hodr⟩ := hr
  rw [hna _ hg] at hal
  have hgood := good_of_F6 hp hR hgi hgl
  have hpref := hgood.2.1.2
  refine ⟨aid, i + 1, k, rfl, hb, hk, hs.symm, fun al hd => ?_,
    by rw [hks, hs, ← LayoutMemTy.alloc_eq hgood.2.1, hnt _ hg]⟩
  have hd' : al ∣ gl.ty.abiAlign := by
    rw [← hpref]; simpa [Equiv.Whole.RunHypF3.declAlign,
      Vellvm.Semantics.Attributes.explicit_alignment, Vellvm.Utils.ListUtil.find_option,
      Vellvm.Numeric.Rocqlib.option_map] using hd
  rw [ha]
  have hba : gl.blockAlign = gl.ty.globalAlign := by
    simp [Global.blockAlign, hal, hc, hodr]
  rw [hba]
  exact Nat.dvd_trans hd' (abiAlign_dvd_globalAlign _)

/-- **`MemInvInitF4.globalsAligned_of_vpre` at F6** (`EntryF6PtrA.build_env_split6`). -/
theorem globalsAligned_of_vpre6 {p : Equiv.Fragment.Prog} (hp : InF6 p)
    (hgi : GlobInitPtr6 (lower p)) {s0 : FusedS} (hV : VPre (lower p) s0) :
    GlobalsAligned (lower p) s0.2.2 := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, -⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1' h1
  have hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => EntryF6PtrA.dtyp_eqb_void_of_memTyD6 (EntryF6PtrLow.globalOkD6 p hp g hg).2
  obtain ⟨-, -, -, s', hr, -, -, -, -, -, -, hAI, -⟩ :=
    EntryF6PtrA.build_env_split6 (lower p) (Equiv.Whole.BaFX.mcfg_ba_F6 p hp) s1'
      (Equiv.Whole.EntryF6.nodup_of_F6 hp) (EntryF6PtrLeaves.alias_of_F6 hp) hv hgi hA
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  intro g hg pv hpv
  have hmem : (g.g_ident, g.g_typ) ∈
      declTab ((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype) ++
        globTab (lower p).m_globals :=
    List.mem_append_right _ (List.mem_map_of_mem hg)
  obtain ⟨addr, aid, hl, hp', hali, -⟩ := hAI.2.2.1 _ hmem
  have e : pv = (addr, some [aid]) := vptr_inj (hpv.symm.trans hl)
  subst e
  exact ⟨by rw [declAlign_nil]; exact Equiv.Corr.preferred_alignment_pos _, dvd_of_aligned hp' hali⟩

/-- **`MemF6InitF6.allocSize_eq_SS` over `hR`.** -/
theorem allocSize_eq_SS6 {q : mcfg dtyp} {m : Module} (hR : GRel q m) {s0 : FusedS}
    (hbad : ¬ Equiv.Whole.F6.BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    {j : Nat} (hj : j < q.m_globals.length) {gl : Global} (hgl : m.globals.toList[j]? = some gl) :
    gl.ty.allocSize = SS q.m_globals[j].g_typ := by
  have hr := forall2_getElem? hR (List.getElem?_eq_getElem hj) hgl
  have ht := Equiv.Bridge.toTy?_complete hr.2.1
  have hsplit : q.m_globals = q.m_globals.take j ++ q.m_globals[j] :: q.m_globals.drop (j + 1) := by
    simp
  obtain ⟨a, aid, hlk, -, -⟩ := hGP _ (List.getElem_mem hj)
  refine Classical.byContradiction fun hne => ?_
  exact hbad (.inl ⟨_, _, _, _, _, a, aid, hsplit, ht, hlk, by
    simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?], .inl hne⟩)

/-- **`MemF6InitF6.placeSize_of_back` over `hR`.** -/
theorem placeSize_of_back6 {q : mcfg dtyp} {m : Module} (hR : GRel q m) {s0 : FusedS}
    (hbad : ¬ Equiv.Whole.F6.BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    {μ : MemMap} {mem : Mem} (hinj : ∀ a1 a2 b o1 o2, μ.ι.blockOf a1 = some (b, o1) →
      μ.ι.blockOf a2 = some (b, o2) → a1 = a2)
    (hB : GlobalsBlk μ q m s0.2.2 mem)
    (hback : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ¬ RelF6.ArgvAid aid →
      ∃ j, j < q.m_globals.length ∧ b = j + 1) :
    RelF6.PlaceSize μ mem := by
  intro aid b base k hA hb hk _
  obtain ⟨j, hj, rfl⟩ := hback _ _ _ hb hA
  obtain ⟨aid', base', k', gl, -, hb', hs, hgl, hk', -, hks⟩ := hB j _ (List.getElem?_eq_getElem hj)
  obtain rfl := hinj aid aid' _ _ _ hb hb'
  rw [hk] at hk'; cases hk'
  rw [hks, hs, allocSize_eq_SS6 hR hbad hGP hj hgl]; exact Nat.le_refl _

end Helpers

/-! ## (A) at `i32 @main()` -/

section Main0
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain Equiv.Ops.MemF3InitF4
open Equiv.Ops.MemF3InitF4Live Equiv.Ops.MemF3InitF4Const

/-- **(A) at `i32 @main()`**: `Ext6Main0` for every `InF6` program with `CorrP`, from the back-map
statement `hB0` and the `null` bytes' premise `hnull` (module docstring). -/
theorem memF6_init_main0_ext6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m)
    (hB0 : MemInvInitF6Back.MemInvInitBack6Main0Stmt) (hnull : NullEntry6Main0 p m) :
    Ext6Main0 p m := by
  have hnp := EntryF6NoPad.noInitPad_of_F6 hp hc
  have hnt := EntryF6NoPad.globalsNoTail_of_F6' hp
  intro e he hbad o hstart sL hrun σ1 σ2 va hal hst
  have he' := he
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, -, -, hGP, -, hP4⟩ := he
  obtain ⟨hV, -, -, rfl⟩ := hP4
  have hr1 := runMemE_of_memM_interp hal
  have hr2 := runMemE_of_memM_interp hst
  have hv : dtyp_eqb Equiv.Sim.VInstr.mainVaT (.DTYPE_Base .DTYPE_Void) = false := by decide +kernel
  have hgi := EntryF6PtrInit.globInitPtr6_of_F6 hp hc
  have hM6 := EntryF6Ptr.modF6_of_F6 EntryF6PtrLow.globalOkD6 hp hc
  have hlow := EntryF6PtrLow.globalsLow6At hp hgi s0 hV
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  have hna := Equiv.Whole.EntryF6.noAlign_of_F6 hp
  have hpos := Equiv.Corr.FactsF6.globals_storeSize_pos_F6 p hp
  have hR := MemPtrsEntry6Init.hR_of_corr hc.1
  have hfix := MemInvInitF6L.initFixes_of_globals hR
  have hGO : Equiv.Corr.GlobOnly m ((lower p).m_globals.map (·.g_ident)) := by
    obtain ⟨⟨ws, hw⟩, -⟩ := hc
    exact MemInvInitF6Back.globOnly_of_corrWith hw
  obtain ⟨μ, h1, h2, h3, h5, h6, h7, h8, hB, hP, hback, hnA⟩ :=
    hB0 hM6 hgi hGO hba hV hlow o sL hrun
  have hPB0 := MemF6InitF6Ptr.ptrBytesP_F6 hp hgi hV
  have h4 : PtrFragCanon μ s0.1 sL.mem :=
    PtrFragCanon.of_ptrBytes h1.rel (FragsIn.of_wf h1.wf) (MemF6InitF6Ptr.ptrBytesOk_of_PN μ hPB0)
  obtain ⟨ps, mG, mC, hGc, hF, -, hI⟩ := MemInvInitF6L.initModule_run_inv6 hfix hrun
  have hGM := InitPorts6.globalsMeta_init6 hGc hF hI
  have hL := globalsLive_of_blk6 hR h8 hB hGM hP hnp
  have hK := constBlocksGlobal_of_init6 hR h1.rel.inj hB (InitPorts6.const_init6 hGc hF hI)
  have hLog : GlueF4.GlobalsLogInv μ (lower p) s0.2.2 sL.mem :=
    ⟨globalsLog_of_blk6 hp hR hna hnt hB, globalsAligned_of_vpre6 hp hgi hV,
      globalsAidInj_of_blk hB⟩
  obtain ⟨μ', hle, hι, i1, i2, i3, i4, hvva⟩ := main_varargs_F3_vo h1 h2 h4 h5 _ _ _ hv hr1 _ hr2
  have hP' : PadG μ' sL.mem := by
    intro b o' hp'; rw [hle.pad] at hp'; exact h7 b o' hp'
  have hMF3 : MemF3 μ' σ2 sL.mem.pushFrame :=
    ⟨i1, i2, NoCopy.push h3, i3, i4, (NoStack.push h6).nofrag, PadG.push h7 hle⟩
  -- the lock's pointer bytes: `PtrOkN` along Vellvm's run
  have hPB : PtrBytesP MemF6InitF6Ptr.PtrOkN (memV σ2) := by
    have hs1 : PtrBytesP MemF6InitF6Ptr.PtrOkN (memV σ1) := fun z p' i o' hz =>
      hPB0 z p' i o' ((alloca_bytes_back _ _ _ hv hr1).1 z p' i o' hz)
    exact ptrBytesP_store σ1 _ _ _
      (leafP_mono (fun _ h => .inl h) _ EntryF6Init.leafP_mainVa) hr2 hs1
  -- addresses and liveness
  have hmap : ∀ aid b base, μ'.ι.blockOf aid = some (b, base) → ∃ j,
      ∃ hj : j < (lower p).m_globals.length, b = j + 1 ∧
        Maps.lookup (lower p).m_globals[j].g_ident s0.2.2 = some (vptr (base, some [aid])) := by
    intro aid b base hb
    rw [hι] at hb
    obtain ⟨j, hj, rfl⟩ := hback _ _ _ hb
    obtain ⟨aid', base', k, gl, e, hb', -⟩ := hB j _ (List.getElem?_eq_getElem hj)
    obtain rfl := h1.rel.inj.2 aid aid' _ _ _ hb hb'
    rw [hb] at hb'; cases hb'
    exact ⟨j, hj, rfl, e⟩
  have hsz : ∀ aid e, μ'.ι.blockOf aid = some e → 0 < μ'.size aid := by
    intro aid e he
    rw [hι] at he
    rw [hle.size aid e he]
    obtain ⟨b, base⟩ := e
    obtain ⟨j, hj, rfl⟩ := hback _ _ _ he
    obtain ⟨aid', base', k, gl, -, hb', hs, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
    obtain rfl := h1.rel.inj.2 aid aid' _ _ _ he hb'
    rw [hs]; exact hpos _ (List.getElem_mem hj)
  obtain ⟨hA, hLA⟩ := InitPorts6.addrLive_entry6 hR hbad hGP hstart hrun
    (mem := sL.mem.pushFrame) (fun _ => rfl) i1.rel hmap hsz
  have hvc : VFrameCover σ2 := by
    obtain ⟨sD, sA, ysD, ysG, ws, hS, -⟩ := MemF6InitF6Ptr.hini6 hp hgi hV
    open MemF6InitF6Cover in
    exact vFrameCover_main (AllListed.stores hS.stores (AllListed.vallocs hS.allocsG
      (AllListed.vallocs hS.allocsD allListed_a4))) h1 _ _ _ hv hr1 _ hr2
  -- the placement invariant: globals at their store sizes, and no `argv` block
  have hPS : RelF6.PlaceSize μ sL.mem :=
    placeSize_of_back6 hR hbad hGP h1.rel.inj.2 hB fun aid b base hb _ => hback aid b base hb
  have hpl : RelF6.PlaceInv μ' sL.mem.pushFrame := by
    refine ⟨fun aid b base k hna' hb hk hl => ?_, fun aid b base k ha hb _ => ?_⟩
    · rw [hι] at hb
      rw [hle.size aid _ hb]
      exact hPS aid b base k hna' hb (by simpa using hk) hl
    · rw [hι, (hnA aid ha).2] at hb; cases hb
  -- every mapped block is a global's: not a function's
  have hmk : ∀ aid b base, μ'.ι.blockOf aid = some (b, base) →
      ∃ k, sL.mem.meta? b = some k ∧ k.kind ≠ .func := by
    intro aid b base hb
    obtain ⟨j, hj, rfl, -⟩ := hmap aid b base hb
    obtain ⟨-, -, -, gl, -, -, -, hgl, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
    obtain ⟨k, hk, hkk, -⟩ := hGM j gl hgl
    exact ⟨k, hk, by rcases hkk with h | h <;> rw [h] <;> decide⟩
  -- the glue invariant, no heap block, no stack block
  have hgl : GlueF6NullBlk.GlueInvF6 μ' sL.mem.pushFrame := by
    have h0 := InitPorts6.glueInvF6_initModule6 hfix hrun hmk
    exact ⟨GlueF6NullBlk.nullBlk_pushFrame h0.1, h0.2.fixedKept
      (fun aid b base hb => (hmk aid b base hb).imp fun _ h => h.1)
      fun b k hk => ⟨k, by simpa [Mem.pushFrame, Mem.meta?] using hk, rfl⟩⟩
  -- the lock: `PtrBytesFrag` from `PtrOkN` and the `null` bytes' premise
  have hnf : ∀ aid b base k, μ'.ι.blockOf aid = some (b, base) →
      sL.mem.pushFrame.meta? b = some k → k.kind ≠ .func := by
    intro aid b base k hb hk
    obtain ⟨k', hk', hkk⟩ := hmk aid b base hb
    have : sL.mem.meta? b = some k := by simpa [Mem.pushFrame, Mem.meta?] using hk
    rw [hk'] at this; cases this
    exact hkk
  have hnull' : NullBytesFrag μ' σ2 sL.mem.pushFrame := by
    have h0 := hnull _ he' o hstart sL hrun σ1 σ2 va hal hst μ h1 hB hback
    intro x i aid b base k hx hb hk hal'
    exact h0 x i aid b base k hx (by rw [← hι]; exact hb) hk hal'
  have hk : LockF6 μ' σ2 sL.mem.pushFrame :=
    ⟨MemF6InitF6Ptr.ptrBytesOk_of_PN μ' hPB, FragsIn.of_wf i1.wf,
      MemF6InitF6Ptr.ptrBytesFrag_of_PN i1.rel hPB hnf hnull'⟩
  have hNH := (noHeap_initModule_run m hrun).2
  have hhp : HeapMalloc sL.mem.pushFrame :=
    HeapMalloc.pushFrame fun b k fam hk hh => absurd hh (hNH b k fam hk)
  have hss : StackSized μ' sL.mem.pushFrame :=
    fun _ b _ k _ hk hs => absurd hs (NoStack.push h6 b k hk)
  exact ⟨μ', MemF6.of_memF3 hMF3 hk (AddrAgreeNoArgv.of_addrAgree hA) hLA
      (RelF6EntryProof.stackOwned_pushFrame (RelF6EntryProof.stackOwned_of_noStack h6)) hvc hpl
      hgl hhp hss,
    EntryF6LSet.initModule_accessFree6 hp hc hrun, h6, hP', GlobalsRel.of_ι h8 hι,
    hL.of_ι_pad hι hle.pad, hle.pad.trans hP, GlueF4.globalsLogInv_mono hle hLog,
    EntryConjF4.constGlobals_of_cbgE (hK.of_ι hι), i1.rel.inj,
    fun i g hg => by
      obtain ⟨aid, base, k, gl, e, hb, hs, hgl, hk, ha, hks⟩ := hB i g hg
      exact ⟨aid, base, k, gl, e, hle.ι _ _ hb, by rw [hle.size _ _ hb, hs], hgl, hk, ha, hks⟩,
    fun aid b base hb => (hmap aid b base hb).imp fun j ⟨hj, e, _⟩ => ⟨hj, e⟩,
    fun aid ha => hle.vo _ (hnA aid ha), hvva⟩

end Main0

/-! ## `EntrySealedP` for every `InF6` program with `CorrP` -/

/-- **`EntrySealedP`** (part `EntrySealedF6Stmt`, text
`∀ p m, InF6 p → CorrP p m → AddrAdmissible p → EntrySealedP p`, without `AddrAdmissible`):
`ArgvSealedF6.entrySealedP_of_F6` at `EntryF6PtrInit.globInitPtr6_of_F6`. -/
theorem entrySealedP_of_inF6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hc : CorrP p m) : Equiv.Whole.ArgvSealedF6.EntrySealedP p :=
  Equiv.Whole.ArgvSealedF6.entrySealedP_of_F6 hp (EntryF6PtrInit.globInitPtr6_of_F6 hp hc)

end Equiv.Whole.MemF6InitF6Ext6
