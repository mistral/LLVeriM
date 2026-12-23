import Equiv.Whole.UBFreeF4AidFreshStep
import Equiv.Whole.UBFreeF4ConverseEntry

/-!
# `GlobalsBound` at `@main`'s entry

`FreshInv μ x` (`CallersMapped μ x ∧ GlobalsBound μ (globals x.st)`) is established at `@main`'s
entry by `freshInv_entry` (`UBFreeF4AidFreshStep`) from `GlobalsBound` of the entry globals. This
file discharges that premise at the entry map `μ0`:

* `tab_of_vpre`: every entry of `s0`'s global environment is one of `build_global_environment`'s
  slots (`MainEntryF4.Tab`, `build_env_split`'s `AInv` at its end state, which is `s0` by
  `TopRet_det`): a pointer `(addr, some [aid])` whose store-size bytes `aid` owns.
* `globalsBound_of_tab`: under `MemRel μ s0.1 _`, a declaration/definition slot (pointer type, 8
  bytes) owns a byte, so `MemRel.bytesV` makes its aid Vellvm-only or mapped; a global's aid is
  mapped by `GlobalsRel` (`PtrRel.alloc`), which also covers zero-sized globals.
* `globalsBound_entry`: the two together, from `VPre`.
* `memF3_init_F4_main0_log4_exact_gb`: `UBFreeF4ConverseEntry.memF3_init_F4_main0_log4_exact`'s
  conclusion, unchanged, with `GlobalsBound μ0 s0.2.2` at the same `μ0` (its `MemF3` is at the
  varargs state `σ2`, so the bound is taken at the initialiser's map and carried by `μ.Le`).
* `globalsBound_argc_entry`: for `i32 @main(i32, ptr)`, `memF3_init_F4_argc_log4_exact`'s `MemF3`
  is at `s0.1`, so its conclusion gives the bound directly.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4AidFresh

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
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.GlueF4 (logG globalLogE)
open Equiv.Whole.UBFreeF4Converse4 (LogExact ConstExact HeapAlivePos)
open Equiv.Whole.UBFreeF4ConverseEntry

set_option autoImplicit false

/-- **`s0`'s global environment is `build_global_environment`'s slot table** (`Tab`, at the end of
`build_env_split`, which is `s0` by `TopRet_det`). -/
theorem tab_of_vpre {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) :
    Tab s0 (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, -⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  have hal : ∀ g ∈ q.m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨sA, ys, ws, s', hr, -, -, -, -, -, -, hAI, -⟩ :=
    build_env_split q hba s1 hM.nodup hal hv GInitF4.iniOf (GInitF4.ginit_iniOf hM.globals hM.ok) hA
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  exact hAI.2.2

theorem store_size_ptr_pos :
    0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base DTYPE_Pointer)).toNat := by
  decide +kernel

/-- **`GlobalsBound` from the slot table**: a declaration slot's aid owns a byte, so `bytesV`
makes it Vellvm-only or mapped; a global's aid is mapped by `GlobalsRel`. -/
theorem globalsBound_of_tab {μ : MemMap} {q : mcfg dtyp} {s : FusedS} {mL : Mem} {sL : St}
    {ds : List (declaration dtyp)} (hR : MemRel μ s.1 mL)
    (hT : Tab s (declTab ds ++ globTab q.m_globals)) (hGR : GlobalsRel μ q s.2.2 sL) :
    GlobalsBound μ s.2.2 := by
  intro z v hz aid ha
  have hzL : z ∈ (declTab ds ++ globTab q.m_globals).map Prod.fst := by
    refine Classical.byContradiction fun hn => ?_
    rw [hT.2.1 z hn] at hz; cases hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hzL
  obtain ⟨addr, aid0, hl, -, -, -, hown⟩ := hT.1 p hp
  rw [hl] at hz; cases hz
  have e : aid = aid0 := by simpa [RelF3.dvAids, VPtr.aid?] using ha
  subst e
  rcases List.mem_append.1 hp with hd | hg
  · obtain ⟨d, -, rfl⟩ := List.mem_map.1 hd
    obtain ⟨mb, hmb⟩ := hown 0 store_size_ptr_pos
    rcases hR.bytesV _ mb (some aid) hmb with ⟨a', e, hvo⟩ | ⟨a', b, base, k, e, hb, -⟩
    · cases e; exact .inr hvo.1
    · cases e; exact .inl ⟨_, hb⟩
  · obtain ⟨g, hgm, rfl⟩ := List.mem_map.1 hg
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hgm
    obtain ⟨pv, pl, hf, -, hr⟩ := hGR i g hi
    have e : RM.find g.g_ident s.2.2 = Maps.lookup g.g_ident s.2.2 := rfl
    rw [e, hl] at hf
    cases hf
    cases hr with
    | alloc _ _ b base hb => exact .inl ⟨_, hb⟩

/-- **`GlobalsBound` of the entry globals**, at any map relating `s0`'s memory and the globals. -/
theorem globalsBound_entry {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) {μ : MemMap} {mL : Mem}
    {sL : St} (hR : MemRel μ s0.1 mL) (hGR : GlobalsRel μ q s0.2.2 sL) : GlobalsBound μ s0.2.2 :=
  globalsBound_of_tab hR (tab_of_vpre hM hba hV) hGR

/-- **`i32 @main()`'s entry map with `GlobalsBound`**: `memF3_init_F4_main0_log4_exact`'s
conclusion, unchanged, and `GlobalsBound μ0 s0.2.2` at the same `μ0`. -/
theorem memF3_init_F4_main0_log4_exact_gb {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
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
    ∃ μ0, (MemF3 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLiveE μ0 m s0.2.2 sL ∧
      μ0.pad = padF4 m ∧ GlueF4.GlobalsLogInv μ0 q s0.2.2 sL.mem ∧
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem ∧
      ∀ (x : VPos) (mem : Mem), (∀ aid, x.log aid = none) →
        Equiv.Sim.VInstr.globals x.st = s0.2.2 → (∀ b, mem.meta? b = sL.mem.meta? b) →
        LogExact q μ0 x mem ∧ ConstExact q μ0 x mem ∧ HeapAlivePos mem) ∧
      GlobalsBound μ0 s0.2.2 := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, hB, hP⟩ :=
    memInv_init_F4_main0_pad hM hba hV hlow o sL hrun
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := initModule_run_inv (heval_of hM) hrun
  have hL := globalsLive_of_blk hM h8 hB (globalsMeta_init hG hF hI) hP hnp
  have hK := constBlocksGlobal_of_init hM h1.rel.inj hB (const_init hG hF hI)
  have hLog : GlueF4.GlobalsLogInv μ q s0.2.2 sL.mem :=
    ⟨globalsLog_of_blk hM hna hnt hB, globalsAligned_of_vpre hM hba hV, globalsAidInj_of_blk hB⟩
  have hGB := globalsBound_entry hM hba hV h1.rel h8
  obtain ⟨μ', hle, hι, i1, i2, i3, i4⟩ := main_varargs_F3 h1 h2 h4 h5 dt n align hv hr1 v hr2
  have hP' : PadG μ' sL.mem := by
    intro b o' hp; rw [hle.pad] at hp; exact h7 b o' hp
  refine ⟨μ', ⟨⟨i1, i2, NoCopy.push h3, i3, i4, (NoStack.push h6).nofrag, PadG.push h7 hle⟩,
    initModule_accessFree (heval_of hM) hrun, h6, hP', GlobalsRel.of_ι h8 hι,
    hL.of_ι_pad hι hle.pad, hle.pad.trans hP, GlueF4.globalsLogInv_mono hle hLog,
    EntryConjF4.constGlobals_of_cbgE (hK.of_ι hι), fun x mem hlog hg hmeta => ?_⟩,
    GlobalsBound.mono hle hGB⟩
  exact exact_of_meta hmeta (exact_initModule hM hna hnt o sL hrun (globalsBlk_mono hle hB) hlog hg)

/-- **`i32 @main(i32, ptr)`'s entry `GlobalsBound`**: `memF3_init_F4_argc_log4_exact`'s `MemF3`
and `GlobalsRel` are both at `s0`, so its `μ0` bounds the entry globals. -/
theorem globalsBound_argc_entry {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) {μ0 : MemMap} {sL : St}
    (hM3 : MemF3 μ0 s0.1 sL.mem) (hGR : GlobalsRel μ0 q s0.2.2 sL) : GlobalsBound μ0 s0.2.2 :=
  globalsBound_entry hM hba hV hM3.inv.rel hGR

end Equiv.Whole.UBFreeF4AidFresh
