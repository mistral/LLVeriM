import Equiv.Ops.MemInvInitF4Low
import Equiv.Corr.FragmentF4Low

/-!
# `MemInv` at a call's entry for F4 modules

`interpreter_gen dt f (pure a)` (Objective A, `Whole/FnF4.lean`) runs `build_global_environment q`
from the interpreter's initial state, with no `build_main_args` (`VPreC`, which is
`Whole.FnF4.VPreCall` word for word). The `@main` chain (`MemInvInitF4.lean`) starts from
`build_main_args`' state `a4`; its parts are stated over a start state (`VSplitG`, `vpre_splitG`,
`memInv_coreG`, `post_initG`), and this file instantiates them at `initial_state`, paired with
`Mem.empty` by `MemMap.empty (padF4 m)` (`memInv_empty`):

* **`memInv_init_F4_call_pad`**: `memInv_init_F4_main0_pad` at `VPreC` (no Vellvm-only argv ids, no
  `ArgsBytes`): `MemInv ∧ SizeBound ∧ NoCopy ∧ PtrFragCanon ∧ VAddrBound ∧ NoStack ∧ PadG ∧
  GlobalsRel ∧ GlobalsBlk ∧ μ0.pad = padF4 m`;
* **`globalsLow_call_of_small`** / **`globalsLow_call`**: `GlobalsLow` at `VPreC` (the analogues of
  `globalsLow_of_small` and `globalsLow_of_inF4D`; Vellvm's keys start below 1 instead of 21).
-/

namespace Equiv.Ops.MemInvInitF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- The interpreter's initial state satisfies `AInv []` (empty table). -/
theorem ainv_initC : AInv [] (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) := by
  refine ⟨⟨⟨_, rfl⟩, rfl, rfl⟩, aidBound_of_list _ (by decide +kernel), ?_, ?_, ?_, ?_⟩
  · intro p hp; cases hp
  · intro x _; rfl
  · intro p hp; cases hp
  · intro p hp; cases hp

theorem initial_keys : KeysBelow (memV initial_state) 1 := by
  intro z b h; cases h

theorem initial_zero : read_byte_raw_mem (memV initial_state) (Z.ofInt 0) = none := rfl

/-- **`VSplitG` at a call's entry**: `vpre_splitG` from `initial_state`. -/
theorem vpreC_split {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPreC q s0) :
    ∃ sD sA ysD ysG ws, VSplitG q initial_state s0 sD sA ysD ysG ws := by
  obtain ⟨sD, sA, ysD, ysG, ws, hS, -, -⟩ := vpre_splitG hM hba ainv_initC hV initial_zero
  exact ⟨sD, sA, ysD, ysG, ws, hS⟩

/-- **`memInv_init_F4_main0_pad` at a call's entry**: Vellvm's state after
`build_global_environment q` from `initial_state` (`VPreC`) against `initModule`'s end state `sL`. -/
theorem memInv_init_F4_call_pad {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPreC q s0)
    (hlow : GlobalsLow q s0.2.2) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      μ0.pad = padF4 m := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ := initModule_run_inv (heval_of hM) hrun
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpreC_split hM hba hV
  obtain ⟨μ, h1, h2, h3, h4, -, h6, h7, h8, h9, -, -, hB, hP⟩ :=
    post_initG hM (memInv_empty (padF4 m)) (fun _ => rfl) rfl
      (g0 := []) rfl hS hlow hG hF hI
  refine ⟨μ, h1, h2, h3, h6, h7, h4, h8, fun i g hg => ?_, hB, hP⟩
  obtain ⟨pv, pl, e, hp, hr⟩ := h9 i g hg
  exact ⟨pv, pl, e, by rw [← Array.getElem?_toList, hps]; exact hp, hr⟩

/-- **`memInv_init_F4_call_pad` with every mapped allocation a global's**: the entry
map `μ0` maps only the globals' allocations, each to its block `j + 1` (`post_initG_back`). A pointer
argument related at `μ0` (`PtrRel.alloc`) therefore names a global. -/
theorem memInv_init_F4_call_back {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPreC q s0)
    (hlow : GlobalsLow q s0.2.2) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      μ0.pad = padF4 m ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) → ∃ j, j < q.m_globals.length ∧ b = j + 1) := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ := initModule_run_inv (heval_of hM) hrun
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := vpreC_split hM hba hV
  obtain ⟨μ, h1, h2, h3, h4, -, h6, h7, h8, h9, -, -, hB, hP, hJ⟩ :=
    post_initG_back hM (memInv_empty (padF4 m)) (fun _ => rfl) rfl
      (g0 := []) rfl hS hlow hG hF hI
  refine ⟨μ, h1, h2, h3, h6, h7, h4, h8, fun i g hg => ?_, hB, hP, hJ⟩
  obtain ⟨pv, pl, e, hp, hr⟩ := h9 i g hg
  exact ⟨pv, pl, e, by rw [← Array.getElem?_toList, hps]; exact hp, hr⟩

/-- **`GlobalsLow` at a call's entry from the module-size bound** (`globalsLow_of_small` at `VPreC`):
Vellvm's keys start below 1 at `initial_state` (below 21 after `build_main_args`), so the same
`lowBound q < 2^62` bounds each global's address. -/
theorem globalsLow_call_of_small {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPreC q s0)
    (hs : globalsSmall q = true) : GlobalsLow q s0.2.2 := by
  have hA := ainv_initC
  have hal : ∀ g ∈ q.m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => dtyp_eqb_void_of_ok (hM.ok g hg)
  have hsub : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst).Sublist
      ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name) := by
    simp only [declTab, List.map_map, Function.comp_def]
    exact (List.filter_sublist).map _
  have hnd2 : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst ++
      q.m_globals.map (·.g_ident)).Nodup :=
    hM.nodup.sublist (hsub.append (List.Sublist.refl _))
  obtain ⟨sD, rD, hD, kD⟩ := decls_low _ [] _ hA
    (by simpa using hnd2.sublist (List.sublist_append_left _ _)) 1 (by omega) initial_keys
  obtain ⟨sG, rG, hG, -, lG⟩ := globals_low q.m_globals _ sD hD hal hv (by simpa using hnd2) _ (by omega) kD
  obtain ⟨s3, r3, -, e3, -⟩ := globals_init_run q.m_globals _ sG hG (by simp) hal
    (hnd2.sublist (List.sublist_append_right _ _)) GInitF4.iniOf (GInitF4.ginit_iniOf hM.globals hM.ok)
  have hr : TopRet (build_global_environment q)
      (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) s3 () := by
    unfold build_global_environment
    rw [hba]
    have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) sD sD () := by
      unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
      exact TopRet.ret () sD
    exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))
  obtain ⟨rfl, -⟩ := TopRet_det hr hV
  intro g hg b aid hl
  rw [e3] at hl
  obtain ⟨hpos, hle⟩ := lG g hg b aid hl
  have hlt : lowBound q < 2 ^ 62 := of_decide_eq_true hs
  unfold lowBound at hlt
  omega

/-- **`memInv_init_F4_call_pad` with the decidable bound** in place of `GlobalsLow`. -/
theorem memInv_init_F4_call_pad' {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPreC q s0)
    (hs : globalsSmall q = true) (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      μ0.pad = padF4 m :=
  memInv_init_F4_call_pad hM hba hV (globalsLow_call_of_small hM hba hV hs) o sL hrun

/-- **`GlobalsLow` at a call's entry from `InF4D`** (`MemF3InitF4Live.globalsLow_of_inF4D` at
`VPreC`): through `globalsSmall` with a global, vacuous without. -/
theorem globalsLow_call {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPreC q s0) (hD : Equiv.Corr.InF4D q) :
    GlobalsLow q s0.2.2 := by
  by_cases hne : q.m_globals = []
  · intro g hg; rw [hne] at hg; cases hg
  · exact globalsLow_call_of_small hM hba hV (Equiv.Corr.globalsSmall_of_inF4D hD hne)

end Equiv.Ops.MemInvInitF4
