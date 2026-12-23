import Equiv.Whole.EntryF6PtrA

/-!
# the entry pins at F6

`GlueF4.entryPin4_F4` / `genvPin_F4` read `ModF4` only through `MemInvInitF4.keysGenv_of_vpre`
(`globals_init_run` at `GInitF4.iniOf`) and `vpre_split`. At F6 the initialisers are `GInit6` at
the final global environment (`GlobInitPtr6`), so the same pins are stated here from `ModF6`'s three
facts (distinct names, no alias, no `void` global) and `GlobInitPtr6`, the premises of
`EntryF6PtrA.vpre_split6'`. Their proofs are `keysGenv_of_vpre`'s and `entryF4_of_vpre`'s, with
`EntryF6PtrA.globals_init_run6` and `vpre_split6'` in place of `globals_init_run` and `vpre_split`
(the private `keysGenv6` is `keysGenv_of_vpre` at `iniOf6` of the allocation loop's environment, as
`EntryF6PtrLow.globalsLow_of_small6`; `VEntryF4`'s fields never read the stored values).
Consumer: `EntryF6VEntry.vEntry6` (`EntryF6Ptr.VEntry6Stmt`'s `EntryPin4`/`GenvPin` conjuncts).
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.TopLevel
open Equiv.Whole.EntryF6Defs (GlobInitPtr6)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.EntryF6VEntryPin

set_option autoImplicit false

open ITree Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.Memory
open Equiv.Bridge Equiv.Ops Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4 Equiv.Ops.MemInvInitMain Equiv.Ops.LiveBound
open Equiv.Whole.EntryF6Defs (iniOf6)

/-- **The keys and the global environment of every `VPre` state are below `lowBound q`, at F6**
(`MemInvInitF4.keysGenv_of_vpre` from `vpre_split6'`'s three facts and `GlobInitPtr6`). -/
private theorem keysGenv6 {q : mcfg dtyp}
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hgi : GlobInitPtr6 q)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) :
    KeysBelow (memV s0.1) (lowBound q) ∧
      ∀ g ∈ q.m_globals, ∃ a aid, Maps.lookup g.g_ident s0.2.2 = some (vptr (a, some [aid])) ∧
        0 < a.toInt ∧ a.toInt + MainEntryF4.SS g.g_typ ≤ lowBound q := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  have hsub : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst).Sublist
      ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name) := by
    simp only [declTab, List.map_map, Function.comp_def]
    exact (List.filter_sublist).map _
  have hnd2 : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst ++
      q.m_globals.map (·.g_ident)).Nodup :=
    hnd.sublist (hsub.append (List.Sublist.refl _))
  have hk0 : KeysBelow (memV s1.1) 21 := by rw [h4]; exact a4_keys
  obtain ⟨sD, rD, hD, kD⟩ := decls_low _ [] s1 hA
    (by simpa using hnd2.sublist (List.sublist_append_left _ _)) 21 (by omega) hk0
  obtain ⟨sG, rG, hG, kG, lG⟩ := globals_low q.m_globals _ sD hD hal hv (by simpa using hnd2) _ (by omega) kD
  obtain ⟨s3, r3, -, e3, -, ws, -, hws⟩ := Equiv.Whole.EntryF6PtrA.globals_init_run6 q.m_globals _ sG hG
    (by simp) hal (hnd2.sublist (List.sublist_append_right _ _)) (iniOf6 sG.2.2)
    (hgi _ (Equiv.Whole.EntryF6PtrA.genvBindsG_of_AInv hG (by simp)))
  have hr : TopRet (build_global_environment q) s1 s3 () := by
    unfold build_global_environment
    rw [hba]
    have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) sD sD () := by
      unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
      exact TopRet.ret () sD
    exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  have hpres := VStores.pres hws
  refine ⟨fun z b hz => ?_, fun g hg => ?_⟩
  · have hm := (hpres z).1
    rw [hz] at hm
    obtain ⟨b', hb'⟩ : ∃ b', read_byte_raw_mem (memV sG.1) z = some b' := by
      cases e : read_byte_raw_mem (memV sG.1) z with
      | none => rw [e] at hm; cases hm
      | some b' => exact ⟨b', rfl⟩
    have := kG z b' hb'
    unfold lowBound
    omega
  · obtain ⟨a, aid, hl, -⟩ := hG.2.2.1 (g.g_ident, g.g_typ)
      (List.mem_append_right _ (List.mem_map.2 ⟨g, hg, rfl⟩))
    simp only at hl
    obtain ⟨hpos, hle⟩ := lG g hg a aid hl
    refine ⟨a, aid, by rw [e3]; exact hl, hpos, ?_⟩
    unfold lowBound
    push_cast at hle ⊢; omega

/-- **Every F6 entry state is pinned** (`GlueF4.entryPin4_F4` at `GlobInitPtr6`): the state after
`build_main_args` and `build_global_environment` (`VPre`) satisfies `EntryPin4`. -/
theorem entryPin4_F6 {q : mcfg dtyp}
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hgi : GlobInitPtr6 q)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre q s0) :
    Equiv.Whole.GlueF4.EntryPin4 q s0 := by
  have hk := (keysGenv6 hnd hal hv hgi hba hV).1
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := Equiv.Whole.EntryF6PtrA.vpre_split6' hnd hal hv hgi hba hV
  obtain ⟨μ0, h0, hun0, hpad0, hv10, hv20, g0, hg0⟩ := entry_a4 (fun _ _ => false)
  obtain ⟨μ1, h1, ι1, pad1, le1, -, g1, hg1⟩ := slots_vo h0 hg0 hS.allocsD
  obtain ⟨μ2, h2, ι2, pad2, le2, vo2s, -, -⟩ := slots_vo h1 hg1 hS.allocsG
  have hvoW : ∀ w ∈ ws, VOnly μ2.ι μ2.vo w.2.1.2 := by
    intro w hw
    rw [hS.ws_eq] at hw
    obtain ⟨gy, hgy, rfl⟩ := List.mem_map.1 hw
    exact vo2s _ (List.of_mem_zip hgy).2
  obtain ⟨h3, hp3⟩ := VStores.inv_prov hS.stores h2 hvoW
  have pD := VAllocs.prov_eq hS.allocsD
  have pG := VAllocs.prov_eq hS.allocsG
  have pa4 : MemInvVOnlyExamples.a4.state_provenance.toNat = 2 := by decide +kernel
  have hlenD := hS.lenD
  have hlenG := hS.lenG
  have hdt : (declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).length ≤
      q.m_declarations.length + q.m_definitions.length := by
    have := List.length_filter_le (fun d => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d))
      (q.m_declarations ++ q.m_definitions.map df_prototype)
    simp only [declTab, List.length_map, List.length_append] at this ⊢
    omega
  have hE : VEntryF4 q μ2 s0.1 :=
    { inv := h3
      unmapped := fun aid => by rw [ι2, ι1]; exact hun0 aid
      single := hS.single
      vo1 := le2.vo _ (le1.vo _ hv10)
      vo2 := le2.vo _ (le1.vo _ hv20)
      args := hS.args
      zero := hS.zero
      keys := hk
      live := vlive_lt (by unfold lowBound; omega) hk
      nopad := fun b o => by rw [pad2, pad1, hpad0] }
  refine ⟨⟨μ2, hE⟩, ?_⟩
  rw [hp3, pG, pD, pa4, hlenD, hlenG]
  omega

/-- **Every F6 entry environment is pinned** (`GlueF4.genvPin_F4` at `GlobInitPtr6`): each global
is bound in `VPre`'s final environment to a one-provenance pointer inside `(0, lowBound q]`. -/
theorem genvPin_F6 {q : mcfg dtyp}
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hgi : GlobInitPtr6 q)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre q s0) :
    Equiv.Whole.GlueF4.GenvPin q s0 :=
  (keysGenv6 hnd hal hv hgi hba hV).2

end Equiv.Whole.EntryF6VEntryPin
