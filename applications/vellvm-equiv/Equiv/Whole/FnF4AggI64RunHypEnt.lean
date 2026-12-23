import Equiv.Ops.MemInvInitF4Call
import Equiv.Ops.MemInvInitF4Pin
import Equiv.Ops.MemInvInitF4V

/-!
# The keys and globals at a call's entry state

`keysGenv_of_vpre` (`MemInvInitF4Pin`) at `VPreC`, the state of `interpreter_gen` after
`build_global_environment` from `initial_state` (no `build_main_args`): every Vellvm key is in
`(0, lowBound q)` and each global's block lies in `(0, lowBound q]`.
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

/-- **The keys and the global environment of a call's entry state are below `lowBound q`**. -/
theorem keysGenv_of_vpreC {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPreC q s0) :
    KeysBelow (memV s0.1) (lowBound q) ∧
      ∀ g ∈ q.m_globals, ∃ a aid, Maps.lookup g.g_ident s0.2.2 = some (vptr (a, some [aid])) ∧
        0 < a.toInt ∧ a.toInt + MainEntryF4.SS g.g_typ ≤ lowBound q ∧
        aid.toNat ≤ s0.1.state_provenance.toNat := by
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
  obtain ⟨sD, rD, hD, kD⟩ := decls_low _ [] _ ainv_initC
    (by simpa using hnd2.sublist (List.sublist_append_left _ _)) 1 (by omega) initial_keys
  obtain ⟨sG, rG, hG, kG, lG⟩ := globals_low q.m_globals _ sD hD hal hv (by simpa using hnd2) _ (by omega) kD
  obtain ⟨s3, r3, hA3, e3, -, ws, -, hws⟩ := globals_init_run q.m_globals _ sG hG (by simp) hal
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
    refine ⟨a, aid, by rw [e3]; exact hl, ?_⟩
    have := lG g hg a aid hl
    obtain ⟨a', aid', hl', -, -, hp, -⟩ := hA3.2.2.1 (g.g_ident, g.g_typ)
      (List.mem_append_right _ (List.mem_map.2 ⟨g, hg, rfl⟩))
    simp only at hl'
    rw [e3, hl] at hl'
    cases hl'
    refine ⟨by omega, by unfold lowBound; omega, hp⟩

end Equiv.Ops.MemInvInitF4
