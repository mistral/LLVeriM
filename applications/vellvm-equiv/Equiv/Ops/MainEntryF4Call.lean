import Equiv.Ops.MainEntryF4Main
import Equiv.Ops.MemInvInitF4Call

/-!
# The Vellvm entry of a call for F4 modules

`interpreter_gen dt x (pure a) prog` (Vellvm's `TopLevel.lean:327`) runs
`build_global_environment` from `initS` and then calls `x` with `a`; `interpreter_call_entry_F4_runs`
is `interpreter_main_entry_F4_runs` for that entry, at any defined function `x` and any arguments.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr Equiv.Ops.MainEntryF4 Vellvm.Utils.ListUtil
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim.VMainF1

namespace Equiv.Ops.MainEntryF4

/-- The interpreter's initial state. -/
abbrev initS : FusedS := (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty))

theorem ainv_initS : AInv [] initS := Equiv.Ops.MemInvInitF4.ainv_initC

/-- `interpreter_gen` on a linked program is `interp_mcfg` of `denote_vellvm` from `initS`. -/
theorem interpreter_gen_eq (prog : ll_toplevel_entities) (q : mcfg dtyp)
  (hq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q) (dt : dtyp) (x : function_id)
  (a : List (dtyp × dvalue)) :
  interpreter_gen dt x (pure a) prog = interp_mcfg (denote_vellvm dt x a q) initS := by
  unfold interpreter_gen
  rw [hq]
  show interp_mcfg (ITree.bind (Ret a) _) _ = _
  rw [bind_ret_l]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **A call's entry for F4 modules**: `interpreter_gen dt x (pure a)` reaches
`denote_mcfg F dt fv a` from the state `s0` that `build_global_environment` returns from `initS`
(the last conjunct, `VPreC`), with `x`'s denotation at `fv` and the function and library tables.
`interpreter_main_entry_F4_runs` without `build_main_args`: `pure a` allocates nothing. -/
theorem interpreter_call_entry_F4_runs (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
  (hq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
  (hba : mcfg_block_addresses q = [])
  (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++ q.m_globals.map (·.g_ident)).Nodup)
  (hni : ∀ d ∈ q.m_definitions, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
  (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
  (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
  (ini : global dtyp → dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte)
  (hgi : ∀ g ∈ q.m_globals, GInit g (ini g).1 (ini g).2)
  (hmain : df ∈ q.m_definitions) (dt : dtyp) (x : function_id) (hn : dc_name (df_prototype df) = x)
  (a : List (dtyp × dvalue)) :
  ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (s0 : FusedS),
   TauTo (interpreter_gen dt x (pure a) prog)
     (ITree.bind (interp_mcfg (denote_mcfg F dt fv a) s0) mainK)
   ∧ lookup_defn fv F = some (denote_function df) ∧ Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ()
   ∧ (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = []
   ∧ Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none
   ∧ (∀ d ∈ q.m_definitions, ∃ fv, Maps.lookup (dc_name (df_prototype d)) s0.2.2 = some fv ∧
        lookup_defn fv F = some (denote_function d))
   ∧ (∀ p ∈ Vellvm.Semantics.Libraries.library_functions q.m_declarations, ∃ fv, Maps.lookup p.1 s0.2.2 = some fv ∧
        lookup_defn fv F = some p.2)
   ∧ (∀ d ∈ q.m_declarations, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true →
        Maps.lookup (dc_name d) s0.2.2 = none)
   ∧ s0.1.state_memory_stack.Memory_stack_heap = heap_empty ∧ VHeapBytes s0.1
   ∧ AInv (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) s0
   ∧ (∀ g ∈ q.m_globals, Holds s0 g (ini g).2)
   ∧ TopRet (build_global_environment q) initS s0 () := by
  obtain ⟨s0, rb, h0, hc⟩ := build_env_run q hba initS hnd hal hv ini hgi ainv_initS
  let L := declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals
  let libs := Vellvm.Semantics.Libraries.library_functions q.m_declarations
  let es : List (raw_id × function_denotation) :=
    q.m_definitions.map (fun d => (dc_name (df_prototype d), denote_function d)) ++ libs
  let ad := addrG s0.2.2
  -- every name in `es` is a pointer-typed table entry
  have hdefL : ∀ d ∈ q.m_definitions, (dc_name (df_prototype d), DTYPE_Base DTYPE_Pointer) ∈ L := by
    intro d hd
    exact List.mem_append_left _ (mem_declTab (List.mem_append_right _ (List.mem_map_of_mem hd)) (hni d hd))
  have hlibL : ∀ p ∈ libs, (p.1, DTYPE_Base DTYPE_Pointer) ∈ L := by
    intro p hp
    obtain ⟨d, hd, he⟩ := library_declared _ p hp
    have := mem_declTab (List.mem_append_left (q.m_definitions.map df_prototype) hd)
      (by rw [he]; exact library_not_intrinsic _ p hp)
    rw [he] at this
    exact List.mem_append_left _ this
  have hesL : ∀ e ∈ es, (e.1, DTYPE_Base DTYPE_Pointer) ∈ L := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he; exact hdefL d hd
    · exact hlibL e he
  have hesnd : (es.map Prod.fst).Nodup := by
    have hdn : ((q.m_definitions.map df_prototype).map dc_name).Nodup :=
      (hnd.sublist (List.sublist_append_left _ _)).sublist (by rw [List.map_append]; exact List.sublist_append_right _ _)
    have hln : (libs.map Prod.fst).Nodup :=
      (library_names q.m_declarations).nodup (by decide +kernel)
    simp only [es, List.map_append, List.map_map]
    refine List.nodup_append.2 ⟨by simpa [List.map_map, Function.comp_def] using hdn, hln, ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hy
    obtain ⟨d', hd', he'⟩ := library_declared _ p hp
    have hnd1 := hnd.sublist (List.sublist_append_left _ _)
    rw [List.map_append] at hnd1
    exact (List.nodup_append.1 hnd1).2.2 _ (List.mem_map_of_mem hd') _
      (List.mem_map.2 ⟨df_prototype d, List.mem_map_of_mem hd, rfl⟩) (by rw [he', hpe]; rfl)
  have hinj : ∀ e1 ∈ es, ∀ e2 ∈ es, (ad e1.1).1.toInt = (ad e2.1).1.toInt → e1.1 = e2.1 :=
    fun e1 h1 e2 h2 he => h0.2.2.addr_inj (hesL e1 h1) (hesL e2 h2) (by rw [SS_ptr]; omega) (by rw [SS_ptr]; omega) he
  let F := IP.of_list (es.map fun e => (ptr_to_int (ad e.1), e.2))
  have hF : ∀ e ∈ es, Vellvm.Utils.IntMaps.lookup (ptr_to_int (ad e.1)) F = some e.2 :=
    of_list_addr es ad hesnd hinj
  have hlk : ∀ e ∈ es, Maps.lookup e.1 s0.2.2 = some (DVALUE_Base (DVALUE_Pointer (ad e.1))) ∧ 0 < (ad e.1).1.toInt :=
    fun e he => h0.2.2.lookup (hesL e he)
  have hmes : (dc_name (df_prototype df), denote_function df) ∈ es :=
    List.mem_append_left _ (List.mem_map_of_mem hmain)
  obtain ⟨hm1, hm2⟩ := hlk _ hmes
  simp only at hm1
  have hm1' := hm1
  rw [hn] at hm1'
  refine ⟨F, DVALUE_Base (DVALUE_Pointer (ad (dc_name (df_prototype df)))), s0, ?_, ?_, ?_,
    h0.1.1, ?_, ?_, ?_, ?_, ?_, h0.1.2.2, Equiv.Ops.HeapEntry.vHeapBytes_of_heap_eq_empty s0 h0.1.2.2, h0, hc, rb⟩
  · rw [interpreter_gen_eq prog q hq]
    unfold denote_vellvm
    refine (TopRet.bind rb).trans ?_
    refine (addr_loop q.m_definitions _ s0 (fun d => ad (dc_name (df_prototype d)))
      (fun d hd => (hlk _ (List.mem_append_left _ (List.mem_map_of_mem hd))).1)).trans ?_
    refine (lib_loop libs _ s0 ad (fun p hp => (hlk p (List.mem_append_right _ hp)).1)).trans ?_
    rw [top_gread _ _ _ _ hm1']
    refine .tau (.tau ?_)
    have eF : (List.map (fun d => (ptr_to_int (ad (dc_name (df_prototype d))), denote_function d)) q.m_definitions ++
        List.map (fun p => (ptr_to_int (ad p.fst), p.snd)) libs) = es.map fun e => (ptr_to_int (ad e.1), e.2) := by
      simp only [es, List.map_append, List.map_map, Function.comp_def]
    rw [eF, hn, ← fold_bind]
    refine tauTo_bind_k _ _ _ _ rfl ?_
    funext p
    rcases p with ⟨s, e | v⟩
    · show _ = interp_mcfg (raiseLLVM e) s
      rfl
    · show _ = interp_mcfg (pure v) s
      rfl
  · exact hF _ hmes
  · refine check_callee_ptr _ ?_
    rw [Equiv.Bridge.Num.Z_eqb_toInt]
    have h0' : (ptr_to_int null).toInt = 0 := rfl
    have h1' : (ptr_to_int (ad (dc_name (df_prototype df)))).toInt = (ad (dc_name (df_prototype df))).1.toInt := rfl
    rw [h0']
    have : (ptr_to_int (ad (dc_name (df_prototype df)))).toInt ≠ 0 := by simp only at hm2; omega
    simpa using this
  · exact h0.1.2.1
  · exact of_list_addr_none es ad (fun e he => (hlk e he).2)
  · intro d hd
    have he : (dc_name (df_prototype d), denote_function d) ∈ es := List.mem_append_left _ (List.mem_map_of_mem hd)
    exact ⟨_, (hlk _ he).1, hF _ he⟩
  · intro p hp
    have he : p ∈ es := List.mem_append_right _ hp
    exact ⟨_, (hlk _ he).1, hF _ he⟩
  · intro d hd hi
    refine h0.2.2.2.1 _ (fun hm => ?_)
    simp only [List.map_append, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hp
      obtain ⟨-, hf⟩ := List.mem_filter.1 hd'
      simp only at hpe; rw [hpe, hi] at hf; cases hf
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
      exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map_of_mem (List.mem_append_left _ hd)) _
        (List.mem_map_of_mem hg) hpe.symm

end Equiv.Ops.MainEntryF4

