import Equiv.Ops.MemInvInitMain

/-!
# `@main`'s entry with one intrinsic declaration

`interpreter_main_entry_F3i` is `MemInvInitMain.interpreter_main_entry_F3` for a module with one
declaration `dm` that Vellvm treats as an intrinsic (`malloc`, `free`, `llvm.mem*`): an intrinsic
declaration gets no global slot (`allocate_declaration`, `TopLevel.lean:221-223`, `loop_intrinsic`)
and is not a library function (`hlib`), so the entry state is F3's. The proof is F3's, with the
extra `simp` facts for `dm`.
-/

namespace Equiv.Ops.MemInvInitMain
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV read_byte_raw_mem
  Memory_stack_memory state_memory_stack Memory_stack_frame_stack)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Denotation Vellvm.Semantics.Interfaces.Pointer Equiv.Sim Equiv.Sim.VInstr
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Handlers.Global
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.Interfaces.Provenance Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VMainF1

/-- An intrinsic declaration gets no slot (`allocate_declaration`, `TopLevel.lean:221-223`). -/
theorem loop_intrinsic (dm : declaration dtyp) (l : List (declaration dtyp))
    (hdm : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name dm) = true) :
    Vellvm.Utils.ListUtil.loop_monad (m := MCFGtop) allocate_declaration ([dm] ++ l) =
      Vellvm.Utils.ListUtil.loop_monad allocate_declaration l := by
  show ITree.bind (allocate_declaration dm) (fun _ => _) = _
  simp only [allocate_declaration, hdm, ite_true]
  exact bind_ret_l _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem interpreter_main_entry_F3i (prog : ll_toplevel_entities) (q : mcfg dtyp)
  (ds : List (definition dtyp (cfg dtyp))) (df : definition dtyp (cfg dtyp)) (dm : declaration dtyp)
  (hq : Vellvm.Syntax.TypToDtyp.convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
  (hg : q.m_globals = []) (hd : q.m_declarations = [dm]) (hdefs : q.m_definitions = ds)
  (hdm : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name dm) = true)
  (hlib : Vellvm.Semantics.Libraries.library_functions [dm] = [])
  (hba : mcfg_block_addresses q = [])
  (hni : ∀ d ∈ ds, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
  (hnd : (ds.map fun d => dc_name (df_prototype d)).Nodup) (hmain : df ∈ ds)
  (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
  ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (p : ptr) (s0 : FusedS),
   TauTo (interpreter [string.ofString "todo"] prog)
     (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs p)) s0)
       mainK)
   ∧ lookup_defn fv F = some (denote_function df)
   ∧ Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ()
   ∧ (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = []
   ∧ p = (Z.ofInt 8, some [N.ofNat 1])
   ∧ Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none
   ∧ (∀ d ∈ ds, ∃ fv, Maps.lookup (dc_name (df_prototype d)) s0.2.2 = some fv ∧
        lookup_defn fv F = some (denote_function d))
   ∧ (∃ μ, VEntryF3 μ s0.1)
   ∧ s0.1.state_provenance.toNat = 2 + ds.length := by
  generalize hX : interpreter [string.ofString "todo"] prog = X
  vstepE [hq, hg, hd, hdefs, hba, hdm, hlib, loop_intrinsic dm _ hdm, allocate_arg, i8_array_of_string, i8] at hX
  erw [interp_mcfg_fold] at hX
  generalize hs : ((_, ((_, _), _)) : FusedS) = s0 at hX
  generalize ha : ((_ :: _) : List (dtyp × dvalue)) = a at hX
  have hfs : ∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0 := by subst hs; exact ⟨_, rfl⟩
  have hls : s0.2.1.2 = [] := by subst hs; rfl
  have hpa : a = mainArgs (Z.ofInt 8, some [N.ofNat 1]) := by subst ha; with_unfolding_all rfl
  have h40 : s0.1 = MemInvVOnlyExamples.a4 := by subst hs; with_unfolding_all rfl
  clear hs ha
  have hX' : TauTo X (ITree.bind (interp_mcfg (Vellvm.Utils.ListUtil.loop_monad allocate_declaration (List.map df_prototype ds)) s0)
     (fun sx => interp_mcfg (bindH (Vellvm.Utils.ListUtil.map_monad address_one_function ds) (mainTail a)) sx.1)) := by
    subst hX
    iterate 8 apply TauTo.tau
    refine tauTo_bind_k _ _ _ _ rfl ?_
    funext sx
    unfold interp_mcfg interp_intrinsics mainTail
    congr 2
    apply congrArg
    funext defns
    congr 1
    funext addr
    congr 1
    funext rv
    cases rv <;> rfl
  clear hX
  rw [fold_bind _ (fun _ => bindH (Vellvm.Utils.ListUtil.map_monad address_one_function ds) (mainTail a))] at hX'
  have hni' : ∀ d ∈ ds.map df_prototype, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = false := by
    intro d hd'; obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd'; exact hni d0 h0
  have hnd' : ((ds.map df_prototype).map dc_name).Nodup := by rw [List.map_map]; exact hnd
  have hp0 : s0.1.state_provenance.toNat = 2 := by rw [h40]; decide +kernel
  obtain ⟨s', h1, hP, ⟨f1, hf1⟩, h2, -, -, h5, h6, hcnt⟩ := decl_loop (R := dvalue) _ (fun _ => bindH (Vellvm.Utils.ListUtil.map_monad address_one_function ds) (mainTail a)) s0 hfs hni' hnd'
    (fun σ => ∃ μ, VEntryF3 μ σ) (by rw [h40]; exact entryF3_a4)
    (fun σ ⟨μ, hV⟩ _ => hV.slot)
  have haddr : ∀ d ∈ ds, ∃ x, AddrOf s'.2.2 (dc_name (df_prototype d)) x ∧ 0 < x.toInt :=
    fun d hd' => by obtain ⟨x, hx, hp, -⟩ := h5 _ (List.mem_map_of_mem hd'); exact ⟨x, hx, hp⟩
  have hlk : ∀ d ∈ ds, Maps.lookup (dc_name (df_prototype d)) s'.2.2 =
      some (DVALUE_Base (DVALUE_Pointer (addrF s'.2.2 d))) ∧ 0 < (addrF s'.2.2 d).1.toInt := by
    intro d hd'; obtain ⟨x, hx, hp⟩ := haddr d hd'
    obtain ⟨e1, e2⟩ := addrF_of hx; exact ⟨e1, e2 ▸ hp⟩
  have h3 := addr_loop ds (mainTail a) s' (addrF s'.2.2) (fun d hd' => (hlk d hd').1)
  let defns := ds.map fun d => (ptr_to_int (addrF s'.2.2 d), denote_function d)
  have hF : ∀ d ∈ ds, Vellvm.Utils.IntMaps.lookup (ptr_to_int (addrF s'.2.2 d)) (IP.of_list defns) = some (denote_function d) := by
    intro d hd'
    refine find_of_list_some ds (fun d => ptr_to_int (addrF s'.2.2 d)) denote_function _ _ ⟨d, hd', rfl⟩ ?_
    intro d2 hd2 he
    obtain ⟨x1, hx1, -⟩ := haddr d hd'
    obtain ⟨x2, hx2, -⟩ := haddr d2 hd2
    have e1 := (addrF_of hx1).2; have e2 := (addrF_of hx2).2
    have := h6 _ (List.mem_map_of_mem hd2) _ (List.mem_map_of_mem hd') x2 x1 hx2 hx1
      (by rw [← e1, ← e2]; exact he)
    rw [mem_eq_of_nodup_map _ ds hnd d2 hd2 d hd' this]
  have hnull : Vellvm.Utils.IntMaps.lookup (ptr_to_int null) (IP.of_list defns) = none := by
    refine find_of_list_none ds (fun d => ptr_to_int (addrF s'.2.2 d)) denote_function _ ?_
    intro d hd' he
    have := (hlk d hd').2
    have h0 : (ptr_to_int null).toInt = 0 := rfl
    have h1 : (ptr_to_int (addrF s'.2.2 d)).toInt = (addrF s'.2.2 d).1.toInt := rfl
    omega
  obtain ⟨hm1, hm2⟩ := hlk df hmain
  rw [hn] at hm1
  rw [main_str] at hm1
  subst hpa
  refine ⟨IP.of_list defns, DVALUE_Base (DVALUE_Pointer (addrF s'.2.2 df)), _, s', ?_, ?_, ?_, ⟨f1, hf1⟩, by rw [h2]; exact hls, rfl, hnull, ?_, hP, by rw [hcnt, hp0, List.length_map]⟩
  · refine hX'.trans (h1.trans (h3.trans ?_))
    unfold mainTail
    rw [top_greadVis _ _ _ _ hm1]
    refine .tau (.tau ?_)
    rw [← fold_bind]
    refine tauTo_bind_k _ _ _ _ rfl ?_
    funext p
    rcases p with ⟨s, e | v⟩
    · show _ = interp_mcfg (raiseLLVM e) s
      rfl
    · show _ = interp_mcfg (pure v) s
      rfl
  · exact hF df hmain
  · refine check_callee_ptr _ ?_
    rw [Equiv.Bridge.Num.Z_eqb_toInt]
    have h0 : (ptr_to_int null).toInt = 0 := rfl
    have h1 : (ptr_to_int (addrF s'.2.2 df)).toInt = (addrF s'.2.2 df).1.toInt := rfl
    rw [h0]
    have : (ptr_to_int (addrF s'.2.2 df)).toInt ≠ 0 := by omega
    simpa using this
  · intro d hd'
    exact ⟨_, (hlk d hd').1, hF d hd'⟩

end Equiv.Ops.MemInvInitMain
