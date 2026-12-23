import Equiv.Sim.VCall
import Equiv.Sim.VTactic
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-!
# `@main`'s entry and exit, Vellvm side

`TopLevel.interpreter ["todo"] prog`, for a module whose only definition is `@main` with no
globals, declarations or block addresses, up to the call of `@main`:

* `interpreter_main_entry`: after 16 `Tau`s, the tree is `interp_mcfg (denote_mcfg F i32 fv a) s0`
  followed by `mainK` (what `denote_vellvm` does with the result). `F` maps `fv` to `@main`,
  `fv` passes `check_callee`, the arguments are `mainArgs p` (`argc = 1`, `argv = p`), and in
  `s0` the memory frame stack is a single frame and the local stack is empty.
* `obs_main`: from a proof `hbody` that `@main`'s body, run from `callSt s0 df (mainArgs p)`,
  returns `v` in `s2` with the frame-stack facts `hfs`/`hls` of `VRun_call`, Vellvm observes
  `.fin {} (.ret v)`. `hbody` is quantified over `F`, `s0` and `p`, so that it is proved for any
  initial state satisfying the stated facts; the concrete `s0` is never unfolded (unifying it
  with anything diverges in `whnf` on the `TreeMap`s).

`vstepE ... at h` is `vstep` (`VTactic.lean`) on a hypothesis, without `denote_mcfg` and
`unfold_mrec`, so that the call of `@main` stays folded.

Equations only; the axioms are propext, Classical.choice and Quot.sound.
-/

namespace Equiv.Sim
/-- `vstep` on a hypothesis, stopping at `denote_mcfg` (see the module docstring). -/
syntax (name := vstepEAt) "vstepE" " [" Lean.Parser.Tactic.simpLemma,* "]" " at " ident : tactic

set_option maxRecDepth 10000 in
macro_rules
  | `(tactic| vstepE [$conv,*] at $h:ident) => `(tactic| set_option linter.unusedSimpArgs false in (
    simp only [$conv,*, interpreter, interpreter_param, interpreter_gen, interp_mcfg, interp_intrinsics,
    ITree.bind_eq, interp_bind, interp_state_bind, build_main_args, allocate_args, denote_vellvm, bind_bind, bind_ret_l, ITree.pure_eq,
    build_global_environment, allocate_declarations, allocate_block_addresses, allocate_globals, initialize_globals,
    Vellvm.Utils.ListUtil.loop_monad, Vellvm.Utils.ListUtil.map_monad, List.map, List.nil_append] at $h:ident
    simp (config := {decide := true}) only [$conv,*, 
-- trees
    ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l, bind_tau, bind_vis, interp_bind, interp_state_bind, interp_vis, interp_ret, interp_tau,
    interp_state_vis, interp_state_tau, interp_state_ret, unfold_trigger, bindH_ret, bindH_tau, bindH_vis,
    -- events
    alloca, store, gread, gwrite, allocate_declaration, allocate_block_address,
    -- handlers
    interp_intrinsics_h, case_, subevent, ReSum.resum, Vellvm.Semantics.Handlers.F_trigger, Vellvm.Semantics.Handlers.E_trigger, interp_vellvm_h, fused_memory, fused_global, on_mem, on_genv, handle_memory, handle_memoryM,
    handle_global_debug_eq, handle_global, stateT_bind_app, stateT_pure_app,
    -- memory
    allocate_dtyp, allocate_bytes, ite_false, allocate_bytes_with_pr, Allocate_bytes_with_pr, get_free_block, memS_bind_eq, memS_pure_eq, memS_bind_Mret, memS_bind_assoc,
    memM_interp_fresh_prov, memM_interp_next_key, store_size_dtyp, dtyp_alignment,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base,
    Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment, Vellvm.Semantics.Implementations.Sizeof.Dtyp_base_alignment,
    next_key_with_alignment, IM_greatest_key, initial_state, empty_memory_stack, memory_empty,
    empty, IM.empty, get_consecutive_ptrs, Vellvm.Semantics.Interfaces.IPtr.intptr_seq, lift, generate_poison_bytes, generate_num_poison_bytes,
    generate_num_poison_bytes_h, veval, vstr, EOU_bind_ret, EOU_pure_eq, add_block_to_stack, add_block, add_ptrs_to_frame, get_mem, upd_mem, app_mem, app_mem_stack, Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put,
    memS_bind_Mget, memS_bind_Mput, TreeMap_maxKey?_empty, Vellvm.Semantics.Handlers.Memory.pad_to, Vellvm.Semantics.Handlers.Memory.pad_amount, int_to_ptr,
    Vellvm.Utils.ListUtil.map_monad_acc, Vellvm.Utils.ListUtil.map_monad_acc.loop, ptr_byte_offset, alloc_size_dtyp, pad_to_align,
    write_dvalue, write_bytes, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes, Vellvm.Semantics.MemoryBytes.acc_dvalue_to_memory_bytes_h,
    Vellvm.Semantics.MemoryBytes.acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes, Vellvm.Semantics.MemoryBytes.acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop,
    Vellvm.Semantics.MemoryBytes.packed_vector_type, memM_interp,
    -- toplevel
    Vellvm.Utils.ListUtil.loop_monad, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic,
    -- maps
    Vellvm.Utils.IntMaps.add, add_all_index_acc, Std.TreeMap.maxKey?_insert, Option.elim, state_get_memory, add_all_to_frame, List.foldl, add_to_frame,
    Vellvm.Utils.IntMaps.IM.add, frame_empty, heap_empty, stateT_bind_eq, stateT_pure_eq,
    Vellvm.Syntax.CFG.mcfg_block_addresses, Vellvm.Syntax.CFG.block_block_addresses, List.flatMap, List.nodup, List.flatten, List.append_nil, List.nil_append,
    Vellvm.Syntax.CFG.term_block_addresses, Vellvm.Syntax.CFG.texps_block_addresses, Vellvm.Syntax.CFG.exp_block_addresses, Vellvm.Syntax.CFG.instr_block_addresses, List.map_nil, List.map_cons, List.flatMap_nil, List.flatMap_cons,
    address_one_function, address_one_library_function, Vellvm.Utils.ListUtil.map_monad, Vellvm.Semantics.Libraries.library_functions, List.filter, ptr_to_int,
    -- mcfg
    interp_mrec_bind, interp_mrec_ret, interp_mrec_tau, interp_mrec_vis_inl, interp_mrec_vis_inr,
    IP_of_list_cons, IP_of_list_nil, IM_find_add, IM_find_empty, IM.find, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, TreeMap_getElem?_empty, Vellvm.Semantics.Interfaces.IPtr.to_Z, lookup_eq_find, lookup_defn, ite_true, ite_false,
    Vellvm.Semantics.Attributes.check_callee, EOU_to_itree, Vellvm.Semantics.Attributes.check_cconv,
    Vellvm.Semantics.Attributes.apply_args_attrs, push_call_frame, combine_lists_varargs, mem_push, stack_push, pop_call_frame, mem_pop, stack_pop,
    Vellvm.Semantics.Attributes.check_call_return, Vellvm.Semantics.Attributes.apply_attrs, Vellvm.Semantics.Attributes.assert_attrs_dereferenceable,
    Vellvm.Utils.ListUtil.find_option, Function.comp_apply,
    -- frames
    mempush, Mempush, app_frame_stack, push_frame_stack, initial_frame, mempop, Mempop, get_frame, get_frame_stack, app_frame_stack_eob,
    get_framestack, pop_frame_stack, upd_frame_stack, free_frame_memory, free_byte, Vellvm.Utils.IntMaps.delete, Vellvm.Utils.IntMaps.IM.remove,
    fused_stack, on_ls, handle_stack, fused_local, handle_local_stack, handle_local_debug_eq, handle_local, update_locals_ref, upd_local_sf,
    -- varargs
    canonicalize_agg, agg_is_poison, dtyp_is_empty, fields_all_poison, dvalue_is_poison, List.all_cons, List.all_nil, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.or_true, Bool.false_or,
    Vellvm.Semantics.MemoryBytes.acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes, Vellvm.Utils.ListUtil.seq_map_monad_acc, Vellvm.Utils.ListUtil.seq_map_monad_acc_go,
    Vellvm.Utils.ListUtil.N_to_nat_safe, Vellvm.Utils.ListUtil.N.length, Vellvm.Utils.ListUtil.zip_acc, Vellvm.Utils.ListUtil.zip_acc_go, Function.comp,
    Vellvm.Semantics.MemoryBytes.acc_memory_bytes_of_dvalue_base, Vellvm.Semantics.MemoryBytes.accumulate_padding, Vellvm.Semantics.MemoryBytes.accumulate_padding_bytes,
    Vellvm.Utils.ListUtil.N.length_h,
    write_byte, Write_byte, read_byte_raw, read_byte_raw_mem, set_byte_raw, set_byte_raw_mem, ptr_provenance, access_allowed,
    run_exc_ret, run_exc_tau, run_exc_vis, vfind,  denote_ocfg_map, ITree.iter_step, ITree.iter_k_inl, ITree.iter_k_inr, denote_block, denote_phis, denote_code,
    denote_terminator, denote_exp', withCall, translate_ret, translate_tau, translate_vis, denote_exp, denote_int_syntax_as_int, exc_of_event,
    -- locals, phis, instructions
    denote_phi, Vellvm.Utils.Assoc.assoc, lwrite, lread, lookup_id, denote_instr, rmap_lookup_eq, rmap_add_eq, Prod.fst, Prod.snd,
    -- calls
    denote_call_args, denote_operand_bundles, Vellvm.Semantics.LLVMEvents.call, Vellvm.Semantics.Attributes.apply_attrs,
    Vellvm.Semantics.Attributes.check_call_result, Vellvm.Semantics.Attributes.apply_value_attrs, Vellvm.Semantics.Attributes.value_attrs_poison,
    Vellvm.Semantics.Attributes.value_attr_nofpclass, Vellvm.Semantics.Attributes.value_attr_range, Vellvm.Semantics.Attributes.value_attr_align,
    Vellvm.Semantics.Attributes.value_attr_nonnull, Vellvm.Semantics.Attributes.value_metadata_range, List.any_nil, List.any_cons] at $h:ident))

end Equiv.Sim

namespace Equiv.Sim.VInstr
/-- What `denote_vellvm` does with `@main`'s result. -/
def mainK (p : FusedS × (exc ⊕ dvalue)) : MCFGbot (Res dvalue) :=
  interp_mcfg (match p.2 with
    | .inl e => raiseLLVM e
    | .inr v => pure v) p.1

/-- Rewrite both parts of a `bind` under `TauTo`. -/
theorem tauTo_bind_k {E : Type → Type} {R S : Type} (t t' : itree E R) (K K' : R → itree E S)
    (h0 : t = t') (h : K = K') : TauTo (ITree.bind t K) (ITree.bind t' K') := h0 ▸ h ▸ TauTo.refl _

/-- `TauTo` is preserved by `bind`. -/
theorem TauTo.bind_left {E : Type → Type} {R S : Type} {t u : itree E R} (h : TauTo t u)
    (k : R → itree E S) : TauTo (ITree.bind t k) (ITree.bind u k) := by
  induction h with
  | refl => exact .refl _
  | tau _ ih => rw [bind_tau]; exact .tau ih

/-- Fold `interp_mcfg`. -/
theorem interp_mcfg_fold {R : Type} (t : MCFGtop R) (s : FusedS) :
    interp_state interp_vellvm_h (interp interp_intrinsics_h t) s = interp_mcfg t s := rfl

/-- `@main`'s arguments `(argc, argv)` for the argument list `["todo"]`. -/
def mainArgs (a : Vellvm.Semantics.Interfaces.Pointer.ptr) : List (dtyp × dvalue) :=
  [(DTYPE_Base (DTYPE_I 32), DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1))),
   (DTYPE_Base DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer a))]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`@main`'s entry**: see the module docstring. -/
theorem interpreter_main_entry (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
  (hq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
  (hg : q.m_globals = []) (hd : q.m_declarations = []) (hdefs : q.m_definitions = [df])
  (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = []) :
  ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (dt : dtyp) (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS),
   TauTo (interpreter [string.ofString "todo"] prog)
     (ITree.bind (interp_mcfg (denote_mcfg F dt fv a) s0) mainK) ∧ dt = DTYPE_Base (DTYPE_I 32)
   ∧ lookup_defn fv F = some (denote_function df) ∧ Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ()
   ∧ (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = []
   ∧ ∃ p, a = mainArgs p ∧ ∃ x aid, p = (x, some [aid]) := by
  generalize hX : interpreter [string.ofString "todo"] prog = X
  vstepE [hq, hg, hd, hdefs, hba, hn, allocate_arg, i8_array_of_string, i8] at hX
  erw [interp_mcfg_fold] at hX
  generalize hF : (Std.TreeMap.insert _ _ (denote_function df) : Vellvm.Utils.IntMaps.IntMap function_denotation) = F at hX
  generalize hs : ((_, ((_, _), _)) : FusedS) = s0 at hX
  generalize ha : ((_ :: _) : List (dtyp × dvalue)) = a at hX
  generalize hv : (DVALUE_Base (DVALUE_Pointer _) : dvalue) = fv at hX
  subst hX
  refine ⟨F, ?dt, fv, a, s0, ?h1, ?h0, ?h2, ?h3, ?h4, ?h5, ?h6⟩
  case h1 =>
    iterate 16 apply TauTo.tau
    refine tauTo_bind_k _ _ _ _ ?e1 ?e2
    case e1 => rfl
    case e2 =>
      funext p
      rcases p with ⟨s, e | v⟩
      · show _ = interp_mcfg (raiseLLVM e) s
        rfl
      · show _ = interp_mcfg (pure v) s
        rfl
  case h0 => rfl
  case h2 =>
    subst hv hF
    show (Std.TreeMap.empty.insert _ _ : Std.TreeMap IM.key function_denotation IM.cmp)[(_ : IM.key)]? = _
    rw [Std.TreeMap.getElem?_insert, TreeMap_getElem?_empty]
    rfl
  case h3 =>
    subst hv
    exact check_callee_ptr _ (by decide)
  case h4 =>
    subst hs
    exact ⟨_, rfl⟩
  case h5 =>
    subst hs
    rfl
  case h6 =>
    subst ha
    exact ⟨_, rfl, _, _, rfl⟩

/-- **A whole program**: if `@main`'s body returns `v` from any entry state satisfying the facts of
`interpreter_main_entry`, Vellvm observes `.fin {} (.ret v)`. -/
theorem obs_main (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
    (hq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
    (hg : q.m_globals = []) (hd : q.m_declarations = []) (hdefs : q.m_definitions = [df])
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args df).length = 2) (v : dvalue)
    (hbody : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s : FusedS) (p : Vellvm.Semantics.Interfaces.Pointer.ptr),
      (∃ fv, lookup_defn fv F = some (denote_function df)) →
      (∃ f0, s.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s.2.1.2 = [] →
      ∃ (s2 : FusedS) (f : Frame),
        (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
          TauTo (VRun (mcfg_ctx F) (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df)))
            (df_instrs df) (some (callVa s)))) K) (callSt s df (mainArgs p))) (VRun (mcfg_ctx F) (K (.inr v)) s2))
        ∧ s2.1.state_memory_stack.Memory_stack_frame_stack = .Snoc s.1.state_memory_stack.Memory_stack_frame_stack f
        ∧ s2.2.1.2 = s.2.1.1 :: s.2.1.2) :
    ObsV (interpreter [string.ofString "todo"] prog) (.fin {} (.ret v)) := by
  obtain ⟨F, dt, fv, a, s0, h1, hdt, hf, hchk, hfs0, hls0, p, hp, -⟩ :=
    interpreter_main_entry prog q df hq hg hd hdefs hn hba
  subst hdt hp
  obtain ⟨s2, f, hb, hfs, hls⟩ := hbody F s0 p ⟨fv, hf⟩ hfs0 hls0
  have hc : CallSpec (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs p)) s0 (.inr v) (retSt s0 s2 f) :=
    VRun_call F (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs p) df s0 s2 v f hf hchk hcc hra hpa hfa
      (by simp [mainArgs, hlen]) (fun K => hb K) hfs hls
  rw [ObsV_TauTo h1]
  have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs p)) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs p))) Ret) s0 := by
    rw [bind_ret_r]; rfl
  rw [he, ObsV_TauTo (TauTo.bind_left (hc Ret) _), VRun_ret, bind_ret_l]
  simp only [mainK, ITree.pure_eq, interp_mcfg, interp_intrinsics, interp_ret, interp_state_ret, ObsV_Ret, and_self]
end Equiv.Sim.VInstr
