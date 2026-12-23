import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0032

`differences/D-0032.ll`: the callee frees the object of its `ptr nofreeobj` argument
through another pointer. Vellvm ignores `nofreeobj` (syntax only), so `main` returns `i32 7`. `D0032` is `differences/D-0032.ll` (from `vellvm -print-ast`, mechanically
transcribed), with its source positions. The proof is symbolic execution: no kernel
evaluation of the tree.

`vstep` stops at the first `malloc`: the `intrinsic` event (`LLVMEvents.intrinsic`), its handler
(`fused_intrinsic`, `handle_intrinsicM`, `handle_malloc`, `handle_free`) and the heap functions are
not in its set, and its first `simp` (the toplevel unfolding) fails with "no progress" when called
again. So this file defines a local copy, `vstepx`, identical except that the extra lemmas also go
to the second `simp` and the first one is under `try`; the extra lemmas are the malloc/free path
and three projection lemmas of `add_to_heap` (whose `match` on the structure `simp` does not
reduce). These are candidates for `VTactic.lean`.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

open Vellvm.Syntax.LLVMAst.instr Vellvm.Syntax.LLVMAst.exp Vellvm.Syntax.LLVMAst.terminator Vellvm.Syntax.LLVMAst.metadata Vellvm.Syntax.LLVMAst.toplevel_entity Vellvm.Syntax.LLVMAst.instr_id Vellvm.Syntax.LLVMAst.conversion_type
namespace Equiv.Sim.Examples.D0032
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `differences/D-0032.ll`. -/
def D0032 : ll_toplevel_entities :=
 [(TLE_Declaration (mk_declaration (Name (string.ofString "malloc")) (TYPE_Function ((TYPE_Pointer none))
        [(TYPE_I 64)] false) ([], [[]]) [] [])),(TLE_Declaration (mk_declaration (Name (string.ofString "free")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "nofreeobj_frees_other")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none), (TYPE_Pointer none)] false) ([], [[PARAMATTR_Nofreeobj], []]) [] []) [(Name (string.ofString "p")), (Name (string.ofString "q"))] ((mk_block (Anon (0)) [] [(((IVoid (0)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "free"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "q"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0032.ll") (7) (62) (8) (25)))])] (((IVoid (1)), TERM_Ret_void), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0032.ll") (9) (2) (9) (10)))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0032.ll") (13) (6) (13) (30)))]), (((IVoid (0)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "nofreeobj_frees_other"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), []), (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0032.ll") (13) (30) (14) (50)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D7 Decimal.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0032.ll") (15) (2) (15) (11)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0032 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0032)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "malloc"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] },
          { dc_name := Name (string.ofString "free"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], [[]]),
            dc_attrs := [], dc_annotations := [] }],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "nofreeobj_frees_other"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], [[PARAMATTR_Nofreeobj], []]), dc_attrs := [], dc_annotations := [] },
            df_args := [Name (string.ofString "p"), Name (string.ofString "q")],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IVoid 0,
                              INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "free"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "q")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0032.ll", start_line := 7,
                                  start_col := 62, end_line := 8, end_col := 25 }])],
                      blk_term :=
                        ((IVoid 1, TERM_Ret_void),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0032.ll", start_line := 9,
                                start_col := 2, end_line := 9, end_col := 10 }]),
                      blk_comments := none }],
                args := [Name (string.ofString "p"), Name (string.ofString "q")] } },
          {
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "p")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0032.ll", start_line := 13,
                                  start_col := 6, end_line := 13, end_col := 30 }]),
                          ((IVoid 0,
                              INSTR_Call
                                (DTYPE_Base DTYPE_Void,
                                  EXP_Ident (ID_Global (Name (string.ofString "nofreeobj_frees_other"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), []),
                                  ((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0032.ll", start_line := 13,
                                  start_col := 30, end_line := 14, end_col := 50 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0032.ll", start_line := 15,
                                start_col := 2, end_line := 15, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] } := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0032, nm, int, loc, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata, userdecl_defined_in]

section
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local

/-- `add_to_heap`'s projections (its `match` on the structure does not reduce under `simp`). -/
theorem add_to_heap_memory {Pa : Vellvm.Semantics.Interfaces.Params.Params} (m) (root p) :
    (@Vellvm.Semantics.Implementations.Memory.add_to_heap Pa m root p).Memory_stack_memory =
    m.Memory_stack_memory := by cases m; rfl

theorem add_to_heap_frame_stack {Pa : Vellvm.Semantics.Interfaces.Params.Params} (m) (root p) :
    (@Vellvm.Semantics.Implementations.Memory.add_to_heap Pa m root p).Memory_stack_frame_stack =
    m.Memory_stack_frame_stack := by cases m; rfl

theorem add_to_heap_heap {Pa : Vellvm.Semantics.Interfaces.Params.Params} (m) (root p) :
    (@Vellvm.Semantics.Implementations.Memory.add_to_heap Pa m root p).Memory_stack_heap =
    Vellvm.Utils.IntMaps.add_with (@Vellvm.Semantics.Interfaces.Pointer.PI.ptr_to_int Pa.PROV Pa.PTR Pa.P2I root) p
        (fun q => [q]) List.cons m.Memory_stack_heap := by cases m; rfl

/-- A local variant of `vstep` (`Equiv/Sim/VTactic.lean`): the extra lemmas also go to the second
`simp`, and the first `simp` may make no progress, so that it can be called again after the
`intrinsic` events (malloc, free) appear. -/
syntax (name := vstepxTac) "vstepx" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

set_option maxRecDepth 10000 in
macro_rules
  | `(tactic| vstepx [$conv,*]) => `(tactic| set_option linter.unusedSimpArgs false in (
    (try simp only [$conv,*, interpreter, interpreter_param, interpreter_gen, interp_mcfg, interp_intrinsics,
    ITree.bind_eq, interp_bind, interp_state_bind, build_main_args, allocate_args, denote_vellvm, bind_bind, bind_ret_l, ITree.pure_eq,
    build_global_environment, allocate_declarations, allocate_block_addresses, allocate_globals, initialize_globals,
    Vellvm.Utils.ListUtil.loop_monad, Vellvm.Utils.ListUtil.map_monad, List.map, List.nil_append])
    simp (config := {decide := true}) only [$conv,*,
-- trees
    ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l, bind_tau, bind_vis, interp_bind, interp_state_bind, interp_vis, interp_ret, interp_tau,
    interp_state_vis, interp_state_tau, interp_state_ret, unfold_trigger, bindH_ret, bindH_tau, bindH_vis,
    -- events
    alloca, Vellvm.Semantics.LLVMEvents.load, store, gread, gwrite, allocate_declaration, allocate_block_address,
    -- handlers
    interp_intrinsics_h, case_, subevent, ReSum.resum, Vellvm.Semantics.Handlers.F_trigger, Vellvm.Semantics.Handlers.E_trigger, interp_vellvm_h, fused_memory, fused_global, on_mem, on_genv, handle_memory, handle_memoryM,
    handle_global_debug_eq, handle_global, stateT_bind_app, stateT_pure_app,
    -- memory
    allocate_dtyp, allocate_bytes, ite_false, allocate_bytes_with_pr, Allocate_bytes_with_pr, get_free_block, memS_bind_eq, memS_pure_eq, memS_bind_Mret, vbindRet, memS_bind_assoc,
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
    denote_mcfg, unfold_mrec, interp_mrec_bind, interp_mrec_ret, interp_mrec_tau, interp_mrec_vis_inl, interp_mrec_vis_inr,
    IP_of_list_cons, IP_of_list_nil, IM_find_add, IM_find_empty, IM.find, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, TreeMap_getElem?_empty, Vellvm.Semantics.Interfaces.IPtr.to_Z, lookup_eq_find, lookup_defn, ite_true, ite_false,
    Vellvm.Semantics.Attributes.check_callee, EOU_to_itree, denote_function, Vellvm.Semantics.Attributes.check_cconv,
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
    read_dvalue, read_bytes, read_byte, Read_byte, mub, Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', Std.TreeMap.getElem?_erase, memS_bind_Mub, memS_bind_Moom, memS_bind_Merr,
    write_byte, Write_byte, read_byte_raw, read_byte_raw_mem, set_byte_raw, set_byte_raw_mem, ptr_provenance, access_allowed,
    run_exc_ret, run_exc_tau, run_exc_vis, vfind, denote_cfg_map, denote_ocfg_map, ITree.iter_step, ITree.iter_k_inl, ITree.iter_k_inr, denote_block, denote_phis, denote_code,
    denote_terminator, denote_exp', withCall, translate_ret, translate_tau, translate_vis, denote_exp, denote_int_syntax_as_int, exc_of_event,
    -- conversions (a bitcast goes through the bytes; `memory_bytes_to_dvalue` is well-founded: its equation)
    Vellvm.Semantics.Operations.Conversion.convert, memory_bytes_to_dvalue_base_eq,
    Vellvm.Semantics.Implementations.Sizeof.Bit_sizeof_dtyp_base, Bit_sizeof_dtyp_base_eq, bit_sizeof_dtyp,
    -- locals, phis, instructions
    denote_phi, Vellvm.Utils.Assoc.assoc, lwrite, lread, lookup_id, denote_instr, rmap_lookup_eq, rmap_add_eq, Prod.fst, Prod.snd,
    -- calls
    denote_call_args, denote_operand_bundles, Vellvm.Semantics.LLVMEvents.call, Vellvm.Semantics.Attributes.apply_attrs,
    Vellvm.Semantics.Attributes.check_call_result, Vellvm.Semantics.Attributes.apply_value_attrs, Vellvm.Semantics.Attributes.value_attrs_poison,
    Vellvm.Semantics.Attributes.value_attr_nofpclass, Vellvm.Semantics.Attributes.value_attr_range, Vellvm.Semantics.Attributes.value_attr_align,
    Vellvm.Semantics.Attributes.value_attr_nonnull, Vellvm.Semantics.Attributes.value_metadata_range, List.any_nil, List.any_cons,
    -- loads
    Vellvm.Semantics.Attributes.assert_load_dereferenceable, Vellvm.Syntax.LLVMAst.load_metadata_dereferenceable]))

end

set_option maxRecDepth 200000 in
/-- **D-0032, Vellvm side**: Vellvm's run of `differences/D-0032.ll` returns `DVALUE_I 32 (Integers.repr 32 7)`. -/
theorem obs_D0032 : ObsV (interpreter [] D0032) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))) := by
  vstepx [conv_D0032, List.cons_append,
    Vellvm.Semantics.LLVMEvents.intrinsic,
    fused_intrinsic,
    Vellvm.Semantics.Handlers.Memory.handle_intrinsic,
    Vellvm.Semantics.Implementations.Memory.handle_intrinsicM,
    Vellvm.Semantics.Implementations.Memory.handle_malloc,
    Vellvm.Semantics.Implementations.Memory.handle_free,
    Vellvm.Semantics.Implementations.Memory.malloc_bytes,
    Vellvm.Semantics.Implementations.Memory.Malloc_bytes_with_pr,
    Vellvm.Semantics.Implementations.Memory.add_block_to_heap,
    Vellvm.Semantics.Implementations.Memory.add_ptrs_to_heap,
    Vellvm.Semantics.Implementations.Memory.get_heap,
    Vellvm.Semantics.Implementations.Memory.app_heap,
    Vellvm.Semantics.Implementations.Memory.upd_heap,
    Vellvm.Semantics.Implementations.Memory.Free,
    Vellvm.Semantics.Implementations.Memory.free_block_memory,
    Vellvm.Semantics.Implementations.Memory.NONE,
    Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic,
    Vellvm.Semantics.IntrinsicsDefinitions.strip_prefix,
    Vellvm.Semantics.IntrinsicsDefinitions.named_intrinsic_semantics,
    Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_semantics,
    Vellvm.Semantics.Handlers.Intrinsics.handle_intrinsics,
    Vellvm.Semantics.DynamicValues.dvalue_to_dvalue_base,
    Vellvm.Semantics.Interfaces.Memory.malloc_bytes_with_pr,
    Vellvm.Semantics.Interfaces.Memory.free,
    Vellvm.Semantics.Implementations.Memory.add_all_to_heap,
    Vellvm.Semantics.Implementations.Memory.add_all_to_heap',
    add_to_heap_memory, add_to_heap_frame_stack, add_to_heap_heap,
    Vellvm.Utils.IntMaps.add_with]
  simp only [ObsV_Tau, ObsV_Ret, and_self]


end Equiv.Sim.Examples.D0032
