import Equiv.Sim.VMem

/-!
# `vstep`: symbolic execution of `TopLevel.interpreter`

`vstep` rewrites `TopLevel.interpreter args prog` to its tree for a concrete program, node by node,
without evaluating the tree in the kernel: the ITree laws
(`Equiv/Sim/VLaws.lean`), the handlers' and memory model's laws (`Equiv/Sim/VMem.lean`), the
definitions of the denotation and of the handlers, and `veval`/`vstr`/`vfind`
(`Equiv/Sim/VEval.lean`) for the closed pure values met on the way.

The program must first be converted (`convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS
prog))`) to its `mcfg dtyp`, by a lemma passed as `vstep [conv]`: `typ_to_dtyp` is well-founded
recursion, which `simp` unfolds by its equation lemmas.

## The four `dsimproc`s (`Equiv/Sim/VEval.lean`)

All four are ordinary `dsimproc`s: each replaces a term by a definitionally equal one, found by
`Meta.reduce`/`whnf` at default transparency, and the kernel re-checks that equality when it
checks the proof. They use no native evaluation, `implemented_by` or `Lean.ofReduceBool`.

* `veval` reduces a closed pure term of a first-order data type (sizes, bytes, integers, keys,
  `EOU` results of `eval_iop`/`eval_icmp`) to its constructor value.
* `vstr` turns `string.ofString "…"` into its constructor term, which `Meta` cannot reduce through
  `String`'s runtime representation.
* `vfind` computes `RM.find k m` on a closed key and map (a function's block map). It is needed
  because `RM` has no `Std.TransCmp` instance, so the `TreeMap` lookup lemmas
  (`getElem?_insert`, …) do not apply to it, as they do to `IM`.
* `vwf` reduces a closed pure term of a first-order data type that mentions a function of
  `wfConsts` (`eval_gep`, the `Sizeof` functions, `eval_icmp` on pointers through
  `bit_sizeof_dtyp`). These are defined by well-founded recursion, or computed through one, so
  `veval`'s default transparency does not unfold them; `vwf` reduces at `.all`. The step is still
  definitional, and the kernel re-checks it.

## Coverage

The set covers the instructions (`ret`, `br`, `phi`, integer `add`/`mul`,
`icmp`, direct calls), floating-point `fadd`, `bitcast` and `zext` (D-0011), and `alloca`, `load`,
`store` and a load from freed memory (D-0001). The memory entries (D-0002..D-0009, D-0020, D-0026, D-0027) added:
* `getelementptr`, also on structs and arrays, through `vwf`;
* `alloca` with an element count;
* `ptrtoint`, `inttoptr`, and `icmp` on pointers;
* globals with initialisers, including a store to a `constant`;
* `main`'s `argc`/`argv`: the theorems use the argument list `[string.ofString "todo"]`, which is
  the argv of Vellvm in Lean and `vellvm -i`; `argv`'s allocations move the later addresses;
* load metadata (`!align`, `!noundef`) and parameter attributes;
* external declarations (`List.cons_append`; the conversion needs `userdecl_defined_in` and
  `List.any`);
* `malloc` and `free` (the heap: `handle_intrinsicM`, `Malloc_bytes_with_pr`, `Free`);
* named types (`%s`) in the conversion: see `Equiv/Differences/Vellvm/D0027.lean`.
It grows with the instructions met.

## How to prove a Vellvm side

For a difference entry `D-NNNN`, copy `Equiv/Sim/Examples/D0011.lean` (a returned value) or
`Equiv/Sim/Examples/D0001.lean` (undefined behaviour), then:

1. **Transcribe the AST.** Get it with `vellvm -print-ast` (it is
  ) and write it as `def DNNNN : ll_toplevel_entities`, keeping
   the `METADATA_File_info` positions. Coq's `(n)%Z` is `n`, `Name "x"` is `nm "x"`,
   `EXP_Ident (ID_Local (Name "x"))` is `loc "x"` and `None` is `none`. Check it with
   `lake env lean`.
2. **State the converted `mcfg`.** Print it with a scratch file outside `Equiv/`:
   `have h : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS DNNNN)) = (the same) := rfl`,
   then `conv at h => rhs; simp [<conv_D0011's list>]` and `trace_state`. Paste the right-hand
   side as the statement of `conv_DNNNN`, proved by the same `simp` under
   `set_option maxRecDepth 100000 in`.
3. **Run `vstep`.** Under `set_option maxRecDepth 200000 in` (D0003's `obs_` needs the full
   200000). The default heartbeats are
   enough for all but D0027, whose global initialiser needs `set_option maxHeartbeats 1000000 in`
   as well; raise heartbeats when `vstep` reports a timeout, not before:
   `theorem obs_DNNNN : ObsV (interpreter [string.ofString "todo"] DNNNN) (.fin {} e) := by vstep [conv_DNNNN]; simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]`.
   The argument list `["todo"]` is the one Vellvm in Lean and `vellvm -i` pass, so a program whose
   `main` takes `argc`/`argv` sees the same addresses; with `[]`, D-0020 returns 28, not 44.
   Read the end `e` from Vellvm in Lean (`--source X.ll X.v.ast`) first: `.ret v`, `.ub`, ….
4. **If a node is left over**, replace the closing `simp only` by `trace_state; sorry` and look
   at the first non-`Tau` node, with `set_option pp.deepTerms false` and
   `set_option pp.fullNames true`. Typical leftovers, and what to add (to `vstep`'s set in this
   file, or as an extra `vstep [conv, lemma]` argument while experimenting):
   * an event wrapper (`load`, `store`, `alloca`, `raiseUB`, …): its definition;
   * a `memM`/`memS` function (`read_bytes`, `Read_byte`, …): its definition, and
     `memS_bind`/`memM_interp` of the constructor reached (`VMem.lean`);
   * a closed pure value that is not a constructor: add its type to `evalTypes` in
     `VEval.lean`, so that `veval` reduces it;
   * a well-founded function (`memory_bytes_to_dvalue`, `typ_to_dtyp`, …): its generated
     equation `f.eq_1`, through an `abbrev` alias as above;
   * a map lookup: `IM` uses the `TreeMap` lemmas (`getElem?_insert`, `getElem?_erase`), and `RM`
     uses `vfind`;
   * a new kind of end node: an `ObsV_…` lemma in `VLaws.lean`, in the style of `ObsV_Vis_UB`.
   * UB raised by the denotation itself (`br` on poison, D-0010) is a `fused_trigger` node:
     `unfold fused_trigger` then `simp only [ITree.bind_eq, bind_vis, bind_ret_l, unfold_trigger,
     subevent, ReSum.resum]` exposes the `ThrowUB` event for `ObsV_Vis_UB`.
   * a huge literal that `vstep` would unfold (an `alloca` of `2^64 - 1` elements, whose byte
     list `allocate_dtyp` builds with `repeatN`): hold it opaque. Define an `@[irreducible] def`
     for the call with the literal written out (`bigAlloc dt a := allocate_dtyp dt (Npos …) a`),
     prove `big_eq : allocate_dtyp dt (Npos …) a = bigAlloc dt a` by `unfold bigAlloc; rfl`, run
     `vstep [↓ big_eq, conv_DNNNN]` so the call is folded before it is unfolded, then rewrite the
     stuck node with a run lemma stated on the opaque name (`bigAlloc_run`, a corollary of
     `VAlloc.allocate_dtyp_run` in `VMem.lean`) using `erw` (plain `rw` fails: the instance arguments
     match only up to reducible unfolding), and continue with `vstep`. See
     `Equiv/Differences/Vellvm/D0036.lean`. When the literal is large but not
     prohibitive, `vstep (maxSteps := n)` is the simpler alternative.
   Never unfold by modifying `Vellvm/` or `ITree/`: if an equation cannot be derived, report it.
5. **Check and measure.** Run `#print axioms obs_DNNNN` (only `propext`, `Classical.choice` and
   `Quot.sound` are allowed), and `set_option profiler true` for the simp and kernel times.
   Then import the file in `Equiv.lean`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Sim

namespace Equiv.Sim

/-- `memory_bytes_to_dvalue` at a base type: its generated equation `eq_1` (the definition is
well-founded, so it does not unfold by `rfl`). An alias, because a quoted name in `vstep`'s macro
does not realise the reserved name `eq_1`. -/
abbrev memory_bytes_to_dvalue_base_eq := @Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.eq_1

/-- `Bit_sizeof_dtyp` at a base type: its generated equation (well-founded, as above). -/
abbrev Bit_sizeof_dtyp_base_eq := @Vellvm.Semantics.Implementations.Sizeof.Bit_sizeof_dtyp.eq_1

/-- `vstep [conv]`: rewrite `TopLevel.interpreter args prog` to its tree, where `conv` states the
converted `mcfg` of `prog`. -/
syntax (name := vstepTac) "vstep" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
/-- `vstep (maxSteps := n) [conv]`: `vstep` with `n` as the second simp's step bound (the default
is 4000000; a longer program may need more). -/
syntax (name := vstepTacB) "vstep" " (" &"maxSteps" " := " num ")" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

set_option maxRecDepth 10000 in
macro_rules
  | `(tactic| vstep [$conv,*]) => `(tactic| vstep (maxSteps := 4000000) [$conv,*])
  | `(tactic| vstep (maxSteps := $n) [$conv,*]) => `(tactic| set_option linter.unusedSimpArgs false in (
    simp only [$conv,*, interpreter, interpreter_param, interpreter_gen, interp_mcfg, interp_intrinsics,
    ITree.bind_eq, interp_bind, interp_state_bind, build_main_args, allocate_args, denote_vellvm, bind_bind, bind_ret_l, ITree.pure_eq,
    build_global_environment, allocate_declarations, allocate_block_addresses, allocate_globals, initialize_globals,
    Vellvm.Utils.ListUtil.loop_monad, Vellvm.Utils.ListUtil.map_monad, List.map, List.nil_append, List.cons_append]
    simp (config := {decide := true, maxSteps := $n}) only [$conv,*,
-- trees
    ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l, bind_tau, bind_vis, interp_bind, interp_state_bind, interp_vis, interp_ret, interp_tau,
    interp_state_vis, interp_state_tau, interp_state_ret, unfold_trigger, bindH_ret, bindH_tau, bindH_vis,
    -- events
    alloca, Vellvm.Semantics.LLVMEvents.load, store, gread, gwrite, allocate_declaration, allocate_block_address,
    -- handlers
    interp_intrinsics_h, case_, subevent, ReSum.resum, Vellvm.Semantics.Handlers.F_trigger, Vellvm.Semantics.Handlers.E_trigger, interp_vellvm_h, fused_memory, fused_global, on_mem, on_genv, handle_memory, handle_memoryM,
    handle_global_debug_eq, handle_global, stateT_bind_app, stateT_pure_app,
    -- memory
    allocate_dtyp, allocate_bytes, ite_false, allocate_bytes_with_pr, Allocate_bytes_with_pr, get_free_block, memS_bind_eq, memS_pure_eq, memS_map_eq, memS_bind_Mret, vbindRet, memS_bind_assoc,
    memM_interp_fresh_prov, memM_interp_next_key, store_size_dtyp, dtyp_alignment,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base,
    Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment, Vellvm.Semantics.Implementations.Sizeof.Dtyp_base_alignment,
    next_key_with_alignment, IM_greatest_key, initial_state, empty_memory_stack, memory_empty,
    empty, IM.empty, get_consecutive_ptrs, Vellvm.Semantics.Interfaces.IPtr.intptr_seq, lift, generate_poison_bytes, generate_num_poison_bytes,
    generate_num_poison_bytes_h, veval, vwf, vstr, EOU_bind_ret, EOU_pure_eq, add_block_to_stack, add_block, add_ptrs_to_frame, get_mem, upd_mem, app_mem, app_mem_stack, Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put,
    memS_bind_Mget, memS_bind_Mput, TreeMap_maxKey?_empty, Vellvm.Semantics.Handlers.Memory.pad_to, Vellvm.Semantics.Handlers.Memory.pad_amount, int_to_ptr,
    Vellvm.Utils.ListUtil.map_monad_acc, Vellvm.Utils.ListUtil.map_monad_acc.loop, ptr_byte_offset, alloc_size_dtyp, pad_to_align,
    write_dvalue, write_bytes, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes, Vellvm.Semantics.MemoryBytes.acc_dvalue_to_memory_bytes_h,
    Vellvm.Semantics.MemoryBytes.acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes, Vellvm.Semantics.MemoryBytes.acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop,
    Vellvm.Semantics.MemoryBytes.packed_vector_type, memM_interp,
    -- intrinsics with a memory effect: `malloc`, `free` (heap blocks)
    Vellvm.Semantics.LLVMEvents.intrinsic, Vellvm.Semantics.Handlers.Intrinsics.handle_intrinsics, Vellvm.Semantics.IntrinsicsDefinitions.named_intrinsic_semantics, Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_semantics, fused_intrinsic, Vellvm.Semantics.Handlers.Memory.handle_intrinsic, Vellvm.Semantics.Implementations.Memory.handle_intrinsicM, Vellvm.Semantics.Implementations.Memory.handle_malloc, Vellvm.Semantics.Implementations.Memory.handle_free, Vellvm.Semantics.Implementations.Memory.malloc_bytes, Vellvm.Semantics.Implementations.Memory.Malloc_bytes_with_pr, Vellvm.Semantics.Implementations.Memory.add_block_to_heap, Vellvm.Semantics.Implementations.Memory.add_ptrs_to_heap, Vellvm.Semantics.Implementations.Memory.app_heap, Vellvm.Semantics.Implementations.Memory.get_heap, Vellvm.Semantics.Implementations.Memory.upd_heap, Vellvm.Semantics.Implementations.Memory.Free, Vellvm.Semantics.Implementations.Memory.free_block_memory, Vellvm.Utils.IntMaps.lookup, Vellvm.Utils.IntMaps.delete, Vellvm.Semantics.Interfaces.Memory.malloc_bytes_with_pr, Vellvm.Semantics.Interfaces.Memory.free, Vellvm.Semantics.Implementations.Memory.add_all_to_heap, Vellvm.Semantics.Implementations.Memory.add_all_to_heap', Vellvm.Semantics.Implementations.Memory.add_to_heap, Vellvm.Semantics.Implementations.Memory.assert_inttoptr_types_ok,
    -- toplevel
    Vellvm.Utils.ListUtil.loop_monad, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic,
    -- maps
    Vellvm.Utils.IntMaps.add, add_all_index_acc, Std.TreeMap.maxKey?_insert, Option.elim, state_get_memory, add_all_to_frame, List.foldl, add_to_frame,
    Vellvm.Utils.IntMaps.IM.add, frame_empty, heap_empty, stateT_bind_eq, stateT_pure_eq,
    Vellvm.Syntax.CFG.mcfg_block_addresses, Vellvm.Syntax.CFG.block_block_addresses, List.flatMap, List.nodup, List.flatten, List.append_nil, List.nil_append, List.cons_append,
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
    Vellvm.Semantics.LLVMEvents.conv, convert_impure, convert_impure_base, Vellvm.Semantics.Operations.Conversion.get_base_conversion_type,
    coerce_integer_to_int, Vellvm.Semantics.Operations.Conversion.convert,
    -- loads: metadata checks after the load, and `memS_bind` itself when its first argument is
    -- only reached by `match` reduction (a read through `read_byte_raw_mem`)
    Vellvm.Semantics.Attributes.assert_load_dereferenceable, load_metadata_dereferenceable, load_metadata_attrs,
    load_metadata_attr, metadata_range, Vellvm.Semantics.Interfaces.Memory.memS_bind,
    -- an event the handlers re-trigger (a `raiseUB` of the denotation)
    fused_trigger,
    -- globals
    allocate_global, initialize_global,
    -- an `alloca` with an element count
    ann_num_elements, dvalue_to_dvalue_base, dvalue_base_int_unsigned,
    -- `main`'s arguments (the driver's argv `["todo"]`)
    allocate_arg, i8, i8_array_of_string, string.length, string.list_ascii_of_string, ascii.N_of_ascii, memory_bytes_to_dvalue_base_eq,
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

end Equiv.Sim
