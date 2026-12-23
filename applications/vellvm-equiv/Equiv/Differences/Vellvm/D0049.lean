import Equiv.Whole.ExamplesRunCommon
import Equiv.Differences.Vellvm.D0051

/-!
# The Vellvm side of D-0049

`differences/D-0049.ll`: `@s = global [2 x i8] c"A\00"`, `store i8 poison, ptr @s`, then
`call i32 @puts(ptr @s)` and `ret i32 0`. Vellvm's `puts_denotation` reads the string with
`i8_str_index` (`Vellvm/Semantics/Libraries.lean:79-85`), which `raise`s on the poison byte: a
`FailureE` event, so no claim (`noClaim .vFailure`). That matches the `.vellvm-i.json` beside the
program ("i8_str_index failed with non-DVALUE_I8 poison", exit 2).

The control `puts_global_ok.ll` stores `i8 66` instead:
`puts` prints `B\n` and `@main` returns `i32 0`. That is the mutation's other side.

Both programs are Vellvm's own parses (`vellvm -print-ast`), read by
`vellvm_ast%`/`vellvm_prog%`. The proofs are symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`),
with the library denotations unfolded as in `ExamplesRunF4.obs_F4_puts`.
-/

namespace Equiv.Differences.Vellvm.D0049
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret pos_eq_dec_self)
open Equiv.Differences.Vellvm.D0051 (ObsV_Vis_Failure)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.pos_eq_dec_self
set_option linter.unusedSimpArgs false

/-- D-0049.ll, Vellvm's parse. -/
def d49P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0049.v.ast"
def d49V : VProg := vellvm_prog% "differences/D-0049.v.ast"
/-- The control `puts_global_ok.ll`, Vellvm's parse. -/
def d49cP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0049/puts_global_ok.v.ast"
def d49cV : VProg := vellvm_prog% "fixtures/d0049/puts_global_ok.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d49 : lower d49P = d49V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d49P) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs d49P) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d49P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, d49P, d49V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 10000 in
theorem lower_d49c : lower d49cP = d49cV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d49cP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs d49cP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d49cP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, d49cP, d49cV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **D-0049, Vellvm side**: `puts` reads the poison byte and `i8_str_index` raises, so Vellvm makes
no claim. -/
theorem obs_D0049 : ObsV (runV d49P) (.fin {} (.noClaim .vFailure)) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d49P] []))) = d49V from lower_d49, d49V, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind,
    Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ObsV_Vis_Failure, and_self]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **The control** (`store i8 66`): `puts` prints `B\n` and `@main` returns `i32 0`. -/
theorem obs_D0049_ctl : ObsV (runV d49cP) (.fin { out := [66, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d49cP] []))) = d49cV from lower_d49c, d49cV, vagg,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    Vellvm.Semantics.Libraries.putchar_denotation, Vellvm.Semantics.Libraries.puts_denotation,
    Vellvm.Semantics.Libraries.i8_str_index, Vellvm.Semantics.LLVMEvents.io_stdout, pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, ExamplesRunCommon.ObsV_Vis_stdout, V.bytes, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, and_self, and_true]

end Equiv.Differences.Vellvm.D0049
