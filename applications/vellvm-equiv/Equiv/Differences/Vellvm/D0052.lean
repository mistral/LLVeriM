import Equiv.Whole.ExamplesRunCommon
import Equiv.Differences.Vellvm.D0051

/-!
# The Vellvm side of D-0052

`differences/D-0052.ll`: `define i32 @puts(ptr %x) { ret i32 7 }`, and `@main` returns
`call i32 @puts(ptr null)`. Vellvm binds its library denotations only to declarations
(`library_functions` filters `_LIBRARIES` by `m_declarations`, `Vellvm/Semantics/Libraries.lean:138-159`),
so the call runs the module's body: `@main` returns `i32 7`, as the `.vellvm-i.json` beside the
program records.

The control `puts_i32_ctl.ll` defines `@puts(i32)`, a
prototype that is not C's, and returns its argument 1; the program `puts_nobuiltin.ll` is the
reproducer with a `nobuiltin` call site, and returns `i32 7`. Both match their recorded runs.

The programs are Vellvm's own parses (`vellvm -print-ast`), read by
`vellvm_ast%`/`vellvm_prog%`. The proofs are symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`).
-/

namespace Equiv.Differences.Vellvm.D0052
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret pos_eq_dec_self)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.pos_eq_dec_self
set_option linter.unusedSimpArgs false

/-- D-0052.ll, Vellvm's parse. -/
def d52P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0052.v.ast"
def d52V : VProg := vellvm_prog% "differences/D-0052.v.ast"
/-- The control `puts_i32_ctl.ll`, Vellvm's parse. -/
def d52cP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0052/puts_i32_ctl.v.ast"
def d52cV : VProg := vellvm_prog% "fixtures/d0052/puts_i32_ctl.v.ast"
/-- `puts_nobuiltin.ll`, Vellvm's parse. -/
def d52nP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0052/puts_nobuiltin.v.ast"
def d52nV : VProg := vellvm_prog% "fixtures/d0052/puts_nobuiltin.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d52 : lower d52P = d52V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d52P) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs d52P) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d52P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, d52P, d52V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **D-0052, Vellvm side**: the call runs the module's `@puts`, so `@main` returns `i32 7`. -/
theorem obs_D0052 : ObsV (runV d52P) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d52P] []))) = d52V from lower_d52, d52V,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

set_option maxRecDepth 10000 in
theorem lower_d52c : lower d52cP = d52cV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d52cP) = some ([], [[], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs d52cP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d52cP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, d52cP, d52cV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **The control** (`@puts(i32)`, not C's prototype): the body returns its argument, `i32 1`. -/
theorem obs_D0052_ctl : ObsV (runV d52cP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d52cP] []))) = d52cV from lower_d52c, d52cV,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

set_option maxRecDepth 10000 in
theorem lower_d52n : lower d52nP = d52nV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs d52nP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs d52nP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs d52nP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, d52nP, d52nV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
  all_goals rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **`puts_nobuiltin.ll`** (the call site `nobuiltin`): the body runs, `i32 7`. -/
theorem obs_D0052_nobuiltin : ObsV (runV d52nP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d52nP] []))) = d52nV from lower_d52n, d52nV,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0052
