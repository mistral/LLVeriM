import Equiv.Whole.E3Examples

/-!
# The Vellvm side of D-0050

`differences/D-0050.ll`: `%p = alloca {i8}` without `align`, `store i8 5` at `align 1`, then
`load i8, ptr %p, align 8`. Vellvm gives the `alloca` the struct's preferred alignment, the maximum
of its fields' (`i8`: 1), and places it at address 44, so `assert_alignment` fails on the `align 8`
load: UB "Load with overestimated alignment.", as the `.vellvm-i.json` beside it records.

The control `explicit_align8_ctl.ll` is the same text with
`alloca {i8}, align 8`: the load succeeds and `@main` returns `i32 5` (the mutation's other side).

The programs are Vellvm's own parses (`vellvm -print-ast`), read by
`vellvm_ast%`/`vellvm_prog%`. The proofs are symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`).
-/

namespace Equiv.Differences.Vellvm.D0050
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option linter.unusedSimpArgs false
@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

@[local simp] theorem t2d_Struct_i8 (env) :
    typ_to_dtyp env (TYPE_Struct [TYPE_I 8]) = DTYPE_Struct false [DTYPE_Base (DTYPE_I 8)] := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, Vellvm.Utils.ListUtil.map_In]

/-- D-0050.ll, Vellvm's parse. -/
def d50P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0050.v.ast"
def d50V : VProg := vellvm_prog% "differences/D-0050.v.ast"
/-- The control `explicit_align8_ctl.ll`, Vellvm's parse. -/
def d50cP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0050/explicit_align8_ctl.v.ast"
def d50cV : VProg := vellvm_prog% "fixtures/d0050/explicit_align8_ctl.v.ast"

set_option maxRecDepth 10000 in
theorem lower_d50 : lower d50P = d50V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d50P, d50V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 10000 in
theorem lower_d50c : lower d50cP = d50cV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d50cP, d50cV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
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
/-- **D-0050, Vellvm side**: the `align 8` load of the 1-aligned `alloca {i8}` is UB. -/
theorem obs_D0050 : ObsV (runV d50P) (.fin {} .ub) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d50P] []))) = d50V from lower_d50, d50V]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **The control** (`alloca {i8}, align 8`): the same load succeeds and `@main` returns `i32 5`. -/
theorem obs_D0050_ctl : ObsV (runV d50cP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [d50cP] []))) = d50cV from lower_d50c, d50cV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]

end Equiv.Differences.Vellvm.D0050
