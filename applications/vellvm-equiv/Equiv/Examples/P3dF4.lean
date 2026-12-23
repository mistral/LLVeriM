import Equiv.Corr.FragmentExamples
import Equiv.Obs
import Equiv.FragmentXMono

/-!
# Corpus pairs for the whole-program theorems

Each pair is a program of
level F4 (in F4 or F4fr, not in F3fr): a corpus dump new at the level,
or a pinned program of `data/p3d-programs/F4/` with Vellvm's own dump, whose module LLVM2Lean's
front end gives (`ll_file%`), such that
`CorrP` holds (`corrP_<name>`), the whole values of the two runs agree (the differential runs,
harness), and
Vellvm's run is short. `<name>Obs` is Vellvm's observation of the run, as data: the theorems about
the runs are not here (`Equiv.Whole`). Everything is checked by `decide +kernel` or `simp`, with no
evaluation by compiled code.
-/

namespace Equiv.Examples.P3dF4

open Equiv Equiv.Corr Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

set_option linter.unusedSimpArgs false

theorem map_In_const {A B : Type} (l : List A) (f : A → B) :
    Vellvm.Utils.ListUtil.map_In l (fun t _ => f t) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Vellvm.Utils.ListUtil.map_In, ih]
@[local simp] theorem typ_to_dtyp_Array (env) (n t) :
    typ_to_dtyp env (TYPE_Array n t) = DTYPE_Array false n (typ_to_dtyp env t) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Struct (env) (fs) :
    typ_to_dtyp env (TYPE_Struct fs) = DTYPE_Struct false (fs.map (typ_to_dtyp env)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, map_In_const]
@[local simp] theorem typ_to_dtyp_Packed_struct (env) (fs) :
    typ_to_dtyp env (TYPE_Packed_struct fs) = DTYPE_Struct true (fs.map (typ_to_dtyp env)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, map_In_const]
@[local simp] theorem typ_to_dtyp_Vector_I (env) (n sz) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_I sz)) = DTYPE_Array true n (DTYPE_Base (DTYPE_I sz)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, vector_dtyp_base_dec]
@[local simp] theorem typ_to_dtyp_Vector_Pointer (env) (n t) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_Pointer t)) = DTYPE_Array true n (DTYPE_Base DTYPE_Pointer) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, vector_dtyp_base_dec]
@[local simp] theorem typ_to_dtyp_Vector_FP (env) (n fp) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_FP fp)) = DTYPE_Array true n (DTYPE_Base (DTYPE_FP fp)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, vector_dtyp_base_dec]

/-! ## `data/p3d-programs/F4/global_array.ll` (F4, F4fr) -/

def F4_global_arrayP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_array.ll.v.ast"
def F4_global_arrayV : VProg := vellvm_prog% "data/p3d-programs/F4/global_array.ll.v.ast"
def F4_global_arrayM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_array.ll"
/-- Vellvm's observation of `data/p3d-programs/F4/global_array.ll` (the differential runs). -/
def F4_global_arrayObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 50)))
theorem inF4_F4_global_array : Equiv.Fragment.InF4 F4_global_arrayP := by decide +kernel
theorem inF4fr_F4_global_array : Equiv.Fragment.InF4fr F4_global_arrayP := by decide +kernel
theorem not_inF3fr_F4_global_array : ¬ Equiv.Fragment.InF3fr F4_global_arrayP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F4_global_array : lower F4_global_arrayP = F4_global_arrayV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_arrayP, F4_global_arrayV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F4_global_array : CorrP F4_global_arrayP F4_global_arrayM :=
  ⟨lower_F4_global_array ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F4/global_const.ll` (F4, F4fr) -/

def F4_global_constP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_const.ll.v.ast"
def F4_global_constV : VProg := vellvm_prog% "data/p3d-programs/F4/global_const.ll.v.ast"
def F4_global_constM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_const.ll"
/-- Vellvm's observation of `data/p3d-programs/F4/global_const.ll` (the differential runs). -/
def F4_global_constObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 11)))
theorem inF4_F4_global_const : Equiv.Fragment.InF4 F4_global_constP := by decide +kernel
theorem inF4fr_F4_global_const : Equiv.Fragment.InF4fr F4_global_constP := by decide +kernel
theorem not_inF3fr_F4_global_const : ¬ Equiv.Fragment.InF3fr F4_global_constP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F4_global_const : lower F4_global_constP = F4_global_constV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_constP, F4_global_constV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F4_global_const : CorrP F4_global_constP F4_global_constM :=
  ⟨lower_F4_global_const ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F4/global_counter.ll` (F4, F4fr) -/

def F4_global_counterP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_counter.ll.v.ast"
def F4_global_counterV : VProg := vellvm_prog% "data/p3d-programs/F4/global_counter.ll.v.ast"
def F4_global_counterM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_counter.ll"
/-- Vellvm's observation of `data/p3d-programs/F4/global_counter.ll` (the differential runs). -/
def F4_global_counterObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 10)))
theorem inF4_F4_global_counter : Equiv.Fragment.InF4 F4_global_counterP := by decide +kernel
theorem inF4fr_F4_global_counter : Equiv.Fragment.InF4fr F4_global_counterP := by decide +kernel
theorem not_inF3fr_F4_global_counter : ¬ Equiv.Fragment.InF3fr F4_global_counterP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F4_global_counter : lower F4_global_counterP = F4_global_counterV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "bump")) (callee_attrs F4_global_counterP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F4_global_counterP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F4_global_counterP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F4_global_counterP, F4_global_counterV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F4_global_counter : CorrP F4_global_counterP F4_global_counterM :=
  ⟨lower_F4_global_counter ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F4/global_oob.ll` (F4, F4fr) -/

def F4_global_oobP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_oob.ll.v.ast"
def F4_global_oobV : VProg := vellvm_prog% "data/p3d-programs/F4/global_oob.ll.v.ast"
def F4_global_oobM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_oob.ll"
/-- Vellvm's observation of `data/p3d-programs/F4/global_oob.ll` (the differential runs). -/
def F4_global_oobObs : Equiv.Obs dvalue := .fin {} .ub
theorem inF4_F4_global_oob : Equiv.Fragment.InF4 F4_global_oobP := by decide +kernel
theorem inF4fr_F4_global_oob : Equiv.Fragment.InF4fr F4_global_oobP := by decide +kernel
theorem not_inF3fr_F4_global_oob : ¬ Equiv.Fragment.InF3fr F4_global_oobP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F4_global_oob : lower F4_global_oobP = F4_global_oobV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_oobP, F4_global_oobV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F4_global_oob : CorrP F4_global_oobP F4_global_oobM :=
  ⟨lower_F4_global_oob ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F4/global_ptrarg.ll` (F4, F4fr) -/

def F4_global_ptrargP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_ptrarg.ll.v.ast"
def F4_global_ptrargV : VProg := vellvm_prog% "data/p3d-programs/F4/global_ptrarg.ll.v.ast"
def F4_global_ptrargM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_ptrarg.ll"
/-- Vellvm's observation of `data/p3d-programs/F4/global_ptrarg.ll` (the differential runs). -/
def F4_global_ptrargObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))
theorem inF4_F4_global_ptrarg : Equiv.Fragment.InF4 F4_global_ptrargP := by decide +kernel
theorem inF4fr_F4_global_ptrarg : Equiv.Fragment.InF4fr F4_global_ptrargP := by decide +kernel
theorem not_inF3fr_F4_global_ptrarg : ¬ Equiv.Fragment.InF3fr F4_global_ptrargP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F4_global_ptrarg : lower F4_global_ptrargP = F4_global_ptrargV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F4_global_ptrargP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "sum")) (callee_attrs F4_global_ptrargP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F4_global_ptrargP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F4_global_ptrargP, F4_global_ptrargV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F4_global_ptrarg : CorrP F4_global_ptrargP F4_global_ptrargM :=
  ⟨lower_F4_global_ptrarg ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F4/global_rw.ll` (F4, F4fr) -/

def F4_global_rwP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_rw.ll.v.ast"
def F4_global_rwV : VProg := vellvm_prog% "data/p3d-programs/F4/global_rw.ll.v.ast"
def F4_global_rwM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_rw.ll"
/-- Vellvm's observation of `data/p3d-programs/F4/global_rw.ll` (the differential runs). -/
def F4_global_rwObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 15)))
theorem inF4_F4_global_rw : Equiv.Fragment.InF4 F4_global_rwP := by decide +kernel
theorem inF4fr_F4_global_rw : Equiv.Fragment.InF4fr F4_global_rwP := by decide +kernel
theorem not_inF3fr_F4_global_rw : ¬ Equiv.Fragment.InF3fr F4_global_rwP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F4_global_rw : lower F4_global_rwP = F4_global_rwV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_rwP, F4_global_rwV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F4_global_rw : CorrP F4_global_rwP F4_global_rwM :=
  ⟨lower_F4_global_rw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F4/global_struct.ll` (F4, F4fr) -/

def F4_global_structP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_struct.ll.v.ast"
def F4_global_structV : VProg := vellvm_prog% "data/p3d-programs/F4/global_struct.ll.v.ast"
def F4_global_structM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_struct.ll"
/-- Vellvm's observation of `data/p3d-programs/F4/global_struct.ll` (the differential runs). -/
def F4_global_structObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 108)))
theorem inF4_F4_global_struct : Equiv.Fragment.InF4 F4_global_structP := by decide +kernel
theorem inF4fr_F4_global_struct : Equiv.Fragment.InF4fr F4_global_structP := by decide +kernel
theorem not_inF3fr_F4_global_struct : ¬ Equiv.Fragment.InF3fr F4_global_structP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F4_global_struct : lower F4_global_structP = F4_global_structV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_structP, F4_global_structV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F4_global_struct : CorrP F4_global_structP F4_global_structM :=
  ⟨lower_F4_global_struct ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F4/global_vec.ll` (F4, F4fr) -/

def F4_global_vecP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_vec.ll.v.ast"
def F4_global_vecV : VProg := vellvm_prog% "data/p3d-programs/F4/global_vec.ll.v.ast"
def F4_global_vecM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/global_vec.ll"
/-- Vellvm's observation of `data/p3d-programs/F4/global_vec.ll` (the differential runs). -/
def F4_global_vecObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 8)))
theorem inF4_F4_global_vec : Equiv.Fragment.InF4 F4_global_vecP := by decide +kernel
theorem inF4fr_F4_global_vec : Equiv.Fragment.InF4fr F4_global_vecP := by decide +kernel
theorem not_inF3fr_F4_global_vec : ¬ Equiv.Fragment.InF3fr F4_global_vecP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F4_global_vec : lower F4_global_vecP = F4_global_vecV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F4_global_vecP, F4_global_vecV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F4_global_vec : CorrP F4_global_vecP F4_global_vecM :=
  ⟨lower_F4_global_vec ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F4/putchar.ll` (F4, F4fr) -/

def F4_putcharP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/putchar.ll.v.ast"
def F4_putcharV : VProg := vellvm_prog% "data/p3d-programs/F4/putchar.ll.v.ast"
def F4_putcharM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/putchar.ll"
/-- Vellvm's observation of `data/p3d-programs/F4/putchar.ll` (the differential runs). -/
def F4_putcharObs : Equiv.Obs dvalue := .fin { out := [79, 75, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 3)))
theorem inF4_F4_putchar : Equiv.Fragment.InF4 F4_putcharP := by decide +kernel
theorem inF4fr_F4_putchar : Equiv.Fragment.InF4fr F4_putcharP := by decide +kernel
theorem not_inF3fr_F4_putchar : ¬ Equiv.Fragment.InF3fr F4_putcharP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F4_putchar : lower F4_putcharP = F4_putcharV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F4_putcharP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "putchar")) (callee_attrs F4_putcharP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F4_putcharP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F4_putcharP, F4_putcharV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F4_putchar : CorrP F4_putcharP F4_putcharM :=
  ⟨lower_F4_putchar ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F4/puts.ll` (F4, F4fr) -/

def F4_putsP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/puts.ll.v.ast"
def F4_putsV : VProg := vellvm_prog% "data/p3d-programs/F4/puts.ll.v.ast"
def F4_putsM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/puts.ll"
/-- Vellvm's observation of `data/p3d-programs/F4/puts.ll` (the differential runs). -/
def F4_putsObs : Equiv.Obs dvalue := .fin { out := [104, 105, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF4_F4_puts : Equiv.Fragment.InF4 F4_putsP := by decide +kernel
theorem inF4fr_F4_puts : Equiv.Fragment.InF4fr F4_putsP := by decide +kernel
theorem not_inF3fr_F4_puts : ¬ Equiv.Fragment.InF3fr F4_putsP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F4_puts : lower F4_putsP = F4_putsV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F4_putsP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs F4_putsP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F4_putsP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F4_putsP, F4_putsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F4_puts : CorrP F4_putsP F4_putsM :=
  ⟨lower_F4_puts ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F4/puts_local.ll` (F4, F4fr) -/

def F4_puts_localP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/puts_local.ll.v.ast"
def F4_puts_localV : VProg := vellvm_prog% "data/p3d-programs/F4/puts_local.ll.v.ast"
def F4_puts_localM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F4/puts_local.ll"
/-- Vellvm's observation of `data/p3d-programs/F4/puts_local.ll` (the differential runs). -/
def F4_puts_localObs : Equiv.Obs dvalue := .fin { out := [111, 110, 101, 10, 116, 119, 111, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 2)))
theorem inF4_F4_puts_local : Equiv.Fragment.InF4 F4_puts_localP := by decide +kernel
theorem inF4fr_F4_puts_local : Equiv.Fragment.InF4fr F4_puts_localP := by decide +kernel
theorem not_inF3fr_F4_puts_local : ¬ Equiv.Fragment.InF3fr F4_puts_localP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F4_puts_local : lower F4_puts_localP = F4_puts_localV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F4_puts_localP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs F4_puts_localP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F4_puts_localP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F4_puts_localP, F4_puts_localV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F4_puts_local : CorrP F4_puts_localP F4_puts_localM :=
  ⟨lower_F4_puts_local ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll` (F4, F4fr) -/

def s0_fidelity_putscallP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll.v.ast"
def s0_fidelity_putscallV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll.v.ast"
def s0_fidelity_putscallM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll`
    (the differential runs). -/
def s0_fidelity_putscallObs : Equiv.Obs dvalue := .fin { out := [104, 105, 10] } (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF4_s0_fidelity_putscall : Equiv.Fragment.InF4 s0_fidelity_putscallP := by decide +kernel
theorem inF4fr_s0_fidelity_putscall : Equiv.Fragment.InF4fr s0_fidelity_putscallP := by decide +kernel
theorem not_inF3fr_s0_fidelity_putscall : ¬ Equiv.Fragment.InF3fr s0_fidelity_putscallP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_putscall : lower s0_fidelity_putscallP = s0_fidelity_putscallV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs s0_fidelity_putscallP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs s0_fidelity_putscallP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs s0_fidelity_putscallP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, s0_fidelity_putscallP, s0_fidelity_putscallV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_fidelity_putscall : CorrP s0_fidelity_putscallP s0_fidelity_putscallM :=
  ⟨lower_s0_fidelity_putscall ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## Mutations of level F4

Near-misses that fail F4 and F4fr for condition (d);
a membership in a later fragment shows the level's clause is the one that fails. -/

/--: global_counter's counter in a calloc'd block instead of a global: calloc is not an F4 library declaration (libDeclsOk) -/
def F4_mut_callocP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/mut/calloc.ll.v.ast"
theorem not_inF4_F4_mut_calloc : ¬ Equiv.Fragment.InF4 F4_mut_callocP := by decide +kernel
theorem not_inF4fr_F4_mut_calloc : ¬ Equiv.Fragment.InF4fr F4_mut_callocP := by decide +kernel

/--: global_counter's global with align 16, above i32's ABI alignment (globalOk, D-0002) -/
def F4_mut_global_overalignP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/mut/global_overalign.ll.v.ast"
theorem not_inF4_F4_mut_global_overalign : ¬ Equiv.Fragment.InF4 F4_mut_global_overalignP := by decide +kernel
theorem not_inF4fr_F4_mut_global_overalign : ¬ Equiv.Fragment.InF4fr F4_mut_global_overalignP := by decide +kernel

/--: puts of a pointer into the string, not the global itself (libArgsOk) -/
def F4_mut_puts_gepP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/mut/puts_gep.ll.v.ast"
theorem not_inF4_F4_mut_puts_gep : ¬ Equiv.Fragment.InF4 F4_mut_puts_gepP := by decide +kernel
theorem not_inF4fr_F4_mut_puts_gep : ¬ Equiv.Fragment.InF4fr F4_mut_puts_gepP := by decide +kernel

end Equiv.Examples.P3dF4
