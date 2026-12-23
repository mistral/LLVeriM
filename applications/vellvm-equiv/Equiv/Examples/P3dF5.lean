import Equiv.Corr.FragmentExamples
import Equiv.Obs
import Equiv.FragmentXMono

/-!
# Corpus pairs for the whole-program theorems

Each pair is a program of
level F5 (in F5 or F5fr, not in F4fr): a corpus dump new at the level,
or a pinned program of `data/p3d-programs/F5/` with Vellvm's own dump, whose module LLVM2Lean's front end gives (`ll_file%`), such that
`CorrP` holds (`corrP_<name>`), the whole values of the two runs agree in the differential runs, and
Vellvm's run is short. `<name>Obs` is Vellvm's observation of the run, as data: the theorems about
the runs are not here (`Equiv.Whole`). Everything is checked by `decide +kernel` or `simp`, with no
evaluation by compiled code.
-/

namespace Equiv.Examples.P3dF5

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
@[local simp] theorem typ_to_dtyp_FP (env) (fp) :
    typ_to_dtyp env (TYPE_FP fp) = DTYPE_Base (DTYPE_FP fp) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

/-! ## `data/p3d-programs/F5/bitcast_float.ll` (F5, F5fr) -/

def F5_bitcast_floatP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/bitcast_float.ll.v.ast"
def F5_bitcast_floatV : VProg := vellvm_prog% "data/p3d-programs/F5/bitcast_float.ll.v.ast"
def F5_bitcast_floatM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/bitcast_float.ll"
/-- Vellvm's observation of `data/p3d-programs/F5/bitcast_float.ll` in the differential runs. -/
def F5_bitcast_floatObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 129)))
theorem inF5_F5_bitcast_float : Equiv.Fragment.InF5 F5_bitcast_floatP := by decide +kernel
theorem inF5fr_F5_bitcast_float : Equiv.Fragment.InF5fr F5_bitcast_floatP := by decide +kernel
theorem not_inF4fr_F5_bitcast_float : ¬ Equiv.Fragment.InF4fr F5_bitcast_floatP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F5_bitcast_float : lower F5_bitcast_floatP = F5_bitcast_floatV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_bitcast_floatP, F5_bitcast_floatV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F5_bitcast_float : CorrP F5_bitcast_floatP F5_bitcast_floatM :=
  ⟨lower_F5_bitcast_float ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F5/fadd_double.ll` (F5, F5fr) -/

def F5_fadd_doubleP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fadd_double.ll.v.ast"
def F5_fadd_doubleV : VProg := vellvm_prog% "data/p3d-programs/F5/fadd_double.ll.v.ast"
def F5_fadd_doubleM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fadd_double.ll"
/-- Vellvm's observation of `data/p3d-programs/F5/fadd_double.ll` in the differential runs. -/
def F5_fadd_doubleObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))
theorem inF5_F5_fadd_double : Equiv.Fragment.InF5 F5_fadd_doubleP := by decide +kernel
theorem inF5fr_F5_fadd_double : Equiv.Fragment.InF5fr F5_fadd_doubleP := by decide +kernel
theorem not_inF4fr_F5_fadd_double : ¬ Equiv.Fragment.InF4fr F5_fadd_doubleP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F5_fadd_double : lower F5_fadd_doubleP = F5_fadd_doubleV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fadd_doubleP, F5_fadd_doubleV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F5_fadd_double : CorrP F5_fadd_doubleP F5_fadd_doubleM :=
  ⟨lower_F5_fadd_double ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F5/fcmp_branch.ll` (F5, F5fr) -/

def F5_fcmp_branchP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fcmp_branch.ll.v.ast"
def F5_fcmp_branchV : VProg := vellvm_prog% "data/p3d-programs/F5/fcmp_branch.ll.v.ast"
def F5_fcmp_branchM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fcmp_branch.ll"
/-- Vellvm's observation of `data/p3d-programs/F5/fcmp_branch.ll` in the differential runs. -/
def F5_fcmp_branchObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 128)))
theorem inF5_F5_fcmp_branch : Equiv.Fragment.InF5 F5_fcmp_branchP := by decide +kernel
theorem inF5fr_F5_fcmp_branch : Equiv.Fragment.InF5fr F5_fcmp_branchP := by decide +kernel
theorem not_inF4fr_F5_fcmp_branch : ¬ Equiv.Fragment.InF4fr F5_fcmp_branchP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F5_fcmp_branch : lower F5_fcmp_branchP = F5_fcmp_branchV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fcmp_branchP, F5_fcmp_branchV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F5_fcmp_branch : CorrP F5_fcmp_branchP F5_fcmp_branchM :=
  ⟨lower_F5_fcmp_branch ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F5/fcmp_float.ll` (F5, F5fr) -/

def F5_fcmp_floatP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fcmp_float.ll.v.ast"
def F5_fcmp_floatV : VProg := vellvm_prog% "data/p3d-programs/F5/fcmp_float.ll.v.ast"
def F5_fcmp_floatM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fcmp_float.ll"
/-- Vellvm's observation of `data/p3d-programs/F5/fcmp_float.ll` in the differential runs. -/
def F5_fcmp_floatObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))
theorem inF5_F5_fcmp_float : Equiv.Fragment.InF5 F5_fcmp_floatP := by decide +kernel
theorem inF5fr_F5_fcmp_float : Equiv.Fragment.InF5fr F5_fcmp_floatP := by decide +kernel
theorem not_inF4fr_F5_fcmp_float : ¬ Equiv.Fragment.InF4fr F5_fcmp_floatP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F5_fcmp_float : lower F5_fcmp_floatP = F5_fcmp_floatV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fcmp_floatP, F5_fcmp_floatV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F5_fcmp_float : CorrP F5_fcmp_floatP F5_fcmp_floatM :=
  ⟨lower_F5_fcmp_float ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F5/fneg.ll` (F5, F5fr) -/

def F5_fnegP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fneg.ll.v.ast"
def F5_fnegV : VProg := vellvm_prog% "data/p3d-programs/F5/fneg.ll.v.ast"
def F5_fnegM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fneg.ll"
/-- Vellvm's observation of `data/p3d-programs/F5/fneg.ll` in the differential runs. -/
def F5_fnegObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 3)))
theorem inF5_F5_fneg : Equiv.Fragment.InF5 F5_fnegP := by decide +kernel
theorem inF5fr_F5_fneg : Equiv.Fragment.InF5fr F5_fnegP := by decide +kernel
theorem not_inF4fr_F5_fneg : ¬ Equiv.Fragment.InF4fr F5_fnegP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F5_fneg : lower F5_fnegP = F5_fnegV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fnegP, F5_fnegV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F5_fneg : CorrP F5_fnegP F5_fnegM :=
  ⟨lower_F5_fneg ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F5/fpext_fptrunc.ll` (F5, F5fr) -/

def F5_fpext_fptruncP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fpext_fptrunc.ll.v.ast"
def F5_fpext_fptruncV : VProg := vellvm_prog% "data/p3d-programs/F5/fpext_fptrunc.ll.v.ast"
def F5_fpext_fptruncM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fpext_fptrunc.ll"
/-- Vellvm's observation of `data/p3d-programs/F5/fpext_fptrunc.ll` in the differential runs. -/
def F5_fpext_fptruncObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 10)))
theorem inF5_F5_fpext_fptrunc : Equiv.Fragment.InF5 F5_fpext_fptruncP := by decide +kernel
theorem inF5fr_F5_fpext_fptrunc : Equiv.Fragment.InF5fr F5_fpext_fptruncP := by decide +kernel
theorem not_inF4fr_F5_fpext_fptrunc : ¬ Equiv.Fragment.InF4fr F5_fpext_fptruncP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F5_fpext_fptrunc : lower F5_fpext_fptruncP = F5_fpext_fptruncV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fpext_fptruncP, F5_fpext_fptruncV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F5_fpext_fptrunc : CorrP F5_fpext_fptruncP F5_fpext_fptruncM :=
  ⟨lower_F5_fpext_fptrunc ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F5/fptosi_poison.ll` (F5, F5fr) -/

def F5_fptosi_poisonP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/fptosi_poison.ll.v.ast"
def F5_fptosi_poisonV : VProg := vellvm_prog% "data/p3d-programs/F5/fptosi_poison.ll.v.ast"
def F5_fptosi_poisonM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/fptosi_poison.ll"
/-- Vellvm's observation of `data/p3d-programs/F5/fptosi_poison.ll` in the differential runs. -/
def F5_fptosi_poisonObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF5_F5_fptosi_poison : Equiv.Fragment.InF5 F5_fptosi_poisonP := by decide +kernel
theorem inF5fr_F5_fptosi_poison : Equiv.Fragment.InF5fr F5_fptosi_poisonP := by decide +kernel
theorem not_inF4fr_F5_fptosi_poison : ¬ Equiv.Fragment.InF4fr F5_fptosi_poisonP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F5_fptosi_poison : lower F5_fptosi_poisonP = F5_fptosi_poisonV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_fptosi_poisonP, F5_fptosi_poisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F5_fptosi_poison : CorrP F5_fptosi_poisonP F5_fptosi_poisonM :=
  ⟨lower_F5_fptosi_poison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F5/itofp.ll` (F5, F5fr) -/

def F5_itofpP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/itofp.ll.v.ast"
def F5_itofpV : VProg := vellvm_prog% "data/p3d-programs/F5/itofp.ll.v.ast"
def F5_itofpM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/itofp.ll"
/-- Vellvm's observation of `data/p3d-programs/F5/itofp.ll` (the differential runs). -/
def F5_itofpObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 33)))
theorem inF5_F5_itofp : Equiv.Fragment.InF5 F5_itofpP := by decide +kernel
theorem inF5fr_F5_itofp : Equiv.Fragment.InF5fr F5_itofpP := by decide +kernel
theorem not_inF4fr_F5_itofp : ¬ Equiv.Fragment.InF4fr F5_itofpP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F5_itofp : lower F5_itofpP = F5_itofpV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_itofpP, F5_itofpV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F5_itofp : CorrP F5_itofpP F5_itofpM :=
  ⟨lower_F5_itofp ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F5/qnan_uno.ll` (F5, F5fr)

Marked: D-0011-adjacent (D-0011 both-allowed): the NaN result's payload is LLVM2Lean's choice (D-0011), but this program reads its quiet NaN only through `fcmp uno`/`fcmp ord`, so the payload cannot show; the det runs agree. -/

def F5_qnan_unoP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/qnan_uno.ll.v.ast"
def F5_qnan_unoV : VProg := vellvm_prog% "data/p3d-programs/F5/qnan_uno.ll.v.ast"
def F5_qnan_unoM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F5/qnan_uno.ll"
/-- Vellvm's observation of `data/p3d-programs/F5/qnan_uno.ll` (the differential runs). -/
def F5_qnan_unoObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF5_F5_qnan_uno : Equiv.Fragment.InF5 F5_qnan_unoP := by decide +kernel
theorem inF5fr_F5_qnan_uno : Equiv.Fragment.InF5fr F5_qnan_unoP := by decide +kernel
theorem not_inF4fr_F5_qnan_uno : ¬ Equiv.Fragment.InF4fr F5_qnan_unoP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F5_qnan_uno : lower F5_qnan_unoP = F5_qnan_unoV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F5_qnan_unoP, F5_qnan_unoV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F5_qnan_uno : CorrP F5_qnan_unoP F5_qnan_unoM :=
  ⟨lower_F5_qnan_uno ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll` (F5, F5fr) -/

def s0_fidelity_fnanP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll.v.ast"
def s0_fidelity_fnanV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll.v.ast"
def s0_fidelity_fnanM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll`
(the differential runs). -/
def s0_fidelity_fnanObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF5_s0_fidelity_fnan : Equiv.Fragment.InF5 s0_fidelity_fnanP := by decide +kernel
theorem inF5fr_s0_fidelity_fnan : Equiv.Fragment.InF5fr s0_fidelity_fnanP := by decide +kernel
theorem not_inF4fr_s0_fidelity_fnan : ¬ Equiv.Fragment.InF4fr s0_fidelity_fnanP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_fnan : lower s0_fidelity_fnanP = s0_fidelity_fnanV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_fnanP, s0_fidelity_fnanV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_fidelity_fnan : CorrP s0_fidelity_fnanP s0_fidelity_fnanM :=
  ⟨lower_s0_fidelity_fnan ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/float/subnormal_float.ll` (F5, F5fr) -/

def v_llvm_arith_float_subnormal_floatP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/float/subnormal_float.ll.v.ast"
def v_llvm_arith_float_subnormal_floatV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/float/subnormal_float.ll.v.ast"
def v_llvm_arith_float_subnormal_floatM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/float/subnormal_float.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/float/subnormal_float.ll`
(the differential runs). -/
def v_llvm_arith_float_subnormal_floatObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF5_v_llvm_arith_float_subnormal_float : Equiv.Fragment.InF5 v_llvm_arith_float_subnormal_floatP := by decide +kernel
theorem inF5fr_v_llvm_arith_float_subnormal_float : Equiv.Fragment.InF5fr v_llvm_arith_float_subnormal_floatP := by decide +kernel
theorem not_inF4fr_v_llvm_arith_float_subnormal_float : ¬ Equiv.Fragment.InF4fr v_llvm_arith_float_subnormal_floatP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_float_subnormal_float : lower v_llvm_arith_float_subnormal_floatP = v_llvm_arith_float_subnormal_floatV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_float_subnormal_floatP, v_llvm_arith_float_subnormal_floatV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_v_llvm_arith_float_subnormal_float : CorrP v_llvm_arith_float_subnormal_floatP v_llvm_arith_float_subnormal_floatM :=
  ⟨lower_v_llvm_arith_float_subnormal_float ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## Mutations of level F5

Near-misses that fail F5 and F5fr for the clause named (condition (d));
a membership in a later fragment shows the level's clause is the one that fails. -/

/--: fadd_double at x86_fp80: the floating-point types are float and double only (tyOk 5, fpTy) -/
def F5_mut_fadd_fp80P : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/mut/fadd_fp80.ll.v.ast"
theorem not_inF5_F5_mut_fadd_fp80 : ¬ Equiv.Fragment.InF5 F5_mut_fadd_fp80P := by decide +kernel
theorem not_inF5fr_F5_mut_fadd_fp80 : ¬ Equiv.Fragment.InF5fr F5_mut_fadd_fp80P := by decide +kernel

/-- `data/p3d-programs/F5/mut/store_ptr.ll`: a double result chosen through a pointer kept in memory: ptr is a memory type only from F6 (memTyOk) -/
def F5_mut_store_ptrP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F5/mut/store_ptr.ll.v.ast"
theorem not_inF5_F5_mut_store_ptr : ¬ Equiv.Fragment.InF5 F5_mut_store_ptrP := by decide +kernel
theorem not_inF5fr_F5_mut_store_ptr : ¬ Equiv.Fragment.InF5fr F5_mut_store_ptrP := by decide +kernel
theorem inF6_F5_mut_store_ptr : Equiv.Fragment.InF6 F5_mut_store_ptrP := by decide +kernel
theorem inF6fr_F5_mut_store_ptr : Equiv.Fragment.InF6fr F5_mut_store_ptrP := by decide +kernel

end Equiv.Examples.P3dF5
