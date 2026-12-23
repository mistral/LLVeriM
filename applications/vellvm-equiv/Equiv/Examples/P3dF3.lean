import Equiv.Corr.FragmentExamples
import Equiv.Obs
import Equiv.FragmentXMono

/-!
# Corpus pairs for the whole-program theorems

Each pair is a program of
level F3 (in F3 or F3fr, not in F2fr): a corpus dump new at the level,
or a pinned program of `data/p3d-programs/F3/` with Vellvm's own dump, whose module LLVM2Lean's
front end gives (`ll_file%`), such that
`CorrP` holds (`corrP_<name>`), the whole values of the two runs agree (the differential runs), and
Vellvm's run is short. `<name>Obs` is Vellvm's observation of the run, as data: the theorems about
the runs are not here (`Equiv.Whole`). Everything is checked by `decide +kernel` or `simp`, with no
evaluation by compiled code.
-/

namespace Equiv.Examples.P3dF3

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

/-! ## `data/p3d-programs/F3/array_gep.ll` (F3, F3fr) -/

def F3_array_gepP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/array_gep.ll.v.ast"
def F3_array_gepV : VProg := vellvm_prog% "data/p3d-programs/F3/array_gep.ll.v.ast"
def F3_array_gepM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/array_gep.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/array_gep.ll` (the differential runs). -/
def F3_array_gepObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 33)))
theorem inF3_F3_array_gep : Equiv.Fragment.InF3 F3_array_gepP := by decide +kernel
theorem inF3fr_F3_array_gep : Equiv.Fragment.InF3fr F3_array_gepP := by decide +kernel
theorem not_inF2fr_F3_array_gep : ¬ Equiv.Fragment.InF2fr F3_array_gepP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_array_gep : lower F3_array_gepP = F3_array_gepV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_array_gepP, F3_array_gepV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_array_gep : CorrP F3_array_gepP F3_array_gepM :=
  ⟨lower_F3_array_gep ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F3/call_struct.ll` (F3, F3fr) -/

def F3_call_structP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/call_struct.ll.v.ast"
def F3_call_structV : VProg := vellvm_prog% "data/p3d-programs/F3/call_struct.ll.v.ast"
def F3_call_structM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/call_struct.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/call_struct.ll` (the differential runs). -/
def F3_call_structObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 93)))
theorem inF3_F3_call_struct : Equiv.Fragment.InF3 F3_call_structP := by decide +kernel
theorem inF3fr_F3_call_struct : Equiv.Fragment.InF3fr F3_call_structP := by decide +kernel
theorem not_inF2fr_F3_call_struct : ¬ Equiv.Fragment.InF2fr F3_call_structP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_call_struct : lower F3_call_structP = F3_call_structV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F3_call_structP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "swap")) (callee_attrs F3_call_structP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F3_call_structP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F3_call_structP, F3_call_structV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_call_struct : CorrP F3_call_structP F3_call_structM :=
  ⟨lower_F3_call_struct ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F3/loop_sum.ll` (F3, F3fr) -/

def F3_loop_sumP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/loop_sum.ll.v.ast"
def F3_loop_sumV : VProg := vellvm_prog% "data/p3d-programs/F3/loop_sum.ll.v.ast"
def F3_loop_sumM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/loop_sum.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/loop_sum.ll` (the differential runs). -/
def F3_loop_sumObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 10)))
theorem inF3_F3_loop_sum : Equiv.Fragment.InF3 F3_loop_sumP := by decide +kernel
theorem inF3fr_F3_loop_sum : Equiv.Fragment.InF3fr F3_loop_sumP := by decide +kernel
theorem not_inF2fr_F3_loop_sum : ¬ Equiv.Fragment.InF2fr F3_loop_sumP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_loop_sum : lower F3_loop_sumP = F3_loop_sumV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_loop_sumP, F3_loop_sumV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_loop_sum : CorrP F3_loop_sumP F3_loop_sumM :=
  ⟨lower_F3_loop_sum ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F3/oob_ub.ll` (F3, F3fr) -/

def F3_oob_ubP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/oob_ub.ll.v.ast"
def F3_oob_ubV : VProg := vellvm_prog% "data/p3d-programs/F3/oob_ub.ll.v.ast"
def F3_oob_ubM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/oob_ub.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/oob_ub.ll` (the differential runs). -/
def F3_oob_ubObs : Equiv.Obs dvalue := .fin {} .ub
theorem inF3_F3_oob_ub : Equiv.Fragment.InF3 F3_oob_ubP := by decide +kernel
theorem inF3fr_F3_oob_ub : Equiv.Fragment.InF3fr F3_oob_ubP := by decide +kernel
theorem not_inF2fr_F3_oob_ub : ¬ Equiv.Fragment.InF2fr F3_oob_ubP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_oob_ub : lower F3_oob_ubP = F3_oob_ubV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_oob_ubP, F3_oob_ubV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_oob_ub : CorrP F3_oob_ubP F3_oob_ubM :=
  ⟨lower_F3_oob_ub ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F3/partial_write.ll` (F3, F3fr) -/

def F3_partial_writeP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/partial_write.ll.v.ast"
def F3_partial_writeV : VProg := vellvm_prog% "data/p3d-programs/F3/partial_write.ll.v.ast"
def F3_partial_writeM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/partial_write.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/partial_write.ll` (the differential runs). -/
def F3_partial_writeObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 513)))
theorem inF3_F3_partial_write : Equiv.Fragment.InF3 F3_partial_writeP := by decide +kernel
theorem inF3fr_F3_partial_write : Equiv.Fragment.InF3fr F3_partial_writeP := by decide +kernel
theorem not_inF2fr_F3_partial_write : ¬ Equiv.Fragment.InF2fr F3_partial_writeP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_partial_write : lower F3_partial_writeP = F3_partial_writeV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_partial_writeP, F3_partial_writeV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_partial_write : CorrP F3_partial_writeP F3_partial_writeM :=
  ⟨lower_F3_partial_write ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F3/ptr_arg.ll` (F3, F3fr) -/

def F3_ptr_argP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/ptr_arg.ll.v.ast"
def F3_ptr_argV : VProg := vellvm_prog% "data/p3d-programs/F3/ptr_arg.ll.v.ast"
def F3_ptr_argM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/ptr_arg.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/ptr_arg.ll` (the differential runs). -/
def F3_ptr_argObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 20)))
theorem inF3_F3_ptr_arg : Equiv.Fragment.InF3 F3_ptr_argP := by decide +kernel
theorem inF3fr_F3_ptr_arg : Equiv.Fragment.InF3fr F3_ptr_argP := by decide +kernel
theorem not_inF2fr_F3_ptr_arg : ¬ Equiv.Fragment.InF2fr F3_ptr_argP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_ptr_arg : lower F3_ptr_argP = F3_ptr_argV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "inc")) (callee_attrs F3_ptr_argP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs F3_ptr_argP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs F3_ptr_argP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, F3_ptr_argP, F3_ptr_argV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_ptr_arg : CorrP F3_ptr_argP F3_ptr_argM :=
  ⟨lower_F3_ptr_arg ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F3/pun.ll` (F3, F3fr) -/

def F3_punP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/pun.ll.v.ast"
def F3_punV : VProg := vellvm_prog% "data/p3d-programs/F3/pun.ll.v.ast"
def F3_punM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/pun.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/pun.ll` (the differential runs). -/
def F3_punObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 86)))
theorem inF3_F3_pun : Equiv.Fragment.InF3 F3_punP := by decide +kernel
theorem inF3fr_F3_pun : Equiv.Fragment.InF3fr F3_punP := by decide +kernel
theorem not_inF2fr_F3_pun : ¬ Equiv.Fragment.InF2fr F3_punP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_pun : lower F3_punP = F3_punV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_punP, F3_punV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_pun : CorrP F3_punP F3_punM :=
  ⟨lower_F3_pun ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F3/store_load.ll` (F3, F3fr) -/

def F3_store_loadP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/store_load.ll.v.ast"
def F3_store_loadV : VProg := vellvm_prog% "data/p3d-programs/F3/store_load.ll.v.ast"
def F3_store_loadM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/store_load.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/store_load.ll` (the differential runs). -/
def F3_store_loadObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))
theorem inF3_F3_store_load : Equiv.Fragment.InF3 F3_store_loadP := by decide +kernel
theorem inF3fr_F3_store_load : Equiv.Fragment.InF3fr F3_store_loadP := by decide +kernel
theorem not_inF2fr_F3_store_load : ¬ Equiv.Fragment.InF2fr F3_store_loadP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_store_load : lower F3_store_loadP = F3_store_loadV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_store_loadP, F3_store_loadV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_store_load : CorrP F3_store_loadP F3_store_loadM :=
  ⟨lower_F3_store_load ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F3/struct_field.ll` (F3, F3fr) -/

def F3_struct_fieldP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/struct_field.ll.v.ast"
def F3_struct_fieldV : VProg := vellvm_prog% "data/p3d-programs/F3/struct_field.ll.v.ast"
def F3_struct_fieldM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/struct_field.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/struct_field.ll` (the differential runs). -/
def F3_struct_fieldObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))
theorem inF3_F3_struct_field : Equiv.Fragment.InF3 F3_struct_fieldP := by decide +kernel
theorem inF3fr_F3_struct_field : Equiv.Fragment.InF3fr F3_struct_fieldP := by decide +kernel
theorem not_inF2fr_F3_struct_field : ¬ Equiv.Fragment.InF2fr F3_struct_fieldP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_struct_field : lower F3_struct_fieldP = F3_struct_fieldV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_struct_fieldP, F3_struct_fieldV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_struct_field : CorrP F3_struct_fieldP F3_struct_fieldM :=
  ⟨lower_F3_struct_field ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F3/struct_roundtrip.ll` (F3, F3fr) -/

def F3_struct_roundtripP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/struct_roundtrip.ll.v.ast"
def F3_struct_roundtripV : VProg := vellvm_prog% "data/p3d-programs/F3/struct_roundtrip.ll.v.ast"
def F3_struct_roundtripM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/struct_roundtrip.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/struct_roundtrip.ll` (the differential runs). -/
def F3_struct_roundtripObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))
theorem inF3_F3_struct_roundtrip : Equiv.Fragment.InF3 F3_struct_roundtripP := by decide +kernel
theorem inF3fr_F3_struct_roundtrip : Equiv.Fragment.InF3fr F3_struct_roundtripP := by decide +kernel
theorem not_inF2fr_F3_struct_roundtrip : ¬ Equiv.Fragment.InF2fr F3_struct_roundtripP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_struct_roundtrip : lower F3_struct_roundtripP = F3_struct_roundtripV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_struct_roundtripP, F3_struct_roundtripV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_struct_roundtrip : CorrP F3_struct_roundtripP F3_struct_roundtripM :=
  ⟨lower_F3_struct_roundtrip ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F3/uninit_load.ll` (F3fr) -/

def F3_uninit_loadP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/uninit_load.ll.v.ast"
def F3_uninit_loadV : VProg := vellvm_prog% "data/p3d-programs/F3/uninit_load.ll.v.ast"
def F3_uninit_loadM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/uninit_load.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/uninit_load.ll` (the differential runs). -/
def F3_uninit_loadObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF3fr_F3_uninit_load : Equiv.Fragment.InF3fr F3_uninit_loadP := by decide +kernel
theorem not_inF2fr_F3_uninit_load : ¬ Equiv.Fragment.InF2fr F3_uninit_loadP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_uninit_load : lower F3_uninit_loadP = F3_uninit_loadV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_uninit_loadP, F3_uninit_loadV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_uninit_load : CorrP F3_uninit_loadP F3_uninit_loadM :=
  ⟨lower_F3_uninit_load ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F3/vec_mem.ll` (F3, F3fr) -/

def F3_vec_memP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/vec_mem.ll.v.ast"
def F3_vec_memV : VProg := vellvm_prog% "data/p3d-programs/F3/vec_mem.ll.v.ast"
def F3_vec_memM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F3/vec_mem.ll"
/-- Vellvm's observation of `data/p3d-programs/F3/vec_mem.ll` (the differential runs). -/
def F3_vec_memObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 8)))
theorem inF3_F3_vec_mem : Equiv.Fragment.InF3 F3_vec_memP := by decide +kernel
theorem inF3fr_F3_vec_mem : Equiv.Fragment.InF3fr F3_vec_memP := by decide +kernel
theorem not_inF2fr_F3_vec_mem : ¬ Equiv.Fragment.InF2fr F3_vec_memP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F3_vec_mem : lower F3_vec_memP = F3_vec_memV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F3_vec_memP, F3_vec_memV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F3_vec_mem : CorrP F3_vec_memP F3_vec_memM :=
  ⟨lower_F3_vec_mem ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll` (F3, F3fr) -/

def s0_fidelity_flags23P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll.v.ast"
def s0_fidelity_flags23V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll.v.ast"
def s0_fidelity_flags23M : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll"
/-- Vellvm's observation of
`third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll` (the differential runs). -/
def s0_fidelity_flags23Obs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 11)))
theorem inF3_s0_fidelity_flags23 : Equiv.Fragment.InF3 s0_fidelity_flags23P := by decide +kernel
theorem inF3fr_s0_fidelity_flags23 : Equiv.Fragment.InF3fr s0_fidelity_flags23P := by decide +kernel
theorem not_inF2fr_s0_fidelity_flags23 : ¬ Equiv.Fragment.InF2fr s0_fidelity_flags23P := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_flags23 : lower s0_fidelity_flags23P = s0_fidelity_flags23V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_flags23P, s0_fidelity_flags23V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_fidelity_flags23 : CorrP s0_fidelity_flags23P s0_fidelity_flags23M :=
  ⟨lower_s0_fidelity_flags23 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## Mutations of level F3

Near-misses that fail F3 and F3fr for condition (d);
a membership in a later fragment shows the level's clause is the one that fails. -/

/--: store_load on a global: F3 has no globals (globalOk is F4) -/
def F3_mut_global_loadP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/mut/global_load.ll.v.ast"
theorem not_inF3_F3_mut_global_load : ¬ Equiv.Fragment.InF3 F3_mut_global_loadP := by decide +kernel
theorem not_inF3fr_F3_mut_global_load : ¬ Equiv.Fragment.InF3fr F3_mut_global_loadP := by decide +kernel
theorem inF4_F3_mut_global_load : Equiv.Fragment.InF4 F3_mut_global_loadP := by decide +kernel
theorem inF5_F3_mut_global_load : Equiv.Fragment.InF5 F3_mut_global_loadP := by decide +kernel
theorem inF6_F3_mut_global_load : Equiv.Fragment.InF6 F3_mut_global_loadP := by decide +kernel
theorem inF4fr_F3_mut_global_load : Equiv.Fragment.InF4fr F3_mut_global_loadP := by decide +kernel
theorem inF5fr_F3_mut_global_load : Equiv.Fragment.InF5fr F3_mut_global_loadP := by decide +kernel
theorem inF6fr_F3_mut_global_load : Equiv.Fragment.InF6fr F3_mut_global_loadP := by decide +kernel

/--: store_load at i24: the memory types must be byte-sized (byteWidth, D-0033) -/
def F3_mut_store_i24P : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/mut/store_i24.ll.v.ast"
theorem not_inF3_F3_mut_store_i24 : ¬ Equiv.Fragment.InF3 F3_mut_store_i24P := by decide +kernel
theorem not_inF3fr_F3_mut_store_i24 : ¬ Equiv.Fragment.InF3fr F3_mut_store_i24P := by decide +kernel

/--: store_load without align on the load: accessAnnOk requires an explicit align (D-0003) -/
def F3_mut_store_noalignP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F3/mut/store_noalign.ll.v.ast"
theorem not_inF3_F3_mut_store_noalign : ¬ Equiv.Fragment.InF3 F3_mut_store_noalignP := by decide +kernel
theorem not_inF3fr_F3_mut_store_noalign : ¬ Equiv.Fragment.InF3fr F3_mut_store_noalignP := by decide +kernel

end Equiv.Examples.P3dF3
