import Equiv.Corr.FragmentExamples
import Equiv.Obs
import Equiv.FragmentXMono

/-!
# Corpus pairs for the whole-program theorems

Each pair is a program of
level F2 (in F2 or F2fr, not in F1fr): a corpus dump at the level,
or a pinned program of `data/p3d-programs/F2/` with Vellvm's own dump, whose module
LLVM2Lean's front end gives (`ll_file%`), such that
`CorrP` holds (`corrP_<name>`), the whole values of the two runs agree
(the differential runs, harness), and
Vellvm's run is short. `<name>Obs` is Vellvm's observation of the run, as data: the theorems about
the runs are not here (`Equiv.Whole`). Everything is checked by `decide +kernel` or `simp`, with no
evaluation by compiled code.
-/

namespace Equiv.Examples.P3dF2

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

/-! ## `data/p3d-programs/F2/array_nested.ll` (F2, F2fr) -/

def F2_array_nestedP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/array_nested.ll.v.ast"
def F2_array_nestedV : VProg := vellvm_prog% "data/p3d-programs/F2/array_nested.ll.v.ast"
def F2_array_nestedM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/array_nested.ll"
/-- Vellvm's observation of `data/p3d-programs/F2/array_nested.ll` (the differential runs). -/
def F2_array_nestedObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 35)))
theorem inF2_F2_array_nested : Equiv.Fragment.InF2 F2_array_nestedP := by decide +kernel
theorem inF2fr_F2_array_nested : Equiv.Fragment.InF2fr F2_array_nestedP := by decide +kernel
theorem not_inF1fr_F2_array_nested : ¬ Equiv.Fragment.InF1fr F2_array_nestedP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F2_array_nested : lower F2_array_nestedP = F2_array_nestedV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F2_array_nestedP, F2_array_nestedV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F2_array_nested : CorrP F2_array_nestedP F2_array_nestedM :=
  ⟨lower_F2_array_nested ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F2/struct_insert.ll` (F2, F2fr) -/

def F2_struct_insertP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/struct_insert.ll.v.ast"
def F2_struct_insertV : VProg := vellvm_prog% "data/p3d-programs/F2/struct_insert.ll.v.ast"
def F2_struct_insertM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/struct_insert.ll"
/-- Vellvm's observation of `data/p3d-programs/F2/struct_insert.ll` (the differential runs). -/
def F2_struct_insertObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))
theorem inF2_F2_struct_insert : Equiv.Fragment.InF2 F2_struct_insertP := by decide +kernel
theorem inF2fr_F2_struct_insert : Equiv.Fragment.InF2fr F2_struct_insertP := by decide +kernel
theorem not_inF1fr_F2_struct_insert : ¬ Equiv.Fragment.InF1fr F2_struct_insertP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F2_struct_insert : lower F2_struct_insertP = F2_struct_insertV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F2_struct_insertP, F2_struct_insertV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F2_struct_insert : CorrP F2_struct_insertP F2_struct_insertM :=
  ⟨lower_F2_struct_insert ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F2/vec_add.ll` (F2, F2fr) -/

def F2_vec_addP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_add.ll.v.ast"
def F2_vec_addV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_add.ll.v.ast"
def F2_vec_addM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_add.ll"
/-- Vellvm's observation of `data/p3d-programs/F2/vec_add.ll` (the differential runs). -/
def F2_vec_addObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 66)))
theorem inF2_F2_vec_add : Equiv.Fragment.InF2 F2_vec_addP := by decide +kernel
theorem inF2fr_F2_vec_add : Equiv.Fragment.InF2fr F2_vec_addP := by decide +kernel
theorem not_inF1fr_F2_vec_add : ¬ Equiv.Fragment.InF1fr F2_vec_addP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F2_vec_add : lower F2_vec_addP = F2_vec_addV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F2_vec_addP, F2_vec_addV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F2_vec_add : CorrP F2_vec_addP F2_vec_addM :=
  ⟨lower_F2_vec_add ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F2/vec_icmp.ll` (F2, F2fr) -/

def F2_vec_icmpP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_icmp.ll.v.ast"
def F2_vec_icmpV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_icmp.ll.v.ast"
def F2_vec_icmpM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_icmp.ll"
/-- Vellvm's observation of `data/p3d-programs/F2/vec_icmp.ll` (the differential runs). -/
def F2_vec_icmpObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 20)))
theorem inF2_F2_vec_icmp : Equiv.Fragment.InF2 F2_vec_icmpP := by decide +kernel
theorem inF2fr_F2_vec_icmp : Equiv.Fragment.InF2fr F2_vec_icmpP := by decide +kernel
theorem not_inF1fr_F2_vec_icmp : ¬ Equiv.Fragment.InF1fr F2_vec_icmpP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F2_vec_icmp : lower F2_vec_icmpP = F2_vec_icmpV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F2_vec_icmpP, F2_vec_icmpV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F2_vec_icmp : CorrP F2_vec_icmpP F2_vec_icmpM :=
  ⟨lower_F2_vec_icmp ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F2/vec_phi.ll` (F2, F2fr) -/

def F2_vec_phiP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_phi.ll.v.ast"
def F2_vec_phiV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_phi.ll.v.ast"
def F2_vec_phiM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_phi.ll"
/-- Vellvm's observation of `data/p3d-programs/F2/vec_phi.ll` (the differential runs). -/
def F2_vec_phiObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 72)))
theorem inF2_F2_vec_phi : Equiv.Fragment.InF2 F2_vec_phiP := by decide +kernel
theorem inF2fr_F2_vec_phi : Equiv.Fragment.InF2fr F2_vec_phiP := by decide +kernel
theorem not_inF1fr_F2_vec_phi : ¬ Equiv.Fragment.InF1fr F2_vec_phiP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F2_vec_phi : lower F2_vec_phiP = F2_vec_phiV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F2_vec_phiP, F2_vec_phiV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F2_vec_phi : CorrP F2_vec_phiP F2_vec_phiM :=
  ⟨lower_F2_vec_phi ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F2/vec_shuffle.ll` (F2, F2fr) -/

def F2_vec_shuffleP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_shuffle.ll.v.ast"
def F2_vec_shuffleV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_shuffle.ll.v.ast"
def F2_vec_shuffleM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_shuffle.ll"
/-- Vellvm's observation of `data/p3d-programs/F2/vec_shuffle.ll` (the differential runs). -/
def F2_vec_shuffleObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 108)))
theorem inF2_F2_vec_shuffle : Equiv.Fragment.InF2 F2_vec_shuffleP := by decide +kernel
theorem inF2fr_F2_vec_shuffle : Equiv.Fragment.InF2fr F2_vec_shuffleP := by decide +kernel
theorem not_inF1fr_F2_vec_shuffle : ¬ Equiv.Fragment.InF1fr F2_vec_shuffleP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F2_vec_shuffle : lower F2_vec_shuffleP = F2_vec_shuffleV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F2_vec_shuffleP, F2_vec_shuffleV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F2_vec_shuffle : CorrP F2_vec_shuffleP F2_vec_shuffleM :=
  ⟨lower_F2_vec_shuffle ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F2/vec_trunc.ll` (F2, F2fr) -/

def F2_vec_truncP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_trunc.ll.v.ast"
def F2_vec_truncV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_trunc.ll.v.ast"
def F2_vec_truncM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_trunc.ll"
/-- Vellvm's observation of `data/p3d-programs/F2/vec_trunc.ll` (the differential runs). -/
def F2_vec_truncObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF2_F2_vec_trunc : Equiv.Fragment.InF2 F2_vec_truncP := by decide +kernel
theorem inF2fr_F2_vec_trunc : Equiv.Fragment.InF2fr F2_vec_truncP := by decide +kernel
theorem not_inF1fr_F2_vec_trunc : ¬ Equiv.Fragment.InF1fr F2_vec_truncP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F2_vec_trunc : lower F2_vec_truncP = F2_vec_truncV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F2_vec_truncP, F2_vec_truncV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F2_vec_trunc : CorrP F2_vec_truncP F2_vec_truncM :=
  ⟨lower_F2_vec_trunc ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F2/vec_udiv_ub.ll` (F2, F2fr) -/

def F2_vec_udiv_ubP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/vec_udiv_ub.ll.v.ast"
def F2_vec_udiv_ubV : VProg := vellvm_prog% "data/p3d-programs/F2/vec_udiv_ub.ll.v.ast"
def F2_vec_udiv_ubM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F2/vec_udiv_ub.ll"
/-- Vellvm's observation of `data/p3d-programs/F2/vec_udiv_ub.ll` (the differential runs). -/
def F2_vec_udiv_ubObs : Equiv.Obs dvalue := .fin {} .ub
theorem inF2_F2_vec_udiv_ub : Equiv.Fragment.InF2 F2_vec_udiv_ubP := by decide +kernel
theorem inF2fr_F2_vec_udiv_ub : Equiv.Fragment.InF2fr F2_vec_udiv_ubP := by decide +kernel
theorem not_inF1fr_F2_vec_udiv_ub : ¬ Equiv.Fragment.InF1fr F2_vec_udiv_ubP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F2_vec_udiv_ub : lower F2_vec_udiv_ubP = F2_vec_udiv_ubV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F2_vec_udiv_ubP, F2_vec_udiv_ubV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F2_vec_udiv_ub : CorrP F2_vec_udiv_ubP F2_vec_udiv_ubM :=
  ⟨lower_F2_vec_udiv_ub ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll` (F2, F2fr) -/

def s0_coverage_select_vecP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll.v.ast"
def s0_coverage_select_vecV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll.v.ast"
def s0_coverage_select_vecM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll`
(the differential runs). -/
def s0_coverage_select_vecObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))
theorem inF2_s0_coverage_select_vec : Equiv.Fragment.InF2 s0_coverage_select_vecP := by decide +kernel
theorem inF2fr_s0_coverage_select_vec : Equiv.Fragment.InF2fr s0_coverage_select_vecP := by decide +kernel
theorem not_inF1fr_s0_coverage_select_vec : ¬ Equiv.Fragment.InF1fr s0_coverage_select_vecP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_coverage_select_vec : lower s0_coverage_select_vecP = s0_coverage_select_vecV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_coverage_select_vecP, s0_coverage_select_vecV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_coverage_select_vec : CorrP s0_coverage_select_vecP s0_coverage_select_vecM :=
  ⟨lower_s0_coverage_select_vec ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## Mutations of level F2

Near-misses that fail F2 and F2fr for the clause named (condition (d));
a membership in a later fragment shows the level's clause is the one that fails. -/

/--: vec_add's arithmetic in float: opF2/tyOk 2 admit no floating point (F5) -/
def F2_mut_scalar_faddP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/mut/scalar_fadd.ll.v.ast"
theorem not_inF2_F2_mut_scalar_fadd : ¬ Equiv.Fragment.InF2 F2_mut_scalar_faddP := by decide +kernel
theorem not_inF2fr_F2_mut_scalar_fadd : ¬ Equiv.Fragment.InF2fr F2_mut_scalar_faddP := by decide +kernel
theorem inF5_F2_mut_scalar_fadd : Equiv.Fragment.InF5 F2_mut_scalar_faddP := by decide +kernel
theorem inF6_F2_mut_scalar_fadd : Equiv.Fragment.InF6 F2_mut_scalar_faddP := by decide +kernel
theorem inF5fr_F2_mut_scalar_fadd : Equiv.Fragment.InF5fr F2_mut_scalar_faddP := by decide +kernel
theorem inF6fr_F2_mut_scalar_fadd : Equiv.Fragment.InF6fr F2_mut_scalar_faddP := by decide +kernel

/--: vec_add through memory: F2 has no alloca/load/store (instrF3) -/
def F2_mut_store_vecP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/mut/store_vec.ll.v.ast"
theorem not_inF2_F2_mut_store_vec : ¬ Equiv.Fragment.InF2 F2_mut_store_vecP := by decide +kernel
theorem not_inF2fr_F2_mut_store_vec : ¬ Equiv.Fragment.InF2fr F2_mut_store_vecP := by decide +kernel
theorem inF3_F2_mut_store_vec : Equiv.Fragment.InF3 F2_mut_store_vecP := by decide +kernel
theorem inF4_F2_mut_store_vec : Equiv.Fragment.InF4 F2_mut_store_vecP := by decide +kernel
theorem inF5_F2_mut_store_vec : Equiv.Fragment.InF5 F2_mut_store_vecP := by decide +kernel
theorem inF6_F2_mut_store_vec : Equiv.Fragment.InF6 F2_mut_store_vecP := by decide +kernel
theorem inF3fr_F2_mut_store_vec : Equiv.Fragment.InF3fr F2_mut_store_vecP := by decide +kernel
theorem inF4fr_F2_mut_store_vec : Equiv.Fragment.InF4fr F2_mut_store_vecP := by decide +kernel
theorem inF5fr_F2_mut_store_vec : Equiv.Fragment.InF5fr F2_mut_store_vecP := by decide +kernel
theorem inF6fr_F2_mut_store_vec : Equiv.Fragment.InF6fr F2_mut_store_vecP := by decide +kernel

end Equiv.Examples.P3dF2
