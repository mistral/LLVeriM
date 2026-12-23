import Equiv.Corr.FragmentExamples
import Equiv.Obs
import Equiv.FragmentXMono

/-!
# Corpus pairs for the whole-program theorems

Each pair is a program of
level F6 (in F6 or F6fr, not in F5fr): a corpus dump new at the level,
or a pinned program with Vellvm's own dump, whose module LLVM2Lean's front end gives (`ll_file%`),
such that `CorrP` holds (`corrP_<name>`), the whole values of the two runs agree, and
Vellvm's run is short. `<name>Obs` is Vellvm's observation of the run, as data: the theorems about
the runs are not here (`Equiv.Whole`). Everything is checked by `decide +kernel` or `simp`, with no
evaluation by compiled code.
-/

namespace Equiv.Examples.P3dF6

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

/-! ## `data/p3d-programs/F6/null_int.ll` (F6, F6fr) -/

def F6_null_intP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F6/null_int.ll.v.ast"
def F6_null_intV : VProg := vellvm_prog% "data/p3d-programs/F6/null_int.ll.v.ast"
def F6_null_intM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F6/null_int.ll"
/-- Vellvm's observation of `data/p3d-programs/F6/null_int.ll` (the differential runs). -/
def F6_null_intObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF6_F6_null_int : Equiv.Fragment.InF6 F6_null_intP := by decide +kernel
theorem inF6fr_F6_null_int : Equiv.Fragment.InF6fr F6_null_intP := by decide +kernel
theorem not_inF5fr_F6_null_int : ¬ Equiv.Fragment.InF5fr F6_null_intP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F6_null_int : lower F6_null_intP = F6_null_intV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F6_null_intP, F6_null_intV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F6_null_int : CorrP F6_null_intP F6_null_intM :=
  ⟨lower_F6_null_int ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F6/ptr_icmp.ll` (F6, F6fr) -/

def F6_ptr_icmpP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F6/ptr_icmp.ll.v.ast"
def F6_ptr_icmpV : VProg := vellvm_prog% "data/p3d-programs/F6/ptr_icmp.ll.v.ast"
def F6_ptr_icmpM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F6/ptr_icmp.ll"
/-- Vellvm's observation of `data/p3d-programs/F6/ptr_icmp.ll` (the differential runs). -/
def F6_ptr_icmpObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 3)))
theorem inF6_F6_ptr_icmp : Equiv.Fragment.InF6 F6_ptr_icmpP := by decide +kernel
theorem inF6fr_F6_ptr_icmp : Equiv.Fragment.InF6fr F6_ptr_icmpP := by decide +kernel
theorem not_inF5fr_F6_ptr_icmp : ¬ Equiv.Fragment.InF5fr F6_ptr_icmpP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F6_ptr_icmp : lower F6_ptr_icmpP = F6_ptr_icmpV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F6_ptr_icmpP, F6_ptr_icmpV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F6_ptr_icmp : CorrP F6_ptr_icmpP F6_ptr_icmpM :=
  ⟨lower_F6_ptr_icmp ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `data/p3d-programs/F6/ptrdiff.ll` (F6, F6fr) -/

def F6_ptrdiffP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F6/ptrdiff.ll.v.ast"
def F6_ptrdiffV : VProg := vellvm_prog% "data/p3d-programs/F6/ptrdiff.ll.v.ast"
def F6_ptrdiffM : LLVM2Lean.IR.Module := ll_file% "data/p3d-programs/F6/ptrdiff.ll"
/-- Vellvm's observation of `data/p3d-programs/F6/ptrdiff.ll` (the differential runs). -/
def F6_ptrdiffObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 24)))
theorem inF6_F6_ptrdiff : Equiv.Fragment.InF6 F6_ptrdiffP := by decide +kernel
theorem inF6fr_F6_ptrdiff : Equiv.Fragment.InF6fr F6_ptrdiffP := by decide +kernel
theorem not_inF5fr_F6_ptrdiff : ¬ Equiv.Fragment.InF5fr F6_ptrdiffP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_F6_ptrdiff : lower F6_ptrdiffP = F6_ptrdiffV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [F6_ptrdiffP, F6_ptrdiffV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_F6_ptrdiff : CorrP F6_ptrdiffP F6_ptrdiffM :=
  ⟨lower_F6_ptrdiff ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/ptr_agg_int.ll` (F6, F6fr) -/

def s0_fidelity_ptr_agg_intP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptr_agg_int.ll.v.ast"
def s0_fidelity_ptr_agg_intV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptr_agg_int.ll.v.ast"
def s0_fidelity_ptr_agg_intM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/ptr_agg_int.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/ptr_agg_int.ll`
(the differential runs). -/
def s0_fidelity_ptr_agg_intObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF6_s0_fidelity_ptr_agg_int : Equiv.Fragment.InF6 s0_fidelity_ptr_agg_intP := by decide +kernel
theorem inF6fr_s0_fidelity_ptr_agg_int : Equiv.Fragment.InF6fr s0_fidelity_ptr_agg_intP := by decide +kernel
theorem not_inF5fr_s0_fidelity_ptr_agg_int : ¬ Equiv.Fragment.InF5fr s0_fidelity_ptr_agg_intP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_ptr_agg_int : lower s0_fidelity_ptr_agg_intP = s0_fidelity_ptr_agg_intV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_ptr_agg_intP, s0_fidelity_ptr_agg_intV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_fidelity_ptr_agg_int : CorrP s0_fidelity_ptr_agg_intP s0_fidelity_ptr_agg_intM :=
  ⟨lower_s0_fidelity_ptr_agg_int ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll` (F6, F6fr)

Marked: E3 by D-0020 (both-allowed): an `alloca`'s address is an implementation choice (LangRef c46feed:12304-12309), Vellvm's one allocator gives 44, LLVM2Lean's det layout 48; LLVM2Lean reaches Vellvm's 44 at an oracle list of length 3 (D-0020's `D0020_e3`). -/

def s0_fidelity_ptraddrP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll.v.ast"
def s0_fidelity_ptraddrV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll.v.ast"
def s0_fidelity_ptraddrM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll`
(the differential runs). -/
def s0_fidelity_ptraddrObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 44)))
theorem inF6_s0_fidelity_ptraddr : Equiv.Fragment.InF6 s0_fidelity_ptraddrP := by decide +kernel
theorem inF6fr_s0_fidelity_ptraddr : Equiv.Fragment.InF6fr s0_fidelity_ptraddrP := by decide +kernel
theorem not_inF5fr_s0_fidelity_ptraddr : ¬ Equiv.Fragment.InF5fr s0_fidelity_ptraddrP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_ptraddr : lower s0_fidelity_ptraddrP = s0_fidelity_ptraddrV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_ptraddrP, s0_fidelity_ptraddrV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_fidelity_ptraddr : CorrP s0_fidelity_ptraddrP s0_fidelity_ptraddrM :=
  ⟨lower_s0_fidelity_ptraddr ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_oob.ll` (F6, F6fr) -/

def s0_provenance_prv_gep_inbounds_oobP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_oob.ll.v.ast"
def s0_provenance_prv_gep_inbounds_oobV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_oob.ll.v.ast"
def s0_provenance_prv_gep_inbounds_oobM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_oob.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_oob.ll`
(the differential runs). -/
def s0_provenance_prv_gep_inbounds_oobObs : Equiv.Obs dvalue := .fin {} .ub
theorem inF6_s0_provenance_prv_gep_inbounds_oob : Equiv.Fragment.InF6 s0_provenance_prv_gep_inbounds_oobP := by decide +kernel
theorem inF6fr_s0_provenance_prv_gep_inbounds_oob : Equiv.Fragment.InF6fr s0_provenance_prv_gep_inbounds_oobP := by decide +kernel
theorem not_inF5fr_s0_provenance_prv_gep_inbounds_oob : ¬ Equiv.Fragment.InF5fr s0_provenance_prv_gep_inbounds_oobP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_provenance_prv_gep_inbounds_oob : lower s0_provenance_prv_gep_inbounds_oobP = s0_provenance_prv_gep_inbounds_oobV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_provenance_prv_gep_inbounds_oobP, s0_provenance_prv_gep_inbounds_oobV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_provenance_prv_gep_inbounds_oob : CorrP s0_provenance_prv_gep_inbounds_oobP s0_provenance_prv_gep_inbounds_oobM :=
  ⟨lower_s0_provenance_prv_gep_inbounds_oob ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_sole.ll` (F6, F6fr) -/

def s0_provenance_prv_gep_inbounds_soleP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_sole.ll.v.ast"
def s0_provenance_prv_gep_inbounds_soleV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_sole.ll.v.ast"
def s0_provenance_prv_gep_inbounds_soleM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_sole.ll"
/-- Vellvm's observation of
`third_party/llvm2lean/corpus/stage0/provenance/prv_gep_inbounds_sole.ll`
(the differential runs). -/
def s0_provenance_prv_gep_inbounds_soleObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 11)))
theorem inF6_s0_provenance_prv_gep_inbounds_sole : Equiv.Fragment.InF6 s0_provenance_prv_gep_inbounds_soleP := by decide +kernel
theorem inF6fr_s0_provenance_prv_gep_inbounds_sole : Equiv.Fragment.InF6fr s0_provenance_prv_gep_inbounds_soleP := by decide +kernel
theorem not_inF5fr_s0_provenance_prv_gep_inbounds_sole : ¬ Equiv.Fragment.InF5fr s0_provenance_prv_gep_inbounds_soleP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_provenance_prv_gep_inbounds_sole : lower s0_provenance_prv_gep_inbounds_soleP = s0_provenance_prv_gep_inbounds_soleV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_provenance_prv_gep_inbounds_soleP, s0_provenance_prv_gep_inbounds_soleV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_provenance_prv_gep_inbounds_sole : CorrP s0_provenance_prv_gep_inbounds_soleP s0_provenance_prv_gep_inbounds_soleM :=
  ⟨lower_s0_provenance_prv_gep_inbounds_sole ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_misaligned.ll` (F6, F6fr) -/

def s0_provenance_prv_misalignedP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_misaligned.ll.v.ast"
def s0_provenance_prv_misalignedV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_misaligned.ll.v.ast"
def s0_provenance_prv_misalignedM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_misaligned.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/provenance/prv_misaligned.ll`
(the differential runs). -/
def s0_provenance_prv_misalignedObs : Equiv.Obs dvalue := .fin {} .ub
theorem inF6_s0_provenance_prv_misaligned : Equiv.Fragment.InF6 s0_provenance_prv_misalignedP := by decide +kernel
theorem inF6fr_s0_provenance_prv_misaligned : Equiv.Fragment.InF6fr s0_provenance_prv_misalignedP := by decide +kernel
theorem not_inF5fr_s0_provenance_prv_misaligned : ¬ Equiv.Fragment.InF5fr s0_provenance_prv_misalignedP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_provenance_prv_misaligned : lower s0_provenance_prv_misalignedP = s0_provenance_prv_misalignedV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_provenance_prv_misalignedP, s0_provenance_prv_misalignedV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_provenance_prv_misaligned : CorrP s0_provenance_prv_misalignedP s0_provenance_prv_misalignedM :=
  ⟨lower_s0_provenance_prv_misaligned ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_oob_inside.ll` (F6, F6fr) -/

def s0_provenance_prv_oob_insideP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_oob_inside.ll.v.ast"
def s0_provenance_prv_oob_insideV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_oob_inside.ll.v.ast"
def s0_provenance_prv_oob_insideM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_oob_inside.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/provenance/prv_oob_inside.ll`
(the differential runs). -/
def s0_provenance_prv_oob_insideObs : Equiv.Obs dvalue := .fin {} .ub
theorem inF6_s0_provenance_prv_oob_inside : Equiv.Fragment.InF6 s0_provenance_prv_oob_insideP := by decide +kernel
theorem inF6fr_s0_provenance_prv_oob_inside : Equiv.Fragment.InF6fr s0_provenance_prv_oob_insideP := by decide +kernel
theorem not_inF5fr_s0_provenance_prv_oob_inside : ¬ Equiv.Fragment.InF5fr s0_provenance_prv_oob_insideP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_provenance_prv_oob_inside : lower s0_provenance_prv_oob_insideP = s0_provenance_prv_oob_insideV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_provenance_prv_oob_insideP, s0_provenance_prv_oob_insideV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_provenance_prv_oob_inside : CorrP s0_provenance_prv_oob_insideP s0_provenance_prv_oob_insideM :=
  ⟨lower_s0_provenance_prv_oob_inside ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_roundtrip_offset.ll` (F6, F6fr) -/

def s0_provenance_prv_roundtrip_offsetP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_roundtrip_offset.ll.v.ast"
def s0_provenance_prv_roundtrip_offsetV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_roundtrip_offset.ll.v.ast"
def s0_provenance_prv_roundtrip_offsetM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_roundtrip_offset.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/provenance/prv_roundtrip_offset.ll`
(the differential runs). -/
def s0_provenance_prv_roundtrip_offsetObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 7)))
theorem inF6_s0_provenance_prv_roundtrip_offset : Equiv.Fragment.InF6 s0_provenance_prv_roundtrip_offsetP := by decide +kernel
theorem inF6fr_s0_provenance_prv_roundtrip_offset : Equiv.Fragment.InF6fr s0_provenance_prv_roundtrip_offsetP := by decide +kernel
theorem not_inF5fr_s0_provenance_prv_roundtrip_offset : ¬ Equiv.Fragment.InF5fr s0_provenance_prv_roundtrip_offsetP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_provenance_prv_roundtrip_offset : lower s0_provenance_prv_roundtrip_offsetP = s0_provenance_prv_roundtrip_offsetV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_provenance_prv_roundtrip_offsetP, s0_provenance_prv_roundtrip_offsetV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_provenance_prv_roundtrip_offset : CorrP s0_provenance_prv_roundtrip_offsetP s0_provenance_prv_roundtrip_offsetM :=
  ⟨lower_s0_provenance_prv_roundtrip_offset ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_slice_ops.ll` (F6fr) -/

def s0_provenance_prv_slice_opsP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_slice_ops.ll.v.ast"
def s0_provenance_prv_slice_opsV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_slice_ops.ll.v.ast"
def s0_provenance_prv_slice_opsM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_slice_ops.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/provenance/prv_slice_ops.ll`
(the differential runs). -/
def s0_provenance_prv_slice_opsObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 35)))
theorem inF6fr_s0_provenance_prv_slice_ops : Equiv.Fragment.InF6fr s0_provenance_prv_slice_opsP := by decide +kernel
theorem not_inF5fr_s0_provenance_prv_slice_ops : ¬ Equiv.Fragment.InF5fr s0_provenance_prv_slice_opsP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_provenance_prv_slice_ops : lower s0_provenance_prv_slice_opsP = s0_provenance_prv_slice_opsV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_provenance_prv_slice_opsP, s0_provenance_prv_slice_opsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_provenance_prv_slice_ops : CorrP s0_provenance_prv_slice_opsP s0_provenance_prv_slice_opsM :=
  ⟨lower_s0_provenance_prv_slice_ops ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_tagged.ll` (F6, F6fr) -/

def s0_provenance_prv_taggedP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_tagged.ll.v.ast"
def s0_provenance_prv_taggedV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_tagged.ll.v.ast"
def s0_provenance_prv_taggedM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_tagged.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/provenance/prv_tagged.ll`
(the differential runs). -/
def s0_provenance_prv_taggedObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 102)))
theorem inF6_s0_provenance_prv_tagged : Equiv.Fragment.InF6 s0_provenance_prv_taggedP := by decide +kernel
theorem inF6fr_s0_provenance_prv_tagged : Equiv.Fragment.InF6fr s0_provenance_prv_taggedP := by decide +kernel
theorem not_inF5fr_s0_provenance_prv_tagged : ¬ Equiv.Fragment.InF5fr s0_provenance_prv_taggedP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_provenance_prv_tagged : lower s0_provenance_prv_taggedP = s0_provenance_prv_taggedV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_provenance_prv_taggedP, s0_provenance_prv_taggedV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_provenance_prv_tagged : CorrP s0_provenance_prv_taggedP s0_provenance_prv_taggedM :=
  ⟨lower_s0_provenance_prv_tagged ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_transitive.ll` (F6, F6fr) -/

def s0_provenance_prv_transitiveP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_transitive.ll.v.ast"
def s0_provenance_prv_transitiveV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_transitive.ll.v.ast"
def s0_provenance_prv_transitiveM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_transitive.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/provenance/prv_transitive.ll`
(the differential runs). -/
def s0_provenance_prv_transitiveObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 33)))
theorem inF6_s0_provenance_prv_transitive : Equiv.Fragment.InF6 s0_provenance_prv_transitiveP := by decide +kernel
theorem inF6fr_s0_provenance_prv_transitive : Equiv.Fragment.InF6fr s0_provenance_prv_transitiveP := by decide +kernel
theorem not_inF5fr_s0_provenance_prv_transitive : ¬ Equiv.Fragment.InF5fr s0_provenance_prv_transitiveP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_provenance_prv_transitive : lower s0_provenance_prv_transitiveP = s0_provenance_prv_transitiveV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_provenance_prv_transitiveP, s0_provenance_prv_transitiveV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_provenance_prv_transitive : CorrP s0_provenance_prv_transitiveP s0_provenance_prv_transitiveM :=
  ⟨lower_s0_provenance_prv_transitive ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/provenance/prv_two_contrib.ll` (F6, F6fr) -/

def s0_provenance_prv_two_contribP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_two_contrib.ll.v.ast"
def s0_provenance_prv_two_contribV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_two_contrib.ll.v.ast"
def s0_provenance_prv_two_contribM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_two_contrib.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/provenance/prv_two_contrib.ll`
(the differential runs). -/
def s0_provenance_prv_two_contribObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 11)))
theorem inF6_s0_provenance_prv_two_contrib : Equiv.Fragment.InF6 s0_provenance_prv_two_contribP := by decide +kernel
theorem inF6fr_s0_provenance_prv_two_contrib : Equiv.Fragment.InF6fr s0_provenance_prv_two_contribP := by decide +kernel
theorem not_inF5fr_s0_provenance_prv_two_contrib : ¬ Equiv.Fragment.InF5fr s0_provenance_prv_two_contribP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_provenance_prv_two_contrib : lower s0_provenance_prv_two_contribP = s0_provenance_prv_two_contribV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_provenance_prv_two_contribP, s0_provenance_prv_two_contribV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_s0_provenance_prv_two_contrib : CorrP s0_provenance_prv_two_contribP s0_provenance_prv_two_contribM :=
  ⟨lower_s0_provenance_prv_two_contrib ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## Mutations of level F6

Near-misses that fail F6 and F6fr for the clause named (condition (d));
a membership in a later fragment shows the level's clause is the one that fails. -/

/-- `ptr_icmp_i24.ll`: ptr_icmp over [4 x i24]: memory types must have byte widths
(memTyOk, D-0006) -/
def F6_mut_ptr_icmp_i24P : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F6/mut/ptr_icmp_i24.ll.v.ast"
theorem not_inF6_F6_mut_ptr_icmp_i24 : ¬ Equiv.Fragment.InF6 F6_mut_ptr_icmp_i24P := by decide +kernel
theorem not_inF6fr_F6_mut_ptr_icmp_i24 : ¬ Equiv.Fragment.InF6fr F6_mut_ptr_icmp_i24P := by decide +kernel

end Equiv.Examples.P3dF6
