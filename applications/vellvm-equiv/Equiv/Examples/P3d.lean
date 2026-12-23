import Equiv.Corr.FragmentExamples
import Equiv.Obs

/-!
# examples: corpus pairs for the whole-program theorems

Each pair is a program of
Vellvm's dumps in F0/F1/F0fr/F1fr whose module LLVM2Lean's front end gives (`ll_file%`), such that
`CorrP` holds (`corrP_<name>`), the whole values of the two runs agree, and
Vellvm's run is short. `<name>Obs` is Vellvm's observation of the run, as data: the theorems about
the runs are not here (`Equiv.Whole`). Everything is checked by `decide +kernel` or `simp`, with no
evaluation by compiled code.
-/

namespace Equiv.Examples.P3d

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

/-! ## `third_party/llvm2lean/corpus/stage0/coverage/flags_poison.ll` (F0fr, F1fr) -/

def s0_coverage_flags_poisonP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/flags_poison.ll.v.ast"
def s0_coverage_flags_poisonV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/flags_poison.ll.v.ast"
def s0_coverage_flags_poisonM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/coverage/flags_poison.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/coverage/flags_poison.ll` (the
differential runs). -/
def s0_coverage_flags_poisonObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF0fr_s0_coverage_flags_poison : Equiv.Fragment.InF0fr s0_coverage_flags_poisonP := by decide +kernel
theorem inF1fr_s0_coverage_flags_poison : Equiv.Fragment.InF1fr s0_coverage_flags_poisonP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_coverage_flags_poison : lower s0_coverage_flags_poisonP = s0_coverage_flags_poisonV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_coverage_flags_poisonP, s0_coverage_flags_poisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_coverage_flags_poison : CorrP s0_coverage_flags_poisonP s0_coverage_flags_poisonM :=
  ⟨lower_s0_coverage_flags_poison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/divzero.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_divzeroP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/divzero.ll.v.ast"
def s0_fidelity_divzeroV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/divzero.ll.v.ast"
def s0_fidelity_divzeroM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/divzero.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/divzero.ll` (the
differential runs). -/
def s0_fidelity_divzeroObs : Equiv.Obs dvalue := .fin {} .ub
theorem inF0_s0_fidelity_divzero : Equiv.Fragment.InF0 s0_fidelity_divzeroP := by decide +kernel
theorem inF1_s0_fidelity_divzero : Equiv.Fragment.InF1 s0_fidelity_divzeroP := by decide +kernel
theorem inF0fr_s0_fidelity_divzero : Equiv.Fragment.InF0fr s0_fidelity_divzeroP := by decide +kernel
theorem inF1fr_s0_fidelity_divzero : Equiv.Fragment.InF1fr s0_fidelity_divzeroP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_divzero : lower s0_fidelity_divzeroP = s0_fidelity_divzeroV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_divzeroP, s0_fidelity_divzeroV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_divzero : CorrP s0_fidelity_divzeroP s0_fidelity_divzeroM :=
  ⟨lower_s0_fidelity_divzero ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/freeze.ll` (F0fr, F1fr) -/

def s0_fidelity_freezeP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freeze.ll.v.ast"
def s0_fidelity_freezeV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freeze.ll.v.ast"
def s0_fidelity_freezeM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/freeze.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/freeze.ll` (the
differential runs). -/
def s0_fidelity_freezeObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF0fr_s0_fidelity_freeze : Equiv.Fragment.InF0fr s0_fidelity_freezeP := by decide +kernel
theorem inF1fr_s0_fidelity_freeze : Equiv.Fragment.InF1fr s0_fidelity_freezeP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_freeze : lower s0_fidelity_freezeP = s0_fidelity_freezeV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_freezeP, s0_fidelity_freezeV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_freeze : CorrP s0_fidelity_freezeP s0_fidelity_freezeM :=
  ⟨lower_s0_fidelity_freeze ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll` (F0fr, F1fr) -/

def s0_fidelity_freezepoisonP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll.v.ast"
def s0_fidelity_freezepoisonV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll.v.ast"
def s0_fidelity_freezepoisonM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll` (the
differential runs). -/
def s0_fidelity_freezepoisonObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF0fr_s0_fidelity_freezepoison : Equiv.Fragment.InF0fr s0_fidelity_freezepoisonP := by decide +kernel
theorem inF1fr_s0_fidelity_freezepoison : Equiv.Fragment.InF1fr s0_fidelity_freezepoisonP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_freezepoison : lower s0_fidelity_freezepoisonP = s0_fidelity_freezepoisonV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_freezepoisonP, s0_fidelity_freezepoisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_freezepoison : CorrP s0_fidelity_freezepoisonP s0_fidelity_freezepoisonM :=
  ⟨lower_s0_fidelity_freezepoison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_mainargsP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll.v.ast"
def s0_fidelity_mainargsV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll.v.ast"
def s0_fidelity_mainargsM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll` (the
differential runs). -/
def s0_fidelity_mainargsObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF0_s0_fidelity_mainargs : Equiv.Fragment.InF0 s0_fidelity_mainargsP := by decide +kernel
theorem inF1_s0_fidelity_mainargs : Equiv.Fragment.InF1 s0_fidelity_mainargsP := by decide +kernel
theorem inF0fr_s0_fidelity_mainargs : Equiv.Fragment.InF0fr s0_fidelity_mainargsP := by decide +kernel
theorem inF1fr_s0_fidelity_mainargs : Equiv.Fragment.InF1fr s0_fidelity_mainargsP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_mainargs : lower s0_fidelity_mainargsP = s0_fidelity_mainargsV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_mainargsP, s0_fidelity_mainargsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_mainargs : CorrP s0_fidelity_mainargsP s0_fidelity_mainargsM :=
  ⟨lower_s0_fidelity_mainargs ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/phi2.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_phi2P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/phi2.ll.v.ast"
def s0_fidelity_phi2V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/phi2.ll.v.ast"
def s0_fidelity_phi2M : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/phi2.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/phi2.ll` (the
differential runs). -/
def s0_fidelity_phi2Obs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 2)))
theorem inF0_s0_fidelity_phi2 : Equiv.Fragment.InF0 s0_fidelity_phi2P := by decide +kernel
theorem inF1_s0_fidelity_phi2 : Equiv.Fragment.InF1 s0_fidelity_phi2P := by decide +kernel
theorem inF0fr_s0_fidelity_phi2 : Equiv.Fragment.InF0fr s0_fidelity_phi2P := by decide +kernel
theorem inF1fr_s0_fidelity_phi2 : Equiv.Fragment.InF1fr s0_fidelity_phi2P := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_phi2 : lower s0_fidelity_phi2P = s0_fidelity_phi2V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_phi2P, s0_fidelity_phi2V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_phi2 : CorrP s0_fidelity_phi2P s0_fidelity_phi2M :=
  ⟨lower_s0_fidelity_phi2 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_poison_brP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll.v.ast"
def s0_fidelity_poison_brV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll.v.ast"
def s0_fidelity_poison_brM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll` (the
differential runs). -/
def s0_fidelity_poison_brObs : Equiv.Obs dvalue := .fin {} .ub
theorem inF0_s0_fidelity_poison_br : Equiv.Fragment.InF0 s0_fidelity_poison_brP := by decide +kernel
theorem inF1_s0_fidelity_poison_br : Equiv.Fragment.InF1 s0_fidelity_poison_brP := by decide +kernel
theorem inF0fr_s0_fidelity_poison_br : Equiv.Fragment.InF0fr s0_fidelity_poison_brP := by decide +kernel
theorem inF1fr_s0_fidelity_poison_br : Equiv.Fragment.InF1fr s0_fidelity_poison_brP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_poison_br : lower s0_fidelity_poison_brP = s0_fidelity_poison_brV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_poison_brP, s0_fidelity_poison_brV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_poison_br : CorrP s0_fidelity_poison_brP s0_fidelity_poison_brM :=
  ⟨lower_s0_fidelity_poison_br ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/poison_ret.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_poison_retP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/poison_ret.ll.v.ast"
def s0_fidelity_poison_retV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/poison_ret.ll.v.ast"
def s0_fidelity_poison_retM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/poison_ret.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/poison_ret.ll` (the
differential runs). -/
def s0_fidelity_poison_retObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_s0_fidelity_poison_ret : Equiv.Fragment.InF0 s0_fidelity_poison_retP := by decide +kernel
theorem inF1_s0_fidelity_poison_ret : Equiv.Fragment.InF1 s0_fidelity_poison_retP := by decide +kernel
theorem inF0fr_s0_fidelity_poison_ret : Equiv.Fragment.InF0fr s0_fidelity_poison_retP := by decide +kernel
theorem inF1fr_s0_fidelity_poison_ret : Equiv.Fragment.InF1fr s0_fidelity_poison_retP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_poison_ret : lower s0_fidelity_poison_retP = s0_fidelity_poison_retV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_poison_retP, s0_fidelity_poison_retV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_poison_ret : CorrP s0_fidelity_poison_retP s0_fidelity_poison_retM :=
  ⟨lower_s0_fidelity_poison_ret ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll` (F1, F1fr) -/

def s0_fidelity_recurseP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll.v.ast"
def s0_fidelity_recurseV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll.v.ast"
def s0_fidelity_recurseM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll`
    (the differential runs). -/
def s0_fidelity_recurseObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 232)))
theorem inF1_s0_fidelity_recurse : Equiv.Fragment.InF1 s0_fidelity_recurseP := by decide +kernel
theorem inF1fr_s0_fidelity_recurse : Equiv.Fragment.InF1fr s0_fidelity_recurseP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_recurse : lower s0_fidelity_recurseP = s0_fidelity_recurseV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs s0_fidelity_recurseP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs s0_fidelity_recurseP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs s0_fidelity_recurseP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, s0_fidelity_recurseP, s0_fidelity_recurseV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_recurse : CorrP s0_fidelity_recurseP s0_fidelity_recurseM :=
  ⟨lower_s0_fidelity_recurse ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/ret.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_retP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret.ll.v.ast"
def s0_fidelity_retV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret.ll.v.ast"
def s0_fidelity_retM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/ret.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/ret.ll`
    (the differential runs). -/
def s0_fidelity_retObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))
theorem inF0_s0_fidelity_ret : Equiv.Fragment.InF0 s0_fidelity_retP := by decide +kernel
theorem inF1_s0_fidelity_ret : Equiv.Fragment.InF1 s0_fidelity_retP := by decide +kernel
theorem inF0fr_s0_fidelity_ret : Equiv.Fragment.InF0fr s0_fidelity_retP := by decide +kernel
theorem inF1fr_s0_fidelity_ret : Equiv.Fragment.InF1fr s0_fidelity_retP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_ret : lower s0_fidelity_retP = s0_fidelity_retV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_retP, s0_fidelity_retV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_ret : CorrP s0_fidelity_retP s0_fidelity_retM :=
  ⟨lower_s0_fidelity_ret ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_ret1P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast"
def s0_fidelity_ret1V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll.v.ast"
def s0_fidelity_ret1M : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/ret1.ll`
    (the differential runs). -/
def s0_fidelity_ret1Obs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF0_s0_fidelity_ret1 : Equiv.Fragment.InF0 s0_fidelity_ret1P := by decide +kernel
theorem inF1_s0_fidelity_ret1 : Equiv.Fragment.InF1 s0_fidelity_ret1P := by decide +kernel
theorem inF0fr_s0_fidelity_ret1 : Equiv.Fragment.InF0fr s0_fidelity_ret1P := by decide +kernel
theorem inF1fr_s0_fidelity_ret1 : Equiv.Fragment.InF1fr s0_fidelity_ret1P := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_ret1 : lower s0_fidelity_ret1P = s0_fidelity_ret1V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_ret1P, s0_fidelity_ret1V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_ret1 : CorrP s0_fidelity_ret1P s0_fidelity_ret1M :=
  ⟨lower_s0_fidelity_ret1 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/sdivmin.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_sdivminP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/sdivmin.ll.v.ast"
def s0_fidelity_sdivminV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/sdivmin.ll.v.ast"
def s0_fidelity_sdivminM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/sdivmin.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/sdivmin.ll`
    (the differential runs). -/
def s0_fidelity_sdivminObs : Equiv.Obs dvalue := .fin {} .ub
theorem inF0_s0_fidelity_sdivmin : Equiv.Fragment.InF0 s0_fidelity_sdivminP := by decide +kernel
theorem inF1_s0_fidelity_sdivmin : Equiv.Fragment.InF1 s0_fidelity_sdivminP := by decide +kernel
theorem inF0fr_s0_fidelity_sdivmin : Equiv.Fragment.InF0fr s0_fidelity_sdivminP := by decide +kernel
theorem inF1fr_s0_fidelity_sdivmin : Equiv.Fragment.InF1fr s0_fidelity_sdivminP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_sdivmin : lower s0_fidelity_sdivminP = s0_fidelity_sdivminV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_sdivminP, s0_fidelity_sdivminV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_sdivmin : CorrP s0_fidelity_sdivminP s0_fidelity_sdivminM :=
  ⟨lower_s0_fidelity_sdivmin ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/selpoison.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_selpoisonP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/selpoison.ll.v.ast"
def s0_fidelity_selpoisonV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/selpoison.ll.v.ast"
def s0_fidelity_selpoisonM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/selpoison.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/selpoison.ll`
    (the differential runs). -/
def s0_fidelity_selpoisonObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_s0_fidelity_selpoison : Equiv.Fragment.InF0 s0_fidelity_selpoisonP := by decide +kernel
theorem inF1_s0_fidelity_selpoison : Equiv.Fragment.InF1 s0_fidelity_selpoisonP := by decide +kernel
theorem inF0fr_s0_fidelity_selpoison : Equiv.Fragment.InF0fr s0_fidelity_selpoisonP := by decide +kernel
theorem inF1fr_s0_fidelity_selpoison : Equiv.Fragment.InF1fr s0_fidelity_selpoisonP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_selpoison : lower s0_fidelity_selpoisonP = s0_fidelity_selpoisonV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_selpoisonP, s0_fidelity_selpoisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_selpoison : CorrP s0_fidelity_selpoisonP s0_fidelity_selpoisonM :=
  ⟨lower_s0_fidelity_selpoison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/shiftover.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_shiftoverP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/shiftover.ll.v.ast"
def s0_fidelity_shiftoverV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/shiftover.ll.v.ast"
def s0_fidelity_shiftoverM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/shiftover.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/shiftover.ll`
    (the differential runs). -/
def s0_fidelity_shiftoverObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_s0_fidelity_shiftover : Equiv.Fragment.InF0 s0_fidelity_shiftoverP := by decide +kernel
theorem inF1_s0_fidelity_shiftover : Equiv.Fragment.InF1 s0_fidelity_shiftoverP := by decide +kernel
theorem inF0fr_s0_fidelity_shiftover : Equiv.Fragment.InF0fr s0_fidelity_shiftoverP := by decide +kernel
theorem inF1fr_s0_fidelity_shiftover : Equiv.Fragment.InF1fr s0_fidelity_shiftoverP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_shiftover : lower s0_fidelity_shiftoverP = s0_fidelity_shiftoverV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_shiftoverP, s0_fidelity_shiftoverV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_shiftover : CorrP s0_fidelity_shiftoverP s0_fidelity_shiftoverM :=
  ⟨lower_s0_fidelity_shiftover ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/udivpoison.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_udivpoisonP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/udivpoison.ll.v.ast"
def s0_fidelity_udivpoisonV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/udivpoison.ll.v.ast"
def s0_fidelity_udivpoisonM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/udivpoison.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/udivpoison.ll`
    (the differential runs). -/
def s0_fidelity_udivpoisonObs : Equiv.Obs dvalue := .fin {} .ub
theorem inF0_s0_fidelity_udivpoison : Equiv.Fragment.InF0 s0_fidelity_udivpoisonP := by decide +kernel
theorem inF1_s0_fidelity_udivpoison : Equiv.Fragment.InF1 s0_fidelity_udivpoisonP := by decide +kernel
theorem inF0fr_s0_fidelity_udivpoison : Equiv.Fragment.InF0fr s0_fidelity_udivpoisonP := by decide +kernel
theorem inF1fr_s0_fidelity_udivpoison : Equiv.Fragment.InF1fr s0_fidelity_udivpoisonP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_udivpoison : lower s0_fidelity_udivpoisonP = s0_fidelity_udivpoisonV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_udivpoisonP, s0_fidelity_udivpoisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_udivpoison : CorrP s0_fidelity_udivpoisonP s0_fidelity_udivpoisonM :=
  ⟨lower_s0_fidelity_udivpoison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/undef.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_undefP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/undef.ll.v.ast"
def s0_fidelity_undefV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/undef.ll.v.ast"
def s0_fidelity_undefM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/undef.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/undef.ll`
    (the differential runs). -/
def s0_fidelity_undefObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_s0_fidelity_undef : Equiv.Fragment.InF0 s0_fidelity_undefP := by decide +kernel
theorem inF1_s0_fidelity_undef : Equiv.Fragment.InF1 s0_fidelity_undefP := by decide +kernel
theorem inF0fr_s0_fidelity_undef : Equiv.Fragment.InF0fr s0_fidelity_undefP := by decide +kernel
theorem inF1fr_s0_fidelity_undef : Equiv.Fragment.InF1fr s0_fidelity_undefP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_undef : lower s0_fidelity_undefP = s0_fidelity_undefV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_undefP, s0_fidelity_undefV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_undef : CorrP s0_fidelity_undefP s0_fidelity_undefM :=
  ⟨lower_s0_fidelity_undef ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage0/fidelity/unreach.ll` (F0, F1, F0fr, F1fr) -/

def s0_fidelity_unreachP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/unreach.ll.v.ast"
def s0_fidelity_unreachV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/unreach.ll.v.ast"
def s0_fidelity_unreachM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/unreach.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage0/fidelity/unreach.ll` (the differential runs). -/
def s0_fidelity_unreachObs : Equiv.Obs dvalue := .fin {} .ub
theorem inF0_s0_fidelity_unreach : Equiv.Fragment.InF0 s0_fidelity_unreachP := by decide +kernel
theorem inF1_s0_fidelity_unreach : Equiv.Fragment.InF1 s0_fidelity_unreachP := by decide +kernel
theorem inF0fr_s0_fidelity_unreach : Equiv.Fragment.InF0fr s0_fidelity_unreachP := by decide +kernel
theorem inF1fr_s0_fidelity_unreach : Equiv.Fragment.InF1fr s0_fidelity_unreachP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s0_fidelity_unreach : lower s0_fidelity_unreachP = s0_fidelity_unreachV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s0_fidelity_unreachP, s0_fidelity_unreachV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s0_fidelity_unreach : CorrP s0_fidelity_unreachP s0_fidelity_unreachM :=
  ⟨lower_s0_fidelity_unreach ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage1/expanded/main.ll` (F0, F1, F0fr, F1fr) -/

def s1_expanded_mainP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/expanded/main.ll.v.ast"
def s1_expanded_mainV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/expanded/main.ll.v.ast"
def s1_expanded_mainM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage1/expanded/main.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage1/expanded/main.ll` (the differential runs). -/
def s1_expanded_mainObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF0_s1_expanded_main : Equiv.Fragment.InF0 s1_expanded_mainP := by decide +kernel
theorem inF1_s1_expanded_main : Equiv.Fragment.InF1 s1_expanded_mainP := by decide +kernel
theorem inF0fr_s1_expanded_main : Equiv.Fragment.InF0fr s1_expanded_mainP := by decide +kernel
theorem inF1fr_s1_expanded_main : Equiv.Fragment.InF1fr s1_expanded_mainP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s1_expanded_main : lower s1_expanded_mainP = s1_expanded_mainV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s1_expanded_mainP, s1_expanded_mainV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s1_expanded_main : CorrP s1_expanded_mainP s1_expanded_mainM :=
  ⟨lower_s1_expanded_main ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage1/expanded/main2.ll` (F0, F1, F0fr, F1fr) -/

def s1_expanded_main2P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/expanded/main2.ll.v.ast"
def s1_expanded_main2V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/expanded/main2.ll.v.ast"
def s1_expanded_main2M : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage1/expanded/main2.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage1/expanded/main2.ll` (the differential runs). -/
def s1_expanded_main2Obs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF0_s1_expanded_main2 : Equiv.Fragment.InF0 s1_expanded_main2P := by decide +kernel
theorem inF1_s1_expanded_main2 : Equiv.Fragment.InF1 s1_expanded_main2P := by decide +kernel
theorem inF0fr_s1_expanded_main2 : Equiv.Fragment.InF0fr s1_expanded_main2P := by decide +kernel
theorem inF1fr_s1_expanded_main2 : Equiv.Fragment.InF1fr s1_expanded_main2P := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s1_expanded_main2 : lower s1_expanded_main2P = s1_expanded_main2V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s1_expanded_main2P, s1_expanded_main2V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s1_expanded_main2 : CorrP s1_expanded_main2P s1_expanded_main2M :=
  ⟨lower_s1_expanded_main2 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage1/expanded/poison.ll` (F0, F1, F0fr, F1fr) -/

def s1_expanded_poisonP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/expanded/poison.ll.v.ast"
def s1_expanded_poisonV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/expanded/poison.ll.v.ast"
def s1_expanded_poisonM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage1/expanded/poison.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage1/expanded/poison.ll` (the differential runs). -/
def s1_expanded_poisonObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_s1_expanded_poison : Equiv.Fragment.InF0 s1_expanded_poisonP := by decide +kernel
theorem inF1_s1_expanded_poison : Equiv.Fragment.InF1 s1_expanded_poisonP := by decide +kernel
theorem inF0fr_s1_expanded_poison : Equiv.Fragment.InF0fr s1_expanded_poisonP := by decide +kernel
theorem inF1fr_s1_expanded_poison : Equiv.Fragment.InF1fr s1_expanded_poisonP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s1_expanded_poison : lower s1_expanded_poisonP = s1_expanded_poisonV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s1_expanded_poisonP, s1_expanded_poisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s1_expanded_poison : CorrP s1_expanded_poisonP s1_expanded_poisonM :=
  ⟨lower_s1_expanded_poison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage1/upstream/main.ll` (F0, F1, F0fr, F1fr) -/

def s1_upstream_mainP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/upstream/main.ll.v.ast"
def s1_upstream_mainV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/upstream/main.ll.v.ast"
def s1_upstream_mainM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage1/upstream/main.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage1/upstream/main.ll` (the differential runs). -/
def s1_upstream_mainObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF0_s1_upstream_main : Equiv.Fragment.InF0 s1_upstream_mainP := by decide +kernel
theorem inF1_s1_upstream_main : Equiv.Fragment.InF1 s1_upstream_mainP := by decide +kernel
theorem inF0fr_s1_upstream_main : Equiv.Fragment.InF0fr s1_upstream_mainP := by decide +kernel
theorem inF1fr_s1_upstream_main : Equiv.Fragment.InF1fr s1_upstream_mainP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s1_upstream_main : lower s1_upstream_mainP = s1_upstream_mainV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s1_upstream_mainP, s1_upstream_mainV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s1_upstream_main : CorrP s1_upstream_mainP s1_upstream_mainM :=
  ⟨lower_s1_upstream_main ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage1/upstream/main2.ll` (F0, F1, F0fr, F1fr) -/

def s1_upstream_main2P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/upstream/main2.ll.v.ast"
def s1_upstream_main2V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/upstream/main2.ll.v.ast"
def s1_upstream_main2M : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage1/upstream/main2.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage1/upstream/main2.ll` (the differential runs). -/
def s1_upstream_main2Obs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF0_s1_upstream_main2 : Equiv.Fragment.InF0 s1_upstream_main2P := by decide +kernel
theorem inF1_s1_upstream_main2 : Equiv.Fragment.InF1 s1_upstream_main2P := by decide +kernel
theorem inF0fr_s1_upstream_main2 : Equiv.Fragment.InF0fr s1_upstream_main2P := by decide +kernel
theorem inF1fr_s1_upstream_main2 : Equiv.Fragment.InF1fr s1_upstream_main2P := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s1_upstream_main2 : lower s1_upstream_main2P = s1_upstream_main2V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s1_upstream_main2P, s1_upstream_main2V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s1_upstream_main2 : CorrP s1_upstream_main2P s1_upstream_main2M :=
  ⟨lower_s1_upstream_main2 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/llvm2lean/corpus/stage1/upstream/poison.ll` (F0, F1, F0fr, F1fr) -/

def s1_upstream_poisonP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/upstream/poison.ll.v.ast"
def s1_upstream_poisonV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/upstream/poison.ll.v.ast"
def s1_upstream_poisonM : LLVM2Lean.IR.Module := ll_file% "third_party/llvm2lean/corpus/stage1/upstream/poison.ll"
/-- Vellvm's observation of `third_party/llvm2lean/corpus/stage1/upstream/poison.ll` (the differential runs). -/
def s1_upstream_poisonObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_s1_upstream_poison : Equiv.Fragment.InF0 s1_upstream_poisonP := by decide +kernel
theorem inF1_s1_upstream_poison : Equiv.Fragment.InF1 s1_upstream_poisonP := by decide +kernel
theorem inF0fr_s1_upstream_poison : Equiv.Fragment.InF0fr s1_upstream_poisonP := by decide +kernel
theorem inF1fr_s1_upstream_poison : Equiv.Fragment.InF1fr s1_upstream_poisonP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_s1_upstream_poison : lower s1_upstream_poisonP = s1_upstream_poisonV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [s1_upstream_poisonP, s1_upstream_poisonV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_s1_upstream_poison : CorrP s1_upstream_poisonP s1_upstream_poisonM :=
  ⟨lower_s1_upstream_poison ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/ll/add_twice_i8.ll` (F0, F1, F0fr, F1fr) -/

def v_ll_add_twice_i8P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/ll/add_twice_i8.ll.v.ast"
def v_ll_add_twice_i8V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ll/add_twice_i8.ll.v.ast"
def v_ll_add_twice_i8M : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/ll/add_twice_i8.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/ll/add_twice_i8.ll` (the differential runs). -/
def v_ll_add_twice_i8Obs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 29)))
theorem inF0_v_ll_add_twice_i8 : Equiv.Fragment.InF0 v_ll_add_twice_i8P := by decide +kernel
theorem inF1_v_ll_add_twice_i8 : Equiv.Fragment.InF1 v_ll_add_twice_i8P := by decide +kernel
theorem inF0fr_v_ll_add_twice_i8 : Equiv.Fragment.InF0fr v_ll_add_twice_i8P := by decide +kernel
theorem inF1fr_v_ll_add_twice_i8 : Equiv.Fragment.InF1fr v_ll_add_twice_i8P := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_ll_add_twice_i8 : lower v_ll_add_twice_i8P = v_ll_add_twice_i8V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_ll_add_twice_i8P, v_ll_add_twice_i8V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_ll_add_twice_i8 : CorrP v_ll_add_twice_i8P v_ll_add_twice_i8M :=
  ⟨lower_v_ll_add_twice_i8 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/ll/add_twice_named.ll` (F0, F1, F0fr, F1fr) -/

def v_ll_add_twice_namedP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/ll/add_twice_named.ll.v.ast"
def v_ll_add_twice_namedV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ll/add_twice_named.ll.v.ast"
def v_ll_add_twice_namedM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/ll/add_twice_named.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/ll/add_twice_named.ll`
    (the differential runs). -/
def v_ll_add_twice_namedObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 29)))
theorem inF0_v_ll_add_twice_named : Equiv.Fragment.InF0 v_ll_add_twice_namedP := by decide +kernel
theorem inF1_v_ll_add_twice_named : Equiv.Fragment.InF1 v_ll_add_twice_namedP := by decide +kernel
theorem inF0fr_v_ll_add_twice_named : Equiv.Fragment.InF0fr v_ll_add_twice_namedP := by decide +kernel
theorem inF1fr_v_ll_add_twice_named : Equiv.Fragment.InF1fr v_ll_add_twice_namedP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_ll_add_twice_named : lower v_ll_add_twice_namedP = v_ll_add_twice_namedV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_ll_add_twice_namedP, v_ll_add_twice_namedV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_ll_add_twice_named : CorrP v_ll_add_twice_namedP v_ll_add_twice_namedM :=
  ⟨lower_v_ll_add_twice_named ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/ll/generated1.ll` (F1, F1fr) -/

def v_ll_generated1P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/ll/generated1.ll.v.ast"
def v_ll_generated1V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ll/generated1.ll.v.ast"
def v_ll_generated1M : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/ll/generated1.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/ll/generated1.ll`
    (the differential runs). -/
def v_ll_generated1Obs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF1_v_ll_generated1 : Equiv.Fragment.InF1 v_ll_generated1P := by decide +kernel
theorem inF1fr_v_ll_generated1 : Equiv.Fragment.InF1fr v_ll_generated1P := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_ll_generated1 : lower v_ll_generated1P = v_ll_generated1V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs v_ll_generated1P) = some ([], [[], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "test")) (callee_attrs v_ll_generated1P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs v_ll_generated1P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, v_ll_generated1P, v_ll_generated1V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_ll_generated1 : CorrP v_ll_generated1P v_ll_generated1M :=
  ⟨lower_v_ll_generated1 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/add_nsw.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_add_nswP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/add_nsw.ll.v.ast"
def v_llvm_arith_i32_add_nswV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/add_nsw.ll.v.ast"
def v_llvm_arith_i32_add_nswM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/add_nsw.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/add_nsw.ll`
    (the differential runs). -/
def v_llvm_arith_i32_add_nswObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_add_nsw : Equiv.Fragment.InF0 v_llvm_arith_i32_add_nswP := by decide +kernel
theorem inF1_v_llvm_arith_i32_add_nsw : Equiv.Fragment.InF1 v_llvm_arith_i32_add_nswP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_add_nsw : Equiv.Fragment.InF0fr v_llvm_arith_i32_add_nswP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_add_nsw : Equiv.Fragment.InF1fr v_llvm_arith_i32_add_nswP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_add_nsw : lower v_llvm_arith_i32_add_nswP = v_llvm_arith_i32_add_nswV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_add_nswP, v_llvm_arith_i32_add_nswV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_add_nsw : CorrP v_llvm_arith_i32_add_nswP v_llvm_arith_i32_add_nswM :=
  ⟨lower_v_llvm_arith_i32_add_nsw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/add_nuw.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_add_nuwP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/add_nuw.ll.v.ast"
def v_llvm_arith_i32_add_nuwV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/add_nuw.ll.v.ast"
def v_llvm_arith_i32_add_nuwM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/add_nuw.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/add_nuw.ll`
    (the differential runs). -/
def v_llvm_arith_i32_add_nuwObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_add_nuw : Equiv.Fragment.InF0 v_llvm_arith_i32_add_nuwP := by decide +kernel
theorem inF1_v_llvm_arith_i32_add_nuw : Equiv.Fragment.InF1 v_llvm_arith_i32_add_nuwP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_add_nuw : Equiv.Fragment.InF0fr v_llvm_arith_i32_add_nuwP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_add_nuw : Equiv.Fragment.InF1fr v_llvm_arith_i32_add_nuwP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_add_nuw : lower v_llvm_arith_i32_add_nuwP = v_llvm_arith_i32_add_nuwV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_add_nuwP, v_llvm_arith_i32_add_nuwV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_add_nuw : CorrP v_llvm_arith_i32_add_nuwP v_llvm_arith_i32_add_nuwM :=
  ⟨lower_v_llvm_arith_i32_add_nuw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/add_twice.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_add_twiceP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/add_twice.ll.v.ast"
def v_llvm_arith_i32_add_twiceV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/add_twice.ll.v.ast"
def v_llvm_arith_i32_add_twiceM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/add_twice.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/add_twice.ll`
    (the differential runs). -/
def v_llvm_arith_i32_add_twiceObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 29)))
theorem inF0_v_llvm_arith_i32_add_twice : Equiv.Fragment.InF0 v_llvm_arith_i32_add_twiceP := by decide +kernel
theorem inF1_v_llvm_arith_i32_add_twice : Equiv.Fragment.InF1 v_llvm_arith_i32_add_twiceP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_add_twice : Equiv.Fragment.InF0fr v_llvm_arith_i32_add_twiceP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_add_twice : Equiv.Fragment.InF1fr v_llvm_arith_i32_add_twiceP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_add_twice : lower v_llvm_arith_i32_add_twiceP = v_llvm_arith_i32_add_twiceV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_add_twiceP, v_llvm_arith_i32_add_twiceV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_add_twice : CorrP v_llvm_arith_i32_add_twiceP v_llvm_arith_i32_add_twiceM :=
  ⟨lower_v_llvm_arith_i32_add_twice ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/add_twice_named.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_add_twice_namedP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/add_twice_named.ll.v.ast"
def v_llvm_arith_i32_add_twice_namedV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/add_twice_named.ll.v.ast"
def v_llvm_arith_i32_add_twice_namedM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/add_twice_named.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/add_twice_named.ll`
    (the differential runs). -/
def v_llvm_arith_i32_add_twice_namedObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 29)))
theorem inF0_v_llvm_arith_i32_add_twice_named : Equiv.Fragment.InF0 v_llvm_arith_i32_add_twice_namedP := by decide +kernel
theorem inF1_v_llvm_arith_i32_add_twice_named : Equiv.Fragment.InF1 v_llvm_arith_i32_add_twice_namedP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_add_twice_named : Equiv.Fragment.InF0fr v_llvm_arith_i32_add_twice_namedP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_add_twice_named : Equiv.Fragment.InF1fr v_llvm_arith_i32_add_twice_namedP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_add_twice_named : lower v_llvm_arith_i32_add_twice_namedP = v_llvm_arith_i32_add_twice_namedV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_add_twice_namedP, v_llvm_arith_i32_add_twice_namedV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_add_twice_named : CorrP v_llvm_arith_i32_add_twice_namedP v_llvm_arith_i32_add_twice_namedM :=
  ⟨lower_v_llvm_arith_i32_add_twice_named ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/and.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_andP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/and.ll.v.ast"
def v_llvm_arith_i32_andV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/and.ll.v.ast"
def v_llvm_arith_i32_andM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/and.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/and.ll`
    (the differential runs). -/
def v_llvm_arith_i32_andObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF0_v_llvm_arith_i32_and : Equiv.Fragment.InF0 v_llvm_arith_i32_andP := by decide +kernel
theorem inF1_v_llvm_arith_i32_and : Equiv.Fragment.InF1 v_llvm_arith_i32_andP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_and : Equiv.Fragment.InF0fr v_llvm_arith_i32_andP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_and : Equiv.Fragment.InF1fr v_llvm_arith_i32_andP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_and : lower v_llvm_arith_i32_andP = v_llvm_arith_i32_andV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_andP, v_llvm_arith_i32_andV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_and : CorrP v_llvm_arith_i32_andP v_llvm_arith_i32_andM :=
  ⟨lower_v_llvm_arith_i32_and ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/arith_combo.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_arith_comboP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/arith_combo.ll.v.ast"
def v_llvm_arith_i32_arith_comboV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/arith_combo.ll.v.ast"
def v_llvm_arith_i32_arith_comboM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/arith_combo.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/arith_combo.ll`
    (the differential runs). -/
def v_llvm_arith_i32_arith_comboObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 4)))
theorem inF0_v_llvm_arith_i32_arith_combo : Equiv.Fragment.InF0 v_llvm_arith_i32_arith_comboP := by decide +kernel
theorem inF1_v_llvm_arith_i32_arith_combo : Equiv.Fragment.InF1 v_llvm_arith_i32_arith_comboP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_arith_combo : Equiv.Fragment.InF0fr v_llvm_arith_i32_arith_comboP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_arith_combo : Equiv.Fragment.InF1fr v_llvm_arith_i32_arith_comboP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_arith_combo : lower v_llvm_arith_i32_arith_comboP = v_llvm_arith_i32_arith_comboV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_arith_comboP, v_llvm_arith_i32_arith_comboV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_arith_combo : CorrP v_llvm_arith_i32_arith_comboP v_llvm_arith_i32_arith_comboM :=
  ⟨lower_v_llvm_arith_i32_arith_combo ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/ashr.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_ashrP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/ashr.ll.v.ast"
def v_llvm_arith_i32_ashrV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/ashr.ll.v.ast"
def v_llvm_arith_i32_ashrM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/ashr.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/ashr.ll` (the differential runs). -/
def v_llvm_arith_i32_ashrObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 5)))
theorem inF0_v_llvm_arith_i32_ashr : Equiv.Fragment.InF0 v_llvm_arith_i32_ashrP := by decide +kernel
theorem inF1_v_llvm_arith_i32_ashr : Equiv.Fragment.InF1 v_llvm_arith_i32_ashrP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_ashr : Equiv.Fragment.InF0fr v_llvm_arith_i32_ashrP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_ashr : Equiv.Fragment.InF1fr v_llvm_arith_i32_ashrP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_ashr : lower v_llvm_arith_i32_ashrP = v_llvm_arith_i32_ashrV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_ashrP, v_llvm_arith_i32_ashrV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_ashr : CorrP v_llvm_arith_i32_ashrP v_llvm_arith_i32_ashrM :=
  ⟨lower_v_llvm_arith_i32_ashr ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/ashr_ex.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_ashr_exP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/ashr_ex.ll.v.ast"
def v_llvm_arith_i32_ashr_exV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/ashr_ex.ll.v.ast"
def v_llvm_arith_i32_ashr_exM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/ashr_ex.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/ashr_ex.ll` (the differential runs). -/
def v_llvm_arith_i32_ashr_exObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_ashr_ex : Equiv.Fragment.InF0 v_llvm_arith_i32_ashr_exP := by decide +kernel
theorem inF1_v_llvm_arith_i32_ashr_ex : Equiv.Fragment.InF1 v_llvm_arith_i32_ashr_exP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_ashr_ex : Equiv.Fragment.InF0fr v_llvm_arith_i32_ashr_exP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_ashr_ex : Equiv.Fragment.InF1fr v_llvm_arith_i32_ashr_exP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_ashr_ex : lower v_llvm_arith_i32_ashr_exP = v_llvm_arith_i32_ashr_exV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_ashr_exP, v_llvm_arith_i32_ashr_exV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_ashr_ex : CorrP v_llvm_arith_i32_ashr_exP v_llvm_arith_i32_ashr_exM :=
  ⟨lower_v_llvm_arith_i32_ashr_ex ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/ashr_und.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_ashr_undP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/ashr_und.ll.v.ast"
def v_llvm_arith_i32_ashr_undV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/ashr_und.ll.v.ast"
def v_llvm_arith_i32_ashr_undM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/ashr_und.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/ashr_und.ll` (the differential runs). -/
def v_llvm_arith_i32_ashr_undObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_ashr_und : Equiv.Fragment.InF0 v_llvm_arith_i32_ashr_undP := by decide +kernel
theorem inF1_v_llvm_arith_i32_ashr_und : Equiv.Fragment.InF1 v_llvm_arith_i32_ashr_undP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_ashr_und : Equiv.Fragment.InF0fr v_llvm_arith_i32_ashr_undP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_ashr_und : Equiv.Fragment.InF1fr v_llvm_arith_i32_ashr_undP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_ashr_und : lower v_llvm_arith_i32_ashr_undP = v_llvm_arith_i32_ashr_undV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_ashr_undP, v_llvm_arith_i32_ashr_undV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_ashr_und : CorrP v_llvm_arith_i32_ashr_undP v_llvm_arith_i32_ashr_undM :=
  ⟨lower_v_llvm_arith_i32_ashr_und ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/lshr.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_lshrP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/lshr.ll.v.ast"
def v_llvm_arith_i32_lshrV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/lshr.ll.v.ast"
def v_llvm_arith_i32_lshrM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/lshr.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/lshr.ll` (the differential runs). -/
def v_llvm_arith_i32_lshrObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF0_v_llvm_arith_i32_lshr : Equiv.Fragment.InF0 v_llvm_arith_i32_lshrP := by decide +kernel
theorem inF1_v_llvm_arith_i32_lshr : Equiv.Fragment.InF1 v_llvm_arith_i32_lshrP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_lshr : Equiv.Fragment.InF0fr v_llvm_arith_i32_lshrP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_lshr : Equiv.Fragment.InF1fr v_llvm_arith_i32_lshrP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_lshr : lower v_llvm_arith_i32_lshrP = v_llvm_arith_i32_lshrV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_lshrP, v_llvm_arith_i32_lshrV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_lshr : CorrP v_llvm_arith_i32_lshrP v_llvm_arith_i32_lshrM :=
  ⟨lower_v_llvm_arith_i32_lshr ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/lshr_ex.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_lshr_exP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/lshr_ex.ll.v.ast"
def v_llvm_arith_i32_lshr_exV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/lshr_ex.ll.v.ast"
def v_llvm_arith_i32_lshr_exM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/lshr_ex.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/lshr_ex.ll` (the differential runs). -/
def v_llvm_arith_i32_lshr_exObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_lshr_ex : Equiv.Fragment.InF0 v_llvm_arith_i32_lshr_exP := by decide +kernel
theorem inF1_v_llvm_arith_i32_lshr_ex : Equiv.Fragment.InF1 v_llvm_arith_i32_lshr_exP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_lshr_ex : Equiv.Fragment.InF0fr v_llvm_arith_i32_lshr_exP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_lshr_ex : Equiv.Fragment.InF1fr v_llvm_arith_i32_lshr_exP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_lshr_ex : lower v_llvm_arith_i32_lshr_exP = v_llvm_arith_i32_lshr_exV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_lshr_exP, v_llvm_arith_i32_lshr_exV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_lshr_ex : CorrP v_llvm_arith_i32_lshr_exP v_llvm_arith_i32_lshr_exM :=
  ⟨lower_v_llvm_arith_i32_lshr_ex ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/lshr_und.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_lshr_undP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/lshr_und.ll.v.ast"
def v_llvm_arith_i32_lshr_undV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/lshr_und.ll.v.ast"
def v_llvm_arith_i32_lshr_undM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/lshr_und.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/lshr_und.ll` (the differential runs). -/
def v_llvm_arith_i32_lshr_undObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_lshr_und : Equiv.Fragment.InF0 v_llvm_arith_i32_lshr_undP := by decide +kernel
theorem inF1_v_llvm_arith_i32_lshr_und : Equiv.Fragment.InF1 v_llvm_arith_i32_lshr_undP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_lshr_und : Equiv.Fragment.InF0fr v_llvm_arith_i32_lshr_undP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_lshr_und : Equiv.Fragment.InF1fr v_llvm_arith_i32_lshr_undP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_lshr_und : lower v_llvm_arith_i32_lshr_undP = v_llvm_arith_i32_lshr_undV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_lshr_undP, v_llvm_arith_i32_lshr_undV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_lshr_und : CorrP v_llvm_arith_i32_lshr_undP v_llvm_arith_i32_lshr_undM :=
  ⟨lower_v_llvm_arith_i32_lshr_und ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/mul.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_mulP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/mul.ll.v.ast"
def v_llvm_arith_i32_mulV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/mul.ll.v.ast"
def v_llvm_arith_i32_mulM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/mul.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/mul.ll` (the differential runs). -/
def v_llvm_arith_i32_mulObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 45)))
theorem inF0_v_llvm_arith_i32_mul : Equiv.Fragment.InF0 v_llvm_arith_i32_mulP := by decide +kernel
theorem inF1_v_llvm_arith_i32_mul : Equiv.Fragment.InF1 v_llvm_arith_i32_mulP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_mul : Equiv.Fragment.InF0fr v_llvm_arith_i32_mulP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_mul : Equiv.Fragment.InF1fr v_llvm_arith_i32_mulP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_mul : lower v_llvm_arith_i32_mulP = v_llvm_arith_i32_mulV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_mulP, v_llvm_arith_i32_mulV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_mul : CorrP v_llvm_arith_i32_mulP v_llvm_arith_i32_mulM :=
  ⟨lower_v_llvm_arith_i32_mul ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/mul_nsw.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_mul_nswP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/mul_nsw.ll.v.ast"
def v_llvm_arith_i32_mul_nswV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/mul_nsw.ll.v.ast"
def v_llvm_arith_i32_mul_nswM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/mul_nsw.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/mul_nsw.ll` (the differential runs). -/
def v_llvm_arith_i32_mul_nswObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_mul_nsw : Equiv.Fragment.InF0 v_llvm_arith_i32_mul_nswP := by decide +kernel
theorem inF1_v_llvm_arith_i32_mul_nsw : Equiv.Fragment.InF1 v_llvm_arith_i32_mul_nswP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_mul_nsw : Equiv.Fragment.InF0fr v_llvm_arith_i32_mul_nswP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_mul_nsw : Equiv.Fragment.InF1fr v_llvm_arith_i32_mul_nswP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_mul_nsw : lower v_llvm_arith_i32_mul_nswP = v_llvm_arith_i32_mul_nswV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_mul_nswP, v_llvm_arith_i32_mul_nswV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_mul_nsw : CorrP v_llvm_arith_i32_mul_nswP v_llvm_arith_i32_mul_nswM :=
  ⟨lower_v_llvm_arith_i32_mul_nsw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/mul_nuw.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_mul_nuwP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/mul_nuw.ll.v.ast"
def v_llvm_arith_i32_mul_nuwV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/mul_nuw.ll.v.ast"
def v_llvm_arith_i32_mul_nuwM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/mul_nuw.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/mul_nuw.ll`
(the differential runs). -/
def v_llvm_arith_i32_mul_nuwObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_mul_nuw : Equiv.Fragment.InF0 v_llvm_arith_i32_mul_nuwP := by decide +kernel
theorem inF1_v_llvm_arith_i32_mul_nuw : Equiv.Fragment.InF1 v_llvm_arith_i32_mul_nuwP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_mul_nuw : Equiv.Fragment.InF0fr v_llvm_arith_i32_mul_nuwP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_mul_nuw : Equiv.Fragment.InF1fr v_llvm_arith_i32_mul_nuwP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_mul_nuw : lower v_llvm_arith_i32_mul_nuwP = v_llvm_arith_i32_mul_nuwV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_mul_nuwP, v_llvm_arith_i32_mul_nuwV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_mul_nuw : CorrP v_llvm_arith_i32_mul_nuwP v_llvm_arith_i32_mul_nuwM :=
  ⟨lower_v_llvm_arith_i32_mul_nuw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/or.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_orP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/or.ll.v.ast"
def v_llvm_arith_i32_orV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/or.ll.v.ast"
def v_llvm_arith_i32_orM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/or.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/or.ll`
(the differential runs). -/
def v_llvm_arith_i32_orObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF0_v_llvm_arith_i32_or : Equiv.Fragment.InF0 v_llvm_arith_i32_orP := by decide +kernel
theorem inF1_v_llvm_arith_i32_or : Equiv.Fragment.InF1 v_llvm_arith_i32_orP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_or : Equiv.Fragment.InF0fr v_llvm_arith_i32_orP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_or : Equiv.Fragment.InF1fr v_llvm_arith_i32_orP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_or : lower v_llvm_arith_i32_orP = v_llvm_arith_i32_orV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_orP, v_llvm_arith_i32_orV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_or : CorrP v_llvm_arith_i32_orP v_llvm_arith_i32_orM :=
  ⟨lower_v_llvm_arith_i32_or ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sdiv.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_sdivP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sdiv.ll.v.ast"
def v_llvm_arith_i32_sdivV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sdiv.ll.v.ast"
def v_llvm_arith_i32_sdivM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/sdiv.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/sdiv.ll`
(the differential runs). -/
def v_llvm_arith_i32_sdivObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 4294967294)))
theorem inF0_v_llvm_arith_i32_sdiv : Equiv.Fragment.InF0 v_llvm_arith_i32_sdivP := by decide +kernel
theorem inF1_v_llvm_arith_i32_sdiv : Equiv.Fragment.InF1 v_llvm_arith_i32_sdivP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_sdiv : Equiv.Fragment.InF0fr v_llvm_arith_i32_sdivP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_sdiv : Equiv.Fragment.InF1fr v_llvm_arith_i32_sdivP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_sdiv : lower v_llvm_arith_i32_sdivP = v_llvm_arith_i32_sdivV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_sdivP, v_llvm_arith_i32_sdivV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_sdiv : CorrP v_llvm_arith_i32_sdivP v_llvm_arith_i32_sdivM :=
  ⟨lower_v_llvm_arith_i32_sdiv ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sdiv_ex.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_sdiv_exP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sdiv_ex.ll.v.ast"
def v_llvm_arith_i32_sdiv_exV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sdiv_ex.ll.v.ast"
def v_llvm_arith_i32_sdiv_exM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/sdiv_ex.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/sdiv_ex.ll`
(the differential runs). -/
def v_llvm_arith_i32_sdiv_exObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_sdiv_ex : Equiv.Fragment.InF0 v_llvm_arith_i32_sdiv_exP := by decide +kernel
theorem inF1_v_llvm_arith_i32_sdiv_ex : Equiv.Fragment.InF1 v_llvm_arith_i32_sdiv_exP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_sdiv_ex : Equiv.Fragment.InF0fr v_llvm_arith_i32_sdiv_exP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_sdiv_ex : Equiv.Fragment.InF1fr v_llvm_arith_i32_sdiv_exP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_sdiv_ex : lower v_llvm_arith_i32_sdiv_exP = v_llvm_arith_i32_sdiv_exV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_sdiv_exP, v_llvm_arith_i32_sdiv_exV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_sdiv_ex : CorrP v_llvm_arith_i32_sdiv_exP v_llvm_arith_i32_sdiv_exM :=
  ⟨lower_v_llvm_arith_i32_sdiv_ex ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/shl.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_shlP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/shl.ll.v.ast"
def v_llvm_arith_i32_shlV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/shl.ll.v.ast"
def v_llvm_arith_i32_shlM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/shl.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/shl.ll`
(the differential runs). -/
def v_llvm_arith_i32_shlObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 168)))
theorem inF0_v_llvm_arith_i32_shl : Equiv.Fragment.InF0 v_llvm_arith_i32_shlP := by decide +kernel
theorem inF1_v_llvm_arith_i32_shl : Equiv.Fragment.InF1 v_llvm_arith_i32_shlP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_shl : Equiv.Fragment.InF0fr v_llvm_arith_i32_shlP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_shl : Equiv.Fragment.InF1fr v_llvm_arith_i32_shlP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_shl : lower v_llvm_arith_i32_shlP = v_llvm_arith_i32_shlV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_shlP, v_llvm_arith_i32_shlV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_shl : CorrP v_llvm_arith_i32_shlP v_llvm_arith_i32_shlM :=
  ⟨lower_v_llvm_arith_i32_shl ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/shl_nsw.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_shl_nswP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/shl_nsw.ll.v.ast"
def v_llvm_arith_i32_shl_nswV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/shl_nsw.ll.v.ast"
def v_llvm_arith_i32_shl_nswM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/shl_nsw.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/shl_nsw.ll`
(the differential runs). -/
def v_llvm_arith_i32_shl_nswObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_shl_nsw : Equiv.Fragment.InF0 v_llvm_arith_i32_shl_nswP := by decide +kernel
theorem inF1_v_llvm_arith_i32_shl_nsw : Equiv.Fragment.InF1 v_llvm_arith_i32_shl_nswP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_shl_nsw : Equiv.Fragment.InF0fr v_llvm_arith_i32_shl_nswP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_shl_nsw : Equiv.Fragment.InF1fr v_llvm_arith_i32_shl_nswP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_shl_nsw : lower v_llvm_arith_i32_shl_nswP = v_llvm_arith_i32_shl_nswV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_shl_nswP, v_llvm_arith_i32_shl_nswV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_shl_nsw : CorrP v_llvm_arith_i32_shl_nswP v_llvm_arith_i32_shl_nswM :=
  ⟨lower_v_llvm_arith_i32_shl_nsw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/shl_nuw.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_shl_nuwP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/shl_nuw.ll.v.ast"
def v_llvm_arith_i32_shl_nuwV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/shl_nuw.ll.v.ast"
def v_llvm_arith_i32_shl_nuwM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/shl_nuw.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/shl_nuw.ll`
(the differential runs). -/
def v_llvm_arith_i32_shl_nuwObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_shl_nuw : Equiv.Fragment.InF0 v_llvm_arith_i32_shl_nuwP := by decide +kernel
theorem inF1_v_llvm_arith_i32_shl_nuw : Equiv.Fragment.InF1 v_llvm_arith_i32_shl_nuwP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_shl_nuw : Equiv.Fragment.InF0fr v_llvm_arith_i32_shl_nuwP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_shl_nuw : Equiv.Fragment.InF1fr v_llvm_arith_i32_shl_nuwP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_shl_nuw : lower v_llvm_arith_i32_shl_nuwP = v_llvm_arith_i32_shl_nuwV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_shl_nuwP, v_llvm_arith_i32_shl_nuwV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_shl_nuw : CorrP v_llvm_arith_i32_shl_nuwP v_llvm_arith_i32_shl_nuwM :=
  ⟨lower_v_llvm_arith_i32_shl_nuw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/srem.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_sremP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/srem.ll.v.ast"
def v_llvm_arith_i32_sremV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/srem.ll.v.ast"
def v_llvm_arith_i32_sremM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/srem.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/srem.ll`
(the differential runs). -/
def v_llvm_arith_i32_sremObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF0_v_llvm_arith_i32_srem : Equiv.Fragment.InF0 v_llvm_arith_i32_sremP := by decide +kernel
theorem inF1_v_llvm_arith_i32_srem : Equiv.Fragment.InF1 v_llvm_arith_i32_sremP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_srem : Equiv.Fragment.InF0fr v_llvm_arith_i32_sremP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_srem : Equiv.Fragment.InF1fr v_llvm_arith_i32_sremP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_srem : lower v_llvm_arith_i32_sremP = v_llvm_arith_i32_sremV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_sremP, v_llvm_arith_i32_sremV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_srem : CorrP v_llvm_arith_i32_sremP v_llvm_arith_i32_sremM :=
  ⟨lower_v_llvm_arith_i32_srem ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sub.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_subP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sub.ll.v.ast"
def v_llvm_arith_i32_subV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sub.ll.v.ast"
def v_llvm_arith_i32_subM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/sub.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/sub.ll`
    (the differential runs). -/
def v_llvm_arith_i32_subObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF0_v_llvm_arith_i32_sub : Equiv.Fragment.InF0 v_llvm_arith_i32_subP := by decide +kernel
theorem inF1_v_llvm_arith_i32_sub : Equiv.Fragment.InF1 v_llvm_arith_i32_subP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_sub : Equiv.Fragment.InF0fr v_llvm_arith_i32_subP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_sub : Equiv.Fragment.InF1fr v_llvm_arith_i32_subP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_sub : lower v_llvm_arith_i32_subP = v_llvm_arith_i32_subV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_subP, v_llvm_arith_i32_subV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_sub : CorrP v_llvm_arith_i32_subP v_llvm_arith_i32_subM :=
  ⟨lower_v_llvm_arith_i32_sub ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sub_neg.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_sub_negP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sub_neg.ll.v.ast"
def v_llvm_arith_i32_sub_negV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sub_neg.ll.v.ast"
def v_llvm_arith_i32_sub_negM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/sub_neg.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/sub_neg.ll`
    (the differential runs). -/
def v_llvm_arith_i32_sub_negObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 4294967295)))
theorem inF0_v_llvm_arith_i32_sub_neg : Equiv.Fragment.InF0 v_llvm_arith_i32_sub_negP := by decide +kernel
theorem inF1_v_llvm_arith_i32_sub_neg : Equiv.Fragment.InF1 v_llvm_arith_i32_sub_negP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_sub_neg : Equiv.Fragment.InF0fr v_llvm_arith_i32_sub_negP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_sub_neg : Equiv.Fragment.InF1fr v_llvm_arith_i32_sub_negP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_sub_neg : lower v_llvm_arith_i32_sub_negP = v_llvm_arith_i32_sub_negV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_sub_negP, v_llvm_arith_i32_sub_negV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_sub_neg : CorrP v_llvm_arith_i32_sub_negP v_llvm_arith_i32_sub_negM :=
  ⟨lower_v_llvm_arith_i32_sub_neg ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sub_nsw.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_sub_nswP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sub_nsw.ll.v.ast"
def v_llvm_arith_i32_sub_nswV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sub_nsw.ll.v.ast"
def v_llvm_arith_i32_sub_nswM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/sub_nsw.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/sub_nsw.ll`
    (the differential runs). -/
def v_llvm_arith_i32_sub_nswObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_sub_nsw : Equiv.Fragment.InF0 v_llvm_arith_i32_sub_nswP := by decide +kernel
theorem inF1_v_llvm_arith_i32_sub_nsw : Equiv.Fragment.InF1 v_llvm_arith_i32_sub_nswP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_sub_nsw : Equiv.Fragment.InF0fr v_llvm_arith_i32_sub_nswP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_sub_nsw : Equiv.Fragment.InF1fr v_llvm_arith_i32_sub_nswP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_sub_nsw : lower v_llvm_arith_i32_sub_nswP = v_llvm_arith_i32_sub_nswV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_sub_nswP, v_llvm_arith_i32_sub_nswV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_sub_nsw : CorrP v_llvm_arith_i32_sub_nswP v_llvm_arith_i32_sub_nswM :=
  ⟨lower_v_llvm_arith_i32_sub_nsw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/sub_nuw.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_sub_nuwP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sub_nuw.ll.v.ast"
def v_llvm_arith_i32_sub_nuwV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/sub_nuw.ll.v.ast"
def v_llvm_arith_i32_sub_nuwM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/sub_nuw.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/sub_nuw.ll`
    (the differential runs). -/
def v_llvm_arith_i32_sub_nuwObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_sub_nuw : Equiv.Fragment.InF0 v_llvm_arith_i32_sub_nuwP := by decide +kernel
theorem inF1_v_llvm_arith_i32_sub_nuw : Equiv.Fragment.InF1 v_llvm_arith_i32_sub_nuwP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_sub_nuw : Equiv.Fragment.InF0fr v_llvm_arith_i32_sub_nuwP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_sub_nuw : Equiv.Fragment.InF1fr v_llvm_arith_i32_sub_nuwP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_sub_nuw : lower v_llvm_arith_i32_sub_nuwP = v_llvm_arith_i32_sub_nuwV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_sub_nuwP, v_llvm_arith_i32_sub_nuwV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_sub_nuw : CorrP v_llvm_arith_i32_sub_nuwP v_llvm_arith_i32_sub_nuwM :=
  ⟨lower_v_llvm_arith_i32_sub_nuw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/udiv.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_udivP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/udiv.ll.v.ast"
def v_llvm_arith_i32_udivV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/udiv.ll.v.ast"
def v_llvm_arith_i32_udivM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/udiv.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/udiv.ll`
    (the differential runs). -/
def v_llvm_arith_i32_udivObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF0_v_llvm_arith_i32_udiv : Equiv.Fragment.InF0 v_llvm_arith_i32_udivP := by decide +kernel
theorem inF1_v_llvm_arith_i32_udiv : Equiv.Fragment.InF1 v_llvm_arith_i32_udivP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_udiv : Equiv.Fragment.InF0fr v_llvm_arith_i32_udivP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_udiv : Equiv.Fragment.InF1fr v_llvm_arith_i32_udivP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_udiv : lower v_llvm_arith_i32_udivP = v_llvm_arith_i32_udivV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_udivP, v_llvm_arith_i32_udivV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_udiv : CorrP v_llvm_arith_i32_udivP v_llvm_arith_i32_udivM :=
  ⟨lower_v_llvm_arith_i32_udiv ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/udiv_ex.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_udiv_exP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/udiv_ex.ll.v.ast"
def v_llvm_arith_i32_udiv_exV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/udiv_ex.ll.v.ast"
def v_llvm_arith_i32_udiv_exM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/udiv_ex.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/udiv_ex.ll`
    (the differential runs). -/
def v_llvm_arith_i32_udiv_exObs : Equiv.Obs dvalue := .fin {} (.ret DVALUE_Poison)
theorem inF0_v_llvm_arith_i32_udiv_ex : Equiv.Fragment.InF0 v_llvm_arith_i32_udiv_exP := by decide +kernel
theorem inF1_v_llvm_arith_i32_udiv_ex : Equiv.Fragment.InF1 v_llvm_arith_i32_udiv_exP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_udiv_ex : Equiv.Fragment.InF0fr v_llvm_arith_i32_udiv_exP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_udiv_ex : Equiv.Fragment.InF1fr v_llvm_arith_i32_udiv_exP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_udiv_ex : lower v_llvm_arith_i32_udiv_exP = v_llvm_arith_i32_udiv_exV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_udiv_exP, v_llvm_arith_i32_udiv_exV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_udiv_ex : CorrP v_llvm_arith_i32_udiv_exP v_llvm_arith_i32_udiv_exM :=
  ⟨lower_v_llvm_arith_i32_udiv_ex ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/urem.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_uremP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/urem.ll.v.ast"
def v_llvm_arith_i32_uremV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/urem.ll.v.ast"
def v_llvm_arith_i32_uremM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/urem.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/urem.ll`
    (the differential runs). -/
def v_llvm_arith_i32_uremObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 1)))
theorem inF0_v_llvm_arith_i32_urem : Equiv.Fragment.InF0 v_llvm_arith_i32_uremP := by decide +kernel
theorem inF1_v_llvm_arith_i32_urem : Equiv.Fragment.InF1 v_llvm_arith_i32_uremP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_urem : Equiv.Fragment.InF0fr v_llvm_arith_i32_uremP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_urem : Equiv.Fragment.InF1fr v_llvm_arith_i32_uremP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_urem : lower v_llvm_arith_i32_uremP = v_llvm_arith_i32_uremV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_uremP, v_llvm_arith_i32_uremV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_urem : CorrP v_llvm_arith_i32_uremP v_llvm_arith_i32_uremM :=
  ⟨lower_v_llvm_arith_i32_urem ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-arith/i32/xor.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_arith_i32_xorP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/xor.ll.v.ast"
def v_llvm_arith_i32_xorV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/xor.ll.v.ast"
def v_llvm_arith_i32_xorM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-arith/i32/xor.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-arith/i32/xor.ll`
    (the differential runs). -/
def v_llvm_arith_i32_xorObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF0_v_llvm_arith_i32_xor : Equiv.Fragment.InF0 v_llvm_arith_i32_xorP := by decide +kernel
theorem inF1_v_llvm_arith_i32_xor : Equiv.Fragment.InF1 v_llvm_arith_i32_xorP := by decide +kernel
theorem inF0fr_v_llvm_arith_i32_xor : Equiv.Fragment.InF0fr v_llvm_arith_i32_xorP := by decide +kernel
theorem inF1fr_v_llvm_arith_i32_xor : Equiv.Fragment.InF1fr v_llvm_arith_i32_xorP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_arith_i32_xor : lower v_llvm_arith_i32_xorP = v_llvm_arith_i32_xorV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_arith_i32_xorP, v_llvm_arith_i32_xorV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_arith_i32_xor : CorrP v_llvm_arith_i32_xorP v_llvm_arith_i32_xorM :=
  ⟨lower_v_llvm_arith_i32_xor ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/llvm-sanity/int-constants.ll` (F0, F1, F0fr, F1fr) -/

def v_llvm_sanity_int_constantsP : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-sanity/int-constants.ll.v.ast"
def v_llvm_sanity_int_constantsV : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-sanity/int-constants.ll.v.ast"
def v_llvm_sanity_int_constantsM : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/llvm-sanity/int-constants.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/llvm-sanity/int-constants.ll`
    (the differential runs). -/
def v_llvm_sanity_int_constantsObs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))
theorem inF0_v_llvm_sanity_int_constants : Equiv.Fragment.InF0 v_llvm_sanity_int_constantsP := by decide +kernel
theorem inF1_v_llvm_sanity_int_constants : Equiv.Fragment.InF1 v_llvm_sanity_int_constantsP := by decide +kernel
theorem inF0fr_v_llvm_sanity_int_constants : Equiv.Fragment.InF0fr v_llvm_sanity_int_constantsP := by decide +kernel
theorem inF1fr_v_llvm_sanity_int_constants : Equiv.Fragment.InF1fr v_llvm_sanity_int_constantsP := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_llvm_sanity_int_constants : lower v_llvm_sanity_int_constantsP = v_llvm_sanity_int_constantsV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_llvm_sanity_int_constantsP, v_llvm_sanity_int_constantsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_llvm_sanity_int_constants : CorrP v_llvm_sanity_int_constantsP v_llvm_sanity_int_constantsM :=
  ⟨lower_v_llvm_sanity_int_constants ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## `third_party/vellvm/tests/opaque-ptrs/add_twice_i8.ll` (F0, F1, F0fr, F1fr) -/

def v_opaque_ptrs_add_twice_i8P : Equiv.Fragment.Prog := vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/opaque-ptrs/add_twice_i8.ll.v.ast"
def v_opaque_ptrs_add_twice_i8V : VProg := vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/opaque-ptrs/add_twice_i8.ll.v.ast"
def v_opaque_ptrs_add_twice_i8M : LLVM2Lean.IR.Module := ll_file% "third_party/vellvm/tests/opaque-ptrs/add_twice_i8.ll"
/-- Vellvm's observation of `third_party/vellvm/tests/opaque-ptrs/add_twice_i8.ll`
    (the differential runs). -/
def v_opaque_ptrs_add_twice_i8Obs : Equiv.Obs dvalue := .fin {} (.ret (DVALUE_I 32 (Integers.repr 32 29)))
theorem inF0_v_opaque_ptrs_add_twice_i8 : Equiv.Fragment.InF0 v_opaque_ptrs_add_twice_i8P := by decide +kernel
theorem inF1_v_opaque_ptrs_add_twice_i8 : Equiv.Fragment.InF1 v_opaque_ptrs_add_twice_i8P := by decide +kernel
theorem inF0fr_v_opaque_ptrs_add_twice_i8 : Equiv.Fragment.InF0fr v_opaque_ptrs_add_twice_i8P := by decide +kernel
theorem inF1fr_v_opaque_ptrs_add_twice_i8 : Equiv.Fragment.InF1fr v_opaque_ptrs_add_twice_i8P := by decide +kernel
set_option maxRecDepth 10000 in
theorem lower_v_opaque_ptrs_add_twice_i8 : lower v_opaque_ptrs_add_twice_i8P = v_opaque_ptrs_add_twice_i8V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [v_opaque_ptrs_add_twice_i8P, v_opaque_ptrs_add_twice_i8V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
theorem corrP_v_opaque_ptrs_add_twice_i8 : CorrP v_opaque_ptrs_add_twice_i8P v_opaque_ptrs_add_twice_i8M :=
  ⟨lower_v_opaque_ptrs_add_twice_i8 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

end Equiv.Examples.P3d
