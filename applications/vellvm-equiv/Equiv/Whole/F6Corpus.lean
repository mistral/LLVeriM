import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.ExamplesRunCommon
import Equiv.FragmentXMono

/-!
# The rule-6 programs, loaded with their definition-level facts

The 16 programs, loaded in
`ExamplesRunF5F6`'s pattern (`vellvm_ast%` / `vellvm_prog%` / `ll_file%`). For each program `X`
this file proves only facts that depend on existing definitions, not on the F6 statement:
`inF6_X` (`X` is in F6), `lower_X` (Vellvm's lowering), `corrP_X` (the two front ends agree on the
program, `CorrP`) and `start_X` (`startL` picks `@main`). The F6 statement file builds
its clause instances and mutations on these lemmas.

Programs, by `RunHypF6` clause (instance / mutation):
NoUnnamedAddrObs `named_ptrtoint` / `unnamed_ptrtoint`; ptrpun `pun_h_cmp` / `pun_h_i64`;
NoDanglingObs `dangle_icmp` / `dangle_load`, `dangle_reuse`, `dangle_stack`;
AddrAdmissible `addr_reuse` / `heap_gap`; StoreInRange `sir_store_ok` / `sir_store_wrap`
(its `ptrtoint` arm `ptrint_ok` / `ptrint_wrap`);
NoWildAccess `wild_inbounds`, `wild_inside` / `wild_next`, `wild_const`; F6's `noNofreeDef`
`nofree_free_ctl` / `nofree_free` (decider facts only); the root branch of `select_sim6`
(a `select` of two malloc roots) `select_roots`; NoPtrMix `ptrmix_whole` /
`foreign_int`, `nullmix` (arm 1), `nullpun`,
`nullpun5` (arm 2, the sides disagree), `ptrmix_intbytes`, `pun_noderef`, `nullpun_ctl` (arm 2,
conservative: the sides agree);
NoWildAccess, pointer pun through memory: `pun_noderef` / `pun_self`,
`bytes_ptr_f4` (`pun_noderef` is a NoWildAccess instance but a NoPtrMix arm-2 mutation);
NoUnnamedAddrObs's `puts` arm (`BadUnnamedPuts`) `named_puts` / `unnamed_puts`, `unnamed_puts_st`.
`Equiv.lean` imports this file. No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.F6Corpus

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

/-! ## `fixtures/f6/unnamed_ptrtoint.ll` -/

def unnamed_ptrtointP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/unnamed_ptrtoint.v.ast"
def unnamed_ptrtointV : VProg := vellvm_prog% "fixtures/f6/unnamed_ptrtoint.v.ast"
def unnamed_ptrtointM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/unnamed_ptrtoint.ll"
theorem inF6_unnamed_ptrtoint : Equiv.Fragment.InF6 unnamed_ptrtointP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_unnamed_ptrtoint : lower unnamed_ptrtointP = unnamed_ptrtointV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [unnamed_ptrtointP, unnamed_ptrtointV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_unnamed_ptrtoint : CorrP unnamed_ptrtointP unnamed_ptrtointM :=
  ⟨lower_unnamed_ptrtoint ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_unnamed_ptrtoint : startL unnamed_ptrtointM "unnamed_ptrtoint.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := unnamed_ptrtointM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/named_ptrtoint.ll` -/

def named_ptrtointP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/named_ptrtoint.v.ast"
def named_ptrtointV : VProg := vellvm_prog% "fixtures/f6/named_ptrtoint.v.ast"
def named_ptrtointM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/named_ptrtoint.ll"
theorem inF6_named_ptrtoint : Equiv.Fragment.InF6 named_ptrtointP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_named_ptrtoint : lower named_ptrtointP = named_ptrtointV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [named_ptrtointP, named_ptrtointV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_named_ptrtoint : CorrP named_ptrtointP named_ptrtointM :=
  ⟨lower_named_ptrtoint ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_named_ptrtoint : startL named_ptrtointM "named_ptrtoint.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := named_ptrtointM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/pun_h_i64.ll` -/

def pun_h_i64P : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/pun_h_i64.v.ast"
def pun_h_i64V : VProg := vellvm_prog% "fixtures/f6/pun_h_i64.v.ast"
def pun_h_i64M : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/pun_h_i64.ll"
theorem inF6_pun_h_i64 : Equiv.Fragment.InF6 pun_h_i64P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_pun_h_i64 : lower pun_h_i64P = pun_h_i64V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [pun_h_i64P, pun_h_i64V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_pun_h_i64 : CorrP pun_h_i64P pun_h_i64M :=
  ⟨lower_pun_h_i64 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_pun_h_i64 : startL pun_h_i64M "pun_h_i64.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := pun_h_i64M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/pun_h_cmp.ll` -/

def pun_h_cmpP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/pun_h_cmp.v.ast"
def pun_h_cmpV : VProg := vellvm_prog% "fixtures/f6/pun_h_cmp.v.ast"
def pun_h_cmpM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/pun_h_cmp.ll"
theorem inF6_pun_h_cmp : Equiv.Fragment.InF6 pun_h_cmpP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_pun_h_cmp : lower pun_h_cmpP = pun_h_cmpV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [pun_h_cmpP, pun_h_cmpV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_pun_h_cmp : CorrP pun_h_cmpP pun_h_cmpM :=
  ⟨lower_pun_h_cmp ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_pun_h_cmp : startL pun_h_cmpM "pun_h_cmp.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := pun_h_cmpM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/dangle_icmp.ll` -/

def dangle_icmpP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/dangle_icmp.v.ast"
def dangle_icmpV : VProg := vellvm_prog% "fixtures/f6/dangle_icmp.v.ast"
def dangle_icmpM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/dangle_icmp.ll"
theorem inF6_dangle_icmp : Equiv.Fragment.InF6 dangle_icmpP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_dangle_icmp : lower dangle_icmpP = dangle_icmpV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs dangle_icmpP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs dangle_icmpP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs dangle_icmpP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs dangle_icmpP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, dangle_icmpP, dangle_icmpV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_dangle_icmp : CorrP dangle_icmpP dangle_icmpM :=
  ⟨lower_dangle_icmp ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_dangle_icmp : startL dangle_icmpM "dangle_icmp.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := dangle_icmpM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/dangle_load.ll` -/

def dangle_loadP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/dangle_load.v.ast"
def dangle_loadV : VProg := vellvm_prog% "fixtures/f6/dangle_load.v.ast"
def dangle_loadM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/dangle_load.ll"
theorem inF6_dangle_load : Equiv.Fragment.InF6 dangle_loadP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_dangle_load : lower dangle_loadP = dangle_loadV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs dangle_loadP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs dangle_loadP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs dangle_loadP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs dangle_loadP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, dangle_loadP, dangle_loadV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_dangle_load : CorrP dangle_loadP dangle_loadM :=
  ⟨lower_dangle_load ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_dangle_load : startL dangle_loadM "dangle_load.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := dangle_loadM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/dangle_reuse.ll` -/

def dangle_reuseP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/dangle_reuse.v.ast"
def dangle_reuseV : VProg := vellvm_prog% "fixtures/f6/dangle_reuse.v.ast"
def dangle_reuseM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/dangle_reuse.ll"
theorem inF6_dangle_reuse : Equiv.Fragment.InF6 dangle_reuseP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_dangle_reuse : lower dangle_reuseP = dangle_reuseV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs dangle_reuseP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs dangle_reuseP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs dangle_reuseP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs dangle_reuseP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, dangle_reuseP, dangle_reuseV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_dangle_reuse : CorrP dangle_reuseP dangle_reuseM :=
  ⟨lower_dangle_reuse ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_dangle_reuse : startL dangle_reuseM "dangle_reuse.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := dangle_reuseM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/dangle_stack.ll` -/

def dangle_stackP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/dangle_stack.v.ast"
def dangle_stackV : VProg := vellvm_prog% "fixtures/f6/dangle_stack.v.ast"
def dangle_stackM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/dangle_stack.ll"
theorem inF6_dangle_stack : Equiv.Fragment.InF6 dangle_stackP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_dangle_stack : lower dangle_stackP = dangle_stackV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs dangle_stackP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs dangle_stackP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs dangle_stackP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, dangle_stackP, dangle_stackV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_dangle_stack : CorrP dangle_stackP dangle_stackM :=
  ⟨lower_dangle_stack ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_dangle_stack : startL dangle_stackM "dangle_stack.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := dangle_stackM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/addr_reuse.ll` -/

def addr_reuseP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/addr_reuse.v.ast"
def addr_reuseV : VProg := vellvm_prog% "fixtures/f6/addr_reuse.v.ast"
def addr_reuseM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/addr_reuse.ll"
theorem inF6_addr_reuse : Equiv.Fragment.InF6 addr_reuseP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_addr_reuse : lower addr_reuseP = addr_reuseV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs addr_reuseP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs addr_reuseP) = some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs addr_reuseP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs addr_reuseP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, addr_reuseP, addr_reuseV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_addr_reuse : CorrP addr_reuseP addr_reuseM :=
  ⟨lower_addr_reuse ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_addr_reuse : startL addr_reuseM "addr_reuse.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := addr_reuseM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/heap_gap.ll` -/

def heap_gapP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/heap_gap.v.ast"
def heap_gapV : VProg := vellvm_prog% "fixtures/f6/heap_gap.v.ast"
def heap_gapM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/heap_gap.ll"
theorem inF6_heap_gap : Equiv.Fragment.InF6 heap_gapP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_heap_gap : lower heap_gapP = heap_gapV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs heap_gapP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs heap_gapP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs heap_gapP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, heap_gapP, heap_gapV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_heap_gap : CorrP heap_gapP heap_gapM :=
  ⟨lower_heap_gap ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_heap_gap : startL heap_gapM "heap_gap.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := heap_gapM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/sir_store_ok.ll` -/

def sir_store_okP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/sir_store_ok.v.ast"
def sir_store_okV : VProg := vellvm_prog% "fixtures/f6/sir_store_ok.v.ast"
def sir_store_okM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/sir_store_ok.ll"
theorem inF6_sir_store_ok : Equiv.Fragment.InF6 sir_store_okP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_sir_store_ok : lower sir_store_okP = sir_store_okV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [sir_store_okP, sir_store_okV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_sir_store_ok : CorrP sir_store_okP sir_store_okM :=
  ⟨lower_sir_store_ok ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_sir_store_ok : startL sir_store_okM "sir_store_ok.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := sir_store_okM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/sir_store_wrap.ll` -/

def sir_store_wrapP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/sir_store_wrap.v.ast"
def sir_store_wrapV : VProg := vellvm_prog% "fixtures/f6/sir_store_wrap.v.ast"
def sir_store_wrapM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/sir_store_wrap.ll"
theorem inF6_sir_store_wrap : Equiv.Fragment.InF6 sir_store_wrapP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_sir_store_wrap : lower sir_store_wrapP = sir_store_wrapV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [sir_store_wrapP, sir_store_wrapV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_sir_store_wrap : CorrP sir_store_wrapP sir_store_wrapM :=
  ⟨lower_sir_store_wrap ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_sir_store_wrap : startL sir_store_wrapM "sir_store_wrap.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := sir_store_wrapM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/wild_inbounds.ll` -/

def wild_inboundsP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/wild_inbounds.v.ast"
def wild_inboundsV : VProg := vellvm_prog% "fixtures/f6/wild_inbounds.v.ast"
def wild_inboundsM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/wild_inbounds.ll"
theorem inF6_wild_inbounds : Equiv.Fragment.InF6 wild_inboundsP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_wild_inbounds : lower wild_inboundsP = wild_inboundsV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [wild_inboundsP, wild_inboundsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_wild_inbounds : CorrP wild_inboundsP wild_inboundsM :=
  ⟨lower_wild_inbounds ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_wild_inbounds : startL wild_inboundsM "wild_inbounds.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := wild_inboundsM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/wild_inside.ll` -/

def wild_insideP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/wild_inside.v.ast"
def wild_insideV : VProg := vellvm_prog% "fixtures/f6/wild_inside.v.ast"
def wild_insideM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/wild_inside.ll"
theorem inF6_wild_inside : Equiv.Fragment.InF6 wild_insideP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_wild_inside : lower wild_insideP = wild_insideV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [wild_insideP, wild_insideV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_wild_inside : CorrP wild_insideP wild_insideM :=
  ⟨lower_wild_inside ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_wild_inside : startL wild_insideM "wild_inside.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := wild_insideM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/wild_next.ll` -/

def wild_nextP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/wild_next.v.ast"
def wild_nextV : VProg := vellvm_prog% "fixtures/f6/wild_next.v.ast"
def wild_nextM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/wild_next.ll"
theorem inF6_wild_next : Equiv.Fragment.InF6 wild_nextP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_wild_next : lower wild_nextP = wild_nextV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [wild_nextP, wild_nextV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_wild_next : CorrP wild_nextP wild_nextM :=
  ⟨lower_wild_next ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_wild_next : startL wild_nextM "wild_next.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := wild_nextM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/wild_const.ll` -/

def wild_constP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/wild_const.v.ast"
def wild_constV : VProg := vellvm_prog% "fixtures/f6/wild_const.v.ast"
def wild_constM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/wild_const.ll"
theorem inF6_wild_const : Equiv.Fragment.InF6 wild_constP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_wild_const : lower wild_constP = wild_constV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [wild_constP, wild_constV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_wild_const : CorrP wild_constP wild_constM :=
  ⟨lower_wild_const ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_wild_const : startL wild_constM "wild_const.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := wild_constM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/nofree_free.ll`, `nofree_free_ctl.ll` (F6's `noNofreeDef`, D-0023)

A `nofree` definition that frees a block older than its call is UB in LLVM2Lean and defined in
Vellvm (D-0023). F6 drops `freeOk` only for modules without a `nofree` definition (`noNofreeDef`):
the mutation is outside F6, the control (no `nofree`) inside. -/

def nofree_freeP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/nofree_free.v.ast"
def nofree_free_ctlP : Equiv.Fragment.Prog :=
  vellvm_ast% "fixtures/f6/nofree_free_ctl.v.ast"

theorem not_inF6_nofree_free : ¬ Equiv.Fragment.InF6 nofree_freeP := by decide +kernel
theorem inF6_nofree_free_ctl : Equiv.Fragment.InF6 nofree_free_ctlP := by decide +kernel

/-! ## F6's clause 6, `NoPtrMix` (`F6.BadPtrMix`): arm-1 mutations `foreign_int.ll`, `nullmix.ll`;
instance `ptrmix_whole.ll`; `ptrmix_intbytes.ll` (an arm-1 instance and an arm-2 mutation)

A `load ptr` over bytes that
are not one pointer's, then only `ptrtoint`/`icmp`. Vellvm returns 1 (a `nil_prov` address);
LLVM2Lean is *unsupported* (`addrRead`, "mixed pointer fragments") at every oracle.
`ptrmix_whole` (an intact 8-byte copy)
and `ptrmix_intbytes` (integer bytes) return 1 on both sides. Arm 2 (`BadIntPtrLoad`)
excludes `ptrmix_intbytes` conservatively, so it is a mutation where the sides agree.
`InF6a` is in `F6Examples`
(it needs `Whole.F6`). -/

/-! ## `docs/hypotheses/ptrrun/foreign_int.ll` -/

def foreign_intP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/ptrrun/foreign_int.ll.v.ast"
def foreign_intV : VProg := vellvm_prog% "fixtures/ptrrun/foreign_int.ll.v.ast"
def foreign_intM : LLVM2Lean.IR.Module := ll_file% "fixtures/ptrrun/foreign_int.ll"
theorem inF6_foreign_int : Equiv.Fragment.InF6 foreign_intP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_foreign_int : lower foreign_intP = foreign_intV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs foreign_intP) = some ([], [[], [], [], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs foreign_intP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs foreign_intP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, foreign_intP, foreign_intV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_foreign_int : CorrP foreign_intP foreign_intM :=
  ⟨lower_foreign_int ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_foreign_int : startL foreign_intM "foreign_int.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := foreign_intM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/d0045/nullmix.ll` -/

def nullmixP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0045/nullmix.v.ast"
def nullmixV : VProg := vellvm_prog% "fixtures/d0045/nullmix.v.ast"
def nullmixM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0045/nullmix.ll"
theorem inF6_nullmix : Equiv.Fragment.InF6 nullmixP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_nullmix : lower nullmixP = nullmixV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs nullmixP) = some ([], [[], [], [], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs nullmixP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs nullmixP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, nullmixP, nullmixV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_nullmix : CorrP nullmixP nullmixM :=
  ⟨lower_nullmix ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_nullmix : startL nullmixM "nullmix.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := nullmixM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/ptrmix_whole.ll` -/

def ptrmix_wholeP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/ptrmix_whole.v.ast"
def ptrmix_wholeV : VProg := vellvm_prog% "fixtures/f6/ptrmix_whole.v.ast"
def ptrmix_wholeM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/ptrmix_whole.ll"
theorem inF6_ptrmix_whole : Equiv.Fragment.InF6 ptrmix_wholeP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_ptrmix_whole : lower ptrmix_wholeP = ptrmix_wholeV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs ptrmix_wholeP) = some ([], [[], [], [], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs ptrmix_wholeP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs ptrmix_wholeP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, ptrmix_wholeP, ptrmix_wholeV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_ptrmix_whole : CorrP ptrmix_wholeP ptrmix_wholeM :=
  ⟨lower_ptrmix_whole ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_ptrmix_whole : startL ptrmix_wholeM "ptrmix_whole.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := ptrmix_wholeM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/ptrmix_intbytes.ll` -/

def ptrmix_intbytesP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/ptrmix_intbytes.v.ast"
def ptrmix_intbytesV : VProg := vellvm_prog% "fixtures/f6/ptrmix_intbytes.v.ast"
def ptrmix_intbytesM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/ptrmix_intbytes.ll"
theorem inF6_ptrmix_intbytes : Equiv.Fragment.InF6 ptrmix_intbytesP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_ptrmix_intbytes : lower ptrmix_intbytesP = ptrmix_intbytesV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [ptrmix_intbytesP, ptrmix_intbytesV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_ptrmix_intbytes : CorrP ptrmix_intbytesP ptrmix_intbytesM :=
  ⟨lower_ptrmix_intbytes ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_ptrmix_intbytes : startL ptrmix_intbytesM "ptrmix_intbytes.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := ptrmix_intbytesM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/pun_self.ll` -/

def pun_selfP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/pun_self.v.ast"
def pun_selfV : VProg := vellvm_prog% "fixtures/f6/pun_self.v.ast"
def pun_selfM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/pun_self.ll"
theorem inF6_pun_self : Equiv.Fragment.InF6 pun_selfP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_pun_self : lower pun_selfP = pun_selfV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [pun_selfP, pun_selfV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_pun_self : CorrP pun_selfP pun_selfM :=
  ⟨lower_pun_self ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_pun_self : startL pun_selfM "pun_self.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := pun_selfM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/pun_noderef.ll` -/

def pun_noderefP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/pun_noderef.v.ast"
def pun_noderefV : VProg := vellvm_prog% "fixtures/f6/pun_noderef.v.ast"
def pun_noderefM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/pun_noderef.ll"
theorem inF6_pun_noderef : Equiv.Fragment.InF6 pun_noderefP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_pun_noderef : lower pun_noderefP = pun_noderefV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [pun_noderefP, pun_noderefV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_pun_noderef : CorrP pun_noderefP pun_noderefM :=
  ⟨lower_pun_noderef ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_pun_noderef : startL pun_noderefM "pun_noderef.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := pun_noderefM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/bytes_ptr_f4.ll` -/

def bytes_ptr_f4P : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/bytes_ptr_f4.v.ast"
def bytes_ptr_f4V : VProg := vellvm_prog% "fixtures/f6/bytes_ptr_f4.v.ast"
def bytes_ptr_f4M : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/bytes_ptr_f4.ll"
theorem inF6_bytes_ptr_f4 : Equiv.Fragment.InF6 bytes_ptr_f4P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_bytes_ptr_f4 : lower bytes_ptr_f4P = bytes_ptr_f4V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [bytes_ptr_f4P, bytes_ptr_f4V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_bytes_ptr_f4 : CorrP bytes_ptr_f4P bytes_ptr_f4M :=
  ⟨lower_bytes_ptr_f4 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_bytes_ptr_f4 : startL bytes_ptr_f4M "bytes_ptr_f4.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := bytes_ptr_f4M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## NoPtrMix's second arm:
`nullpun.ll`, `nullpun5.ll` (mutations), `nullpun_ctl.ll` (control)

A `nil_prov` pointer made by an N-2 pun (`load ptr` of integer bytes) is stored, then 4 bytes of
another nil-provenance pointer are `memcpy`'d over it. Vellvm holds `BYTE_Pointer` bytes of two
pointers with the *same* value and provenance (`OnePtrBytes`), so arm 1 of `BadPtrMix` does not
fire; LLVM2Lean holds integer bytes next to `.val` fragments and refuses the `load ptr`
(*unsupported*, "mixed pointer fragments"). Arm 2 of `BadPtrMix` excludes the pun `load ptr` itself.
`nullpun5` is the same with the value 5 (`gep i8, ptr null, 5`); `nullpun_ctl` drops the `memcpy`
and returns 1 on both sides. `InF6a` is in `F6Examples` (it needs `Whole.F6`). -/

/-! ## `fixtures/f6/nullpun.ll` -/

def nullpunP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/nullpun.v.ast"
def nullpunV : VProg := vellvm_prog% "fixtures/f6/nullpun.v.ast"
def nullpunM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/nullpun.ll"
theorem inF6_nullpun : Equiv.Fragment.InF6 nullpunP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_nullpun : lower nullpunP = nullpunV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs nullpunP) = some ([], [[], [], [], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs nullpunP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs nullpunP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, nullpunP, nullpunV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
  all_goals (and_intros <;> first | decide +kernel | simp [typ_to_dtyp, typ_to_dtyp_base_option])

theorem corrP_nullpun : CorrP nullpunP nullpunM :=
  ⟨lower_nullpun ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_nullpun : startL nullpunM "nullpun.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := nullpunM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/nullpun5.ll` -/

def nullpun5P : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/nullpun5.v.ast"
def nullpun5V : VProg := vellvm_prog% "fixtures/f6/nullpun5.v.ast"
def nullpun5M : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/nullpun5.ll"
theorem inF6_nullpun5 : Equiv.Fragment.InF6 nullpun5P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_nullpun5 : lower nullpun5P = nullpun5V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs nullpun5P) = some ([], [[], [], [], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs nullpun5P) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs nullpun5P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, nullpun5P, nullpun5V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
  all_goals (and_intros <;> first | decide +kernel | simp [typ_to_dtyp, typ_to_dtyp_base_option])

theorem corrP_nullpun5 : CorrP nullpun5P nullpun5M :=
  ⟨lower_nullpun5 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_nullpun5 : startL nullpun5M "nullpun5.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := nullpun5M.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/nullpun_ctl.ll` -/

def nullpun_ctlP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/nullpun_ctl.v.ast"
def nullpun_ctlV : VProg := vellvm_prog% "fixtures/f6/nullpun_ctl.v.ast"
def nullpun_ctlM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/nullpun_ctl.ll"
theorem inF6_nullpun_ctl : Equiv.Fragment.InF6 nullpun_ctlP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_nullpun_ctl : lower nullpun_ctlP = nullpun_ctlV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memcpy.p0.p0.i64")) (callee_attrs nullpun_ctlP) = some ([], [[], [], [], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs nullpun_ctlP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs nullpun_ctlP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, nullpun_ctlP, nullpun_ctlV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
  all_goals (and_intros <;> first | decide +kernel | simp [typ_to_dtyp, typ_to_dtyp_base_option])

theorem corrP_nullpun_ctl : CorrP nullpun_ctlP nullpun_ctlM :=
  ⟨lower_nullpun_ctl ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_nullpun_ctl : startL nullpun_ctlM "nullpun_ctl.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := nullpun_ctlM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/named_puts.ll` -/

def named_putsP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/named_puts.v.ast"
def named_putsV : VProg := vellvm_prog% "fixtures/f6/named_puts.v.ast"
def named_putsM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/named_puts.ll"
theorem inF6_named_puts : Equiv.Fragment.InF6 named_putsP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_named_puts : lower named_putsP = named_putsV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs named_putsP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs named_putsP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs named_putsP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, named_putsP, named_putsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_named_puts : CorrP named_putsP named_putsM :=
  ⟨lower_named_puts ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_named_puts : startL named_putsM "named_puts.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := named_putsM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/unnamed_puts.ll` -/

def unnamed_putsP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/unnamed_puts.v.ast"
def unnamed_putsV : VProg := vellvm_prog% "fixtures/f6/unnamed_puts.v.ast"
def unnamed_putsM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/unnamed_puts.ll"
theorem inF6_unnamed_puts : Equiv.Fragment.InF6 unnamed_putsP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_unnamed_puts : lower unnamed_putsP = unnamed_putsV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs unnamed_putsP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs unnamed_putsP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs unnamed_putsP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, unnamed_putsP, unnamed_putsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_unnamed_puts : CorrP unnamed_putsP unnamed_putsM :=
  ⟨lower_unnamed_puts ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_unnamed_puts : startL unnamed_putsM "unnamed_puts.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := unnamed_putsM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `unnamed_puts_st.ll`

`unnamed_puts.ll` with `@c` stored into `@g` at run time instead of by the initialiser: the
`puts` arm of `BadUnnamedObs` fires after the `store`. -/

def unnamed_puts_stP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/unnamed_puts_st.v.ast"
def unnamed_puts_stV : VProg := vellvm_prog% "fixtures/f6/unnamed_puts_st.v.ast"
def unnamed_puts_stM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/unnamed_puts_st.ll"
theorem inF6_unnamed_puts_st : Equiv.Fragment.InF6 unnamed_puts_stP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_unnamed_puts_st : lower unnamed_puts_stP = unnamed_puts_stV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs unnamed_puts_stP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs unnamed_puts_stP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs unnamed_puts_stP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, unnamed_puts_stP, unnamed_puts_stV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil]

theorem corrP_unnamed_puts_st : CorrP unnamed_puts_stP unnamed_puts_stM :=
  ⟨lower_unnamed_puts_st ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_unnamed_puts_st : startL unnamed_puts_stM "unnamed_puts_st.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := unnamed_puts_stM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/ptrint_wrap.ll` -/

def ptrint_wrapP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/ptrint_wrap.v.ast"
def ptrint_wrapV : VProg := vellvm_prog% "fixtures/f6/ptrint_wrap.v.ast"
def ptrint_wrapM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/ptrint_wrap.ll"
theorem inF6_ptrint_wrap : Equiv.Fragment.InF6 ptrint_wrapP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_ptrint_wrap : lower ptrint_wrapP = ptrint_wrapV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [ptrint_wrapP, ptrint_wrapV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_ptrint_wrap : CorrP ptrint_wrapP ptrint_wrapM :=
  ⟨lower_ptrint_wrap ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_ptrint_wrap : startL ptrint_wrapM "ptrint_wrap.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := ptrint_wrapM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `fixtures/f6/ptrint_ok.ll` -/

def ptrint_okP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/ptrint_ok.v.ast"
def ptrint_okV : VProg := vellvm_prog% "fixtures/f6/ptrint_ok.v.ast"
def ptrint_okM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/ptrint_ok.ll"
theorem inF6_ptrint_ok : Equiv.Fragment.InF6 ptrint_okP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_ptrint_ok : lower ptrint_okP = ptrint_okV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [ptrint_okP, ptrint_okV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_ptrint_ok : CorrP ptrint_okP ptrint_okM :=
  ⟨lower_ptrint_ok ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_ptrint_ok : startL ptrint_okM "ptrint_ok.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := ptrint_okM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-! ## `select_roots.ll`

`%r = select i1 %c, ptr %a, ptr %b` between two `malloc` results: `%r` is a malloc root
(`mallocRootsD`), the root branch of `OpSimF6.select_sim6` (`F6Examples.selectRoots_*`). -/

def select_rootsP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/select_roots.v.ast"
def select_rootsV : VProg := vellvm_prog% "fixtures/f6/select_roots.v.ast"
def select_rootsM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/select_roots.ll"
theorem inF6_select_roots : Equiv.Fragment.InF6 select_rootsP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_select_roots : lower select_rootsP = select_rootsV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs select_rootsP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs select_rootsP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs select_rootsP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, select_rootsP, select_rootsV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_select_roots : CorrP select_rootsP select_rootsM :=
  ⟨lower_select_roots ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem start_select_roots : startL select_rootsM "select_roots.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := select_rootsM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

end Equiv.Whole.F6Corpus
